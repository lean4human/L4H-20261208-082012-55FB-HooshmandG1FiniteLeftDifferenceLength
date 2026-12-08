import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.SetTheory.Cardinal.Order

open scoped Pointwise
open Cardinal

universe u

variable {G : Type u} [Group G]

/-- The initial layer is A, and each successor takes the left difference set. -/
def HooshmandG1.diffIter (A : Set G) (n : ℕ) : Set G :=
  Nat.rec A (fun _ S => S⁻¹ * S) n

/-- The left infinity-difference set is the union over positive layers. -/
def HooshmandG1.positiveUnion (A : Set G) : Set G :=
  {g | ∃ n : ℕ, 0 < n ∧ g ∈ HooshmandG1.diffIter A n}

/-- Directness means that a product a * b determines the pair (a, b). -/
def HooshmandG1.direct (A B : Set G) : Prop :=
  Function.Injective (fun p : A × B => (p.1 : G) * (p.2 : G))

/-- A right subfactor is maximal under inclusion among direct right subsets. -/
def HooshmandG1.rightSubfactor (A B : Set G) : Prop :=
  HooshmandG1.direct A B ∧
    ∀ C : Set G, B ⊆ C → HooshmandG1.direct A C → C ⊆ B

def HooshmandG1.rightCardinalities (A : Set G) : Set Cardinal.{u} :=
  {c | ∃ B : Set G, HooshmandG1.rightSubfactor A B ∧ Cardinal.mk B = c}

noncomputable def HooshmandG1.upperRight (A : Set G) : Cardinal.{u} :=
  sSup (HooshmandG1.rightCardinalities A)

noncomputable def HooshmandG1.lowerRight (A : Set G) : Cardinal.{u} :=
  sInf (HooshmandG1.rightCardinalities A)

/-- Hooshmand §1.4(g1), stated for groups in Lean's universe zero. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] (A : Set G),
    HooshmandG1.positiveUnion A = Set.univ →
    (∃ n : ℕ, IsLeast
      {k | HooshmandG1.diffIter A k = HooshmandG1.diffIter A (k + 1)} n) →
    HooshmandG1.upperRight A < ℵ₀ ∨ HooshmandG1.lowerRight A < ℵ₀
