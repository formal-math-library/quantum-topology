import Canon.Lemmas.GradedModule.Internal
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Gradings with everything in one degree

* `GradedModule.concentratedAt G i₀`: the family of additive subgroups of `G` with the whole
  group in position `i₀` and zero elsewhere; it is an internal direct sum.
* `GradedModule.trivialGrading K`: the trivial grading of a ring, with everything in degree
  `0`, and its `GradedRing` instance.
* `GradedModule.smul_mem_concentratedAt`: a module over a ring with the trivial grading,
  placed in one degree, satisfies the compatibility law of graded modules.
-/

open DirectSum

namespace GradedModule

variable {ι : Type*} [DecidableEq ι]

section AddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- The family of additive subgroups with the whole group in position `i₀` and the zero
subgroup elsewhere. -/
def concentratedAt (G : Type*) [AddCommGroup G] (i₀ : ι) : ι → AddSubgroup G :=
  fun i => if i = i₀ then ⊤ else ⊥

/-- Every element lies in the component of position `i₀`. -/
theorem mem_concentratedAt_self (i₀ : ι) (x : G) : x ∈ concentratedAt G i₀ i₀ := by
  simp [concentratedAt]

/-- The components away from `i₀` contain only zero. -/
theorem mem_concentratedAt_of_ne {i₀ i : ι} (h : i ≠ i₀) {x : G} :
    x ∈ concentratedAt G i₀ i ↔ x = 0 := by
  simp [concentratedAt, h]

/-- The family with the whole group in one position is an internal direct sum. -/
theorem isInternal_concentratedAt (i₀ : ι) : IsInternal (concentratedAt G i₀) := by
  rw [isInternal_addSubgroup_iff]
  refine ⟨fun i => ?_, ?_⟩
  · by_cases h : i = i₀
    · subst h
      rw [disjoint_iff_inf_le]
      rintro x ⟨-, hx⟩
      have hle : (⨆ j, ⨆ (_ : j ≠ i), concentratedAt G i j) ≤ ⊥ :=
        iSup₂_le fun j hj => by simp [concentratedAt, hj]
      exact hle hx
    · simp [concentratedAt, h]
  · exact eq_top_iff.2 fun x _ =>
      (le_iSup (concentratedAt G i₀) i₀) (mem_concentratedAt_self i₀ x)

end AddSubgroup

section TrivialGrading

variable (K : Type*) [Ring K]

/-- The trivial grading of a ring by the integers: the whole ring sits in degree `0`. -/
def trivialGrading : ℤ → AddSubgroup K :=
  concentratedAt K 0

variable {K}

/-- Every element of a ring with the trivial grading has degree `0`. -/
theorem mem_trivialGrading_zero (a : K) : a ∈ trivialGrading K 0 :=
  mem_concentratedAt_self 0 a

/-- In a ring with the trivial grading only zero has a degree other than `0`. -/
theorem mem_trivialGrading_of_ne {i : ℤ} (h : i ≠ 0) {a : K} : a ∈ trivialGrading K i ↔ a = 0 :=
  mem_concentratedAt_of_ne h

variable (K)

noncomputable instance trivialGrading.instGradedRing : GradedRing (trivialGrading K) where
  one_mem := mem_concentratedAt_self 0 1
  mul_mem i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj
        exact mem_concentratedAt_self 0 _
      · rw [(mem_concentratedAt_of_ne hj).1 hb, mul_zero]
        exact zero_mem _
    · rw [(mem_concentratedAt_of_ne hi).1 ha, zero_mul]
      exact zero_mem _
  toDecomposition := (isInternal_concentratedAt 0).chooseDecomposition

variable {K}

/-- A module over a ring with the trivial grading, placed in degree `d`, satisfies the
compatibility of the action with the degrees. -/
theorem smul_mem_concentratedAt {V : Type*} [AddCommGroup V] [Module K V] (d : ℤ) {i j : ℤ}
    {a : K} {m : V} (ha : a ∈ trivialGrading K i) (hm : m ∈ concentratedAt V d j) :
    a • m ∈ concentratedAt V d (i + j) := by
  by_cases hj : j = d
  · by_cases hi : i = 0
    · subst hi hj
      rw [zero_add]
      exact mem_concentratedAt_self _ _
    · rw [(mem_concentratedAt_of_ne hi).1 ha, zero_smul]
      exact zero_mem _
  · rw [(mem_concentratedAt_of_ne hj).1 hm, smul_zero]
    exact zero_mem _

end TrivialGrading

end GradedModule
