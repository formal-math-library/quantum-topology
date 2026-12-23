/-
The weight spaces of a representation for Chevalley generators.
-/
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Weight spaces

Let `b` be Chevalley generators of a Lie algebra and `R` a representation.  The weight space
of `μ : ι → ℤ` is the common eigenspace of the coroots `h i` with the eigenvalues `μ i`.

## Main results

* `LieAlgebra.Basis.apply_mem_of_forall`: a subspace stable under the `e i` and the `f i` is stable.
* `LieAlgebra.Basis.apply_mem_weightVectors`: root vectors shift the weights.
* `LieAlgebra.Basis.iSupIndep_weightVectors`: the weight spaces are independent.
* `LieAlgebra.Basis.iSup_weightVectors_eq_top`: they span an irreducible representation that has a
  weight.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Module

namespace LieAlgebra.Basis

variable {ι K : Type*} [Finite ι] [Field K] {g : Type*} [LieRing g] [LieAlgebra K g]
  {H : LieSubalgebra K g} (b : LieAlgebra.Basis ι H) {V : Type*} [AddCommGroup V] [Module K V]
  (R : g →ₗ⁅K⁆ Module.End K V)

/-- The vectors of the weight `μ`. -/
def weightVectors (μ : ι → ℤ) : Submodule K V := ⨅ i, (R (b.h i)).eigenspace (μ i : K)

variable {b R}

theorem mem_weightVectors {μ : ι → ℤ} {u : V} :
    u ∈ b.weightVectors R μ ↔ ∀ i, R (b.h i) u = (μ i : K) • u := by
  simp [weightVectors, Submodule.mem_iInf]

/-- The bracket of two elements on a vector. -/
theorem apply_apply (x y : g) (u : V) : R x (R y u) = R y (R x u) + R ⁅x, y⁆ u := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
  simp

/-- A subspace that is stable under the raising and the lowering generators is stable. -/
theorem apply_mem_of_forall {S : Submodule K V} (he : ∀ i, ∀ u ∈ S, R (b.e i) u ∈ S)
    (hf : ∀ i, ∀ u ∈ S, R (b.f i) u ∈ S) (x : g) : ∀ u ∈ S, R x u ∈ S := by
  have hx : x ∈ LieSubalgebra.lieSpan K g (Set.range b.e ∪ Set.range b.f) := by
    rw [b.span_ef]
    trivial
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx => obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hx; exacts [he i, hf i]
  | zero => simp
  | add x y _ _ hx hy => exact fun u hu => by simpa using S.add_mem (hx u hu) (hy u hu)
  | smul a x _ hx => exact fun u hu => by simpa using S.smul_mem a (hx u hu)
  | lie x y _ _ hx hy =>
    intro u hu
    rw [eq_sub_of_add_eq' (apply_apply x y u).symm]
    exact S.sub_mem (hx _ (hy u hu)) (hy _ (hx u hu))

/-- An element of the weight `m` shifts the weights by `m`. -/
theorem apply_mem_weightVectors {x : g} {m : ι → ℤ} (hx : ∀ i, ⁅b.h i, x⁆ = m i • x) {μ : ι → ℤ}
    {u : V} (hu : u ∈ b.weightVectors R μ) : R x u ∈ b.weightVectors R (μ + m) := by
  rw [mem_weightVectors] at hu ⊢
  intro i
  rw [apply_apply, hu i, hx i, map_smul, map_zsmul, LinearMap.smul_apply, Pi.add_apply,
    Int.cast_add, add_smul, Int.cast_smul_eq_zsmul K (m i)]

/-- The powers of an element of the weight `m` shift the weights by the multiples of `m`. -/
theorem pow_apply_mem_weightVectors {x : g} {m : ι → ℤ} (hx : ∀ i, ⁅b.h i, x⁆ = m i • x)
    {μ : ι → ℤ} {u : V} (hu : u ∈ b.weightVectors R μ) (k : ℕ) :
    (R x ^ k) u ∈ b.weightVectors R (μ + k • m) := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
    exact apply_mem_weightVectors hx ih

/-- The weight spaces are independent. -/
theorem iSupIndep_weightVectors [CharZero K] : iSupIndep (b.weightVectors R) := by
  have hcomm (i j : ι) : Commute (R (b.h i)) (R (b.h j)) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, b.lie_h_h, map_zero]
  refine ((Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun i => R (b.h i))
    fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ).comp
      (f := fun (μ : ι → ℤ) i => (μ i : K)) fun μ ν h => funext fun i =>
        Int.cast_injective (congrFun h i)).mono fun μ => ?_
  exact iInf_mono fun i => (R (b.h i)).eigenspace_le_maxGenEigenspace

/-- The weight spaces span an irreducible representation that has a weight. -/
theorem iSup_weightVectors_eq_top
    (hR : ∀ S : Submodule K V, (∀ x, ∀ u ∈ S, R x u ∈ S) → S = ⊥ ∨ S = ⊤) {v : V} (hv : v ≠ 0)
    {x : ι → ℤ} (hw : v ∈ b.weightVectors R x) : ⨆ μ, b.weightVectors R μ = ⊤ := by
  have key {y : g} {m : ι → ℤ} (hy : ∀ i, ⁅b.h i, y⁆ = m i • y) :
      ∀ u ∈ ⨆ μ, b.weightVectors R μ, R y u ∈ ⨆ μ, b.weightVectors R μ := fun u hu => by
    induction hu using Submodule.iSup_induction' with
    | mem μ u hu => exact Submodule.mem_iSup_of_mem _ (apply_mem_weightVectors hy hu)
    | zero => simp
    | add u w _ _ hu hw => simpa using add_mem hu hw
  refine (hR _ (apply_mem_of_forall (fun i => key (b.lie_h_e i)) fun i =>
    key (m := fun j => -b.A i j) (b.lie_h_f i))).resolve_left fun h => hv ?_
  exact (Submodule.mem_bot K).1 (h ▸ Submodule.mem_iSup_of_mem x hw)

end LieAlgebra.Basis
