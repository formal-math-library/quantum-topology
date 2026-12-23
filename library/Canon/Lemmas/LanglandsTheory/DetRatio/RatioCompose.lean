import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.RatioScalar
import Mathlib.RingTheory.PicardGroup

/-!
# Ratios of three inclusions and bilinear values on a line

The ratios of three inclusions of one complex compose.  Semilinear values on an invertible module
are symmetric: the product of the values at two elements does not see their order.

## Main results

* `LanglandsTheory.ratioMap_comp`
* `LanglandsTheory.mul_comm_values`
-/

noncomputable section

universe u

open Matrix Module DetCohomology DetCohomology.Inclusion exteriorPower TensorProduct
open LanglandsSpectral

namespace LanglandsTheory

variable {R : Type u} [CommRing R]

section Ratio

variable {M₀ M₁ N₀ N₁ L₀ L₁ X₀ X₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup L₀] [AddCommGroup L₁] [AddCommGroup X₀] [AddCommGroup X₁]
  [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁] [Module R L₀] [Module R L₁]
  [Module R X₀] [Module R X₁]
  {d : M₀ →ₗ[R] M₁} {d₀ : N₀ →ₗ[R] N₁} {d₁ : L₀ →ₗ[R] L₁} {d₂ : X₀ →ₗ[R] X₁}
  {I₀ : Inclusion d d₀} {I₁ : Inclusion d d₁} {I₂ : Inclusion d d₂}
  {T₀ T₁ T₂ : Type u} [AddCommGroup T₀] [Module R T₀] [AddCommGroup T₁] [Module R T₁]
  [AddCommGroup T₂] [Module R T₂]
  (P₀ : Classes I₀ T₀) (P₁ : Classes I₁ T₁) (P₂ : Classes I₂ T₂) {n : ℕ}

/-- **Ratios compose.** -/
theorem ratioMap_comp (a : Res d) (b₀ : Res d₀) (b₁ : Res d₁) (b₂ : Res d₂)
    (β₀ : Basis (Fin n) R T₀) (β₁ : Basis (Fin n) R T₁) (β₂ : Basis (Fin n) R T₂) :
    ratioMap P₁ P₂ a b₁ b₂ β₁ β₂ ∘ₗ ratioMap P₀ P₁ a b₀ b₁ β₀ β₁ =
      ratioMap P₀ P₂ a b₀ b₂ β₀ β₂ := by
  refine LinearMap.ext fun x => ?_
  simp only [ratioMap, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    map_smul, topDet_ιMulti, Basis.det_self, smul_smul, mul_one]
  congr 1
  have h := Ring.inverse_mul_cancel _ (P₁.isUnit_twistScalar a b₁ β₁)
  linear_combination
    (P₀.twistScalar a b₀ β₀ * topDet β₀ x * Ring.inverse (P₂.twistScalar a b₂ β₂)) * h

end Ratio

section Values

variable {S : Type u} [CommRing S] {σ : R →+* S} {M : Type u} [AddCommGroup M] [Module R M]
  [Module.Invertible R M]

/-- **On an invertible module the product of two semilinear values is symmetric.** -/
theorem mul_comm_values (u v : M →+ S) (hu : ∀ (r : R) x, u (r • x) = σ r * u x)
    (hv : ∀ (r : R) x, v (r • x) = σ r * v x) (x y : M) : u x * v y = u y * v x := by
  let _ : Module R S := Module.compHom S σ
  let f : M ⊗[R] M →ₗ[R] S := TensorProduct.lift (LinearMap.mk₂ R (fun x y => u x * v y)
    (fun a b c => by rw [map_add, add_mul])
    (fun r a c => by
      change u (r • a) * v c = σ r * (u a * v c)
      rw [hu, mul_assoc])
    (fun a b c => by rw [map_add, mul_add])
    (fun r a c => by
      change u a * v (r • c) = σ r * (u a * v c)
      rw [hv]
      ring))
  exact congrArg f (Module.Invertible.tmul_comm (m₁ := x) (m₂ := y))

variable {P : Type u} [AddCommGroup P] [Module S P] {ι : Type*}

/-- Values without a common zero cancel. -/
theorem eq_of_forall_smul_eq {u : ι → S} (hu : Ideal.span (Set.range u) = ⊤) {p p' : P}
    (h : ∀ x, u x • p = u x • p') : p = p' := by
  obtain ⟨s, hs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (show (1 : S) ∈ Submodule.span S (Set.range u) from hu.ge Submodule.mem_top)
  rw [← one_smul S p, ← one_smul S p', ← hs, Finsupp.sum, Finset.sum_smul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun x _ => by rw [smul_assoc, smul_assoc, h]

/-- **A quotient of semilinear values on an invertible module is a scalar**: with the first
values without a common zero, some element has as multiples by the first those of a given one by
the second. -/
theorem existsUnique_smul_eq (u v : M →+ S) (hu : ∀ (r : R) x, u (r • x) = σ r * u x)
    (hv : ∀ (r : R) x, v (r • x) = σ r * v x) (hspan : Ideal.span (Set.range u) = ⊤) (p : P) :
    ∃! p' : P, ∀ x, u x • p' = v x • p := by
  obtain ⟨s, hs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (show (1 : S) ∈ Submodule.span S (Set.range u) from hspan.ge Submodule.mem_top)
  refine ⟨(s.sum fun y c => c * v y) • p, fun x => ?_, fun p' hp' => ?_⟩
  · rw [smul_smul]
    congr 1
    calc u x * (s.sum fun y c => c * v y) = s.sum fun y c => c • u y * v x := by
          rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [smul_eq_mul, mul_left_comm, mul_comm_values u v hu hv x y, mul_assoc]
      _ = v x := by
          rw [Finsupp.sum, ← Finset.sum_mul]
          exact (congrArg (· * v x) hs).trans (one_mul _)
  · refine eq_of_forall_smul_eq hspan fun x => (hp' x).trans ?_
    rw [smul_smul]
    congr 1
    calc v x = (s.sum fun y c => c • u y) * v x := by rw [hs, one_mul]
      _ = u x * (s.sum fun y c => c * v y) := by
          rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [smul_eq_mul, mul_left_comm (u x), mul_comm_values u v hu hv x y, mul_assoc]

end Values

end LanglandsTheory

end
