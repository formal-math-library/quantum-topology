import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.TopPower
import Canon.Lemmas.LanglandsStatement.RankedDeterminant
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Maps of top exterior powers along a change of scalars

For finite projective modules of constant rank `n` and their changes of scalars, a map of the top
exterior powers has one map over the new scalars that commutes with the changes, and these maps
span all of them.

## Main results

* `LanglandsSpectral.exists_pushedMap`, `LanglandsSpectral.span_pushedMap`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra TensorProduct
open exteriorPower LanglandsStatement.RankedDet

namespace LanglandsSpectral

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] {Q Q' Q₁ Q₁' : Type u}
  [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R' Q'] [AddCommGroup Q₁] [Module R Q₁]
  [AddCommGroup Q₁'] [Module R' Q₁'] {n : ℕ} [Module.Finite R Q] [Module.Projective R Q]
  (hQ : ∀ p, Module.rankAtStalk (R := R) Q p = n)
  {g : Q →ₛₗ[algebraMap R R'] Q'} (Λ : R' ⊗[R] Q →ₗ[R'] Q') (hΛ : Function.Bijective Λ)
  (hΛg : ∀ q, Λ (1 ⊗ₜ q) = g q) (g₁ : Q₁ →ₛₗ[algebraMap R R'] Q₁')

/-- Semilinear maps of exterior powers preserve generation. -/
theorem span_range_semilinearMap {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R' M'] (f : M →ₛₗ[algebraMap R R'] M')
    (h : Submodule.span R' (Set.range f) = ⊤) (m : ℕ) :
    Submodule.span R' (Set.range (semilinearMap (algebraMap R R') m f)) = ⊤ := by
  refine eq_top_iff.2 ((ιMulti_span_of_span R' m M' h).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨q, hq, rfl⟩
  choose v hv using fun i => hq ⟨i, rfl⟩
  exact Submodule.subset_span
    ⟨ιMulti R m v, (semilinearMap_ιMulti f v).trans (congrArg _ (funext hv))⟩

omit [Module.Finite R Q] [Module.Projective R Q] in
include hΛ hΛg in
/-- The images of a change of scalars generate. -/
theorem span_range_of_bijective : Submodule.span R' (Set.range g) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨z, rfl⟩ := hΛ.2 y
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add a c ha hc => rw [map_add]; exact add_mem ha hc
  | tmul b q =>
    rw [show b ⊗ₜ[R] q =
      b • ((1 : R') ⊗ₜ[R] q) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, hΛg]
    exact Submodule.smul_mem _ b (Submodule.subset_span ⟨q, rfl⟩)

omit [Module.Finite R Q] [Module.Projective R Q] in
include hΛ hΛg in
/-- Forms extend over the new scalars. -/
theorem exists_form_extension (φ : Module.Dual R Q) :
    ∃ φ' : Module.Dual R' Q', ∀ q, φ' (g q) = algebraMap R R' (φ q) := by
  refine ⟨((Algebra.TensorProduct.rid R R' R').toLinearMap ∘ₗ φ.baseChange R') ∘ₗ
    (LinearEquiv.ofBijective Λ hΛ).symm.toLinearMap, fun q => ?_⟩
  have h : (LinearEquiv.ofBijective Λ hΛ).symm (g q) = 1 ⊗ₜ q :=
    (LinearEquiv.ofBijective Λ hΛ).symm_apply_eq.2 (hΛg q).symm
  simp [h, Algebra.algebraMap_eq_smul_one]

include hQ hΛ hΛg in
/-- **A map of top exterior powers extends over the new scalars.** -/
theorem exists_pushedMap (ω : ⋀[R]^n Q →ₗ[R] ⋀[R]^n Q₁) :
    ∃ ψ : ⋀[R']^n Q' →ₗ[R'] ⋀[R']^n Q₁',
      ∀ x, ψ (semilinearMap (algebraMap R R') n g x) = semilinearMap _ n g₁ (ω x) := by
  obtain ⟨r, v, φ, hvφ⟩ := exists_topFrame hQ
  choose φ' hφ' using fun s j => exists_form_extension Λ hΛ hΛg (φ s j)
  refine ⟨∑ s, (pairingDual R' Q' n (ιMulti R' n (φ' s))).smulRight
    (semilinearMap (algebraMap R R') n g₁ (ω (ιMulti R n (v s)))), fun x => ?_⟩
  have hδ : ∀ s x, pairingDual R' Q' n (ιMulti R' n (φ' s))
      (semilinearMap (algebraMap R R') n g x) =
        algebraMap R R' (pairingDual R Q n (ιMulti R n (φ s)) x) := fun s x => by
    induction (ιMulti_span R n Q).ge (Submodule.mem_top (x := x)) using
      Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [semilinearMap_ιMulti, pairingDual_ιMulti_ιMulti, pairingDual_ιMulti_ιMulti,
        RingHom.map_det]
      exact congrArg Matrix.det (Matrix.ext fun i j => hφ' s j (a i))
    | zero => simp
    | add x y _ _ hx hy => simp [map_add, hx, hy]
    | smul c x _ hx => simp [map_smulₛₗ, hx]
  conv_rhs => rw [← sum_pairingDual_smul hQ v φ hvφ x]
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, hδ, map_sum, map_smulₛₗ,
    RingHom.id_apply]

variable {g₁}

omit [Module.Finite R Q] [Module.Projective R Q] in
include hΛ hΛg in
/-- A map over the new scalars is determined by the images. -/
theorem pushedMap_ext {ψ ψ' : ⋀[R']^n Q' →ₗ[R'] ⋀[R']^n Q₁'}
    (h : ∀ x, ψ (semilinearMap (algebraMap R R') n g x) =
      ψ' (semilinearMap (algebraMap R R') n g x)) : ψ = ψ' :=
  LinearMap.ext_on (span_range_semilinearMap g (span_range_of_bijective Λ hΛ hΛg) n)
    (by rintro _ ⟨x, rfl⟩; exact h x)

include hQ hΛ hΛg in
/-- **The extended maps span.** -/
theorem span_pushedMap (h₁ : Submodule.span R' (Set.range g₁) = ⊤) :
    Submodule.span R' {ψ : ⋀[R']^n Q' →ₗ[R'] ⋀[R']^n Q₁' |
      ∃ ω : ⋀[R]^n Q →ₗ[R] ⋀[R]^n Q₁,
        ∀ x, ψ (semilinearMap (algebraMap R R') n g x) = semilinearMap _ n g₁ (ω x)} = ⊤ := by
  refine top_unique fun ψ _ => ?_
  obtain ⟨r, v, φ, hvφ⟩ := exists_topFrame hQ
  choose φ' hφ' using fun s j => exists_form_extension Λ hΛ hΛg (φ s j)
  let δ' := fun s => pairingDual R' Q' n (ιMulti R' n (φ' s))
  have hδ : ∀ s x, δ' s (semilinearMap (algebraMap R R') n g x) =
        algebraMap R R' (pairingDual R Q n (ιMulti R n (φ s)) x) := fun s x => by
    induction (ιMulti_span R n Q).ge (Submodule.mem_top (x := x)) using
      Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      simp only [δ']
      rw [semilinearMap_ιMulti, pairingDual_ιMulti_ιMulti, pairingDual_ιMulti_ιMulti,
        RingHom.map_det]
      exact congrArg Matrix.det (Matrix.ext fun i j => hφ' s j (a i))
    | zero => simp
    | add x y _ _ hx hy => simp [map_add, hx, hy]
    | smul c x _ hx => simp [map_smulₛₗ, hx]
  have hψ : ψ = ∑ s, (δ' s).smulRight (ψ (semilinearMap _ n g (ιMulti R n (v s)))) := by
    refine pushedMap_ext Λ hΛ hΛg fun x => ?_
    conv_lhs => rw [← sum_pairingDual_smul hQ v φ hvφ x]
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, hδ, map_sum, map_smulₛₗ,
      RingHom.id_apply]
  rw [hψ]
  refine sum_mem fun s _ => ?_
  suffices ∀ y, (δ' s).smulRight y ∈ Submodule.span R' {ψ : ⋀[R']^n Q' →ₗ[R'] ⋀[R']^n Q₁' |
      ∃ ω : ⋀[R]^n Q →ₗ[R] ⋀[R]^n Q₁,
        ∀ x, ψ (semilinearMap (algebraMap R R') n g x) = semilinearMap _ n g₁ (ω x)} from this _
  intro y
  induction (span_range_semilinearMap g₁ h₁ n).ge (Submodule.mem_top (x := y)) using
    Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    refine Submodule.subset_span ⟨(pairingDual R Q n (ιMulti R n (φ s))).smulRight z, fun x => ?_⟩
    rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, hδ, map_smulₛₗ]
  | zero =>
    rw [show (δ' s).smulRight (0 : ⋀[R']^n Q₁') = 0 from LinearMap.ext fun x => smul_zero _]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [show (δ' s).smulRight (y + z) = (δ' s).smulRight y + (δ' s).smulRight z from
      LinearMap.ext fun x => smul_add _ _ _]
    exact add_mem hy hz
  | smul c y _ hy =>
    rw [show (δ' s).smulRight (c • y) = c • (δ' s).smulRight y from
      LinearMap.ext fun x => smul_comm _ _ _]
    exact Submodule.smul_mem _ _ hy

end LanglandsSpectral
