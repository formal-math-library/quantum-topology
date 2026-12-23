import Canon.Lemmas.HigherFusion.Ribbon.CurveFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The tangent field on which a covector field takes the value one

A continuous field of covectors that vanishes on no nonzero vector tangent to the fibres of a
family of curves orients the curves: at every point exactly one tangent vector of the fibre is
sent to one, and it depends continuously on the point.

## Main definitions

* `HigherFusion.Ribbon.unitTangent M φ`: that vector.

## Main results

* `HigherFusion.Ribbon.IsCurveFamily.unitTangent_spec`,
  `HigherFusion.Ribbon.IsCurveFamily.eq_unitTangent`,
  `HigherFusion.Ribbon.IsCurveFamily.isFibreField_unitTangent`.
-/

open Set Filter Topology Function Module
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Set (E × ℝ)} {h : E →L[ℝ] ℝ} {a b c d : ℝ} {φ : E × ℝ → E →L[ℝ] ℝ}

/-- The covector field vanishes on no nonzero tangent vector of the fibres. -/
def OrientsFibres (M : Set (E × ℝ)) (φ : E × ℝ → E →L[ℝ] ℝ) : Prop :=
  ContinuousOn φ M ∧ ∀ y ∈ M, ∀ u : E, HigherBord.IsTangent M y (u, 0) → φ y u = 0 → u = 0

open scoped Classical in
/-- A vector tangent to the fibre at which the covector takes the value one, if there is one. -/
def unitTangent (M : Set (E × ℝ)) (φ : E × ℝ → E →L[ℝ] ℝ) (y : E × ℝ) : E :=
  if hy : ∃ u : E, HigherBord.IsTangent M y (u, 0) ∧ φ y u = 1 then hy.choose else 0

namespace IsCurveFamily

variable (hM : IsCurveFamily M h a b c d) (hφ : OrientsFibres M φ) {y : E × ℝ}
include hM hφ

/-- At every point of the family there is such a vector. -/
theorem unitTangent_spec (hy : y ∈ M) :
    HigherBord.IsTangent M y (unitTangent M φ y, 0) ∧ φ y (unitTangent M φ y) = 1 := by
  obtain ⟨k, F, hk, hF, hF', hd⟩ := hM.exists_slice_localEquation (x := y.1) (s := y.2) hy
  have hex : ∃ u : E, HigherBord.IsTangent M y (u, 0) ∧ φ y u = 1 := by
    have hK : 0 < finrank ℝ
        (LinearMap.ker (fderiv ℝ (fun u => F (u, y.2)) y.1).toLinearMap) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker
        (fderiv ℝ (fun u => F (u, y.2)) y.1).toLinearMap
      rw [LinearMap.range_eq_top.2 hF'.2.1, finrank_top, finrank_fin_fun] at h1
      rw [finrank_prod, finrank_self] at hk
      omega
    obtain ⟨⟨u, hu⟩, hu0⟩ := @exists_ne _ (Module.nontrivial_of_finrank_pos hK) 0
    have ht : HigherBord.IsTangent M y (u, 0) := hF.isTangent hy ((hd u).symm.trans hu)
    have hφu : φ y u ≠ 0 := fun h0 => hu0 (Subtype.ext (hφ.2 y hy u ht h0))
    refine ⟨(φ y u)⁻¹ • u, fun c' G hG => ?_, by simp [hφu]⟩
    rw [show (((φ y u)⁻¹ • u, 0) : E × ℝ) = (φ y u)⁻¹ • (u, 0) by simp, map_smul, ht c' G hG,
      smul_zero]
  rw [unitTangent, dif_pos hex]
  exact hex.choose_spec

/-- A tangent vector of the fibre at which the covector takes the value one is that vector. -/
theorem eq_unitTangent (hy : y ∈ M) {u : E} (hu : HigherBord.IsTangent M y (u, 0))
    (h1 : φ y u = 1) : u = unitTangent M φ y := by
  obtain ⟨ht, h2⟩ := hM.unitTangent_spec hφ hy
  refine sub_eq_zero.1 (hφ.2 y hy _ (fun c' G hG => ?_) (by rw [map_sub, h1, h2, sub_self]))
  rw [show ((u - unitTangent M φ y, 0) : E × ℝ) = (u, 0) - (unitTangent M φ y, 0) by simp,
    map_sub, hu c' G hG, ht c' G hG, sub_zero]

/-- It makes a fibre field. -/
theorem isFibreField_unitTangent : IsFibreField M (unitTangent M φ) := by
  refine ⟨fun y hy => ?_, fun y hy => ⟨fun h0 => ?_, (hM.unitTangent_spec hφ hy).1⟩⟩
  swap
  · simpa [h0] using (hM.unitTangent_spec hφ hy).2
  obtain ⟨k, F, hk, hF, hF', hd⟩ := hM.exists_slice_localEquation (x := y.1) (s := y.2) hy
  let L : E × ℝ → E →L[ℝ] (Fin k → ℝ) × ℝ := fun z =>
    ((fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ E ℝ)).prod (φ z)
  have hinj : Injective (L y) := (injective_iff_map_eq_zero _).2 fun u hu =>
    hφ.2 y hy u (hF.isTangent hy (congrArg Prod.fst hu)) (congrArg Prod.snd hu)
  have hdim : finrank ℝ E = finrank ℝ ((Fin k → ℝ) × ℝ) := by
    rw [finrank_prod, finrank_self] at hk
    rw [finrank_prod, finrank_self, finrank_fin_fun]
    omega
  let e₀ : E ≃L[ℝ] (Fin k → ℝ) × ℝ :=
    (LinearEquiv.ofInjectiveOfFinrankEq (L y).toLinearMap hinj hdim).toContinuousLinearEquiv
  have hL : ContinuousOn L M :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      (((hF.1.continuous_fderiv (by simp)).clm_comp continuous_const).continuousOn.prodMk hφ.1)
  have hLy : Tendsto L (𝓝[M] y) (𝓝 (e₀ : E →L[ℝ] (Fin k → ℝ) × ℝ)) := hL y hy
  have hev : ∀ᶠ z in 𝓝[M] y, (L z).inverse (0, 1) = unitTangent M φ z := by
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds hF.eventually_isLocalEquation,
      hLy.eventually (ContinuousLinearEquiv.nhds e₀)] with z hz hFz ⟨e, he⟩
    have hsurj : Surjective (fderiv ℝ F z) := fun w => by
      obtain ⟨u, hu⟩ := e.surjective (w, 0)
      exact ⟨(u, 0), congrArg Prod.fst ((congrArg (fun T => T u) he).symm.trans hu)⟩
    have hu : L z ((L z).inverse (0, 1)) = (0, 1) := by
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact e.apply_symm_apply _
    exact hM.eq_unitTangent hφ hz ((hFz hsurj).isTangent hz (congrArg Prod.fst hu))
      (congrArg Prod.snd hu)
  have hc : Tendsto (fun z => (L z).inverse (0, 1)) (𝓝[M] y)
      (𝓝 ((e₀ : E →L[ℝ] (Fin k → ℝ) × ℝ).inverse (0, 1))) :=
    (((ContinuousLinearMap.apply ℝ E ((0, 1) : (Fin k → ℝ) × ℝ)).continuous.tendsto _).comp
      ((contDiffAt_map_inverse (n := 0) e₀).continuousAt.tendsto.comp hLy))
  have heq : (e₀ : E →L[ℝ] (Fin k → ℝ) × ℝ) = L y := by
    ext u <;> rfl
  rw [heq, hev.self_of_nhdsWithin hy] at hc
  exact hc.congr' hev

end IsCurveFamily

end HigherFusion.Ribbon
