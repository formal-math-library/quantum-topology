/-
The invariant coefficient aligned with an automorphic differential.
-/
import Canon.Lemmas.Kleinian.Deformation.Invariance
import Canon.Lemmas.Kleinian.PoincareSeries.LocalDefect
import Canon.Lemmas.Kleinian.Skinning.Plane

/-!
# The aligned coefficient

An automorphic differential `θ` of a group on an invariant open set `U` has the phase
`conj θ / ‖θ‖`, extended by zero.  It is a measurable coefficient of length at most one which is
invariant under the group, and the loss of a differential against it is the defect against `θ`,
so that small loss of norm of a Poincaré series means small loss against an invariant coefficient.

## Main results

* `Kleinian.Gluing.exists_aligned_coefficient`: the coefficient.
-/

open MeasureTheory Set Complex Hyperbolic
open Kleinian.PoincareSeries Kleinian.Deformation Kleinian.Skinning
open scoped ENNReal MatrixGroups OnePoint ComplexConjugate

noncomputable section

namespace Kleinian.Gluing

/-- **The aligned coefficient.**  An automorphic differential on an invariant open set gives an
invariant measurable coefficient of length at most one, against which the loss of any differential
is its defect. -/
theorem exists_aligned_coefficient
    {G : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)} {U : Set ℂ} {θ : ℂ → ℂ}
    (hU : IsOpen U)
    (hGU : ∀ a ∈ G, ∀ z ∈ U, ∃ w ∈ U, sphereMoebius a (z : OnePoint ℂ) = (w : OnePoint ℂ))
    (hθ : ContinuousOn θ U) (hθG : ∀ a ∈ G, ∀ z ∈ U, pullback (planeMap a) θ z = θ z) :
    ∃ μ : ℂ → ℂ, Measurable μ ∧ (∀ z, ‖μ z‖ ≤ 1) ∧
      (∀ g : SL(2, ℂ), (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ G →
        μ =ᵐ[volume] beltramiPullback g μ) ∧
      (∀ a ∈ G, ∀ᵐ z, μ (planeMap a z) * conj (deriv (planeMap a) z) =
        μ z * deriv (planeMap a) z) ∧
      ∀ (φ : ℂ → ℂ) (D : Set ℂ), MeasurableSet D → D ⊆ U →
        IntegrableOn φ D → ∫⁻ z in D, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) =
          ENNReal.ofReal (∫ z in D, defect θ φ z) := by
  classical
  set θ' : ℂ → ℂ := U.piecewise θ 0
  have hθ'm : Measurable θ' := hθ.measurable_piecewise continuousOn_const hU.measurableSet
  set μ : ℂ → ℂ := fun z => conj (θ' z / (‖θ' z‖ : ℂ))
  have hμm : Measurable μ :=
    Complex.continuous_conj.measurable.comp
      (hθ'm.div (Complex.measurable_ofReal.comp hθ'm.norm))
  have hinv : ∀ g : SL(2, ℂ), (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ G →
      μ =ᵐ[volume] beltramiPullback g μ := fun g hg => by
    filter_upwards [ae_denom_ne_zero g] with z hd
    have hgz : sphereMoebius (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (z : OnePoint ℂ) =
        ((moebiusMap g z : ℂ) : OnePoint ℂ) := by
      rw [sphereMoebius_mk, moebiusAtInfinity_coe_of_ne hd]
    by_cases hz : z ∈ U
    · obtain ⟨w, hw, he⟩ := hGU _ hg z hz
      obtain rfl : w = moebiusMap g z := OnePoint.coe_injective (he.symm.trans hgz)
      -- the maps of the plane of `g` and of the chosen matrix of its class agree near `z`
      have hev : planeMap (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
          =ᶠ[nhds z] moebiusMap g := by
        filter_upwards [(isOpen_ne_fun (f := fun v : ℂ => g 1 0 * v + g 1 1) (g := fun _ => 0)
          (by fun_prop) continuous_const).mem_nhds hd] with v hv
        have hv' : sphereMoebius (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
            (v : OnePoint ℂ) = ((moebiusMap g v : ℂ) : OnePoint ℂ) := by
          rw [sphereMoebius_mk, moebiusAtInfinity_coe_of_ne hv]
        exact OnePoint.coe_injective
          ((coe_planeMap _ (hv' ▸ OnePoint.coe_ne_infty _)).trans hv')
      have h := hθG _ hg z hz
      rw [pullback, hev.deriv_eq, (hasDerivAt_moebiusMap hd).deriv, hev.eq_of_nhds] at h
      have hD := moebiusDeriv_ne_zero hd
      have hn : (‖moebiusDeriv g z‖ : ℂ) ≠ 0 := by simpa using hD
      simp only [beltramiPullback, μ, θ', piecewise_eq_of_mem _ _ _ hz,
        piecewise_eq_of_mem _ _ _ hw]
      rw [← h, norm_mul, norm_pow, ofReal_mul, ofReal_pow]
      rcases eq_or_ne (θ (moebiusMap g z)) 0 with h0 | h0
      · simp [h0]
      simp only [map_div₀, map_mul, map_pow, conj_ofReal]
      have hsq : (‖moebiusDeriv g z‖ : ℂ) ^ 2 =
          conj (moebiusDeriv g z) * moebiusDeriv g z := by
        rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
        push_cast
        rfl
      rw [hsq]
      field_simp
    · have hz' : moebiusMap g z ∉ U := fun hc => hz (by
        obtain ⟨w, hw, he⟩ := hGU _ (inv_mem hg) _ hc
        rw [← hgz, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at he
        rwa [OnePoint.coe_injective he])
      simp [beltramiPullback, μ, θ', hz, hz']
  refine ⟨μ, hμm, fun z => norm_phase_le θ' z, hinv, fun a ha => ?_, fun φ D hDm hDU hφ => ?_⟩
  · filter_upwards [hinv a.out (by rwa [QuotientGroup.out_eq']), ae_denom_ne_zero a.out]
      with z hz hd
    rw [show deriv (planeMap a) z = moebiusDeriv a.out z from (hasDerivAt_moebiusMap hd).deriv, hz,
      beltramiPullback, planeMap, mul_assoc, div_mul_cancel₀ _ (moebiusDeriv_ne_zero hd)]
  · have heq : EqOn (fun z => ‖φ z‖ - (μ z * φ z).re) (defect θ φ) D := fun z hz => by
      simp only [μ, θ', defect, piecewise_eq_of_mem _ _ _ (hDU hz), mul_comm (conj _) (φ z)]
    have hint : IntegrableOn (fun z => ‖φ z‖ - (μ z * φ z).re) D := by
      refine hφ.norm.sub ?_
      refine hφ.norm.mono' (Complex.continuous_re.comp_aestronglyMeasurable
        (hμm.aestronglyMeasurable.mul hφ.aestronglyMeasurable)) (.of_forall fun z => ?_)
      rw [Real.norm_eq_abs]
      exact ((abs_re_le_norm _).trans (norm_mul_le _ _)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_phase_le θ' z))
    rw [← setIntegral_congr_fun hDm heq, ofReal_integral_eq_lintegral_ofReal hint]
    filter_upwards [ae_restrict_mem hDm] with z hz
    refine le_of_le_of_eq ?_ (heq hz).symm
    exact defect_nonneg θ φ z

end Kleinian.Gluing
