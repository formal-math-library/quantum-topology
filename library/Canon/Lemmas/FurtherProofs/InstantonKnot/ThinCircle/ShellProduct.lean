/-
Shells about a circle as products.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sides
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Products

/-!
# Shells about a circle are products

The points of a flat tube between two distances from its axis are a product: the slices are the
surfaces of constant distance.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.isProduct_image`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ : ℝ}
  (U : FlatTube T ℓ c σ ρ) {v : ℝ × EuclideanSpace ℝ (Fin 3)}

/-- The distance from the axis, squared. -/
def distSq (x : M) : ℝ := ‖(U.coord x).2‖ ^ 2

omit [CompleteSpace E] in
theorem distSq_map (hv : v ∈ tubeDomain σ ρ) : U.distSq (U.map v) = ‖v.2‖ ^ 2 := by
  rw [distSq, U.coord_map_snd hv]

/-- **A shell** of a flat tube is a product. -/
theorem isProduct_image (hℓ : 0 < ℓ) (hc : c ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hσ : σ ≤ a)
    (hb : b ≤ ρ) :
    T.IsProduct U.distSq (U.map '' tubeDomain a b) (Ioo (a ^ 2) (b ^ 2)) := by
  have hsub : tubeDomain a b ⊆ tubeDomain σ ρ := fun v hv => ⟨hσ.trans_lt hv.1, hv.2.trans_le hb⟩
  have hs : ContDiff ℝ ∞ fun v : ℝ × EuclideanSpace ℝ (Fin 3) => ‖v.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
  have hd {v} (hv : v ∈ tubeDomain σ ρ) :
      (fun v => U.distSq (U.map v)) =ᶠ[𝓝 v] fun v => ‖v.2‖ ^ 2 := by
    filter_upwards [(isOpen_tubeDomain σ ρ).mem_nhds hv] with w hw using U.distSq_map hw
  have hsm {v} (hv : v ∈ tubeDomain σ ρ) : ContMDiffAt I 𝓘(ℝ) ∞ U.distSq (U.map v) :=
    U.contMDiffAt_of_comp_map hℓ hv (hs.contDiffAt.congr_of_eventuallyEq (hd hv))
  refine ⟨U.isOpen_image hc (isOpen_tubeDomain a b) hsub, ?_, ?_, isOpen_Ioo, ordConnected_Ioo, ?_,
    fun K hK hKJ => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hsm (hsub hv)).contMDiffWithinAt
  · rintro _ ⟨v, hv, rfl⟩
    by_contra! h0
    have hk := U.map_mem (hsub hv)
    have h1 : mfderiv I 𝓘(ℝ) U.distSq (U.map v) = 0 := by
      have h2 : (mfderiv I 𝓘(ℝ) U.distSq (U.map v)).toLinearMap = 0 := by
        refine LinearMap.ext_on_range (v := fun i => T.gauge U.gauge i (U.map v))
          (top_le_iff.1 ((T.isLocalFrameOn_gauge U.gauge).generating hk)) fun i => ?_
        refine (map_sum (mfderiv I 𝓘(ℝ) U.distSq (U.map v)) _ _).trans
          (Finset.sum_eq_zero fun j _ => ?_)
        exact (map_smul _ _ _).trans (smul_eq_zero_of_right _ (h0 j))
      exact ContinuousLinearMap.coe_injective h2
    have h2 : fderiv ℝ (fun v => U.distSq (U.map v)) v (0, v.2) = 0 := by
      have h2 := mfderiv_comp v ((hsm (hsub hv)).mdifferentiableAt (by simp))
        ((U.contMDiffAt_map (hsub hv)).mdifferentiableAt (by simp))
      rw [h1, mfderiv_eq_fderiv] at h2
      exact DFunLike.congr_fun h2 _
    have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := v)).norm_sq.fderiv
    rw [(hd (hsub hv)).fderiv_eq, h3] at h2
    have h4 := ha.trans_lt hv.1
    simp [h4.ne'] at h2
  · rintro _ ⟨v, hv, rfl⟩
    rw [U.distSq_map (hsub hv)]
    exact ⟨pow_lt_pow_left₀ hv.1 ha two_ne_zero, pow_lt_pow_left₀ hv.2 (norm_nonneg _) two_ne_zero⟩
  · have hS (y) (hy : y ∈ {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ ^ 2 ∈ K}) : a < ‖y‖ ∧ ‖y‖ < b :=
      ⟨lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hKJ hy).1,
        lt_of_pow_lt_pow_left₀ 2 (ha.trans hab) (hKJ hy).2⟩
    have h1 : U.map '' tubeDomain a b ∩ U.distSq ⁻¹' K =
        U.map '' {v | v.2 ∈ {y | ‖y‖ ^ 2 ∈ K}} := by
      ext x
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hx⟩
        exact ⟨v, (U.distSq_map (hsub hv)).subst (motive := (· ∈ K)) hx, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hS _ hv, rfl⟩, (U.distSq_map (hsub (hS _ hv))).symm.subst (motive := (· ∈ K)) hv⟩
    have h2 : IsCompact {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ ^ 2 ∈ K} :=
      Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage (by fun_prop))
        ((Metric.isBounded_ball (x := 0) (r := b)).subset fun y hy =>
          mem_ball_zero_iff.2 (hS y hy).2)
    have h3 (y) (hy : y ∈ {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ ^ 2 ∈ K}) : σ < ‖y‖ ∧ ‖y‖ < ρ :=
      hsub (a := (0, y)) (hS y hy)
    have h4 : U.map '' {v | v.2 ∈ {y | ‖y‖ ^ 2 ∈ K}} = U.map '' (Icc 0 ℓ ×ˢ {y | ‖y‖ ^ 2 ∈ K}) :=
      subset_antisymm ((U.image_slices hℓ h3).subset.trans
        (image_mono (prod_mono_left Ico_subset_Icc_self))) (image_mono fun v hv => hv.2)
    rw [h1, h4]
    exact (isCompact_Icc.prod h2).image_of_continuousOn
      (U.contMDiffOn_map.continuousOn.mono fun v hv => h3 _ hv.2)

end FurtherProofs.InstantonKnot.FlatTube
