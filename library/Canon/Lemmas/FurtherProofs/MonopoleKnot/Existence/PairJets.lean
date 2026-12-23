/-
The configuration of class `L²_1` of a smooth pair.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Suitable
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms
import Canon.Lemmas.SeibergWitten.Compactness.Poincare

/-!
# Configurations of smooth pairs

A smooth pair of a one-form and a spinor is a configuration of class `L²_1`.

## Main results

* `FurtherProofs.MonopoleKnot.pairJet`: the configuration of a pair.
* `FurtherProofs.MonopoleKnot.eq_pairJet`: a configuration with the values of a pair is that of
  the pair.
* `FurtherProofs.MonopoleKnot.exists_eq_doubledPair`: each smooth configuration comes from a pair.
* `FurtherProofs.MonopoleKnot.fieldNorm_one_le`: the norm of the configuration bounds the norm of
  order one of the pair.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory SeibergWitten
open MonopoleFloer (IsSmoothField gradient fieldDerivative fieldNorm IsTame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {ξ : Y → Fin 3 → ℝ} {x y : MonopoleFloer.Field Y}
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

variable (he) in
/-- The configuration of class `L²_1` of a smooth pair. -/
def pairJet (hx : IsSmoothField x) : Configuration he :=
  FrameHodge.smoothJet he (contMDiff_doubledPair hx)

/-- The configuration of a smooth pair at almost all points. -/
theorem coeFn_pairJet (hx : IsSmoothField x) :
    ∀ᵐ p ∂frameVolume e, (pairJet he hx).1 p = doubledJet e x p :=
  FrameHodge.coeFn_smoothJet he (contMDiff_doubledPair hx)

/-- A configuration with the values of a smooth pair is the configuration of the pair. -/
theorem eq_pairJet (hx : IsSmoothField x) {h : Configuration he}
    (hh : ∀ᵐ p ∂frameVolume e, (h.1 p).1 = doubledPair x p) : h = pairJet he hx := by
  refine injective_jetValue he (Lp.ext ?_)
  filter_upwards [hh, coeFn_jetValue he h, coeFn_jetValue he (pairJet he hx), coeFn_pairJet hx]
    with p h1 h2 h3 h4
  rw [h2, h3, h1, h4]
  rfl

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The zero pair. -/
theorem doubledPair_zero : doubledPair (0 : MonopoleFloer.Field Y) = 0 :=
  funext fun _ => Prod.ext (smul_zero _) rfl

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- Every smooth configuration comes from a smooth pair. -/
theorem exists_eq_doubledPair {w : Y → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w) :
    ∃ k, IsSmoothField k ∧ doubledPair k = w :=
  ⟨(fun p => (w p).2, fun p => (1 / 2 : ℝ) • (w p).1),
    ⟨(ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hw,
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hw⟩,
    funext fun p => Prod.ext (by simp [doubledPair, smul_smul]) rfl⟩

/-- The configuration of a difference. -/
theorem pairJet_sub (hx : IsSmoothField x) (hy : IsSmoothField y) :
    pairJet he hx - pairJet he hy =
      pairJet he (x := x - y) ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩ := by
  refine eq_pairJet _ ?_
  filter_upwards [coeFn_pairJet (he := he) hx, coeFn_pairJet (he := he) hy,
    Lp.coeFn_sub (pairJet he hx).1 (pairJet he hy).1] with p h1 h2 h3
  rw [Submodule.coe_sub, h3, Pi.sub_apply, h1, h2]
  refine Prod.ext ?_ rfl
  simp [doubledJet, doubledPair, smul_sub]

/-- The norm of order one of a smooth pair is bounded by that of its configuration. -/
theorem fieldNorm_one_le (hx : IsSmoothField x) : fieldNorm e 1 x ≤ 4 * ‖pairJet he hx‖ := by
  have hJ : ‖pairJet he hx‖ ^ 2 = ∫ p, ‖doubledJet e x p‖ ^ 2 ∂frameVolume e :=
    (norm_sq_lp (pairJet he hx).1).trans (integral_congr_ae ((coeFn_pairJet hx).mono fun p hp =>
      congrArg (‖·‖ ^ 2) hp))
  have hJi : Integrable (fun p => ‖doubledJet e x p‖ ^ 2) (frameVolume e) :=
    (Lp.memLp (pairJet he hx).1).norm.integrable_sq.congr ((coeFn_pairJet hx).mono fun p hp =>
      congrArg (‖·‖ ^ 2) hp)
  have hi : ∀ l, Integrable (fun p => MonopoleFloer.derivNormSq e l x.2 p +
      ∑ i, MonopoleFloer.derivNormSq e l (fun z => x.1 z i) p) (frameVolume e) := fun l =>
    (integrable_derivNormSq he hx.2 l).add (integrable_finsetSum _ fun i _ =>
      integrable_derivNormSq he (contMDiff_pi_space.1 hx.1 i) l)
  have hle : ∀ p, ‖x.2 p‖ ^ 2 ≤ ‖doubledJet e x p‖ ^ 2 ∧
      (∀ i, ‖x.1 p i‖ ^ 2 ≤ ‖doubledJet e x p‖ ^ 2) ∧
      (∀ i, ‖frameDeriv e i x.2 p‖ ^ 2 ≤ ‖doubledJet e x p‖ ^ 2) ∧
      ∀ i k, ‖frameDeriv e i (fun z => x.1 z k) p‖ ^ 2 ≤ ‖doubledJet e x p‖ ^ 2 := fun p => by
    have hpow : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a ^ 2 ≤ b ^ 2 := fun h h' => pow_le_pow_left₀ h h' 2
    have h2 : ∀ v : ℍ[ℝ], ‖v‖ ≤ ‖(2 : ℝ) • v‖ := fun v => by
      rw [norm_smul, Real.norm_ofNat]
      linarith [norm_nonneg v]
    have h3 := norm_fst_le (doubledJet e x p)
    have h4 := norm_snd_le (doubledJet e x p)
    rw [doubledJet_eq hx] at h3 h4 ⊢
    refine ⟨hpow (norm_nonneg _) ((h2 _).trans ((norm_fst_le _).trans h3)), fun i =>
      hpow (norm_nonneg _) ((norm_le_pi_norm _ i).trans ((norm_snd_le _).trans h3)), fun i =>
      hpow (norm_nonneg _) ((h2 _).trans ((norm_fst_le _).trans ((norm_le_pi_norm _ i).trans h4))),
      fun i k => hpow (norm_nonneg _) ((norm_le_pi_norm _ k).trans ((norm_snd_le _).trans
        ((norm_le_pi_norm _ i).trans h4)))⟩
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, mul_pow, hJ]
  have h0 := integral_mono (hi 0) (hJi.const_mul 4) fun p => by
    obtain ⟨h1, h2, -, -⟩ := hle p
    simp only [MonopoleFloer.derivNormSq, Fin.sum_univ_three]
    linarith [h2 0, h2 1, h2 2]
  have h1 := integral_mono (hi 1) (hJi.const_mul 12) fun p => by
    obtain ⟨-, -, h1, h2⟩ := hle p
    simp only [MonopoleFloer.derivNormSq, Fin.sum_univ_three]
    linarith [h1 0, h1 1, h1 2, h2 0 0, h2 0 1, h2 0 2, h2 1 0, h2 1 1, h2 1 2, h2 2 0, h2 2 1,
      h2 2 2]
  rw [integral_const_mul] at h0 h1
  linarith

end FurtherProofs.MonopoleKnot
