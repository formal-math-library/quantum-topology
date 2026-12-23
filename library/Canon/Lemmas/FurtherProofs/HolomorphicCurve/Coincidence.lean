/-
Common points of two holomorphic curves.
-/
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Basic
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.SimilarityPrinciple
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Conformal

/-!
# Common points of two holomorphic curves

Near a point of an immersed holomorphic curve there are coordinates `ℂ × N` in which the curve is
`ℂ × {0}`.  The second component of another holomorphic curve satisfies a Cauchy-Riemann inequality,
so it has isolated zeros or vanishes, and then the first component is holomorphic.

## Main results

* `HolomorphicCurve.eventually_ne_or_exists_factor`: two holomorphic curves through a point, the
  second one immersed, meet only there or the first one factors through the second.
-/

open Set Filter
open scoped ContDiff NNReal Topology

noncomputable section

namespace HolomorphicCurve

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- A holomorphic curve in `ℂ × N`, for a structure for which `ℂ × {0}` is holomorphic, meets
`ℂ × {0}` in isolated points or lies in it and is holomorphic in the usual sense. -/
theorem eventually_snd_eq_zero_or_ne {J : ℂ × N → ℂ × N →L[ℝ] ℂ × N} {a b : ℂ}
    (hJ : ∀ᶠ p in 𝓝 (b, (0 : N)), ContDiffAt ℝ 1 J p)
    (hJ2 : ∀ᶠ p in 𝓝 (b, (0 : N)), ∀ v, J p (J p v) = -v)
    (hJ0 : ∀ᶠ w in 𝓝 b, ∀ α, J (w, 0) (α, 0) = (Complex.I * α, 0)) {f : ℂ → ℂ × N}
    (hf : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ 1 f z) (hfa : f a = (b, 0))
    (heq : ∀ᶠ z in 𝓝 a, fderiv ℝ f z 1 + J (f z) (fderiv ℝ f z Complex.I) = 0) :
    ((∀ᶠ z in 𝓝 a, (f z).2 = 0) ∧ AnalyticAt ℂ (fun z => (f z).1) a) ∨
      ∀ᶠ z in 𝓝[≠] a, (f z).2 ≠ 0 := by
  obtain ⟨K, t, ht, hLip⟩ := hJ.self_of_nhds.exists_lipschitzOnWith
  have hfc : Tendsto f (𝓝 a) (𝓝 (b, 0)) := hfa ▸ hf.self_of_nhds.continuousAt
  have hf1 : Tendsto (fun z => (f z).1) (𝓝 a) (𝓝 b) := (continuous_fst.tendsto _).comp hfc
  have hf0 : Tendsto (fun z => ((f z).1, (0 : N))) (𝓝 a) (𝓝 (b, 0)) :=
    hf1.prodMk_nhds tendsto_const_nhds
  set B := ‖fderiv ℝ f a‖ + 1
  have hfB : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ f z‖ < B :=
    (continuous_norm.continuousAt.comp (f := fderiv ℝ f)
      (hf.self_of_nhds.fderiv_right (m := 0) le_rfl).continuousAt).eventually_lt
        continuousAt_const (lt_add_one _)
  obtain ⟨U, hU, hUo, haU⟩ := eventually_nhds_iff.1 (hf.and (heq.and ((hfc.eventually_mem ht).and
    ((hf0.eventually_mem ht).and ((hf0.eventually hJ).and ((hf0.eventually hJ2).and
      ((hf1.eventually hJ0).and hfB)))))))
  set D : ℂ → N →L[ℝ] N := fun z => (ContinuousLinearMap.snd ℝ ℂ N).comp
    ((J ((f z).1, 0)).comp (ContinuousLinearMap.inr ℝ ℂ N)) with hD
  have hJsnd : ∀ z ∈ U, ∀ v : ℂ × N, (J ((f z).1, 0) v).2 = D z v.2 := fun z hz v => by
    have h1 : v = (v.1, 0) + (0, v.2) := by simp
    conv_lhs => rw [h1, map_add, (hU z hz).2.2.2.2.2.2.1]
    simp [hD]
  have hD2 : ∀ z ∈ U, ∀ ν, D z (D z ν) = -ν := fun z hz ν => by
    have h1 := hJsnd z hz (J ((f z).1, 0) (0, ν))
    rw [(hU z hz).2.2.2.2.2.1, hJsnd z hz] at h1
    exact h1.symm
  have hDc : ContDiffOn ℝ 1 D U := fun z hz => by
    have h1 : ContDiffAt ℝ 1 (fun z => J ((f z).1, (0 : N))) z :=
      (hU z hz).2.2.2.2.1.comp z ((hU z hz).1.fst.prodMk contDiffAt_const)
    exact (contDiffAt_const.clm_comp (h1.clm_comp contDiffAt_const)).contDiffWithinAt
  have hfd : ∀ z ∈ U, ∀ v, fderiv ℝ (fun z => (f z).2) z v = (fderiv ℝ f z v).2 := fun z hz v => by
    rw [fderiv.snd ((hU z hz).1.differentiableAt one_ne_zero)]
    rfl
  have hle : ∀ z ∈ U, ‖fderiv ℝ (fun z => (f z).2) z 1 +
      D z (fderiv ℝ (fun z => (f z).2) z Complex.I)‖ ≤ K * B * ‖(f z).2‖ := fun z hz => by
    have h1 : fderiv ℝ f z 1 = -J (f z) (fderiv ℝ f z Complex.I) :=
      eq_neg_of_add_eq_zero_left (hU z hz).2.1
    rw [hfd z hz, hfd z hz, ← hJsnd z hz, h1, ← Prod.snd_add, neg_add_eq_sub,
      ← sub_apply]
    refine (norm_snd_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    have h2 := hLip.norm_sub_le (hU z hz).2.2.2.1 (hU z hz).2.2.1
    have h3 : ‖((f z).1, (0 : N)) - f z‖ = ‖(f z).2‖ := by
      rw [Prod.norm_def]
      simp
    have h4 : ‖fderiv ℝ f z Complex.I‖ ≤ B := by
      refine ((fderiv ℝ f z).le_opNorm _).trans ?_
      rw [Complex.norm_I, mul_one]
      exact (hU z hz).2.2.2.2.2.2.2.le
    rw [h3] at h2
    refine (mul_le_mul h2 h4 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  refine (eventually_eq_zero_or_ne hUo hDc hD2 (fun z hz => (hU z hz).1.snd.contDiffWithinAt)
    hle haU).imp_left fun h0 => ⟨h0, ?_⟩
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hUo.mem_nhds haU, h0, h0.eventually_nhds] with z hz hz0 hzn
  have hd := (hU z hz).1.differentiableAt one_ne_zero
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hd.fst, ?_⟩
  have h1 : ∀ v, fderiv ℝ f z v = ((fderiv ℝ f z v).1, 0) := fun v => by
    refine Prod.ext rfl ?_
    rw [← hfd z hz, (show (fun z => (f z).2) =ᶠ[𝓝 z] fun _ => 0 from hzn).fderiv_eq]
    simp
  have h2 : f z = ((f z).1, 0) := Prod.ext rfl hz0
  have h3 := (hU z hz).2.1
  rw [h2, h1 Complex.I, (hU z hz).2.2.2.2.2.2.1] at h3
  have h4 : (fderiv ℝ f z 1).1 + Complex.I * (fderiv ℝ f z Complex.I).1 = 0 :=
    congrArg Prod.fst h3
  rw [fderiv.fst hd]
  show (fderiv ℝ f z Complex.I).1 = Complex.I * (fderiv ℝ f z 1).1
  rw [eq_neg_of_add_eq_zero_left h4, mul_neg, ← mul_assoc, Complex.I_mul_I]
  ring

/-- An injective linear map of the plane and a complement of its image give coordinates. -/
theorem exists_equiv_prod (G : ℂ →L[ℝ] E) (hG : Function.Injective G) :
    ∃ (N : Submodule ℝ E) (e : (ℂ × N) ≃L[ℝ] E), ∀ p, e p = G p.1 + p.2 := by
  obtain ⟨N, hN⟩ := (LinearMap.range (G : ℂ →ₗ[ℝ] E)).exists_isCompl
  exact ⟨N, (((LinearEquiv.ofInjective (G : ℂ →ₗ[ℝ] E) hG).prodCongr (.refl ℝ N)).trans
    (Submodule.prodEquivOfIsCompl _ _ hN)).toContinuousLinearEquiv, fun p => rfl⟩

/-- **Common points of two holomorphic curves.**  Two holomorphic curves through one point, the
second one immersed, have no other common points near it, or the first one is a holomorphic
reparametrisation of the second. -/
theorem eventually_ne_or_exists_factor {J : E → E →L[ℝ] E} {X : Set E} (hX : IsOpen X)
    (hJ : ContDiffOn ℝ ∞ J X) (hJ2 : ∀ x ∈ X, ∀ v, J x (J x v) = -v) {f g : ℂ → E} {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : IsHolomorphicOn J f U) (hg : IsHolomorphicOn J g V)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ V) (hab : f a = g b) (hx : f a ∈ X)
    (hgb : fderiv ℝ g b ≠ 0) :
    (∃ N ∈ 𝓝 a, ∃ M ∈ 𝓝 b, ∀ z ∈ N, ∀ w ∈ M, f z = g w → z = a) ∨
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ a ∧ ψ a = b ∧ ∀ᶠ z in 𝓝 a, f z = g (ψ z) := by
  have hinj : Function.Injective (fderiv ℝ g b) := by
    refine (injective_iff_map_eq_zero _).2 fun ζ hζ => by_contra fun hne => hgb ?_
    have h1 := hg.fderiv_mul_I hb (hJ2 _ (hab ▸ hx)) ζ
    rw [hζ, map_zero] at h1
    refine ContinuousLinearMap.ext fun w => ?_
    have h2 : w = (w / ζ).re • ζ + (w / ζ).im • (Complex.I * ζ) := by
      rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
        div_mul_cancel₀ _ hne]
    rw [h2, map_add, map_smul, map_smul, hζ, h1]
    simp
  obtain ⟨N, e, he⟩ := exists_equiv_prod _ hinj
  set Φ : ℂ × N → E := fun p => g p.1 + p.2 with hΦ
  have hΦs : ∀ p : ℂ × N, p.1 ∈ V → ContDiffAt ℝ ∞ Φ p := fun p hp =>
    ((hg.1.contDiffAt (hV.mem_nhds hp)).comp p contDiffAt_fst).add
      (N.subtypeL.contDiff.contDiffAt.comp p contDiffAt_snd)
  have hΦd : ∀ p : ℂ × N, p.1 ∈ V → ∀ v, fderiv ℝ Φ p v = fderiv ℝ g p.1 v.1 + v.2 := by
    intro p hp v
    have h1 : HasFDerivAt Φ ((fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ ℂ N) +
        N.subtypeL.comp (ContinuousLinearMap.snd ℝ ℂ N)) p :=
      (((hg.1.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p
        hasFDerivAt_fst).add (N.subtypeL.hasFDerivAt.comp p hasFDerivAt_snd)
    rw [h1.fderiv]
    rfl
  have hΦe : fderiv ℝ Φ (b, 0) = (e : ℂ × N →L[ℝ] E) :=
    ContinuousLinearMap.ext fun v => by rw [hΦd _ hb]; exact (he v).symm
  have hΦb : HasFDerivAt Φ (e : ℂ × N →L[ℝ] E) (b, 0) :=
    hΦe ▸ ((hΦs (b, 0) hb).differentiableAt (by simp)).hasFDerivAt
  set Ψ := (hΦs (b, 0) hb).localInverse hΦb (by simp) with hΨ
  have hΦ0 : Φ (b, 0) = f a := by simp [hΦ, hab]
  have hΨs : ContDiffAt ℝ ∞ Ψ (f a) := hΦ0 ▸ (hΦs (b, 0) hb).to_localInverse hΦb (by simp)
  have hΨa : Ψ (f a) = (b, 0) := by
    rw [← hΦ0]
    exact (hΦs (b, 0) hb).localInverse_apply_image hΦb (by simp)
  have hst := (hΦs (b, 0) hb).hasStrictFDerivAt' hΦb (by simp)
  have hl : ∀ᶠ p in 𝓝 (b, (0 : N)), Ψ (Φ p) = p := hst.eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (f a), Φ (Ψ y) = y := hΦ0 ▸ hst.eventually_right_inverse
  -- the structure in the coordinates
  set J' : ℂ × N → ℂ × N →L[ℝ] ℂ × N := fun p =>
    (fderiv ℝ Φ p).inverse.comp ((J (Φ p)).comp (fderiv ℝ Φ p)) with hJ'
  have hV' : ∀ᶠ p in 𝓝 (b, (0 : N)), p.1 ∈ V := continuousAt_fst.eventually_mem (hV.mem_nhds hb)
  have hX' : ∀ᶠ p in 𝓝 (b, (0 : N)), Φ p ∈ X :=
    (hΦs (b, 0) hb).continuousAt.eventually_mem (hX.mem_nhds (hΦ0 ▸ hx))
  have hinv : ∀ᶠ p in 𝓝 (b, (0 : N)), (fderiv ℝ Φ p).IsInvertible := by
    have h1 := ((hΦs (b, 0) hb).fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : range ((↑) : ((ℂ × N) ≃L[ℝ] E) → ℂ × N →L[ℝ] E) ∈ 𝓝 (fderiv ℝ Φ (b, 0)) :=
      hΦe ▸ e.nhds
    filter_upwards [h1.preimage_mem_nhds h2] with p ⟨e', he'⟩ using ⟨e', he'⟩
  have hJ's : ∀ᶠ p in 𝓝 (b, (0 : N)), ContDiffAt ℝ 1 J' p := by
    filter_upwards [hV', hX', hinv] with p hp1 hp2 hp3
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ Φ) p :=
      ((hΦs p hp1).fderiv_right (m := ∞) (by simp)).of_le (by simp)
    have h2 : ContDiffAt ℝ 1 (fun p => J (Φ p)) p :=
      ((hJ.contDiffAt (hX.mem_nhds hp2)).of_le (by simp)).comp p ((hΦs p hp1).of_le (by simp))
    exact (hp3.contDiffAt_map_inverse.comp p h1).clm_comp (h2.clm_comp h1)
  have hJ'2 : ∀ᶠ p in 𝓝 (b, (0 : N)), ∀ v, J' p (J' p v) = -v := by
    filter_upwards [hX', hinv] with p hp1 hp2 v
    simp only [hJ', ContinuousLinearMap.comp_apply]
    rw [hp2.self_apply_inverse, hJ2 _ hp1, map_neg, hp2.inverse_apply_self]
  have h0 : Tendsto (fun w : ℂ => (w, (0 : N))) (𝓝 b) (𝓝 (b, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hg0 : ∀ w, Φ (w, 0) = g w := fun w => by simp [hΦ]
  have hJ'0 : ∀ᶠ w in 𝓝 b, ∀ α, J' (w, 0) (α, 0) = (Complex.I * α, 0) := by
    filter_upwards [h0.eventually hX', h0.eventually hinv, hV.mem_nhds hb] with w hw1 hw2 hw3 α
    have h1 : ∀ β, fderiv ℝ Φ (w, 0) (β, 0) = fderiv ℝ g w β := fun β => by
      rw [hΦd _ hw3]
      simp
    rw [hg0] at hw1
    simp only [hJ', ContinuousLinearMap.comp_apply]
    rw [h1, hg0, ← hg.fderiv_mul_I hw3 (hJ2 _ hw1), ← h1, hw2.inverse_apply_self]
  -- the curve in the coordinates
  have hfa : ContinuousAt f a := (hf.1.contDiffAt (hU.mem_nhds ha)).continuousAt
  have hf's : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ 1 (fun z => Ψ (f z)) z := by
    have h1 : ContDiffAt ℝ 1 Ψ (f a) := hΨs.of_le (by simp)
    filter_upwards [hfa.eventually (h1.eventually (by simp)), hU.mem_nhds ha] with z hz1 hz2
    exact hz1.comp z ((hf.1.contDiffAt (hU.mem_nhds hz2)).of_le (by simp))
  have heq : ∀ᶠ z in 𝓝 a, fderiv ℝ (fun z => Ψ (f z)) z 1 +
      J' (Ψ (f z)) (fderiv ℝ (fun z => Ψ (f z)) z Complex.I) = 0 := by
    have h1 : Tendsto (fun z => Ψ (f z)) (𝓝 a) (𝓝 (b, 0)) :=
      hΨa ▸ (hf's.self_of_nhds.continuousAt : ContinuousAt (fun z => Ψ (f z)) a)
    filter_upwards [(hfa.eventually hr).eventually_nhds, hf's, h1.eventually hinv,
      h1.eventually hV', hU.mem_nhds ha] with z hz1 hz2 hz3 hz4 hz5
    have h2 : ∀ v, fderiv ℝ Φ (Ψ (f z)) (fderiv ℝ (fun z => Ψ (f z)) z v) = fderiv ℝ f z v := by
      intro v
      have h3 := ((hΦs _ hz4).differentiableAt (by simp)).hasFDerivAt.comp z
        (hz2.differentiableAt one_ne_zero).hasFDerivAt
      rw [← (show Φ ∘ (fun z => Ψ (f z)) =ᶠ[𝓝 z] f from hz1).fderiv_eq, h3.fderiv]
      rfl
    apply hz3.injective
    simp only [hJ', map_add, map_zero, ContinuousLinearMap.comp_apply]
    rw [hz3.self_apply_inverse, h2, h2, hz1.self_of_nhds, hf.2 z hz5]
  rcases eventually_snd_eq_zero_or_ne hJ's hJ'2 hJ'0 hf's hΨa heq with ⟨h1, h2⟩ | h1
  · refine Or.inr ⟨fun z => (Ψ (f z)).1, h2, congrArg Prod.fst hΨa, ?_⟩
    filter_upwards [h1, hfa.eventually hr] with z hz1 hz2
    rw [← hg0, ← hz1]
    exact hz2.symm
  · refine Or.inl ⟨_, eventually_nhdsWithin_iff.1 h1, _, h0.eventually hl, fun z hz w hw hzw => ?_⟩
    by_contra hne
    refine hz hne ?_
    have h2 : Ψ (Φ (w, 0)) = (w, 0) := hw
    rw [hzw, ← hg0, h2]

end HolomorphicCurve
