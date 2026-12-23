/-
The dual map to the circle of an embedded circle of a surface.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.Surface.EmbeddedCircleBand
import Canon.Lemmas.Topology.CircleDegree

/-!
# The dual map of a circle

A smooth circle on a Riemann surface is the core of a band.  The map to the circle that turns once
across the band is `-1` on the core alone, and has degree one up to sign along every curve that
crosses the core once.

## Main results

* `FurtherProofs.ContactClass.DualCore.exists_dualMap`
-/

open scoped Manifold ContDiff Real
open Set Filter Function Topology HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

open FloerAnalysis.Isotopy (IsBand)
open FloerAnalysis.Surgery (collarStep collarMap)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A smooth circle is the core of a band. -/
theorem exists_isBand_core [RiemannSurface S] {b : C(Circle, S)}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) :
    ∃ G : ℝ × ℝ → S, IsBand G ∧ ∀ s, G (s, 0) = b (Circle.exp s) := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨o, -⟩ := Diag.exists_complexPositive_orientation S
  obtain ⟨e, he, hper, hinj, hbij, -, hcore, -⟩ := Surface.exists_openBand_subset
    Complex.finrank_real_complex o isOpen_univ (Surface.EmbeddedCircle.isLoop_unitCurve hb)
    (subset_univ _)
  have hp : 2 * π ≠ 0 := by positivity
  let A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * π)⁻¹ (inv_ne_zero hp))).prodCongr
      (.refl ℝ ℝ)
  have hA : ∀ p, A p = (p.1 / (2 * π), p.2) := fun p => rfl
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (e ∘ A) := he.comp A.contDiff.contMDiff
  refine ⟨e ∘ A, ⟨hG, fun s t => ?_, fun p _ => ?_, fun p q _ _ h => ?_⟩, fun s => ?_⟩
  · rw [comp_apply, comp_apply, hA, hA, add_div, div_self hp, hper]
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => hG y) ?_
    rw [mfderiv_comp p (he.mdifferentiableAt (by simp))
      (A.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv, A.fderiv]
    exact (hbij _).comp A.bijective
  · obtain ⟨h1, k, hk⟩ := hinj _ _ h
    refine ⟨h1, -k, ?_⟩
    rw [hA, hA] at hk
    field_simp at hk
    push_cast
    linarith
  · rw [comp_apply, hA, hcore, Surface.EmbeddedCircle.unitCurve, mul_div_cancel₀ _ hp]

open scoped Classical in
/-- The tent: `1 / 2 - |t|` at the points `G (s, t)` with `|t| < 1 / 2`, zero elsewhere. -/
def tent (G : ℝ × ℝ → S) (x : S) : ℝ :=
  if h : ∃ p : ℝ × ℝ, |p.2| < 1 / 2 ∧ G p = x then 1 / 2 - |h.choose.2| else 0

variable {G : ℝ × ℝ → S}

/-- The tent in band coordinates. -/
theorem tent_apply (hG : IsBand G) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    tent G (G p) = max 0 (1 / 2 - |p.2|) := by
  by_cases h : ∃ q : ℝ × ℝ, |q.2| < 1 / 2 ∧ G q = G p
  · rw [tent, dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    rw [← (hG.injective h.choose p (h1.trans (by norm_num)) hp h2).1]
    exact (max_eq_right (by linarith)).symm
  · rw [tent, dif_neg h]
    exact (max_eq_left (by by_contra! hlt; exact h ⟨p, by linarith, rfl⟩)).symm

/-- The tent is continuous. -/
theorem continuous_tent [T2Space S] (hG : IsBand G) : Continuous (tent G) := by
  have hK : IsClosed (G '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) := by
    have e : G '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) =
        G '' (Icc 0 (2 * π) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
      refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
      rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      refine ⟨(toIcoMod Real.two_pi_pos 0 s, t), ⟨?_, ht⟩, ?_⟩
      · have h := toIcoMod_mem_Ico Real.two_pi_pos 0 s
        exact ⟨h.1, by linarith [h.2]⟩
      · have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 s
        rw [zsmul_eq_mul] at h
        conv_rhs => rw [← h, hG.periodic_int]
    rw [e]
    exact ((isCompact_Icc.prod isCompact_Icc).image hG.contMDiff.continuous).isClosed
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ G '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  · obtain ⟨p, ⟨-, h0⟩, rfl⟩ := hx
    have hp : |p.2| < 1 := (abs_le.2 h0).trans_lt (by norm_num)
    rw [ContinuousAt, ← Surgery.map_nhds_band hG hp, tendsto_map'_iff, tent_apply hG hp]
    refine ((by fun_prop : Continuous fun q : ℝ × ℝ => max 0 (1 / 2 - |q.2|)).tendsto p).congr' ?_
    filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds hp)] with q hq
    rw [comp_apply, tent_apply hG hq]
  · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    rw [tent, dif_neg]
    rintro ⟨p, h1, h2⟩
    exact hy ⟨p, ⟨mem_univ _, abs_le.1 h1.le⟩, h2⟩

/-- **The dual map.** A smooth circle on a surface has a dual map to the circle. -/
theorem exists_dualMap [RiemannSurface S] {b : C(Circle, S)}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) :
    ∃ u : C(S, Circle), (∀ x, u x = -1 ↔ x ∈ range b) ∧
      ∀ g : C(Circle, S), Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ g →
        (∀ s t, b s = g t ↔ s = 1 ∧ t = 1) → crossingSign b g 1 1 ≠ 0 →
          (Circle.degree (u.comp g)).natAbs = 1 := by
  obtain ⟨G, hG, hGb⟩ := exists_isBand_core hb
  have hT := continuous_tent hG
  refine ⟨⟨fun x => collarMap hG x * Circle.exp (-(2 * π * tent G x)), by fun_prop⟩,
    fun x => ?_, fun g hg hgb hs => ?_⟩
  · show Circle.exp _ * Circle.exp _ = -1 ↔ _
    have hpi : Circle.exp π = -1 := Circle.ext (by simp)
    rw [← Circle.exp_add, ← hpi, Circle.exp_eq_exp]
    refine ⟨fun ⟨m, hm⟩ => ?_, ?_⟩
    · by_contra hx
      have h1 : |collarStep G x - tent G x| < 1 / 2 := by
        by_cases hp : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G p = x
        · obtain ⟨⟨s, t⟩, hp, rfl⟩ := hp
          have ht : t ≠ 0 := fun ht => hx ⟨Circle.exp s, by rw [← hGb, ht]⟩
          rw [Surgery.collarStep_apply hG hp, tent_apply hG hp]
          dsimp only at hp ⊢
          rcases ht.lt_or_gt with h0 | h0
          · rw [if_neg h0.not_gt, abs_of_neg h0]
            rcases le_total 0 (1 / 2 - -t) with h2 | h2
            · rw [max_eq_right h2, abs_lt]
              constructor <;> linarith
            · rw [max_eq_left h2]
              norm_num
          · rw [if_pos h0, abs_of_pos h0]
            rcases le_total 0 (1 / 2 - t) with h2 | h2
            · rw [max_eq_right h2, max_eq_right (by linarith), abs_lt]
              constructor <;> linarith
            · rw [max_eq_left h2, max_eq_left (by linarith)]
              norm_num
        · rw [Surgery.collarStep_eq_zero fun p h1 h2 h3 =>
              hp ⟨p, by rw [abs_of_pos h1]; linarith, h3⟩,
            tent, dif_neg fun ⟨p, h1, h2⟩ => hp ⟨p, by linarith, h2⟩]
          norm_num
      have h2 : collarStep G x - tent G x = 1 / 2 + m := by
        have := Real.pi_pos.ne'
        field_simp at hm ⊢
        linear_combination hm
      rw [h2, abs_lt] at h1
      have h3 : (-1 : ℝ) < m := by linarith [h1.1]
      have h4 : (m : ℝ) < 0 := by linarith [h1.2]
      have h5 : -1 < m := by exact_mod_cast h3
      have h6 : m < 0 := by exact_mod_cast h4
      omega
    · rintro ⟨z, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      refine ⟨-1, ?_⟩
      rw [← hGb, Surgery.collarStep_apply hG (by simp), tent_apply hG (by simp)]
      norm_num
      ring
  · have h0 : Circle.degree ⟨fun z => Circle.exp (-(2 * π * tent G (g z))), by fun_prop⟩ = 0 :=
      Circle.degree_eq_of_lift (F := fun t => -(2 * π * tent G (g (Circle.exp t)))) (by fun_prop)
        (fun _ => rfl) (t := 0) (by simp)
    have h1 := Circle.degree_zpow_mul_zpow ((collarMap hG).comp g)
      ⟨fun z => Circle.exp (-(2 * π * tent G (g z))), by fun_prop⟩ 1 1
    rw [h0] at h1
    rw [one_mul, mul_zero, add_zero] at h1
    have h2 := FloerTheory.GradingAgreement.natAbs_degree_collarMap hG (a := b) (c := g) hGb
      ((hg.contMDiff.comp contMDiff_circleExp).of_le (by simp)) (fun θ s e => ?_) (θ₀ := 0)
      ⟨1, (hgb _ _).2 ⟨rfl, Circle.exp_zero⟩⟩
      fun u ⟨s, hu⟩ => ((hgb _ _).1 hu).2.trans Circle.exp_zero.symm
    · rw [← h1] at h2
      refine Eq.trans (congrArg (fun f => (Circle.degree f).natAbs) ?_) h2
      ext1 z
      simp
    · obtain ⟨h3, h4⟩ := (hgb _ _).1 e
      rw [h3, h4]
      exact fun h5 => hs (by rw [crossingSign, h5]; simp)

end FurtherProofs.ContactClass.DualCore
