/-
The angle on a core along a radius of another band.
-/
import Canon.Lemmas.FloerAnalysis.SURG.RadialBands
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A radius inside a core

When the middle radius of a band lies on the core of a second band, the angle on the core is a
smooth function of the height, with nowhere vanishing derivative, hence of a constant sign.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_radiusLift`: the angle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {G H : ℝ × ℝ → S}

/-- **The angle on a core along a radius.** -/
theorem exists_radiusLift (hG : IsBand G) (hH : IsBand H)
    (hr : ∀ t : ℝ, |t| < 1 → ∃ s, H (s, 0) = G (0, t)) :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ ∞ u (Ioo (-1) 1) ∧ (∀ t ∈ Ioo (-1 : ℝ) 1, H (u t, 0) = G (0, t)) ∧
      ((∀ t ∈ Ioo (-1 : ℝ) 1, 0 < deriv u t) ∨ ∀ t ∈ Ioo (-1 : ℝ) 1, deriv u t < 0) := by
  set c := graphCircle H 0
  have hc : Topology.IsEmbedding c :=
    (hH.isSmoothEmbedding_graph (h := 0) contDiff_const (fun _ => rfl) fun _ => by simp).isEmbedding
  -- the line as the interval of heights
  set w : ℝ → ℝ := fun r => r / √(1 + r ^ 2) with hw
  have hsq : ∀ r : ℝ, 0 < √(1 + r ^ 2) := fun r => Real.sqrt_pos.2 (by positivity)
  have hwc : Continuous w :=
    continuous_id.div (Real.continuous_sqrt.comp (by fun_prop)) fun r => (hsq r).ne'
  have hw1 : ∀ r, |w r| < 1 := fun r => by
    rw [hw, abs_div, abs_of_pos (hsq r), div_lt_one (hsq r), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg r) (by linarith)
  have hwinv : ∀ t ∈ Ioo (-1 : ℝ) 1, w (t / √(1 - t ^ 2)) = t := fun t ht => by
    have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h2 : √(1 + (t / √(1 - t ^ 2)) ^ 2) = (√(1 - t ^ 2))⁻¹ := by
      rw [div_pow, Real.sq_sqrt h1.le, ← Real.sqrt_inv]
      congr 1
      field_simp
      ring
    have h3 := (Real.sqrt_pos.2 h1).ne'
    simp only [hw, h2]
    field_simp
  choose s hs using fun r => hr (w r) (hw1 r)
  have hqc : Continuous fun r => Circle.exp (s r) := by
    rw [hc.continuous_iff]
    refine (hG.contMDiff.continuous.comp ((continuous_const (y := (0 : ℝ))).prodMk hwc)).congr
      fun r => ?_
    show G (0, w r) = c (Circle.exp (s r))
    rw [show c (Circle.exp (s r)) = H (s r, 0) from graphCircle_zero_exp hH _, hs]
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun r => Circle.exp (s r), hqc⟩ : C(ℝ, Circle)) 0 (s 0) rfl
  set u : ℝ → ℝ := fun t => L (t / √(1 - t ^ 2)) with hu
  have hueq : ∀ t ∈ Ioo (-1 : ℝ) 1, H (u t, 0) = G (0, t) := fun t ht => by
    have h := congrArg c (congrFun hL (t / √(1 - t ^ 2)))
    simp only [comp_apply, ContinuousMap.coe_mk, c, graphCircle_zero_exp hH, hs, hwinv t ht] at h
    exact h
  have huc : ContinuousOn u (Ioo (-1) 1) := L.continuous.comp_continuousOn
    (continuousOn_id.div (Real.continuous_sqrt.comp_continuousOn (by fun_prop)) fun t ht =>
      (Real.sqrt_pos.2 (by show 0 < 1 - t ^ 2; nlinarith [ht.1, ht.2])).ne')
  -- locally the first coordinate of the inverse of the second band
  have hlocal : ∀ t ∈ Ioo (-1 : ℝ) 1, ContDiffAt ℝ ∞ u t ∧
      bandDeriv H (u t, 0) (deriv u t, 0) = bandDeriv G (0, t) (0, 1) := by
    intro t ht
    have hd := hH.isLocalDiffeomorphAt (u t, (0 : ℝ)) (by simp)
    set R : ℝ → ℝ := fun r => (hd.localInverse (G (0, r))).1 with hR
    have hsrc : G (0, t) ∈ hd.localInverse.source := hueq t ht ▸ hd.localInverse_mem_source
    have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun r : ℝ => G (0, r) :=
      hG.contMDiff.comp (contDiff_const.prodMk contDiff_id).contMDiff
    have hI : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun r => hd.localInverse (G (0, r))) t :=
      (hd.localInverse_contMDiffOn.contMDiffAt
        (hd.localInverse_open_source.mem_nhds hsrc)).comp t (hline t)
    have hRc : ContDiffAt ℝ ∞ R t := contDiffAt_fst.comp t (contMDiffAt_iff_contDiffAt.1 hI)
    have hRt : hd.localInverse (G (0, t)) = (u t, 0) := by
      rw [← hueq t ht]
      exact hd.localInverse_eqOn_left hd.localInverse_mem_target
    have hev : u =ᶠ[𝓝 t] R := by
      have h1 : ∀ᶠ r in 𝓝 t, |(hd.localInverse (G (0, r))).2| < 1 :=
        (hI.continuousAt.snd.abs).eventually_lt continuousAt_const (by simp [hRt])
      have h2 : ∀ᶠ r in 𝓝 t, |u r - R r| < 2 * π :=
        (((huc.continuousAt (isOpen_Ioo.mem_nhds ht)).sub hRc.continuousAt).abs).eventually_lt
          continuousAt_const (by simp [hR, hRt, Real.pi_pos])
      filter_upwards [h1, h2, hline.continuous.continuousAt.preimage_mem_nhds
        (hd.localInverse_open_source.mem_nhds hsrc), isOpen_Ioo.mem_nhds ht] with r h1 h2 h3 h4
      have h5 := hH.eq_of_abs_lt (p := (u r, 0)) (by simp) h1
        ((hueq r h4).trans (hd.localInverse_right_inv h3).symm) (by simpa [hR] using h2)
      exact congrArg Prod.fst h5
    have hus : ContDiffAt ℝ ∞ u t := hRc.congr_of_eventuallyEq hev
    refine ⟨hus, ?_⟩
    have h1 : FloerAnalysis.curveVelocity (fun r => G (0, r)) t = bandDeriv G (0, t) (0, 1) :=
      hG.curveVelocity_eq (q := fun r => ((0 : ℝ), r)) ((hasDerivAt_const t 0).prodMk
        (hasDerivAt_id t)) EventuallyEq.rfl
    refine (hH.curveVelocity_eq (q := fun r => (u r, (0 : ℝ))) (γ := fun r => G (0, r))
      ((hus.differentiableAt (by simp)).hasDerivAt.prodMk (hasDerivAt_const t 0)) ?_).symm.trans h1
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using (hueq r hr).symm
  have hcd : ContDiffOn ℝ ∞ u (Ioo (-1) 1) := fun t ht => (hlocal t ht).1.contDiffWithinAt
  have hne : ∀ t ∈ Ioo (-1 : ℝ) 1, deriv u t ≠ 0 := fun t ht h => by
    have h2 := (hlocal t ht).2
    rw [h, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero] at h2
    have := hG.bandDeriv_injective (p := (0, t)) (abs_lt.2 ⟨ht.1, ht.2⟩)
      ((map_zero _).trans h2)
    simp [Prod.ext_iff] at this
  refine ⟨u, hcd, hueq, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := h
  obtain ⟨r, hr, hr0⟩ := isPreconnected_Ioo.intermediate_value ha hb
    ((hcd.deriv_of_isOpen isOpen_Ioo (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousOn)
    (show (0 : ℝ) ∈ Icc (deriv u a) (deriv u b) from ⟨ha', hb'⟩)
  exact hne r hr hr0

end FloerTheory.TorsionNonvanishing

end
