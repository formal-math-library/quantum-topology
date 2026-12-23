/-
A sheet of the figure-eight surface around the complete structure.
-/
import Canon.Analysis.Complex.TopologicalRecursion.LogCurve
import Canon.Lemmas.Knot.FigureEightGeometricCurve.Family
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The geometric branch near the complete structure

Over a small disc around `s = -1` the curve has the branch `w = i √3 √(poly s / (-3))`.  The sheet
of this branch is simply connected, `log s` is a coordinate on it and `-L` has positive real part
there.

## Main results

* `Knot.FigureEightSurface.exists_sheet`: the sheet, with the branch and its properties.
-/

noncomputable section

open Set Topology Filter
open scoped Manifold OnePoint

namespace Knot.FigureEightSurface

open TopologicalRecursion (logRegularSet)

/-- An open set on which the meridian is injective, finite and not zero consists of points where
its logarithm is a coordinate. -/
theorem mem_logRegularSet_of_injOn {V : Set Surface} (hV : IsOpen V)
    (hfin : ∀ p ∈ V, proj p ≠ ∞) (hne : ∀ p ∈ V, meridian p ≠ 0) (hinj : InjOn meridian V)
    {p : Surface} (hp : p ∈ V) : p ∈ logRegularSet meridian := by
  have hd := differentiableOn_coords_symm (chart_mem_atlas ℂ p) false
  have hU := (chartAt ℂ p).isOpen_inter_preimage_symm hV
  have hm : DifferentiableOn ℂ (meridian ∘ (chartAt ℂ p).symm)
      ((chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' V) := by
    refine (hd.fst.mono fun z hz => ⟨hz.1, hfin _ hz.2⟩).congr fun z hz => ?_
    obtain ⟨c, hc, e⟩ := exists_point (hfin _ hz.2)
    show meridian ((chartAt ℂ p).symm z) = (affine ((chartAt ℂ p).symm z)).1
    rw [← e, meridian_point, affine_point]
  have hz : chartAt ℂ p p ∈ (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' V :=
    ⟨mem_chart_target ℂ p, by simpa using hp⟩
  refine ⟨hm.analyticAt (hU.mem_nhds hz), hne p hp,
    StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU hm ?_ hz⟩
  intro a ha b hb e
  exact (chartAt ℂ p).symm.injOn ha.1 hb.1 (hinj ha.2 hb.2 e)

/-- The branch of `w` near `s = -1` with value `i √3`. -/
def branch (s : ℂ) : ℂ := sqrtNegThree * (poly s / (-3)) ^ (1 / 2 : ℂ)

/-- It is a branch of `w`. -/
theorem sq_branch (s : ℂ) : branch s ^ 2 = poly s := by
  rw [branch, mul_pow, sq_sqrtNegThree, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
    Complex.cpow_nat_inv_pow _ two_ne_zero, poly]
  norm_num
  ring

/-- At `-1` it is `i √3`. -/
theorem branch_neg_one : branch (-1) = sqrtNegThree := by
  rw [branch, show poly (-1) / (-3) = 1 by norm_num [poly], Complex.one_cpow, mul_one]

/-- An open simply connected sheet through the point of the complete structure, with a continuous
branch over a disc around `-1`: the logarithm of the meridian is a coordinate on it and the
negative of the longitude lies in the slit plane. -/
theorem exists_sheet :
    ∃ (r : ℝ) (V : Set Surface) (g : ℂ → Surface), 0 < r ∧ IsOpen V ∧ IsSimplyConnected V ∧
      V ⊆ logRegularSet meridian ∧ ContinuousOn longitude V ∧
      (∀ p ∈ V, -longitude p ∈ Complex.slitPlane) ∧ ContinuousOn g (Metric.ball (-1) r) ∧
      g (-1) = complete ∧ ∀ s ∈ Metric.ball (-1 : ℂ) r, g s ∈ V ∧ meridian (g s) = s := by
  set S := {s : ℂ | poly s / (-3) ∈ Complex.slitPlane}
  have hS : IsOpen S := Complex.isOpen_slitPlane.preimage
    (differentiable_poly.continuous.div_const _)
  have hb : ∀ s ∈ S, ContinuousAt branch s := fun s hs =>
    (((differentiable_poly s).div_const _).cpow_const hs).const_mul _ |>.continuousAt
  have h1 : (-1 : ℂ) ∈ S := by
    show poly (-1) / (-3) ∈ Complex.slitPlane
    rw [show poly (-1) / (-3) = 1 by norm_num [poly]]
    exact Complex.one_mem_slitPlane
  have hw0 : sqrtNegThree ≠ 0 := fun h => by
    have := sq_sqrtNegThree
    rw [h] at this
    norm_num [poly] at this
  have hL : ContinuousAt (fun s => longitudeValue (s, branch s)) (-1) := by
    unfold longitudeValue longitudePoly
    have := hb _ h1
    fun_prop (disch := norm_num)
  have hL1 : -longitudeValue ((-1 : ℂ), branch (-1)) ∈ Complex.slitPlane := by
    rw [longitudeValue, longitudePoly]
    norm_num [Complex.mem_slitPlane_iff]
  have hev : ∀ᶠ s in 𝓝 (-1 : ℂ), s ∈ S ∧ s ≠ 0 ∧ branch s ≠ 0 ∧
      -longitudeValue (s, branch s) ∈ Complex.slitPlane := by
    have hn : ∀ᶠ s in 𝓝 (-1 : ℂ), s ≠ 0 := eventually_ne_nhds (by norm_num)
    have hb0 : ∀ᶠ s in 𝓝 (-1 : ℂ), branch s ≠ 0 :=
      (hb _ h1).eventually_ne (by rw [branch_neg_one]; exact hw0)
    filter_upwards [hS.mem_nhds h1, hn, hb0,
      hL.neg.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hL1)] with s e1 e2 e3 e4
    exact ⟨e1, e2, e3, e4⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set g : ℂ → Surface := fun s => point (s, branch s) (sq_branch s)
  set N : Set (ℂ × ℂ) := (Metric.ball (-1 : ℂ) r ×ˢ univ) ∩
    (fun c : ℂ × ℂ => (c.2 / branch c.1).re) ⁻¹' Ioi 0
  have hbc : ContinuousOn branch (Metric.ball (-1 : ℂ) r) := fun s hs =>
    (hb s (hball s hs).1).continuousWithinAt
  have hN : IsOpen N := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (Metric.isOpen_ball.prod isOpen_univ) isOpen_Ioi
    exact Complex.continuous_re.comp_continuousOn (continuous_snd.continuousOn.div₀
      (hbc.comp continuous_fst.continuousOn fun c hc => hc.1) fun c hc => (hball _ hc.1).2.2.1)
  have hg : ContinuousOn g (Metric.ball (-1 : ℂ) r) :=
    (IsInducing.subtypeVal (t := carrier)).continuousOn_iff.2
      (continuous_emb.comp_continuousOn (continuousOn_id.prodMk hbc))
  set V := {p : Surface | proj p ≠ ∞} ∩ affine ⁻¹' N
  have hV : IsOpen V := continuousOn_affine.isOpen_inter_preimage isOpen_finite hN
  have hgV : ∀ s ∈ Metric.ball (-1 : ℂ) r, g s ∈ V ∧ meridian (g s) = s := by
    intro s hs
    refine ⟨⟨OnePoint.coe_ne_infty _, ?_⟩, rfl⟩
    rw [mem_preimage, affine_point]
    exact ⟨⟨hs, mem_univ _⟩, by simp [(hball s hs).2.2.1]⟩
  have hVg : ∀ p ∈ V, ∃ s ∈ Metric.ball (-1 : ℂ) r, g s = p := by
    rintro p ⟨hp, hpN⟩
    obtain ⟨⟨a, b⟩, hc, rfl⟩ := exists_point hp
    rw [mem_preimage, affine_point] at hpN
    obtain ⟨⟨ha, -⟩, hpos⟩ := hpN
    refine ⟨a, ha, point_congr (c := (a, branch a)) (c' := (a, b)) (Prod.ext rfl ?_) _⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hc.trans (sq_branch a).symm) with h | h
    · exact h.symm
    · simp only at hpos h
      rw [mem_preimage, h, neg_div, div_self (hball a ha).2.2.1] at hpos
      norm_num at hpos
  have himg : g '' Metric.ball (-1 : ℂ) r = V :=
    Subset.antisymm (image_subset_iff.2 fun s hs => (hgV s hs).1)
      fun p hp => hVg p hp
  refine ⟨r, V, g, hr, hV, ?_, ?_, ?_, ?_, hg, ?_, hgV⟩
  · set ι : Metric.ball (-1 : ℂ) r → Surface := fun s => g s
    have hι : IsEmbedding ι := by
      have hc : Continuous ι := hg.domRestrict
      have h2 : IsEmbedding (proj ∘ ι) :=
        OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal
      exact IsEmbedding.of_comp hc continuous_proj h2
    rw [← himg, show g '' Metric.ball (-1 : ℂ) r = ι '' univ by
      rw [image_univ, image_eq_range], hι.isSimplyConnected_image]
    have := (convex_ball (-1 : ℂ) r).contractibleSpace ⟨-1, Metric.mem_ball_self hr⟩
    exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
  · intro p hp
    refine mem_logRegularSet_of_injOn hV (fun q hq => hq.1) (fun q hq => ?_) ?_ hp
    · obtain ⟨s, hs, rfl⟩ := hVg q hq
      exact (hball s hs).2.1
    · intro q hq q' hq' e
      obtain ⟨s, -, rfl⟩ := hVg q hq
      obtain ⟨s', -, rfl⟩ := hVg q' hq'
      exact congrArg g e
  · have h : ContinuousOn (fun p => longitudeValue (affine p)) V := by
      have hc := continuousOn_affine.mono (inter_subset_left : V ⊆ _)
      have h0 : ∀ p ∈ V, (affine p).1 ≠ 0 := fun p hp => (hball _ hp.2.1.1).2.1
      unfold longitudeValue longitudePoly
      exact ((((((hc.fst.pow 2).pow 4).sub ((hc.fst.pow 2).pow 3)).sub
        (continuousOn_const.mul ((hc.fst.pow 2).pow 2))).sub (hc.fst.pow 2)).add
          continuousOn_const |>.add (((hc.fst.pow 4).sub continuousOn_const).mul hc.snd)).div
        (continuousOn_const.mul (hc.fst.pow 4))
        fun p hp => mul_ne_zero two_ne_zero (pow_ne_zero 4 (h0 p hp))
    exact h.congr fun p hp => longitude_eq (k := false) hp.1
  · intro p hp
    obtain ⟨s, hs, rfl⟩ := hVg p hp
    rw [longitude_point]
    exact (hball s hs).2.2.2
  · exact point_congr (c := ((-1 : ℂ), branch (-1))) (c' := ((-1 : ℂ), sqrtNegThree))
      (Prod.ext rfl branch_neg_one) _

end Knot.FigureEightSurface

end
