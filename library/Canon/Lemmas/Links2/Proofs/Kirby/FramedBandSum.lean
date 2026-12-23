/-
The framed band sum of two curves in the proofs and the official framed band sum of two knots.
-/
import Canon.Lemmas.Links2.FramedLinks.PlaneKnot
import Canon.Lemmas.Links2.Proofs.FramedLink.NormalFraming
import Canon.Lemmas.Links2.Proofs.Kirby.BandSumCurve
import Canon.Published2.BandSum

/-!
# The framed band sum of two curves

The proofs sum two framed curves at the sides of a band by two caps in the plane of the band, framed
by the vertical vector of the chart.  With the fields of the curves as normal fields, the sum is an
official framed band sum exactly if the curve without its framing is an official band sum, that is,
if each cap follows each side of the band in one piece.

## Main results

* `Published2.Links.Kirby.exists_isFramedBandSum_iff`: the caps whose sum is an official framed band
  sum.
* `Published2.Links.Kirby.exists_isFramedBandSum_bandCap`: the standard cap is one of them.
-/

noncomputable section

open Set Filter Real Function Canon Canon.Skein.Slide Published2.FramedLinks
open scoped ContDiff Topology Manifold

namespace Published2.Links.Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vectors `v` along a loop of period one as a field along its official knot. -/
def loopField (γ v : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨γ ((2 * π)⁻¹ * t), v ((2 * π)⁻¹ * t)⟩

/-- Smooth periodic vectors along a loop that are nowhere tangent frame its official knot. -/
theorem isNormalFraming_loopField {γ v : ℝ → E3} (h : _root_.Kirby.IsEmbeddedLoop γ)
    (hv : ContDiff ℝ ∞ v) (hp : Periodic v 1) (hi : ∀ t, LinearIndependent ℝ ![deriv γ t, v t]) :
    IsNormalFraming (loopKnot h) fun _ => loopField γ v := by
  refine isNormalFraming_iff_vectors.2 ⟨fun t => rfl, ?_, fun t => ?_, fun t => ?_⟩
  · exact hv.comp (contDiff_const.mul contDiff_id)
  · show v ((2 * π)⁻¹ * (t + 2 * π)) = v ((2 * π)⁻¹ * t)
    rw [mul_add, inv_mul_cancel₀ (by positivity), hp]
  · have hd : deriv (loopKnot h 0) t = (2 * π)⁻¹ • deriv γ ((2 * π)⁻¹ * t) :=
      deriv_comp_mul_left (2 * π)⁻¹ γ t
    rw [hd]
    exact (FramedLink.linearIndependent_smul_left_iff (by positivity)).2 (hi _)

variable {S : Set E3} (D : SlideData S) {c d : ℝ → E3}

/-- The first curve with its framing. -/
theorem isNormalFraming_a : IsNormalFraming (loopKnot (isEmbeddedLoop_a D)) fun _ =>
    loopField D.a D.va :=
  isNormalFraming_loopField _ D.smooth_va D.periodic_va D.independent_a

/-- The second curve with its framing. -/
theorem isNormalFraming_b : IsNormalFraming (loopKnot (isEmbeddedLoop_b D)) fun _ =>
    loopField D.b D.vb :=
  isNormalFraming_loopField _ D.smooth_vb D.periodic_vb fun t => by
    simpa using D.independent_b 0 (left_mem_Icc.2 D.width_pos.le) t

variable (hc : IsBandCap c) (hd : IsBandCap d)
include hc hd

/-- The sum with its framing. -/
theorem isNormalFraming_sumCurve : IsNormalFraming (loopKnot (isEmbeddedLoop_sumCurve D hc hd))
    fun _ => loopField (D.sumCurve c d) (D.sumFraming c d) :=
  isNormalFraming_loopField _ (D.contDiff_sumFraming hc hd) D.periodic_sumFraming
    (D.linearIndependent_sum hc hd)

/-- In the cube the sum has the vertical framing. -/
theorem sumFraming_eq {t : ℝ} {q : E3} (hq : q ∈ bandCube) (e : D.φ q = D.sumCurve c d t) :
    D.sumFraming c d t = chartVertical D.φ q := by
  rcases D.sum_cases hc hd t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;>
    rw [h.apply_eq] at e <;> rw [h.2.2.2]
  · exact D.framing_a_eq hq e
  · rw [D.injective_chart e]
  · exact D.framing_b_eq hq e
  · rw [D.injective_chart e]

/-- Along the first curve the sum has the framing of the first curve. -/
theorem sumFraming_eq_left {s t : ℝ} (e : D.sumCurve c d s = D.a t) :
    D.sumFraming c d s = D.va t := by
  rcases D.sum_cases hc hd s with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;>
    rw [h.apply_eq] at e <;> rw [h.2.2.2]
  · obtain ⟨k, rfl⟩ := D.injective_a _ _ e
    simpa using (D.periodic_va.int_mul k u).symm
  · exact (D.framing_a_eq (hc.mem_cube h.1).1 e).symm
  · exact absurd e.symm (D.a_ne_b t u)
  · exact (D.framing_a_eq (hd.mem_cube h.1).2 e).symm

/-- Along the second curve the sum has the framing of the second curve. -/
theorem sumFraming_eq_right {s t : ℝ} (e : D.sumCurve c d s = D.b t) :
    D.sumFraming c d s = D.vb t := by
  rcases D.sum_cases hc hd s with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;>
    rw [h.apply_eq] at e <;> rw [h.2.2.2]
  · exact absurd e (D.a_ne_b u t)
  · exact (D.framing_b_eq (hc.mem_cube h.1).1 e).symm
  · obtain ⟨k, rfl⟩ := (isEmbeddedLoop_b D).eq_imp _ _ e
    simpa using (D.periodic_vb.int_mul k u).symm
  · exact (D.framing_b_eq (hd.mem_cube h.1).2 e).symm

/-- **The framed sum of two curves by two caps is an official framed band sum, along some band,
exactly if each cap follows each side of the band in one piece**, for all pairs of framed curves at
the sides of a band and all caps. -/
theorem exists_isFramedBandSum_iff :
    (∃ β, BandSum.IsFramedBandSum β (loopKnot (isEmbeddedLoop_a D)) (loopField D.a D.va)
      (loopKnot (isEmbeddedLoop_b D)) (loopField D.b D.vb)
      (loopKnot (isEmbeddedLoop_sumCurve D hc hd))
      (loopField (D.sumCurve c d) (D.sumFraming c d))) ↔
      FollowsSides c ∧ FollowsSides d := by
  refine ⟨fun ⟨_, h⟩ => followsSides_of_isBandSum D hc hd h.isBandSum, fun h => ?_⟩
  obtain ⟨s, hs, hs2, hsm, hβ⟩ := exists_isBandSum_plane D hc hd h.1 h.2
  refine ⟨_, hβ, isNormalFraming_a D, isNormalFraming_b D, isNormalFraming_sumCurve D hc hd,
    fun x hx t => ?_, fun s t e => ?_, fun s t e => ?_⟩
  · have key {γ v : ℝ → E3} (h : ∀ u, ∀ q ∈ bandCube, D.φ q = γ u → v u = chartVertical D.φ q) :
        tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => D.φ (s p)) x ≠ loopField γ v t := fun e => by
      have h1 := h _ _ (hsm hx) (congrArg Bundle.TotalSpace.proj e)
      have h2 : fderiv ℝ (fun p => D.φ (s p)) x.proj x.2 = v ((2 * π)⁻¹ * t) := by
        rw [← mfderiv_eq_fderiv]
        exact congrArg (fun y : TangentBundle (𝓡 3) E3 => (y.2 : E3)) e
      rw [h1, fderiv_fun_comp _ (D.smooth_chart.differentiable (by simp) _)
        (hs.differentiable (by simp) _)] at h2
      have h3 := tangentMap_apply_two hs hs2 x
      simp only [tangentMap, mfderiv_eq_fderiv] at h3
      have h4 : fderiv ℝ s x.proj x.2 = EuclideanSpace.single 2 1 := D.injective_fderiv _ h2
      have h5 := (congrArg (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) h4).symm.trans h3
      simp at h5
    exact ⟨key fun u q hq e => D.framing_a_eq hq e, key fun u q hq e => D.framing_b_eq hq e,
      key fun u q hq e => sumFraming_eq D hc hd hq e⟩
  · exact Bundle.TotalSpace.ext e (heq_of_eq (sumFraming_eq_left D hc hd e))
  · exact Bundle.TotalSpace.ext e (heq_of_eq (sumFraming_eq_right D hc hd e))

omit hc hd in
/-- The framed sum by the standard caps is an official framed band sum. -/
theorem exists_isFramedBandSum_bandCap :
    ∃ β, BandSum.IsFramedBandSum β (loopKnot (isEmbeddedLoop_a D)) (loopField D.a D.va)
      (loopKnot (isEmbeddedLoop_b D)) (loopField D.b D.vb)
      (loopKnot (isEmbeddedLoop_sumCurve D isBandCap_bandCap isBandCap_bandCap))
      (loopField (D.sumCurve bandCap bandCap) (D.sumFraming bandCap bandCap)) :=
  (exists_isFramedBandSum_iff D isBandCap_bandCap isBandCap_bandCap).2
    ⟨followsSides_bandCap, followsSides_bandCap⟩

end Published2.Links.Kirby

end
