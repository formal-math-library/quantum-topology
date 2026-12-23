/-
The empty framed link and the framed Hopf link of the proofs on surgery.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Other.Proofs.Lemmas.Manifold.TwistedStrand
import Canon.Published2.FramedLink.Standard

/-!
# The empty link and the Hopf link in surgery

The proofs on surgery use a framed link of `ℝ³` without components and a Hopf link, the unit circle
with framing `-1` and a larger circle through its disc with framing `0`, with curves of period one.
They are the official empty framed link and, up to isotopy of framed links, the official Hopf link
with framings `-1` and `0`.  The second circle of the proofs runs upwards through the disc of the
first one and the official one downwards, so the Hopf links of the two kinds are isotopic after a
reversal of this circle.

## Main results

* `Published2.Links.SurgeryExamples.sphereLink_emptyLink`
* `Published2.Links.SurgeryExamples.hopfCurve_apply`,
  `Published2.Links.SurgeryExamples.isotopicB_hopfLink`: the curves of the Hopf link.
* `Published2.Links.SurgeryExamples.isotopicB_hopf`: the framed link.
-/

open Real
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SurgeryExamples

open Canon.SurgeryExamples

/-- The framed link without components of the proofs on surgery is the official empty framed link of
the 3-sphere. -/
theorem sphereLink_emptyLink :
    SpatialFramedLink.sphereLink emptyLink = Published2.FramedLink.empty :=
  congrArg₂ Knot.IntFramedLink.mk (Knot.Link.ext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)

/-- The first curve of the Hopf link of the proofs is the first circle of the official Hopf link,
and the second curve is the second circle, enlarged by the factor two and reversed. -/
theorem hopfCurve_apply (t : ℝ) :
    hopfCurve 0 t = Knot.hopfLink 0 (2 * π * t) ∧
      hopfCurve 1 t = (2 : ℝ) • Knot.hopfLink 1 (π - 2 * π * t) := by
  refine ⟨rfl, ?_⟩
  ext k
  fin_cases k <;> simp [hopfCurve, strand, Knot.hopfLink, Knot.hopfCurve, cos_pi_sub, sin_pi_sub]
  ring

/-- The link formed by the two curves `Canon.SurgeryExamples.hopfCurve` of the proofs, with the
second one reversed, is isotopic to the official Hopf link: the second circle shrinks and turns in
its plane. -/
theorem isotopicB_hopfLink :
    ((Knot.Link.ofPeriodOne hopf.toLink (Equiv.refl (Fin 2))).reorient ![false, true]).IsotopicB
      Knot.hopfLink := by
  have hπ (t : ℝ) : 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity) t
  refine Knot.Link.isotopic_of_curveFamily _ _ (fun u => ![fun t => !₂[cos t, sin t, 0],
    fun t => !₂[(2 - u) * (1 - cos (t + π * u)), 0, -((2 - u) * sin (t + π * u))]])
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (fun u _ => Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩)
    (fun u hu => Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩) (fun u hu => ?_)
    (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩)
    (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩)
  · refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  · refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  · simp
  · simp [add_right_comm t (2 * π)]
  · exact Knot.deriv_unknotCurve_ne_zero t
  · have hd : HasDerivAt (fun t => (!₂[(2 - u) * (1 - cos (t + π * u)), 0,
        -((2 - u) * sin (t + π * u))] : EuclideanSpace ℝ (Fin 3)))
        !₂[(2 - u) * sin (t + π * u), 0, -((2 - u) * cos (t + π * u))] t := by
      have hl : HasDerivAt (fun t => t + π * u) 1 t := (hasDerivAt_id t).add_const _
      refine Knot.hasDerivAt_euclidean_iff.2 fun k => ?_
      fin_cases k
      · exact ((hl.cos.const_sub 1).const_mul (2 - u)).congr_deriv (by simp)
      · exact hasDerivAt_const t _
      · exact ((hl.sin.const_mul (2 - u)).neg).congr_deriv (by simp)
    refine fun h => ?_
    have h' := hd.deriv.symm.trans h
    have h0 : (2 - u) * sin (t + π * u) = 0 := congrArg (fun p => p.ofLp 0) h'
    have h2 : -((2 - u) * cos (t + π * u)) = 0 := congrArg (fun p => p.ofLp 2) h'
    have hu' : 0 < 2 - u := by linarith [hu.2]
    nlinarith [sin_sq_add_cos_sq (t + π * u), (mul_eq_zero.1 h0).resolve_left hu'.ne',
      (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left hu'.ne']
  · have hu' : 1 ≤ 2 - u := by linarith [hu.2]
    -- the second circle misses the first
    have hne : ∀ s t, (!₂[cos s, sin s, 0] : EuclideanSpace ℝ (Fin 3)) ≠
        !₂[(2 - u) * (1 - cos (t + π * u)), 0, -((2 - u) * sin (t + π * u))] := fun s t h => by
      have h0 : cos s = (2 - u) * (1 - cos (t + π * u)) := congrArg (fun p => p.ofLp 0) h
      have h1 : sin s = 0 := congrArg (fun p => p.ofLp 1) h
      have h2 : 0 = -((2 - u) * sin (t + π * u)) := congrArg (fun p => p.ofLp 2) h
      have h3 := (mul_eq_zero.1 (neg_eq_zero.1 h2.symm)).resolve_left (by linarith)
      have h4 := sin_sq_add_cos_sq s
      have h5 := sin_sq_add_cos_sq (t + π * u)
      rw [h1] at h4
      rw [h3] at h5
      rcases mul_self_eq_one_iff.1 (show cos (t + π * u) * cos (t + π * u) = 1 by linarith)
        with hc | hc <;> rw [hc] at h0
      · nlinarith
      · linarith [cos_le_one s]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun s t h => ⟨rfl, ?_⟩, fun s t h =>
      (hne s t h).elim⟩, Fin.forall_fin_two.2 ⟨fun s t h => (hne t s h.symm).elim,
        fun s t h => ⟨rfl, ?_⟩⟩⟩
    · exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (congrArg (fun p => p.ofLp 0) h)
        (congrArg (fun p => p.ofLp 1) h)
    · have h0 : (2 - u) * (1 - cos (s + π * u)) = (2 - u) * (1 - cos (t + π * u)) :=
        congrArg (fun p => p.ofLp 0) h
      have h2 : -((2 - u) * sin (s + π * u)) = -((2 - u) * sin (t + π * u)) :=
        congrArg (fun p => p.ofLp 2) h
      have hu0 : 2 - u ≠ 0 := by linarith
      simpa using Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq
        (sub_right_injective (mul_left_cancel₀ hu0 h0)) (mul_left_cancel₀ hu0 (neg_injective h2))
  · show _ = Canon.HopfPair.horizontalCircle ((2 * π)⁻¹ * t)
    rw [Canon.HopfPair.horizontalCircle, hπ]
    rfl
  · show _ = strand ((2 * π)⁻¹ * -t)
    rw [strand, hπ]
    simp [mul_sub]
  · simp [Knot.hopfLink, Knot.hopfCurve]
  · norm_num [Knot.hopfLink, Knot.hopfCurve]

/-- **The framed Hopf link.**  The framed Hopf link of the proofs on surgery is the official Hopf
link with framings `-1` and `0`, up to isotopy of framed links without orientation. -/
theorem isotopicB_hopf :
    (Knot.IntFramedLink.ofPeriodOne hopf (Equiv.refl (Fin 2))).IsotopicB
      (Published2.FramedLink.hopf (-1) 0) := by
  refine ⟨Equiv.refl _, ![false, true], isotopicB_hopfLink, Fin.forall_fin_two.2
    ⟨framingNumber_hopf.symm, ?_⟩⟩
  exact (hopf.framingNumber_eq_of_hasPushOffLinking (1 : Fin 2) hasPushOffLinking_strand_ey).symm

end Published2.Links.SurgeryExamples

end
