/-
Smooth curves of the plane near a point, in the proofs and in the library.
-/
import Canon.Lemmas.Jordan.PlaneCurve
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Published2.EmbeddedCurve
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Smooth curves of the plane near a point

`PlaneCurve.IsCurveAt X p` asks that near the point `p` of the plane the set `X` be the zero set of
a smooth function whose differential at `p` is not zero.  If `p` lies on `X`, this is
`Published2.EmbeddedCurve.IsCurveAt`.  The first condition also holds at all points that have a
neighbourhood without points of `X`, and the second one does not.
-/

open Filter Set
open scoped ContDiff Topology

namespace Published2.Links.EmbeddedCurve

/-- **Smooth curves of the plane near a point.**  Near `p` the set `X` is a regular zero set, in the
sense of `PlaneCurve.IsCurveAt`, if and only if it is an embedded smooth curve near `p`, in the
sense of `Published2.EmbeddedCurve.IsCurveAt`, or has no points near `p` at all. -/
theorem isCurveAt_iff_or {X : Set ℂ} {p : ℂ} :
    PlaneCurve.IsCurveAt X p ↔ Published2.EmbeddedCurve.IsCurveAt X p ∨ p ∉ closure X := by
  constructor
  · rintro ⟨U, f, hU, hpU, hf, hfp, hX⟩
    have hUp : U ∈ 𝓝 p := hU.mem_nhds hpU
    have hX' : ∀ x ∈ U, (x ∈ X ↔ f x = 0) := fun x hx => by
      simpa [hx] using Set.ext_iff.1 hX x
    by_cases hp : p ∈ X
    · obtain ⟨g, hg, hgf⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt (p := p)
        (eventually_of_mem hUp fun x hx => hf.contDiffAt (hU.mem_nhds hx))
      have hgp : fderiv ℝ g p ≠ 0 := hgf.fderiv_eq.trans_ne hfp
      obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 ((eventually_mem_set.2 hUp).and
        (hgf.and ((hg.continuous_fderiv (by simp)).continuousAt.eventually_ne hgp)))
      refine Or.inl ⟨hp, V, hVo.mem_nhds hpV, fun x hx => ⟨1, fun y _ => g y,
        Complex.finrank_real_complex.symm, contDiff_pi.2 fun _ => hg, fun w => ?_, V, hVo, hx.2,
        ?_⟩⟩
      · obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hV x hx.2).2.2
        have hd : HasFDerivAt (fun (y : ℂ) (_ : Fin 1) => g y)
            (ContinuousLinearMap.pi fun _ => fderiv ℝ g x) x :=
          hasFDerivAt_pi.2 fun _ => (hg.differentiable (by simp) x).hasFDerivAt
        rw [hd.fderiv]
        refine ⟨(w 0 / fderiv ℝ g x v) • v, funext fun i => ?_⟩
        rw [ContinuousLinearMap.pi_apply, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv,
          Subsingleton.elim i 0]
      · ext y
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, funext_iff, Pi.zero_apply,
          forall_const]
        refine and_congr_left fun hy => ?_
        obtain ⟨hyU, hyf, -⟩ := hV y hy
        rw [hyf, hX' y hyU]
        tauto
    · refine Or.inr fun hcl => ?_
      have hfp0 : f p ≠ 0 := fun h => hp ((hX' p hpU).2 h)
      obtain ⟨x, ⟨hxU, hx⟩, hxX⟩ := mem_closure_iff_nhds.1 hcl _
        (inter_mem hUp ((hf.continuousOn.continuousAt hUp).eventually_ne hfp0))
      exact hx ((hX' x hxU).1 hxX)
  · rintro (⟨hp, U, hU, h⟩ | hp)
    · obtain ⟨c, F, hc, hF, hs, V, hVo, hpV, hV⟩ := h p ⟨hp, mem_of_mem_nhds hU⟩
      obtain rfl : c = 1 := by
        rw [Complex.finrank_real_complex] at hc
        omega
      obtain ⟨W, hWU, hW, hpW⟩ := mem_nhds_iff.1 hU
      refine ⟨W ∩ V, fun x => F x 0, hW.inter hVo, ⟨hpW, hpV⟩,
        ((contDiff_apply ℝ ℝ 0).comp hF).contDiffOn, fun h0 => ?_, ?_⟩
      · obtain ⟨v, hv⟩ := hs fun _ => 1
        have h1 : fderiv ℝ (fun x => F x 0) p v = fderiv ℝ F p v 0 := by
          rw [fderiv_apply (hF.differentiable (by simp) p)]
          rfl
        rw [h0, hv] at h1
        exact zero_ne_one h1
      · ext x
        have h1 := Set.ext_iff.1 hV x
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, funext_iff, Pi.zero_apply,
          Fin.forall_fin_one] at h1
        exact ⟨fun ⟨hx, hxW, hxV⟩ => ⟨(h1.1 ⟨⟨hx, hWU hxW⟩, hxV⟩).1, hxW, hxV⟩,
          fun ⟨hx, hxW, hxV⟩ => ⟨(h1.2 ⟨hx, hxV⟩).1.1, hxW, hxV⟩⟩
    · refine ⟨(closure X)ᶜ ∩ Metric.ball p 1, fun z => 1 + (z - p).re,
        isClosed_closure.isOpen_compl.inter Metric.isOpen_ball, ⟨hp, by simp⟩, ?_, ?_, ?_⟩
      · exact (contDiff_const.add (Complex.reCLM.contDiff.comp
          (contDiff_id.sub contDiff_const))).contDiffOn
      · have hd : HasFDerivAt (fun z : ℂ => 1 + (z - p).re) Complex.reCLM p :=
          (Complex.reCLM.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)).const_add 1
        rw [hd.fderiv]
        exact fun h => one_ne_zero (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h)
      · ext x
        refine ⟨fun hx => absurd (subset_closure hx.1) hx.2.1, fun ⟨h0, _, hxp⟩ => ?_⟩
        have h1 := (Complex.abs_re_le_norm (x - p)).trans_lt (mem_ball_iff_norm.1 hxp)
        have h2 : 1 + (x - p).re = 0 := h0
        rw [show (x - p).re = -1 by linarith] at h1
        norm_num at h1

/-- At the points of the set itself the two notions of a smooth curve of the plane agree. -/
theorem isCurveAt_iff {X : Set ℂ} {p : ℂ} (hp : p ∈ X) :
    PlaneCurve.IsCurveAt X p ↔ Published2.EmbeddedCurve.IsCurveAt X p := by
  rw [isCurveAt_iff_or, or_iff_left (not_not.2 (subset_closure hp))]

end Published2.Links.EmbeddedCurve
