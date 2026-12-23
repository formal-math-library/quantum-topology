/-
Crossings of two sets of the plane in the proofs and transversal intersections.
-/
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Links2.Proofs.EmbeddedCurve.Plane
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.RegularCurve
import Canon.Published2.Submanifold.Transversality

/-!
# Crossings of curves in the plane

`Canon.PlaneCurves.CrossesAt A B x` says that near the point `x` of the plane the sets `A` and `B`
are the zero sets of two smooth functions whose differentials at `x` are independent.  At a common
point of the sets this says that both are smooth curves near `x`, in the official sense of
`Published2.EmbeddedCurve.IsCurveAt`, and that they intersect there transversally, in the official
sense of `Published2.Submanifold.IntersectTransversallyAt`.  The condition of the proofs is also
satisfied at all points outside the closures of both sets.

## Main results

* `Published2.Links.PlaneCurves.crossesAt_iff`: the common points of the sets.
* `Published2.Links.PlaneCurves.crossesAt_of_notMem_closure`: the points outside their closures.
-/

open Set Function HigherBord
open scoped ContDiff Topology

namespace Published2.Links.PlaneCurves

open Canon.PlaneCurves

/-- The tangent line of a regular zero set is the kernel of the differential. -/
theorem tangentSpace_eq_ker_fderiv {X U : Set ℂ} {f : ℂ → ℝ} {x : ℂ} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (h0 : fderiv ℝ f x ≠ 0) (hX : X ∩ U = U ∩ f ⁻¹' {0}) (hxX : x ∈ X) :
    tangentSpace X x = LinearMap.ker (fderiv ℝ f x : ℂ →ₗ[ℝ] ℝ) := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 h0
  have hv' : fderiv ℝ f x v ≠ 0 := hv
  refine tangentSpace_eq_ker_of_isLocalDefiningSubmersion ⟨U, hU, hx, hf, hX.trans (inter_comm _ _),
    ContinuousLinearMap.toSpanSingleton ℝ ((fderiv ℝ f x v)⁻¹ • v),
    ContinuousLinearMap.ext_ring ?_⟩ hxX
  change fderiv ℝ f x ((1 : ℝ) • (fderiv ℝ f x v)⁻¹ • v) = 1
  rw [one_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ hv']

/-- **Crossings are transversal intersections of curves**: at a common point of two sets of the
plane the condition of the proofs says that both are embedded smooth curves near the point and
intersect there transversally. -/
theorem crossesAt_iff {A B : Set ℂ} {x : ℂ} (hx : x ∈ A ∩ B) : CrossesAt A B x ↔
    EmbeddedCurve.IsCurveAt A x ∧ EmbeddedCurve.IsCurveAt B x ∧
      Submanifold.IntersectTransversallyAt A B x := by
  have hd : ∀ {q p : ℂ → ℝ} {U : Set ℂ}, IsOpen U → x ∈ U → ContDiffOn ℝ ∞ q U →
      ContDiffOn ℝ ∞ p U → fderiv ℝ (fun z => (q z, p z)) x = (fderiv ℝ q x).prod (fderiv ℝ p x) :=
    fun hU hxU hq hp => ((hq.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).fderiv_prodMk
      ((hp.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
  constructor
  · rintro ⟨q, p, U, hU, hxU, hq, hp, hA, hB, h⟩
    rw [hd hU hxU hq hp] at h
    have hq0 : fderiv ℝ q x ≠ 0 := fun h0 => by
      obtain ⟨v, hv⟩ := h (1, 0)
      simpa [h0] using congrArg Prod.fst hv
    have hp0 : fderiv ℝ p x ≠ 0 := fun h0 => by
      obtain ⟨v, hv⟩ := h (0, 1)
      simpa [h0] using congrArg Prod.snd hv
    have h1 := (Links.EmbeddedCurve.isCurveAt_iff hx.1).1
      ⟨U, q, hU, hxU, hq, hq0, hA.trans (inter_comm _ _)⟩
    have h2 := (Links.EmbeddedCurve.isCurveAt_iff hx.2).1
      ⟨U, p, hU, hxU, hp, hp0, hB.trans (inter_comm _ _)⟩
    refine ⟨h1, h2, hx, ?_, ?_⟩
    · obtain ⟨-, V, hV, hAV⟩ := h1
      obtain ⟨-, W, hW, hBW⟩ := h2
      obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (Filter.inter_mem hV hW)
      have key : ∀ {X V : Set ℂ}, O ⊆ V → IsSubmanifold 1 (X ∩ V) → IsSubmanifold 1 (X ∩ O) :=
        fun {X V} hOV h y hy => by
          obtain ⟨c, F, hc, hF⟩ := h y ⟨hy.1, hOV hy.2⟩
          have := hF.inter_open hOo hy.2
          rw [inter_assoc, inter_eq_right.2 hOV] at this
          exact ⟨c, F, hc, this⟩
      exact ⟨O, hOo.mem_nhds hxO, 1, 1, key (hO.trans inter_subset_left) hAV,
        key (hO.trans inter_subset_right) hBW⟩
    · rw [tangentSpace_eq_ker_fderiv hU hxU hq hq0 hA hx.1,
        tangentSpace_eq_ker_fderiv hU hxU hp hp0 hB hx.2]
      refine eq_top_iff.2 fun v _ => ?_
      obtain ⟨w, hw⟩ := h (0, fderiv ℝ p x v)
      refine Submodule.mem_sup.2 ⟨w, congrArg Prod.fst hw, v - w, ?_, by abel⟩
      have h3 : fderiv ℝ p x w = fderiv ℝ p x v := congrArg Prod.snd hw
      simp [h3]
  · rintro ⟨h1, h2, h⟩
    obtain ⟨U, q, hU, hxU, hq, hq0, hA⟩ := (Links.EmbeddedCurve.isCurveAt_iff hx.1).2 h1
    obtain ⟨V, p, hV, hxV, hp, hp0, hB⟩ := (Links.EmbeddedCurve.isCurveAt_iff hx.2).2 h2
    refine ⟨q, p, U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, hq.mono inter_subset_left,
      hp.mono inter_subset_right, ?_, ?_, ?_⟩
    · rw [← inter_assoc, hA]
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      tauto
    · rw [inter_comm U, ← inter_assoc, hB]
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      tauto
    · have h3 := h.2.2
      rw [tangentSpace_eq_ker_fderiv hU hxU hq hq0 (hA.trans (inter_comm _ _)) hx.1,
        tangentSpace_eq_ker_fderiv hV hxV hp hp0 (hB.trans (inter_comm _ _)) hx.2] at h3
      have h4 : ∀ {f : ℂ →L[ℝ] ℝ}, f ≠ 0 → LinearMap.range (f : ℂ →ₗ[ℝ] ℝ) = ⊤ := fun hf =>
        LinearMap.range_eq_top.2 (LinearMap.surjective fun h =>
          hf (ContinuousLinearMap.coe_injective h))
      have h5 := LinearMap.range_prod_eq h3
      rw [h4 hq0, h4 hp0, Submodule.prod_top] at h5
      rw [hd (hU.inter hV) ⟨hxU, hxV⟩ (hq.mono inter_subset_left) (hp.mono inter_subset_right)]
      exact LinearMap.range_eq_top.1 h5

/-- At a point outside the closures of both sets the condition of the proofs is satisfied, and the
sets do not intersect there. -/
theorem crossesAt_of_notMem_closure {A B : Set ℂ} {x : ℂ} (hA : x ∉ closure A)
    (hB : x ∉ closure B) : CrossesAt A B x ∧ ¬Submanifold.IntersectTransversallyAt A B x := by
  have hre : HasFDerivAt (fun z : ℂ => 1 + (z - x).re) Complex.reCLM x :=
    (Complex.reCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add 1
  have him : HasFDerivAt (fun z : ℂ => 1 + (z - x).im) Complex.imCLM x :=
    (Complex.imCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add 1
  refine ⟨⟨fun z => 1 + (z - x).re, fun z => 1 + (z - x).im,
    (closure A)ᶜ ∩ (closure B)ᶜ ∩ Metric.ball x 1,
    (isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl).inter Metric.isOpen_ball,
    ⟨⟨hA, hB⟩, by simp⟩,
    (contDiff_const.add (Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn,
    (contDiff_const.add (Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn,
    ?_, ?_, fun v => ⟨⟨v.1, v.2⟩, ?_⟩⟩, fun h => hA (subset_closure h.1.1)⟩
  · ext z
    refine ⟨fun hz => absurd (subset_closure hz.1) hz.2.1.1, fun ⟨hz, h0⟩ => ?_⟩
    have h1 := (neg_le_abs _).trans_lt
      ((Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz.2))
    have h2 : 1 + (z - x).re = 0 := h0
    linarith
  · ext z
    refine ⟨fun hz => absurd (subset_closure hz.1) hz.2.1.2, fun ⟨hz, h0⟩ => ?_⟩
    have h1 := (neg_le_abs _).trans_lt
      ((Complex.abs_im_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz.2))
    have h2 : 1 + (z - x).im = 0 := h0
    linarith
  · rw [(hre.prodMk him).fderiv]
    rfl

end Published2.Links.PlaneCurves
