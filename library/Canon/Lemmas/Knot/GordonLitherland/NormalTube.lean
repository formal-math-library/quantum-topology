/-
The closed tubular neighbourhood of a surface with edge.
-/
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Knot.GordonLitherland.EdgeChart
import Canon.Lemmas.Topology.InvolutionCover
import Canon.Lemmas.Topology.SelfLinkingOrder.LocalInjective

/-!
# The closed tubular neighbourhood of a surface

At the points of a compact surface of `ℝ³`, orientable or not, the normal segments of a small length
are disjoint.  They make up a closed tubular neighbourhood of the surface, which is a bundle of
segments over it.  The end points of the segments lie off the surface and cover it twice.

## Main definitions

* `Knot.GordonLitherland.normalVectors`: the normal vectors of a surface.
* `Knot.GordonLitherland.IsTubeRadius`: the normal segments of this half-length are disjoint.
* `Knot.GordonLitherland.tubeEnds`: the ends of the normal segments.

## Main results

* `Knot.GordonLitherland.exists_pos_forall_isTubeRadius`: small numbers are such radii.
* `Knot.GordonLitherland.isCoveringMap_tubeFoot`, `Knot.GordonLitherland.ncard_preimage_tubeFoot`:
  the ends of the segments cover the surface twice.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Knot.GordonLitherland

variable {F C : Set E3} {r : ℝ}

/-- The **normal vectors** of the surface `F`, each with its foot. -/
def normalVectors (F : Set E3) : Set (E3 × E3) :=
  {q | q.1 ∈ F ∧ ∀ w ∈ tangentConeAt ℝ F q.1, inner ℝ q.2 w = 0}

/-- The normal segments of half-length `r` of the surface `F` are disjoint, so that they make up a
**closed tubular neighbourhood**, a bundle of segments over `F`. -/
structure IsTubeRadius (F : Set E3) (r : ℝ) : Prop where
  /-- The segments have positive length. -/
  pos : 0 < r
  /-- A point lies on one segment only. -/
  injOn : InjOn (fun q => q.1 + q.2) {q ∈ normalVectors F | ‖q.2‖ ≤ r}

/-- The **ends** of the normal segments of half-length `r`, given by the normal vectors of this
length. -/
def tubeEnds (F : Set E3) (r : ℝ) : Set (E3 × E3) :=
  {q ∈ normalVectors F | ‖q.2‖ = r}

/-- A normal vector is a multiple of the unit normal of a parametrisation. -/
theorem eq_smul_normal (c : EdgeParam F C) {q : E3 × E3} (hq : q ∈ normalVectors F)
    (hc : q.1 ∈ c.chart.source) :
    q.2 = inner ℝ q.2 (c.normal (c.coord q.1)) • c.normal (c.coord q.1) := by
  obtain ⟨h1, h2, h3⟩ := c.coord_mem_dom hc hq.1
  have h4 := hq.2
  rw [← h3] at h4
  exact c.eq_smul_normal h1 fun ξ => h4 _ ((c.mem_tangentConeAt_iff h1 h2).2 (mem_range_self ξ))

/-- **Tubular neighbourhoods exist**: the normal segments of a small length are disjoint. -/
theorem exists_pos_forall_isTubeRadius (hF : IsCompact F) (hC : IsClosed C)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, IsTubeRadius F r := by
  have hev := (hF.prod hF).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ε q => ∀ v v', (q.1, v) ∈ normalVectors F → (q.2, v') ∈ normalVectors F →
      ‖v‖ ≤ ε → ‖v'‖ ≤ ε → q.1 + v = q.2 + v' → q.1 = q.2 ∧ v = v') ?_
  · obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun r hr => ⟨hr.1, fun q hq q' hq' he => ?_⟩⟩
    obtain ⟨h1, h2⟩ := h (by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2)
      (q.1, q'.1) ⟨hq.1.1, hq'.1.1⟩ q.2 q'.2 hq.1 hq'.1 hq.2 hq'.2 he
    exact Prod.ext h1 h2
  · rintro ⟨p, p'⟩ ⟨hp, hp'⟩
    by_cases hpp : p = p'
    · subst hpp
      obtain ⟨c, hc⟩ := exists_edgeParam hC hint hedge hp
      obtain ⟨h1, h2, h3⟩ := c.coord_mem_dom hc hp
      have hs : ∀ f : ℝ × ℝ → E3, ContDiffOn ℝ ∞ f c.dom →
          HasStrictFDerivAt f (fderiv ℝ f (c.coord p)) (c.coord p) := fun f hf =>
        (hf.contDiffAt (c.isOpen_dom.mem_nhds h1)).hasStrictFDerivAt (by simp)
      obtain ⟨U, hU, hinj⟩ := SelfLinkingOrder.exists_forall_eq_of_add_smul_eq
        (hs _ c.contDiffOn_param) (hs _ c.contDiffOn_normal) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ)
        fun s v hv _ => by
          have h := congrArg (inner ℝ (c.normal (c.coord p))) hv
          rw [inner_add_right, c.inner_normal, zero_add, inner_smul_right,
            real_inner_self_eq_norm_sq, c.norm_normal h1, one_pow, mul_one, inner_zero_right] at h
          refine ⟨h, c.fderiv_param_injective h1 ?_⟩
          rwa [h, zero_smul, add_zero, ← map_zero (fderiv ℝ c.param (c.coord p))] at hv
      obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1 hU
      obtain ⟨ρ, hρ, hρu⟩ := Metric.mem_nhds_iff.1 hu
      have hN : c.chart.source ∩ c.coord ⁻¹' w ∈ 𝓝 p :=
        Filter.inter_mem (c.chart.open_source.mem_nhds hc) ((c.contDiffOn_coord.continuousOn
          |>.continuousAt (c.chart.open_source.mem_nhds hc)) hw)
      filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hρ) (prod_mem_nhds hN hN)]
      rintro ⟨ε, q, q'⟩ ⟨hε, hq, hq'⟩ v v' hv hv' hvε hvε' he
      have key : ∀ q ∈ c.chart.source ∩ c.coord ⁻¹' w, ∀ v, (q, v) ∈ normalVectors F → ‖v‖ ≤ ε →
          (inner ℝ v (c.normal (c.coord q)), c.coord q) ∈ U ∧ c.param (c.coord q) = q :=
        fun q hq v hv hvε => by
          obtain ⟨h4, -, h5⟩ := c.coord_mem_dom hq.1 hv.1
          refine ⟨huw ⟨hρu ?_, hq.2⟩, h5⟩
          have h6 := abs_real_inner_le_norm v (c.normal (c.coord q))
          rw [c.norm_normal h4, mul_one] at h6
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε ⊢
          exact (h6.trans hvε).trans_lt ((le_abs_self ε).trans_lt hε)
      obtain ⟨hU1, h5⟩ := key q hq v hv hvε
      obtain ⟨hU2, h6⟩ := key q' hq' v' hv' hvε'
      have h7 := eq_smul_normal c hv hq.1
      have h8 := eq_smul_normal c hv' hq'.1
      have h9 := hinj _ hU1 _ hU2 (by rw [h5, h6, ← h7, ← h8]; exact he) rfl
      rw [Prod.mk.injEq] at h9
      exact ⟨h5.symm.trans ((congrArg c.param h9.2).trans h6),
        h7.trans ((congrArg₂ (fun s x => s • c.normal x) h9.1 h9.2).trans h8.symm)⟩
    · have hd : 0 < dist p p' := dist_pos.2 hpp
      have hd' : 0 < dist p p' / 4 := by positivity
      filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hd')
        (prod_mem_nhds (Metric.ball_mem_nhds p hd') (Metric.ball_mem_nhds p' hd'))]
      rintro ⟨ε, q, q'⟩ ⟨hε, hq, hq'⟩ v v' - - hv hv' he
      have h1 : dist q q' = ‖v' - v‖ := by
        rw [dist_eq_norm, sub_eq_sub_iff_add_eq_add.2 (he.trans (add_comm _ _))]
      have h2 := norm_sub_le v' v
      have h3 := dist_triangle4 p q q' p'
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hε hq hq'
      have h4 := le_abs_self ε
      rw [dist_comm] at hq
      linarith

/-- The ends of the segments form a compact space. -/
theorem isCompact_tubeEnds (hF : IsCompact F) (hC : IsClosed C)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) :
    IsCompact (tubeEnds F r) := by
  have hsub : tubeEnds F r ⊆ F ×ˢ Metric.sphere 0 r := fun q hq => ⟨hq.1.1, by simpa using hq.2⟩
  refine (hF.prod (isCompact_sphere 0 r)).of_isClosed_subset (isClosed_of_closure_subset
    fun q hq => ?_) hsub
  have hq' := closure_minimal hsub (hF.isClosed.prod Metric.isClosed_sphere) hq
  obtain ⟨c, hc⟩ := exists_edgeParam hC hint hedge hq'.1
  obtain ⟨h1, h2, h3⟩ := c.coord_mem_dom hc hq'.1
  have : (𝓝[tubeEnds F r] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
  have hn : ContinuousAt (fun q : E3 × E3 => c.normal (c.coord q.1)) q :=
    ((c.contDiffOn_normal.continuousOn.continuousAt (c.isOpen_dom.mem_nhds h1)).comp
      (c.contDiffOn_coord.continuousOn.continuousAt (c.chart.open_source.mem_nhds hc))).comp
      continuousAt_fst
  have hg : ContinuousAt (fun q : E3 × E3 =>
      inner ℝ q.2 (c.normal (c.coord q.1)) • c.normal (c.coord q.1)) q :=
    (continuousAt_snd.inner (𝕜 := ℝ) hn).smul hn
  have he : q.2 = inner ℝ q.2 (c.normal (c.coord q.1)) • c.normal (c.coord q.1) := by
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[tubeEnds F r] q)
      (continuousAt_snd.mono_left nhdsWithin_le_nhds) (hg.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuousAt_fst (c.chart.open_source.mem_nhds hc))] with q' h4 h5
    exact eq_smul_normal c h4.1 h5
  refine ⟨⟨hq'.1, fun w hw => ?_⟩, by simpa using hq'.2⟩
  rw [← h3, c.mem_tangentConeAt_iff h1 h2] at hw
  obtain ⟨ξ, rfl⟩ := hw
  rw [he, inner_smul_left, c.inner_normal, mul_zero]

/-- The **projection** of the ends of the segments to the surface. -/
def tubeFoot (F : Set E3) (r : ℝ) : C(tubeEnds F r, F) :=
  ⟨fun q => ⟨q.1.1, q.2.1.1⟩, by fun_prop⟩

/-- The exchange of the two ends of a segment. -/
def tubeFlip (F : Set E3) (r : ℝ) : C(tubeEnds F r, tubeEnds F r) :=
  ⟨fun q => ⟨(q.1.1, -q.1.2), ⟨q.2.1.1, fun w hw => by
    rw [inner_neg_left, q.2.1.2 w hw, neg_zero]⟩, by rw [norm_neg, q.2.2]⟩, by fun_prop⟩

/-- The two ends of a segment differ. -/
theorem tubeFlip_ne (hr : 0 < r) (q : tubeEnds F r) : tubeFlip F r q ≠ q := fun h => by
  have h1 : -q.1.2 = q.1.2 := congrArg (fun q => q.1.2) h
  have h2 : (2 : ℝ) • q.1.2 = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg, h1]
  have h3 := q.2.2
  rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero, norm_zero] at h3
  exact hr.ne h3

variable (hC : IsClosed C) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
  (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)

include hC hint hedge

/-- A segment has two ends. -/
theorem tubeFoot_eq_iff {q q' : tubeEnds F r} :
    tubeFoot F r q = tubeFoot F r q' ↔ q' = q ∨ q' = tubeFlip F r q := by
  constructor
  · intro h
    have h0 : q.1.1 = q'.1.1 := congrArg Subtype.val h
    obtain ⟨c, hc⟩ := exists_edgeParam hC hint hedge q.2.1.1
    obtain ⟨h1, -, -⟩ := c.coord_mem_dom hc q.2.1.1
    have h2 := eq_smul_normal c q.2.1 hc
    have h3 := eq_smul_normal c q'.2.1 (h0 ▸ hc)
    rw [← h0] at h3
    have h4 := q.2.2.trans q'.2.2.symm
    rw [h2, h3, norm_smul, norm_smul, c.norm_normal h1, mul_one, mul_one] at h4
    refine (abs_eq_abs.1 h4.symm).imp (fun h5 => ?_) fun h5 => ?_
    · exact Subtype.ext (Prod.ext h0.symm (h3.trans (h5 ▸ h2.symm)))
    · refine Subtype.ext (Prod.ext h0.symm (h3.trans ?_))
      rw [h5, neg_smul, ← h2]
      rfl
  · rintro (rfl | rfl) <;> rfl

/-- There are segments at every point of the surface. -/
theorem surjective_tubeFoot (hr : 0 < r) : Function.Surjective (tubeFoot F r) := fun x => by
  obtain ⟨c, hc⟩ := exists_edgeParam hC hint hedge x.2
  obtain ⟨h1, h2, h3⟩ := c.coord_mem_dom hc x.2
  refine ⟨⟨(x.1, r • c.normal (c.coord x)), ⟨x.2, fun w hw => ?_⟩, ?_⟩, rfl⟩
  · dsimp only at hw
    rw [← h3, c.mem_tangentConeAt_iff h1 h2] at hw
    obtain ⟨ξ, rfl⟩ := hw
    rw [inner_smul_left, c.inner_normal, mul_zero]
  · rw [norm_smul, c.norm_normal h1, mul_one, Real.norm_of_nonneg hr.le]

/-- **The ends of the segments cover the surface.** -/
theorem isCoveringMap_tubeFoot (hF : IsCompact F) (hr : 0 < r) : IsCoveringMap (tubeFoot F r) :=
  have := isCompact_iff_compactSpace.1 (isCompact_tubeEnds (r := r) hF hC hint hedge)
  isCoveringMap_of_involution (tubeFoot F r).continuous (surjective_tubeFoot hC hint hedge hr)
    (tubeFlip F r).continuous (fun _ => Subtype.ext (Prod.ext rfl (neg_neg _))) (tubeFlip_ne hr)
    fun _ _ => tubeFoot_eq_iff hC hint hedge

/-- The covering has **two sheets**. -/
theorem ncard_preimage_tubeFoot (hr : 0 < r) (x : F) : (tubeFoot F r ⁻¹' {x}).ncard = 2 := by
  obtain ⟨q, rfl⟩ := surjective_tubeFoot hC hint hedge hr x
  rw [← ncard_pair (tubeFlip_ne hr q).symm]
  exact congrArg ncard (ext fun q' => eq_comm.trans (tubeFoot_eq_iff hC hint hedge))

omit hC hint hedge

/-- A segment meets the surface in its foot only. -/
theorem add_smul_notMem (h : IsTubeRadius F r) (q : tubeEnds F r) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    q.1.1 + s • q.1.2 ∈ Fᶜ := fun hq => by
  have h0 : (q.1.1, s • q.1.2) ∈ {q ∈ normalVectors F | ‖q.2‖ ≤ r} :=
    ⟨⟨q.2.1.1, fun w hw => by rw [inner_smul_left, q.2.1.2 w hw, mul_zero]⟩, by
      rw [norm_smul, q.2.2, Real.norm_of_nonneg hs.1.le]
      exact mul_le_of_le_one_left h.pos.le hs.2⟩
  have h1 := h.injOn h0 (x₂ := (q.1.1 + s • q.1.2, 0))
    ⟨⟨hq, fun w _ => inner_zero_left w⟩, by simpa using h.pos.le⟩ (by simp)
  have h2 := congrArg (fun q => ‖q.2‖) h1
  rw [norm_smul, q.2.2, norm_zero, mul_eq_zero, norm_eq_zero] at h2
  exact h2.elim hs.1.ne' h.pos.ne'

/-- The **end points** of the segments, off the surface. -/
def tubeEndPoint (h : IsTubeRadius F r) : C(tubeEnds F r, ↥Fᶜ) :=
  ⟨fun q => ⟨q.1.1 + q.1.2, by simpa using add_smul_notMem h q ⟨one_pos, le_rfl⟩⟩, by fun_prop⟩

/-- The end points move along the segments off the surface. -/
theorem exists_homotopic_tubeEndPoint (h : IsTubeRadius F r) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    ∃ f : C(tubeEnds F r, ↥Fᶜ), (∀ q, (f q : E3) = q.1.1 + s • q.1.2) ∧
      (tubeEndPoint h).Homotopic f := by
  have hm : ∀ u : unitInterval, 1 - (u : ℝ) + u * s ∈ Ioc 0 1 := fun u => by
    simpa using convex_Ioc (0 : ℝ) 1 ⟨one_pos, le_rfl⟩ hs (sub_nonneg.2 u.2.2) u.2.1
      (sub_add_cancel _ _)
  exact ⟨⟨fun q => ⟨q.1.1 + s • q.1.2, add_smul_notMem h q hs⟩, by fun_prop⟩, fun _ => rfl,
    ⟨⟨fun q => ⟨q.2.1.1 + (1 - (q.1 : ℝ) + q.1 * s) • q.2.1.2, add_smul_notMem h q.2 (hm q.1)⟩,
      by fun_prop⟩, fun q => by simp [tubeEndPoint], fun q => by simp⟩⟩

end Knot.GordonLitherland
