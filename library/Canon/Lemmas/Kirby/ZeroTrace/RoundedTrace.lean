/-
The trace of a tube of a link as a smooth manifold with rounded corners.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.Kirby.ZeroTrace.RoundedGluing
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# The rounded trace of a tube

Take a tube `T` of a link with at least one component, of any framings.  The ball without
neighbourhoods of the attaching regions and one copy of the rounded region of the handle
coordinates for each component, glued by the collar maps, make a manifold `W`.  The maps of the
handles are the rounding map; the map of the ball is the rounding map in collar coordinates near
the tube and the inclusion elsewhere.  Together they identify the trace of `T` with `W`, and off
the tori of the corners they are smooth with bijective differential up to the boundary.

## Main results

* `Kirby.roundedTraceHomeomorph`: the trace of `T` is homeomorphic to `W`, whatever the number
  of components.
* `Kirby.isLocalDiffeomorphWithinAt_roundedBall`,
  `Kirby.isLocalDiffeomorphWithinAt_roundedHandle`: the smoothness of the two maps off the corner.
* `Kirby.exists_orientation_roundedBall`: the orientation extending that of the ball.
-/

open Set Metric Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

open HandleRounding

variable {n : ℕ} [NeZero n] {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube K)

open Classical in
/-- A point of the rounded region, with a default value. -/
def toRegion (q : ℂ × ℂ) : region := if h : q ∈ region then ⟨q, h⟩ else ⟨_, zero_mem_region⟩

open Classical in
/-- A point of the part of the ball, with a default value. -/
def toBallRegion (p : EuclideanSpace ℝ (Fin 4)) : ballRegion T :=
  if h : p ∈ ballRegion T then ⟨p, h⟩ else ⟨0, zero_mem_ballRegion T⟩

/-- On the rounded region the point is the given one. -/
theorem val_toRegion {q : ℂ × ℂ} (h : q ∈ region) : (toRegion q : ℂ × ℂ) = q := by
  rw [toRegion, dif_pos h]

omit [NeZero n] in
/-- On the part of the ball the point is the given one. -/
theorem val_toBallRegion {p : EuclideanSpace ℝ (Fin 4)} (h : p ∈ ballRegion T) :
    (toBallRegion T p : EuclideanSpace ℝ (Fin 4)) = p := by
  rw [toBallRegion, dif_pos h]

/-- The map of the `i`-th handle. -/
def roundedHandle (i : Fin n) (q : ℂ × ℂ) : (roundedGluing T).Space :=
  (roundedGluing T).inl (i, toRegion (roundCorner q))

open Classical in
/-- The map of the ball. -/
def roundedBall (p : EuclideanSpace ℝ (Fin 4)) : (roundedGluing T).Space :=
  if h : ∃ x : Fin n × (ℂ × ℂ), x.2 ∈ shell ∧ collarMap T x.1 x.2 = p then
    roundedHandle T h.choose.1 h.choose.2
  else (roundedGluing T).inr (toBallRegion T p)

/-- On the shell the map of the ball is that of the handle in collar coordinates. -/
theorem roundedBall_collarMap (i : Fin n) {q : ℂ × ℂ} (hq : q ∈ shell) :
    roundedBall T (collarMap T i q) = roundedHandle T i q := by
  have h : ∃ x : Fin n × (ℂ × ℂ), x.2 ∈ shell ∧ collarMap T x.1 x.2 = collarMap T i q :=
    ⟨(i, q), hq, rfl⟩
  rw [roundedBall, dif_pos h]
  obtain ⟨h1, h2⟩ := eq_of_collarMap_eq T h.choose_spec.1 hq h.choose_spec.2
  rw [h1, h2]

/-- Off the box around the attaching region the map of the ball is the inclusion. -/
theorem roundedBall_eq_inr {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ ballRegion T) :
    roundedBall T p = (roundedGluing T).inr (toBallRegion T p) := by
  by_cases h : ∃ x : Fin n × (ℂ × ℂ), x.2 ∈ shell ∧ collarMap T x.1 x.2 = p
  · obtain ⟨⟨i, q⟩, hq, rfl⟩ := h
    obtain ⟨hr, hU⟩ := mem_handleOverlap_of_collarMap_mem T i hq hp
    have hk : roundCorner q = q := by
      refine roundCorner_eq_self ?_
      rcases hU.2 with h | h
      · exact push_eq_zero (Or.inr (Or.inl (by linarith [(show 11 / 10 < ‖q.1‖ from h)])))
      · exact push_eq_zero (Or.inr (Or.inr (Or.inr (by linarith [(show 11 / 10 < ‖q.2‖ from h)]))))
    have he : toRegion q = ⟨q, hr⟩ := Subtype.ext (val_toRegion hr)
    have hU' : (i, (⟨q, hr⟩ : region)) ∈ (handlesOverlap : TopologicalSpace.Opens _) := hU
    rw [roundedBall_collarMap T i hq, roundedHandle, hk, he, ← (roundedGluing T).inr_σ hU']
    refine congrArg (roundedGluing T).inr (Subtype.ext ?_)
    rw [val_toBallRegion T hp]
    exact val_gluingMap T hU'
  · rw [roundedBall, dif_neg h]

omit [NeZero n] in
/-- A point of the closed ball in the image of the shell comes from `1 ≤ ‖a‖`. -/
theorem one_le_of_collarMap_mem (i : Fin n) {q : ℂ × ℂ} (hq : q ∈ shell)
    (hp : collarMap T i q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : 1 ≤ ‖q.1‖ := by
  have := mem_closedBall_zero_iff.1 hp
  rw [norm_collarMap T i (by linarith [hq.2])] at this
  linarith

/-- Shell points with `‖a‖ ≥ 1` round into the region. -/
theorem roundCorner_mem_region_of_mem_shell {q : ℂ × ℂ} (hq : q ∈ shell) (h : 1 ≤ ‖q.1‖) :
    roundCorner q ∈ region :=
  (roundCorner_mem_region_iff q).2 ⟨hq.2, Or.inl h⟩

/-- Points of the bidisc round into the region. -/
theorem roundCorner_mem_region_of_mem_bidisc {q : ℂ × ℂ} (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ ≤ 1) :
    roundCorner q ∈ region :=
  (roundCorner_mem_region_iff q).2 ⟨by linarith, Or.inr hb⟩

/-- Points with `‖a‖ = 1` lie in the shell. -/
theorem mem_shell_of_norm_eq_one {q : ℂ × ℂ} (h : ‖q.1‖ = 1) : q ∈ shell :=
  ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩

/-- The maps of the ball and of the handle agree on the attaching region. -/
theorem roundedBall_attach (i : Fin n) (a : Circle) (b : closedBall (0 : ℂ) 1) :
    roundedBall T (attachingMap T i (a, b) : EuclideanSpace ℝ (Fin 4)) =
      roundedHandle T i ((a : ℂ), (b : ℂ)) := by
  rw [← collarMap_of_norm_eq_one]
  exact roundedBall_collarMap T i (mem_shell_of_norm_eq_one a.norm_coe)

omit [NeZero n] in
/-- A point outside the images of the shells is outside the boxes. -/
theorem notMem_boxes {p : EuclideanSpace ℝ (Fin 4)} (h : p ∉ ⋃ i, collarMap T i '' shell) :
    p ∉ boxes T := fun h' =>
  h (iUnion_mono (fun _ => image_mono attachingBox_subset_shell) h')

/-- The map of the ball is continuous on the closed ball. -/
theorem continuousOn_roundedBall : ContinuousOn (roundedBall T) (closedBall 0 1) := by
  intro p hp
  by_cases h : p ∈ ⋃ i, collarMap T i '' shell
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have hev : ∀ᶠ x in 𝓝[closedBall 0 1] p, x ∈ collarMap T i '' shell ∧ x ∈ closedBall 0 1 :=
      inter_mem (nhdsWithin_le_nhds ((isOpen_image_collarMap T i).mem_nhds hi)) self_mem_nhdsWithin
    have hval : ∀ x ∈ collarMap T i '' shell,
        roundedBall T x = roundedHandle T i (invFunOn (collarMap T i) shell x) := by
      rintro _ ⟨q, hq, rfl⟩
      rw [invFunOn_collarMap T i hq, roundedBall_collarMap T i hq]
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun x => roundedHandle T i
      (invFunOn (collarMap T i) shell x)) ?_ (hev.mono fun x hx => hval x hx.1) (hval p hi)
    refine (roundedGluing T).continuous_inl.continuousAt.comp_continuousWithinAt ?_
    refine continuousWithinAt_const.prodMk ?_
    refine Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 ?_
    refine ((continuous_roundCorner.continuousAt.comp
      (contDiffAt_invFunOn_collarMap T i hi).continuousAt).continuousWithinAt).congr_of_eventuallyEq
        ?_ ?_
    · filter_upwards [hev] with x ⟨⟨q, hq, hqx⟩, hx⟩
      subst hqx
      show (toRegion (roundCorner (invFunOn (collarMap T i) shell (collarMap T i q))) : ℂ × ℂ) = _
      rw [comp_apply, invFunOn_collarMap T i hq,
        val_toRegion (roundCorner_mem_region_of_mem_shell hq (one_le_of_collarMap_mem T i hq hx))]
    · obtain ⟨q, hq, rfl⟩ := hi
      show (toRegion (roundCorner (invFunOn (collarMap T i) shell (collarMap T i q))) : ℂ × ℂ) = _
      rw [comp_apply, invFunOn_collarMap T i hq,
        val_toRegion (roundCorner_mem_region_of_mem_shell hq (one_le_of_collarMap_mem T i hq hp))]
  · have hZ := notMem_boxes T h
    have hev : ∀ᶠ x in 𝓝[closedBall 0 1] p, x ∈ ballRegion T := by
      filter_upwards [nhdsWithin_le_nhds ((isClosed_boxes T).isOpen_compl.mem_nhds hZ),
        self_mem_nhdsWithin] with x hx hx' using ⟨hx', hx⟩
    refine ContinuousWithinAt.congr_of_eventuallyEq
      (f := fun x => (roundedGluing T).inr (toBallRegion T x)) ?_
      (hev.mono fun x hx => roundedBall_eq_inr T hx) (roundedBall_eq_inr T ⟨hp, hZ⟩)
    refine (roundedGluing T).continuous_inr.continuousAt.comp_continuousWithinAt ?_
    refine Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 ?_
    exact continuousWithinAt_id.congr_of_eventuallyEq
      (hev.mono fun x hx => val_toBallRegion T hx) (val_toBallRegion T ⟨hp, hZ⟩)

/-- The maps of the handles are continuous on the bidisc. -/
theorem continuousOn_roundedHandle (i : Fin n) :
    ContinuousOn (roundedHandle T i) (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  refine (roundedGluing T).continuous_inl.comp_continuousOn (continuousOn_const.prodMk ?_)
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  exact continuous_roundCorner.continuousOn.congr fun q hq => val_toRegion
    (roundCorner_mem_region_of_mem_bidisc (mem_closedBall_zero_iff.1 hq.1)
      (mem_closedBall_zero_iff.1 hq.2))

/-- The map of the disjoint union of the ball and the handles. -/
def roundedPreMap (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
    Fin n × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) : (roundedGluing T).Space :=
  Sum.elim (fun p => roundedBall T p.1)
    (fun q => roundedHandle T q.1 ((q.2.1 : ℂ), (q.2.2 : ℂ))) x

/-- The map of the trace onto the glued manifold. -/
def roundedTraceMap : Trace (attachingMap T) → (roundedGluing T).Space :=
  Quot.lift (roundedPreMap T) fun x y hxy => by
    obtain ⟨i, a, b, rfl, rfl⟩ := hxy
    exact roundedBall_attach T i a b

/-- The map of the trace is continuous. -/
theorem continuous_roundedTraceMap : Continuous (roundedTraceMap T) := by
  refine (Trace.isQuotientMap_mk (attachingMap T)).continuous_iff.2 (Continuous.sumElim ?_ ?_)
  · exact (continuousOn_roundedBall T).comp_continuous continuous_subtype_val fun p => p.2
  · exact continuous_prod_of_discrete_left.2 fun i =>
      (continuousOn_roundedHandle T i).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) fun q => ⟨q.1.2, q.2.2⟩

/-- The maps of the handles are jointly injective on the points that round into the region. -/
theorem roundedHandle_inj {i j : Fin n} {q q' : ℂ × ℂ} (h : roundCorner q ∈ region)
    (h' : roundCorner q' ∈ region) (e : roundedHandle T i q = roundedHandle T j q') :
    i = j ∧ q = q' := by
  have h1 := (roundedGluing T).inl_injective e
  have h2 := congrArg (fun x : Fin n × region => (x.2 : ℂ × ℂ)) h1
  simp only [val_toRegion h, val_toRegion h'] at h2
  exact ⟨congrArg Prod.fst h1, injective_roundCorner h2⟩

/-- A value of the map of the ball is a value of a handle map at a point with `1 ≤ ‖a‖`, or a
point of the ball outside the overlap. -/
theorem roundedBall_cases {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall 0 1) :
    (∃ i, ∃ q ∈ shell, 1 ≤ ‖q.1‖ ∧ collarMap T i q = p ∧
        roundedBall T p = roundedHandle T i q) ∨
      ∃ h : p ∈ ballRegion T, (⟨p, h⟩ : ballRegion T) ∉ ballOverlap T ∧
        roundedBall T p = (roundedGluing T).inr ⟨p, h⟩ := by
  by_cases h : p ∈ ⋃ i, collarMap T i '' shell
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    exact Or.inl ⟨i, q, hq, one_le_of_collarMap_mem T i hq hp, rfl, roundedBall_collarMap T i hq⟩
  · have hb : p ∈ ballRegion T := ⟨hp, notMem_boxes T h⟩
    refine Or.inr ⟨hb, h, ?_⟩
    rw [roundedBall_eq_inr T hb]
    exact congrArg _ (Subtype.ext (val_toBallRegion T hb))

/-- Off the overlap the maps of the handles miss the part of the ball. -/
theorem roundedHandle_ne_inr {i : Fin n} {q : ℂ × ℂ} {p : ballRegion T} (hp : p ∉ ballOverlap T) :
    roundedHandle T i q ≠ (roundedGluing T).inr p := fun h => by
  obtain ⟨hU, hσ⟩ := (roundedGluing T).inl_eq_inr_iff.1 h
  exact hp (hσ ▸ gluingMap_mem T hU)

/-- The map of the trace is injective. -/
theorem injective_roundedTraceMap : Injective (roundedTraceMap T) := by
  have key : ∀ (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (j : Fin n)
      (r : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
      roundedBall T p = roundedHandle T j ((r.1 : ℂ), (r.2 : ℂ)) →
      Trace.ball (attachingMap T) p = Trace.handle (attachingMap T) j r := by
    intro p j r he
    have hr1 := mem_closedBall_zero_iff.1 r.1.2
    have hr2 := mem_closedBall_zero_iff.1 r.2.2
    rcases roundedBall_cases T p.2 with ⟨i, q, hq, hq1, hqp, e⟩ | ⟨hb, hV, e⟩
    · obtain ⟨rfl, rfl⟩ := roundedHandle_inj T (roundCorner_mem_region_of_mem_shell hq hq1)
        (roundCorner_mem_region_of_mem_bidisc hr1 hr2) (e.symm.trans he)
      have ha : ‖(r.1 : ℂ)‖ = 1 := le_antisymm hr1 hq1
      refine (Trace.ball_eq_handle_iff_exists (attachingMap T)).2 ⟨ha, ?_⟩
      rw [← hqp]
      exact collarMap_of_norm_eq_one T i ⟨(r.1 : ℂ), mem_sphere_zero_iff_norm.2 ha⟩ r.2
    · exact absurd (he.symm.trans e) (roundedHandle_ne_inr T hV)
  intro x y he
  rcases Trace.exists_ball_or_handle (attachingMap T) x with ⟨p, rfl⟩ | ⟨i, r, rfl⟩ <;>
    rcases Trace.exists_ball_or_handle (attachingMap T) y with ⟨p', rfl⟩ | ⟨j, r', rfl⟩
  · change roundedBall T p = roundedBall T p' at he
    refine congrArg _ (Subtype.ext ?_)
    rcases roundedBall_cases T p.2 with ⟨i, q, hq, hq1, hqp, e⟩ | ⟨hb, hV, e⟩ <;>
      rcases roundedBall_cases T p'.2 with ⟨j, q', hq', hq1', hqp', e'⟩ | ⟨hb', hV', e'⟩
    · obtain ⟨rfl, rfl⟩ := roundedHandle_inj T (roundCorner_mem_region_of_mem_shell hq hq1)
        (roundCorner_mem_region_of_mem_shell hq' hq1') (e.symm.trans (he.trans e'))
      exact hqp.symm.trans hqp'
    · exact absurd (e.symm.trans (he.trans e')) (roundedHandle_ne_inr T hV')
    · exact absurd (e'.symm.trans (he.symm.trans e)) (roundedHandle_ne_inr T hV)
    · exact Subtype.mk.inj ((roundedGluing T).inr_injective (e.symm.trans (he.trans e')))
  · exact key p j r' he
  · exact (key p' i r he.symm).symm
  · obtain ⟨rfl, h⟩ := roundedHandle_inj T
      (roundCorner_mem_region_of_mem_bidisc (mem_closedBall_zero_iff.1 r.1.2)
        (mem_closedBall_zero_iff.1 r.2.2))
      (roundCorner_mem_region_of_mem_bidisc (mem_closedBall_zero_iff.1 r'.1.2)
        (mem_closedBall_zero_iff.1 r'.2.2)) he
    exact congrArg _ (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))

/-- The map of the trace is onto. -/
theorem surjective_roundedTraceMap : Surjective (roundedTraceMap T) := by
  have hinl : ∀ (i : Fin n) (r : region),
      ∃ x, roundedTraceMap T x = (roundedGluing T).inl (i, r) := by
    intro i r
    obtain ⟨q, hq⟩ := surjective_roundCorner (r : ℂ × ℂ)
    have hr : roundCorner q ∈ region := by rw [hq]; exact r.2
    have hh : roundedHandle T i q = (roundedGluing T).inl (i, r) :=
      congrArg (fun z : region => (roundedGluing T).inl (i, z))
        (Subtype.ext ((val_toRegion hr).trans hq))
    obtain ⟨h1, h2⟩ := (roundCorner_mem_region_iff q).1 hr
    by_cases hx : 1 ≤ ‖q.1‖
    · have hs : q ∈ shell := ⟨by linarith, h1⟩
      have hb : collarMap T i q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
        mem_closedBall_zero_iff.2 (by rw [norm_collarMap T i (by linarith)]; linarith)
      exact ⟨Trace.ball (attachingMap T) ⟨_, hb⟩, (roundedBall_collarMap T i hs).trans hh⟩
    · exact ⟨Trace.handle (attachingMap T) i (⟨q.1, mem_closedBall_zero_iff.2 (le_of_not_ge hx)⟩,
        ⟨q.2, mem_closedBall_zero_iff.2 (h2.resolve_left hx)⟩), hh⟩
  intro z
  obtain ⟨⟨i, r⟩ | p, rfl⟩ := (roundedGluing T).surjective_proj z
  · exact hinl i r
  · refine ⟨Trace.ball (attachingMap T) ⟨p, p.2.1⟩, ?_⟩
    show roundedBall T (p : EuclideanSpace ℝ (Fin 4)) = (roundedGluing T).inr p
    rw [roundedBall_eq_inr T p.2]
    exact congrArg _ (Subtype.ext (val_toBallRegion T p.2))

/-- The trace of a tube is homeomorphic to the glued manifold. -/
def roundedTraceHomeomorph : Trace (attachingMap T) ≃ₜ (roundedGluing T).Space :=
  haveI : CompactSpace (Trace (attachingMap T)) := ⟨by
    rw [← (Trace.surjective_mk (attachingMap T)).range_eq]
    exact isCompact_range (Trace.continuous_mk _)⟩
  haveI := t2Space_roundedGluing T
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨injective_roundedTraceMap T, surjective_roundedTraceMap T⟩)
    (continuous_roundedTraceMap T)

/-- A map into the glued manifold that factors near a point of `s` through one of the pieces by a
map which is smooth in the ambient space with bijective differential is a local diffeomorphism
within `s`. -/
theorem isLocalDiffeomorphWithinAt_of_factor {V V' : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] {A : Set V} (h : ∀ x : A, ∃ c : Manifold.DomainChart (𝓡∂ 4) A,
      (x : V) ∈ c.source) (hV : finrank ℝ V' = 4) {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] {ι : A → W}
    (hι : ∀ x, letI := Manifold.DomainChart.chartedSpace h
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ ι x)
    {f : V' → W} {G : V' → A} {F : V' → V} {s : Set V'} {q : V'} (hs : UniqueDiffWithinAt ℝ s q)
    (hf : f =ᶠ[𝓝[s] q] ι ∘ G) (hfq : f q = ι (G q))
    (hG : (fun x => (G x : V)) =ᶠ[𝓝[s] q] F) (hGq : (G q : V) = F q)
    (hF : ContDiffAt ℝ ∞ F q) (hFb : Injective (fderiv ℝ F q)) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) f s q := by
  let _ := Manifold.DomainChart.chartedSpace h
  have : IsManifold (𝓡∂ 4) ∞ A := Manifold.DomainChart.isManifold h
  have hGs : ContMDiffWithinAt 𝓘(ℝ, V') (𝓡∂ 4) ∞ G s q :=
    Manifold.DomainChart.contMDiffWithinAt_of_comp_val h _ _ _ _
      (hF.contMDiffAt.contMDiffWithinAt.congr_of_eventuallyEq hG hGq)
  have hfs : ContMDiffWithinAt 𝓘(ℝ, V') (𝓡∂ 4) ∞ f s q :=
    ((hι (G q)).contMDiffAt.comp_contMDiffWithinAt q hGs).congr_of_eventuallyEq hf hfq
  have hA := (hGs.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hι' := (hι (G q)).contMDiffAt.mdifferentiableAt (by simp) |>.hasMFDerivAt
  refine ⟨hfs, _, (hι'.comp_hasMFDerivWithinAt q hA).congr_of_eventuallyEq hf hfq, ?_⟩
  have hv := ((Manifold.DomainChart.contMDiff_val h (G q)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h1 := (hv.comp_hasMFDerivWithinAt q hA).congr_of_eventuallyEq (f₁ := F) hG.symm hGq.symm
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, V') 𝓘(ℝ, V) F s q (fderiv ℝ F q) :=
    ((hF.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt
  have he := hs.uniqueMDiffWithinAt.eq h2 h1
  let L : V' →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderivWithin 𝓘(ℝ, V') (𝓡∂ 4) G s q
  let J : EuclideanSpace ℝ (Fin 4) →L[ℝ] V :=
    mfderiv (𝓡∂ 4) 𝓘(ℝ, V) (Subtype.val : A → V) (G q)
  have hkey : ∀ v, fderiv ℝ F q v = J (L v) := fun v =>
    congrArg (fun L : V' →L[ℝ] V => L v) he
  have hLi : Injective L := fun v w e => hFb (by rw [hkey, hkey, e])
  have hLb : Bijective L := ⟨hLi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (hV.trans finrank_euclideanSpace_fin.symm)).1 hLi⟩
  exact ((hι (G q)).bijective_mfderiv (by simp)).comp hLb

/-- The inclusion of a copy of the rounded region is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inl_roundedGluing (i : Fin n) (x : region) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun z => (roundedGluing T).inl (i, z)) x :=
  (Manifold.isLocalDiffeomorphAt_copy i x).comp (𝓡∂ 4) (roundedGluing T).Space
    (Manifold.OpenGluing.isLocalDiffeomorphAt_inl (roundedGluing_isSmooth T) (i, x))

/-- The inclusion of the part of the ball is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inr_roundedGluing (x : ballRegion T) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (roundedGluing T).inr x :=
  Manifold.OpenGluing.isLocalDiffeomorphAt_inr (roundedGluing_isSmooth T) x

/-- The map of the handle is a local diffeomorphism off the torus. -/
theorem isLocalDiffeomorphWithinAt_roundedHandle (i : Fin n) {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (hqt : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (roundedHandle T i)
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) q := by
  have hmem : ∀ x ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, roundCorner x ∈ region :=
    fun x hx => roundCorner_mem_region_of_mem_bidisc (mem_closedBall_zero_iff.1 hx.1)
      (mem_closedBall_zero_iff.1 hx.2)
  refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart
    (by rw [finrank_prod, Complex.finrank_real_complex])
    (isLocalDiffeomorphAt_inl_roundedGluing T i) (G := fun x => toRegion (roundCorner x))
    (F := roundCorner)
    ((uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _)) ?_) q hq)
    (Eventually.of_forall fun _ => rfl) rfl ?_ (val_toRegion (hmem q hq))
    (contDiffAt_roundCorner hqt)
    (bijective_fderiv_roundCorner hqt).1
  · rw [interior_prod_eq, interior_closedBall _ one_ne_zero]
    exact (nonempty_ball.2 one_pos).prod (nonempty_ball.2 one_pos)
  · filter_upwards [self_mem_nhdsWithin] with x hx using val_toRegion (hmem x hx)

omit [NeZero n] in
/-- Off the boundary tori of the tube the collar coordinates avoid the torus `‖a‖ = ‖b‖ = 1`. -/
theorem not_torus_of_collarMap (i : Fin n) {q : ℂ × ℂ} {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∉ Subtype.val '' T.boundaryTorus i) (e : collarMap T i q = p) :
    ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1) := by
  rintro ⟨h1, h2⟩
  refine hp ⟨T i (Complex.arg q.1, q.2),
    ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 h2⟩, rfl⟩, ?_⟩
  rw [← e, collarMap, h1, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]

/-- The map of the ball is a local diffeomorphism off the tori. -/
theorem isLocalDiffeomorphWithinAt_roundedBall {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hpt : p ∉ ⋃ i, Subtype.val '' T.boundaryTorus i) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (roundedBall T) (closedBall 0 1) p := by
  have hud : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) p :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) p hp
  by_cases h : p ∈ ⋃ i, collarMap T i '' shell
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    have himg := (isOpen_image_collarMap T i).mem_nhds (mem_image_of_mem (collarMap T i) hq)
    set τ := invFunOn (collarMap T i) shell with hτ
    have hτq : τ (collarMap T i q) = q := invFunOn_collarMap T i hq
    have hqt := not_torus_of_collarMap T i (fun h => hpt (mem_iUnion.2 ⟨i, h⟩)) rfl
    have hτd := contDiffAt_invFunOn_collarMap T i (mem_image_of_mem (collarMap T i) hq)
    have hev : ∀ᶠ x in 𝓝[closedBall 0 1] collarMap T i q,
        x ∈ collarMap T i '' shell ∧ x ∈ closedBall 0 1 :=
      inter_mem (nhdsWithin_le_nhds himg) self_mem_nhdsWithin
    refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart finrank_euclideanSpace_fin
      (isLocalDiffeomorphAt_inl_roundedGluing T i) (G := fun x => toRegion (roundCorner (τ x)))
      (F := roundCorner ∘ τ) hud ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [hev] with x ⟨⟨q', hq', hqx⟩, hx⟩
      subst hqx
      have e' : τ (collarMap T i q') = q' := invFunOn_collarMap T i hq'
      rw [roundedBall_collarMap T i hq']
      show roundedHandle T i q' = (roundedGluing T).inl (i, toRegion (roundCorner (τ _)))
      rw [e']
      rfl
    · rw [roundedBall_collarMap T i hq, hτq]
      rfl
    · filter_upwards [hev] with x ⟨⟨q', hq', hqx⟩, hx⟩
      subst hqx
      have e' : τ (collarMap T i q') = q' := invFunOn_collarMap T i hq'
      simp only [comp_apply, e']
      exact val_toRegion
        (roundCorner_mem_region_of_mem_shell hq' (one_le_of_collarMap_mem T i hq' hx))
    · simp only [comp_apply, hτq]
      exact val_toRegion
        (roundCorner_mem_region_of_mem_shell hq (one_le_of_collarMap_mem T i hq hp))
    · exact ContDiffAt.comp _ (hτq.symm ▸ contDiffAt_roundCorner hqt) hτd
    · have hr := ((contDiffAt_roundCorner hqt).differentiableAt (by simp)).hasFDerivAt
      rw [← hτq] at hr
      rw [(hr.comp _ (hτd.differentiableAt (by simp)).hasFDerivAt).fderiv, hτq]
      have hid : collarMap T i ∘ τ =ᶠ[𝓝 (collarMap T i q)] id := by
        filter_upwards [himg] with y hy using invFunOn_eq hy
      have hf := ((contDiffAt_collarMap T i (ne_zero_of_mem_shell hq)).differentiableAt
        (by simp)).hasFDerivAt
      rw [← hτq] at hf
      have he := ((hf.comp _ (hτd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        hid.symm).unique (hasFDerivAt_id _)
      intro v w hvw
      have h1 := (bijective_fderiv_roundCorner hqt).1 hvw
      rw [← ContinuousLinearMap.id_apply (R₁ := ℝ) v, ← ContinuousLinearMap.id_apply (R₁ := ℝ) w,
        ← he]
      exact congrArg (fderiv ℝ (collarMap T i) (τ (collarMap T i q))) h1
  · have hZ := notMem_boxes T h
    have hev : ∀ᶠ x in 𝓝[closedBall 0 1] p, x ∈ ballRegion T := by
      filter_upwards [nhdsWithin_le_nhds ((isClosed_boxes T).isOpen_compl.mem_nhds hZ),
        self_mem_nhdsWithin] with x hx hx' using ⟨hx', hx⟩
    refine isLocalDiffeomorphWithinAt_of_factor (exists_domainChart_ballRegion T)
      finrank_euclideanSpace_fin (isLocalDiffeomorphAt_inr_roundedGluing T)
      (G := toBallRegion T) (F := id) hud (hev.mono fun x hx => roundedBall_eq_inr T hx)
      (roundedBall_eq_inr T ⟨hp, hZ⟩) (hev.mono fun x hx => val_toBallRegion T hx)
      (val_toBallRegion T ⟨hp, hZ⟩) contDiffAt_id ?_
    rw [fderiv_id]
    exact fun v w e => e

/-- The shell is preconnected. -/
theorem isPreconnected_shell : IsPreconnected shell := by
  have h : shell = (fun t : ℝ × ℝ × ℂ => ((t.1 : ℂ) * Complex.exp (t.2.1 * Complex.I), t.2.2)) ''
      (Ioo (3 / 4 : ℝ) (5 / 4) ×ˢ univ) := by
    ext ⟨a, b⟩
    constructor
    · intro hq
      exact ⟨(‖a‖, Complex.arg a, b), ⟨hq, mem_univ _⟩,
        Prod.ext (Complex.norm_mul_exp_arg_mul_I a) rfl⟩
    · rintro ⟨⟨r, θ, b'⟩, ⟨hr, -⟩, e⟩
      rw [← e]
      have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (le_trans (by norm_num) hr.1.le)]
      show 3 / 4 < ‖(r : ℂ) * _‖ ∧ ‖(r : ℂ) * _‖ < 5 / 4
      rw [hn]
      exact hr
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (Continuous.continuousOn (by fun_prop))

/-- The glued manifold is orientable. -/
theorem exists_orientation_roundedGluing :
    Nonempty (Manifold.Orientation (𝓡∂ 4) (roundedGluing T).Space) := by
  let oN : Manifold.Orientation 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
    Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) (Module.finBasis ℝ (ℂ × ℂ)).orientation
  let oM : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
    Manifold.Orientation.euclidean 4
  have hq₀ : ((1 : ℂ), (0 : ℂ)) ∈ shell := mem_shell_of_norm_eq_one (by simp)
  have hsm : ∀ i, ∀ q ∈ shell, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) 1 (collarMap T i) q :=
    fun i q hq =>
      (contDiffAt_collarMap T i (ne_zero_of_mem_shell hq)).contMDiffAt.of_le (by simp)
  have hbij : ∀ i, ∀ q ∈ shell,
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (collarMap T i) q) := fun i q hq => by
    rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_collarMap T i (ne_zero_of_mem_shell hq) (by linarith [hq.2])
  have hsign : ∀ i, ∃ b : Bool, ∀ q ∈ shell,
      oN.PreservesAt (if b then oM else -oM) (collarMap T i) q := fun i => by
    rcases Manifold.Orientation.preservesAt_or_neg oN oM (hbij i _ hq₀) with h | h
    · exact ⟨true, fun q hq => h.of_isPreconnected isPreconnected_shell (hsm i) (hbij i) hq₀ hq⟩
    · exact ⟨false, fun q hq => h.of_isPreconnected isPreconnected_shell (hsm i) (hbij i) hq₀ hq⟩
  choose b hb using hsign
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (ℂ × ℂ) := by
    rw [finrank_euclideanSpace_fin, finrank_prod, Complex.finrank_real_complex]
  have hR := Manifold.DomainChart.contMDiff_val (I := 𝓡∂ 4) exists_domainChart
  have hB := Manifold.DomainChart.contMDiff_val (exists_domainChart_ballRegion T)
  have hRb := Manifold.DomainChart.bijective_mfderiv_val (I := 𝓡∂ 4) exists_domainChart hE
  have hBb := Manifold.DomainChart.bijective_mfderiv_val (exists_domainChart_ballRegion T) rfl
  have hsnd : ∀ x : Fin n × region,
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (Prod.snd : Fin n × region → region) x :=
    fun x => Manifold.isLocalDiffeomorphAt_snd_copies x
  have hA : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) 1 fun x : Fin n × region => (x.2 : ℂ × ℂ) :=
    (hR.comp Manifold.contMDiff_snd_copies).of_le (by simp)
  have hAb : ∀ x : Fin n × region,
      Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (fun x : Fin n × region => (x.2 : ℂ × ℂ)) x) :=
    fun x => by
      rw [show (fun x : Fin n × region => (x.2 : ℂ × ℂ)) = Subtype.val ∘ Prod.snd from rfl,
        mfderiv_comp x ((hR _).mdifferentiableAt (by simp))
          ((hsnd x).contMDiffAt.mdifferentiableAt (by simp))]
      exact (hRb x.2).comp ((hsnd x).bijective_mfderiv (by simp))
  obtain ⟨oA₀, hoA₀, -⟩ := Manifold.Orientation.existsUnique_preserves oN hA hAb
  obtain ⟨oB, hoB, -⟩ := Manifold.Orientation.existsUnique_preserves oM
    (hB.of_le (by simp)) hBb
  let oA : Manifold.Orientation (𝓡∂ 4) (Fin n × region) :=
    oA₀.signed ⟨fun x => b x.1, (IsLocallyConstant.of_discrete b).comp_continuous continuous_fst⟩
  have hD : (roundedGluing T).IsSmooth (𝓡∂ 4) 1 :=
    ⟨fun x hx => ((roundedGluing_isSmooth T).1 x hx).of_le (by simp),
      fun y hy => ((roundedGluing_isSmooth T).2 y hy).of_le (by simp)⟩
  have hσ : ∀ x ∈ (roundedGluing T).U, oA.PreservesAt oB (roundedGluing T).σ x := fun x hx => by
    have hqs := (mem_shell_of_mem_handleOverlap hx).1
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val) (hoB _) ?_
      ((hB _).mdifferentiableAt (by simp)) ((hD.1 x hx).mdifferentiableAt one_ne_zero)
    have hcomp : oA.PreservesAt oM
        (collarMap T x.1 ∘ fun z : Fin n × region => (z.2 : ℂ × ℂ)) x := by
      have hmd := (hsm x.1 _ hqs).mdifferentiableAt one_ne_zero
      have hmd' := (hA x).mdifferentiableAt one_ne_zero
      cases hbx : b x.1 with
      | true =>
        have h := hb x.1 _ hqs
        rw [hbx, if_pos rfl] at h
        obtain ⟨A, hA', hAo⟩ := h.comp
          (f := fun z : Fin n × region => (z.2 : ℂ × ℂ)) (x := x) (hoA₀ x) hmd hmd'
        refine ⟨A, hA', ?_⟩
        have hx' : oA.toFun x = oA₀.toFun x := if_pos hbx
        rw [hx']
        exact hAo
      | false =>
        have h := hb x.1 _ hqs
        rw [hbx, if_neg Bool.false_ne_true] at h
        have h' := h.neg
        rw [Manifold.Orientation.neg_neg] at h'
        obtain ⟨A, hA', hAo⟩ := h'.comp
          (f := fun z : Fin n × region => (z.2 : ℂ × ℂ)) (x := x) (hoA₀ x).neg hmd hmd'
        refine ⟨A, hA', ?_⟩
        have hx' : oA.toFun x = (-oA₀).toFun x := if_neg (by simp [hbx])
        rw [hx']
        exact hAo
    refine hcomp.congr_of_eventuallyEq ?_
    have hfst : ∀ᶠ z in 𝓝 x, z.1 = x.1 :=
      (continuous_fst.tendsto x).eventually (mem_of_eq_of_mem rfl (mem_nhds_discrete.2 rfl) :
        ({x.1} : Set (Fin n)) ∈ 𝓝 x.1)
    filter_upwards [handlesOverlap.isOpen.mem_nhds hx, hfst] with z hz hz1
    show collarMap T x.1 z.2 = (gluingMap T z : EuclideanSpace ℝ (Fin 4))
    rw [val_gluingMap T hz, hz1]
  obtain ⟨oS, -, -⟩ := Manifold.OpenGluing.exists_orientation hD oA oB hσ
  exact ⟨oS⟩

/-- The glued manifold has an orientation preserved by the map of the ball in the open ball. -/
theorem exists_orientation_roundedBall :
    ∃ o : Manifold.Orientation (𝓡∂ 4) (roundedGluing T).Space,
      ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (Manifold.Orientation.euclidean 4).PreservesAt o (roundedBall T) p := by
  obtain ⟨o₀⟩ := exists_orientation_roundedGluing T
  have hnh : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1, closedBall 0 1 ∈ 𝓝 p := fun p hp =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  have hld : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsLocalDiffeomorphWithinAt (𝓡∂ 4) (roundedBall T) (closedBall 0 1) p := fun p hp => by
    refine isLocalDiffeomorphWithinAt_roundedBall T (ball_subset_closedBall hp) ?_
    intro hu
    obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 hu
    have := mem_ball_zero_iff.1 hp
    rw [← hx, mem_sphere_zero_iff_norm.1 x.2] at this
    exact lt_irrefl _ this
  have hsm : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiffAt (𝓡 4) (𝓡∂ 4) 1 (roundedBall T) p := fun p hp =>
    ((hld p hp).1.contMDiffAt (hnh p hp)).of_le (by simp)
  have hbij : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Bijective (mfderiv (𝓡 4) (𝓡∂ 4) (roundedBall T) p) := fun p hp => by
    obtain ⟨-, A, hA, hb⟩ := hld p hp
    rw [(hA.hasMFDerivAt (hnh p hp)).mfderiv]
    exact hb
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_ball_self one_pos
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4) o₀
    (hbij 0 h0) with h | h <;>
    exact ⟨_, fun p hp => h.of_isPreconnected (convex_ball _ _).isPreconnected hsm hbij h0 hp⟩

end Kirby

end
