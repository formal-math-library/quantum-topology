/-
The corners of the crossings of a drawn diagram, seen from the segments after them.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FloerLinks.SameLink.CrossParam
import Canon.Lemmas.FloerLinks.SameLink.Reposition
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Thin triangles at the corners of crossings

When the crossings are apart, each corner of a crossing starts or ends exactly one further
segment, a plain one, and this segment leaves the quadrilateral of the crossing.  So the small
triangles between the two segments at a corner are empty, and a linear form is positive towards
the outside of the quadrilateral and along the plain segment.

## Main definitions

* `FloerLinks.SameLink.CrossingEnd`: the corners of the crossings, named by their segments.
* `FloerLinks.SameLink.IsThin`: a size at which all these triangles are empty.

## Main results

* `FloerLinks.SameLink.exists_isThin`: there is one.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram}

/-- A crossing, one of its two segments and one end of that: `true` is the head. -/
abbrev CrossingEnd (D : DrawnDiagram) : Type :=
  (Fin D.numCrossings ⊕ Fin D.numCrossings) × Bool

namespace CrossingEnd

variable (h : CrossingEnd D)

/-- The segment of the crossing. -/
def edge : Fin D.numEdges := Sum.elim D.overEdge D.underEdge h.1

/-- The crossing. -/
def crossing : Fin D.numCrossings := Sum.elim id id h.1

/-- The corner. -/
def corner : ℝ × ℝ := bif h.2 then D.head h.edge else D.tail h.edge

/-- The other segment at the corner. -/
def next : Fin D.numEdges := bif h.2 then D.succEdge h.edge else D.succEdge.symm h.edge

/-- The segment of the crossing as a vector into the corner. -/
def inward : ℝ × ℝ :=
  bif h.2 then D.head h.edge - D.tail h.edge else D.tail h.edge - D.head h.edge

/-- The other segment as a vector out of the corner. -/
def outward : ℝ × ℝ :=
  bif h.2 then D.head h.next - D.tail h.next else D.tail h.next - D.head h.next

/-- The segment is in a crossing. -/
theorem not_isPlain_edge : ¬D.IsPlain h.edge := by
  obtain ⟨c | c, b⟩ := h
  · exact fun hp => (hp c).1 rfl
  · exact fun hp => (hp c).2 rfl

/-- The other segment is plain. -/
theorem isPlain_next (hA : CrossingsApart D) : D.IsPlain h.next := by
  obtain ⟨x, b⟩ := h
  have hn := not_isPlain_edge (D := D) (x, b)
  cases b
  · refine (hA (D.succEdge.symm (edge (x, false))) (edge (x, false)) ?_).resolve_right hn
    exact (congrArg D.tail (D.succEdge.apply_symm_apply _)).symm.trans (D.tail_succEdge _)
  · exact (hA (edge (x, true)) _ (D.tail_succEdge _)).resolve_left hn

/-- The segment of the crossing with the given end is determined by it. -/
theorem eq_of_edge_eq {h' : CrossingEnd D} (he : h.edge = h'.edge) (hb : h.2 = h'.2) : h = h' :=
  Prod.ext (D.crossing_injective he) hb

/-- A segment of a crossing belongs to this crossing alone. -/
theorem eq_crossing {c : Fin D.numCrossings} (hc : h.edge = D.overEdge c ∨
    h.edge = D.underEdge c) : c = h.crossing := by
  rcases hc with hc | hc
  · exact congrArg (Sum.elim id id) (D.crossing_injective (a₁ := .inl c) (a₂ := h.1) hc.symm)
  · exact congrArg (Sum.elim id id) (D.crossing_injective (a₁ := .inr c) (a₂ := h.1) hc.symm)

/-- The other segment starts or ends at the corner. -/
theorem next_spec : bif h.2 then D.tail h.next = h.corner else D.head h.next = h.corner := by
  obtain ⟨x, _ | _⟩ := h
  · exact (D.tail_succEdge _).symm.trans (congrArg D.tail (D.succEdge.apply_symm_apply _))
  · exact D.tail_succEdge _

/-- The corner is an end of the segment of the crossing. -/
theorem corner_mem_edge : h.corner = D.tail h.edge ∨ h.corner = D.head h.edge := by
  obtain ⟨x, _ | _⟩ := h
  exacts [Or.inl rfl, Or.inr rfl]

/-- The corner is a corner of the crossing. -/
theorem corner_mem_corners : h.corner ∈ corners D h.crossing := by
  obtain ⟨c | c, _ | _⟩ := h <;> simp [corner, edge, crossing, corners]

/-- At the corner there are these two segments only. -/
theorem eq_edge_or_next {f : Fin D.numEdges} (hf : h.corner = D.tail f ∨ h.corner = D.head f) :
    f = h.edge ∨ f = h.next := by
  have inj : Function.Injective D.tail := (isPosition_tail D).injective
  obtain ⟨x, _ | _⟩ := h
  · rcases hf with hf | hf
    · exact Or.inl (inj hf).symm
    · exact Or.inr (D.head_injective (hf.symm.trans (next_spec (x, false)).symm))
  · rcases hf with hf | hf
    · exact Or.inr (inj (hf.symm.trans (next_spec (x, true)).symm))
    · exact Or.inl (D.head_injective hf).symm

/-- Different ends give different corners. -/
theorem corner_injective (hA : CrossingsApart D) :
    Function.Injective (corner : CrossingEnd D → ℝ × ℝ) := by
  intro h h' he
  rcases h.eq_edge_or_next (f := h'.edge) (by rw [he]; exact h'.corner_mem_edge) with h₁ | h₁
  · refine h.eq_of_edge_eq h₁.symm ?_
    obtain ⟨x, b⟩ := h
    obtain ⟨x', b'⟩ := h'
    simp only [corner] at he
    rw [h₁] at he
    cases b <;> cases b' <;> simp only [Bool.cond_true, Bool.cond_false] at he ⊢
    exacts [absurd he (D.tail_ne_head _), absurd he.symm (D.tail_ne_head _)]
  · exact absurd (h₁ ▸ h.isPlain_next hA) h'.not_isPlain_edge

/-- The corner is off the other segments. -/
theorem corner_notMem_segment (hA : CrossingsApart D) {f : Fin D.numEdges} (he : f ≠ h.edge)
    (hn : f ≠ h.next) : h.corner ∉ segment ℝ (D.tail f) (D.head f) := by
  intro hm
  have hg : h.corner ∈ segment ℝ (D.tail h.next) (D.head h.next) := by
    obtain ⟨x, _ | _⟩ := h
    · exact (next_spec (x, false)) ▸ right_mem_segment ℝ _ _
    · exact (next_spec (x, true)) ▸ left_mem_segment ℝ _ _
  obtain ⟨-, h₂⟩ := D.meet h.next f hn.symm
    (fun c => ⟨fun e => (h.isPlain_next hA c).1 e.1, fun e => (h.isPlain_next hA c).2 e.2⟩)
    ⟨hg, hm⟩
  rcases h.eq_edge_or_next h₂ with h₃ | h₃
  exacts [he h₃, hn h₃]

/-- The corner is off the quadrilaterals of the other crossings. -/
theorem corner_notMem_hull (hA : CrossingsApart D) {c : Fin D.numCrossings}
    (hc : c ≠ h.crossing) : h.corner ∉ convexHull ℝ (corners D c) := by
  intro hm
  have hne : h.edge ≠ D.overEdge c ∧ h.edge ≠ D.underEdge c :=
    ⟨fun e => hc (h.eq_crossing (.inl e)), fun e => hc (h.eq_crossing (.inr e))⟩
  have hs : h.corner ∈ segment ℝ (D.tail h.edge) (D.head h.edge) := by
    rcases h.corner_mem_edge with e | e <;> rw [e]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  obtain ⟨h₁, -⟩ := D.quad_edge c h.edge hne.1 hne.2 ⟨hm, hs⟩
  have key : ∀ f, (f = D.overEdge c ∨ f = D.underEdge c) →
      (h.corner = D.tail f ∨ h.corner = D.head f) → False := by
    intro f hf hm'
    rcases h.eq_edge_or_next hm' with rfl | rfl
    · exact hf.elim hne.1 hne.2
    · exact hf.elim (fun e => (h.isPlain_next hA c).1 e.symm)
        fun e => (h.isPlain_next hA c).2 e.symm
  rcases h₁ with h₁ | h₁ | h₁ | h₁
  exacts [key _ (.inl rfl) (.inl h₁), key _ (.inl rfl) (.inr h₁), key _ (.inr rfl) (.inl h₁),
    key _ (.inr rfl) (.inr h₁)]

/-- An end of a segment is not in the hull of the other three corners of a crossing. -/
theorem end_notMem_hull {e f : Fin D.numEdges} {s s' : ℝ}
    (hd : det2 (D.head e - D.tail e) (D.head f - D.tail f) ≠ 0)
    (hX : point D e s = point D f s') (hs : s ∈ Ioo (0 : ℝ) 1) (b : Bool) :
    (bif b then D.head e else D.tail e) ∉ convexHull ℝ
      (({D.tail e, D.head e, D.tail f, D.head f} : Set (ℝ × ℝ)) \
        {bif b then D.head e else D.tail e}) := by
  intro hm
  cases b <;> simp only [Bool.cond_true, Bool.cond_false] at hm
  · have hm' : point D e 0 ∈ convexHull ℝ
        ({point D e s, point D e 1, point D f 0, point D f 1} : Set (ℝ × ℝ)) := by
      rw [point_zero e]
      refine convexHull_mono (fun z hz => ?_) hm
      obtain ⟨hz, hne⟩ := hz
      simp only [mem_insert_iff, mem_singleton_iff, point_zero, point_one] at hz hne ⊢
      tauto
    linarith [(mem_branch_of_mem_hull hd hX (left_mem_Icc.2 hs.2.le) hm').1, hs.1]
  · have hm' : point D e 1 ∈ convexHull ℝ
        ({point D e 0, point D e s, point D f 0, point D f 1} : Set (ℝ × ℝ)) := by
      rw [point_one e]
      refine convexHull_mono (fun z hz => ?_) hm
      obtain ⟨hz, hne⟩ := hz
      simp only [mem_insert_iff, mem_singleton_iff, point_zero, point_one] at hz hne ⊢
      tauto
    linarith [(mem_branch_of_mem_hull hd hX (right_mem_Icc.2 hs.1.le) hm').2, hs.2]

/-- The corner is not in the hull of the other corners of its crossing. -/
theorem corner_notMem_others :
    h.corner ∉ convexHull ℝ (corners D h.crossing \ {h.corner}) := by
  obtain ⟨c | c, b⟩ := h
  · exact end_notMem_hull (D.crosses c).1 (point_overParam c) (overParam_mem c) b
  · intro hm
    refine end_notMem_hull (f := D.overEdge c) (s := underParam D c) ?_ (point_overParam c).symm
      (underParam_mem c) b (convexHull_mono (sdiff_subset_sdiff_left ?_) hm)
    · have hd := (D.crosses c).1
      simp only [det2] at hd ⊢
      exact fun h' => hd (by linarith)
    · intro z hz
      simp only [corners, crossing, Sum.elim_inr, id_eq, mem_insert_iff, mem_singleton_iff] at hz ⊢
      tauto

/-- The other end of the segment of the crossing. -/
theorem corner_sub_inward_mem :
    h.corner - h.inward ∈ corners D h.crossing \ {h.corner} := by
  obtain ⟨c | c, _ | _⟩ := h <;>
    simp [corner, inward, edge, crossing, corners, D.tail_ne_head,
      Ne.symm (D.tail_ne_head _)]

/-- The other segment runs from the corner along its vector. -/
theorem point_next (μ : ℝ) :
    point D h.next (bif h.2 then μ else 1 - μ) = h.corner + μ • h.outward := by
  have hn := h.next_spec
  rw [point_eq]
  obtain ⟨x, _ | _⟩ := h <;> simp only [outward, Bool.cond_true, Bool.cond_false] at hn ⊢
  · rw [← hn]
    module
  · rw [← hn]

/-- The segment of the crossing runs into the corner along its vector. -/
theorem point_edge (a : ℝ) :
    point D h.edge (bif h.2 then 1 - a else a) = h.corner - a • h.inward := by
  obtain ⟨x, _ | _⟩ := h <;>
    (simp only [inward, corner, Bool.cond_true, Bool.cond_false]; rw [point_eq]; module)

/-- The vector of the other segment is not zero. -/
theorem outward_ne_zero : h.outward ≠ 0 := by
  obtain ⟨x, _ | _⟩ := h
  exacts [sub_ne_zero.2 (D.tail_ne_head _), sub_ne_zero.2 (D.tail_ne_head _).symm]

/-- Outside the quadrilateral at the corner, and along the other segment, a linear form is
positive. -/
theorem exists_functional (hA : CrossingsApart D) : ∃ ℓ : StrongDual ℝ (ℝ × ℝ),
    0 < ℓ h.outward ∧ ∀ z ∈ corners D h.crossing, z ≠ h.corner → 0 < ℓ (h.corner - z) := by
  set R := corners D h.crossing \ {h.corner} with hR
  have hRne : R.Nonempty := ⟨_, h.corner_sub_inward_mem⟩
  have hfin : R.Finite := by
    refine Set.Finite.sdiff ?_
    simp [corners]
  set K := convexHull ℝ (insert h.outward ((fun z => h.corner - z) '' R)) with hK
  have h0 : (0 : ℝ × ℝ) ∉ K := by
    rw [hK, convexHull_insert (hRne.image _)]
    intro hm
    obtain ⟨w, rfl, y, hy, d, m, hd, hm, hdm, he⟩ := mem_convexJoin.1 hm
    have himg : convexHull ℝ ((fun z => h.corner - z) '' R) =
        (fun z => h.corner - z) '' convexHull ℝ R :=
      ((AffineMap.const ℝ (ℝ × ℝ) h.corner - AffineMap.id ℝ (ℝ × ℝ)).image_convexHull R).symm
    rw [himg] at hy
    obtain ⟨P, hP, rfl⟩ := hy
    rcases hm.eq_or_lt with rfl | hm'
    · rw [add_zero] at hdm
      simp [hdm, h.outward_ne_zero] at he
    rcases hd.eq_or_lt with rfl | hd'
    · rw [zero_add] at hdm
      simp [hdm, sub_eq_zero] at he
      rw [← he] at hP
      exact h.corner_notMem_others hP
    have hμ : d / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hz : h.corner + (d / 2) • h.outward ∈ convexHull ℝ (corners D h.crossing) := by
      refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ h.corner_mem_corners)
        (convexHull_mono sdiff_subset hP) ⟨1 - m / 2, m / 2, by linarith, by linarith, by ring, ?_⟩
      linear_combination (norm := module) (-1 / 2 : ℝ) • he
    have hb : (bif h.2 then d / 2 else 1 - d / 2) ∈ Ioo (0 : ℝ) 1 := by
      cases h.2 <;> exact ⟨by simp; linarith [hμ.1, hμ.2], by simp; linarith [hμ.1, hμ.2]⟩
    rw [← h.point_next] at hz
    obtain ⟨-, h₂⟩ := D.quad_edge h.crossing h.next
      (fun e => (h.isPlain_next hA h.crossing).1 e.symm)
      (fun e => (h.isPlain_next hA h.crossing).2 e.symm)
      ⟨hz, mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self hb, rfl⟩⟩
    rcases h₂ with h₂ | h₂
    · exact hb.1.ne' (point_injective _ (h₂.trans (point_zero _).symm))
    · exact hb.2.ne (point_injective _ (h₂.trans (point_one _).symm))
  have hclosed : IsClosed K := ((hfin.image _).insert _).isClosed_convexHull ℝ
  obtain ⟨ℓ, u, hu₀, hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed h0
  have hpos : ∀ v ∈ insert h.outward ((fun z => h.corner - z) '' R), 0 < ℓ v := fun v hv => by
    linarith [hu v (subset_convexHull ℝ _ hv), (map_zero ℓ).symm.le.trans hu₀.le]
  exact ⟨ℓ, hpos _ (mem_insert _ _), fun z hz hne => hpos _ (.inr ⟨z, ⟨hz, hne⟩, rfl⟩)⟩

/-- The parallelogram of size `κ` at the corner. -/
def box (κ : ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => h.corner - p.1 • h.inward + p.2 • h.outward) '' Icc 0 κ ×ˢ Icc 0 κ

/-- Small parallelograms lie in any neighbourhood of the corner. -/
theorem eventually_box_subset {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 h.corner) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), h.box κ ⊆ U := by
  have hcont : Continuous fun p : ℝ × ℝ => h.corner - p.1 • h.inward + p.2 • h.outward := by
    fun_prop
  have hp := hcont.continuousAt.preimage_mem_nhds (x := (0 : ℝ × ℝ)) (t := U) (by simpa using hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hp
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε)] with κ hκ
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  refine hball ?_
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha.1, abs_of_nonneg hb.1]
  exact ⟨ha.2.trans_lt hκ, hb.2.trans_lt hκ⟩

/-- The parameter of the crossing on the segment. -/
def param : ℝ := Sum.elim (overParam D) (underParam D) h.1

/-- The parameter lies inside. -/
theorem param_mem : h.param ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨c | c, b⟩ := h
  exacts [overParam_mem c, underParam_mem c]

end CrossingEnd

/-- A size at which the parallelograms at the corners meet nothing but their two segments and
their quadrilateral, the latter on one side of a line. -/
structure IsThin (D : DrawnDiagram) (κ : ℝ) : Prop where
  /-- The size is positive. -/
  pos : 0 < κ
  /-- Two of it fit into a segment. -/
  lt_half : κ < 1 / 2
  /-- The crossings are further from the ends. -/
  param : ∀ h : CrossingEnd D, κ < h.param ∧ h.param < 1 - κ
  /-- Other segments are avoided. -/
  edge_disjoint : ∀ (h : CrossingEnd D) (f : Fin D.numEdges), f ≠ h.edge → f ≠ h.next →
    Disjoint (h.box κ) (segment ℝ (D.tail f) (D.head f))
  /-- The parallelograms are disjoint. -/
  box_disjoint : ∀ h h' : CrossingEnd D, h ≠ h' → Disjoint (h.box κ) (h'.box κ)
  /-- Other quadrilaterals are avoided. -/
  quad_disjoint : ∀ (h : CrossingEnd D) (c : Fin D.numCrossings), c ≠ h.crossing →
    Disjoint (h.box κ) (convexHull ℝ (corners D c))
  /-- A linear form separates at the corner. -/
  separates : ∀ h : CrossingEnd D, ∃ ℓ : StrongDual ℝ (ℝ × ℝ), 0 < ℓ h.inward ∧ 0 < ℓ h.outward ∧
    ∀ h' : CrossingEnd D, h'.crossing = h.crossing → h' ≠ h → ∀ a ∈ Icc 0 κ,
      ℓ (h'.corner - a • h'.inward) < ℓ (h.corner - a • h.inward)

/-- **Thin triangles.**  A diagram with crossings apart has a size for thin parallelograms. -/
theorem exists_isThin (hA : CrossingsApart D) : ∃ κ, IsThin D κ := by
  choose ℓ hw hℓ using fun h : CrossingEnd D => h.exists_functional hA
  have hu : ∀ h : CrossingEnd D, 0 < ℓ h h.inward := fun h => by
    have := hℓ h _ h.corner_sub_inward_mem.1 h.corner_sub_inward_mem.2
    simpa using this
  have hsmall : ∀ x : ℝ, 0 < x → ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ < x := fun x hx =>
    nhdsWithin_le_nhds (Iio_mem_nhds hx)
  have he : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ (h : CrossingEnd D) (f : Fin D.numEdges), f ≠ h.edge →
      f ≠ h.next → Disjoint (h.box κ) (segment ℝ (D.tail f) (D.head f)) := by
    refine eventually_all.2 fun h => eventually_all.2 fun f => ?_
    simp only [eventually_imp_distrib_left]
    intro h₁ h₂
    have hclosed : IsClosed (segment ℝ (D.tail f) (D.head f)) :=
      convexHull_pair (𝕜 := ℝ) (D.tail f) (D.head f) ▸
        Set.Finite.isClosed_convexHull ℝ ((finite_singleton _).insert _)
    exact (h.eventually_box_subset (hclosed.isOpen_compl.mem_nhds
      (h.corner_notMem_segment hA h₁ h₂))).mono fun _ hs => disjoint_left.2 fun _ hz => hs hz
  have hb : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ h h' : CrossingEnd D, h ≠ h' →
      Disjoint (h.box κ) (h'.box κ) := by
    refine eventually_all.2 fun h => eventually_all.2 fun h' => ?_
    simp only [eventually_imp_distrib_left]
    intro hne
    obtain ⟨U, V, hU, hV, hd⟩ := t2_separation_nhds
      ((CrossingEnd.corner_injective hA).ne hne)
    filter_upwards [h.eventually_box_subset hU, h'.eventually_box_subset hV] with κ a b
    exact hd.mono a b
  have hq : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ (h : CrossingEnd D) (c : Fin D.numCrossings),
      c ≠ h.crossing → Disjoint (h.box κ) (convexHull ℝ (corners D c)) := by
    refine eventually_all.2 fun h => eventually_all.2 fun c => ?_
    simp only [eventually_imp_distrib_left]
    intro hc
    have hclosed : IsClosed (convexHull ℝ (corners D c)) :=
      Set.Finite.isClosed_convexHull ℝ (by simp [corners])
    exact (h.eventually_box_subset (hclosed.isOpen_compl.mem_nhds
      (h.corner_notMem_hull hA hc))).mono fun _ hs => disjoint_left.2 fun _ hz => hs hz
  have hl : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ h h' : CrossingEnd D, h'.crossing = h.crossing → h' ≠ h →
      ∀ a ∈ Icc 0 κ, ℓ h (h'.corner - a • h'.inward) < ℓ h (h.corner - a • h.inward) := by
    refine eventually_all.2 fun h => eventually_all.2 fun h' => ?_
    simp only [eventually_imp_distrib_left]
    intro hc hne
    have ho : IsOpen {a : ℝ | ℓ h (h'.corner - a • h'.inward) < ℓ h (h.corner - a • h.inward)} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have h0 := hℓ h h'.corner (hc ▸ h'.corner_mem_corners)
      fun e => hne (CrossingEnd.corner_injective hA e)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho 0 (by simpa [map_sub] using h0)
    filter_upwards [hsmall ε hε] with κ hκ a ha
    refine hball ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact ha.2.trans_lt hκ
  have hp : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ h : CrossingEnd D, κ < h.param ∧ h.param < 1 - κ :=
    eventually_all.2 fun h => ((hsmall _ h.param_mem.1).and
      (hsmall (1 - h.param) (by linarith [h.param_mem.2]))).mono fun κ hκ =>
        ⟨hκ.1, by linarith [hκ.2]⟩
  obtain ⟨κ, hκ⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ∈ Ioi 0)
    ((hsmall (1 / 2) (by norm_num)).and (hp.and (he.and (hb.and (hq.and hl)))))).exists
  exact ⟨κ, hκ.1, hκ.2.1, hκ.2.2.1, hκ.2.2.2.1, hκ.2.2.2.2.1, hκ.2.2.2.2.2.1,
    fun h => ⟨ℓ h, hu h, hw h, hκ.2.2.2.2.2.2 h⟩⟩

end FloerLinks.SameLink
