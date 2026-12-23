/-
A link of bands with an arc parallel to the boundary whose framed curves have no such arc.
-/
import Canon.Bridge.Proofs.Skein.Marked.OreFactor
import Canon.Lemmas.Links2.Proofs.MarkedSkein.Reduced
import Canon.Lemmas.Links2.Proofs.StatedTangle.MullerBasis

/-!
# Links with an arc parallel to the boundary: the two conditions differ

On the disc with two marked points at the top and at the bottom, an arc from the left to the right
edge is parallel to the boundary.  Stack two copies of it.  For links of bands the lower arc is
still parallel to the boundary: it is pushed into the wall below the ends of the other arc.  For
framed curves it is not: when the heights of the ends grow along the boundary, the ends of the two
arcs alternate on the circle, so each half of the circle between the ends of one arc contains an
end of the other.

## Main results

* `Published2.Links.MarkedSkein.exists_hasBoundaryParallelArc_not`: a link of bands with an arc
  parallel to the boundary to whose class no framed curves with such an arc belong.
-/

noncomputable section

open Set Metric Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSkein

/-! ### Points of the unit circle -/

/-- The side of the line through `a` and `b` on which `c` lies. -/
private def side (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

variable {a b c : EuclideanSpace ℝ (Fin 2)}

/-- Two points on the right, the second one higher, and a point on the left of the circle. -/
private theorem side_pos (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (ha0 : 0 < a 0)
    (hb0 : 0 < b 0) (hc0 : c 0 < 0) (hab : a 1 < b 1) : 0 < side a b c := by
  have ha' := norm_sq_plane a
  have hb' := norm_sq_plane b
  have hc' := norm_sq_plane c
  rw [ha] at ha'
  rw [hb] at hb'
  rw [hc] at hc'
  have hs : ∀ x y : ℝ, 1 ^ 2 = x ^ 2 + y ^ 2 → -1 ≤ y ∧ y ≤ 1 := fun x y h =>
    abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg x]))
  obtain ⟨a1, a2⟩ := hs _ _ ha'
  obtain ⟨b1, b2⟩ := hs _ _ hb'
  obtain ⟨c1, c2⟩ := hs _ _ hc'
  have hK : 0 < (a 0 + b 0) * (a 0 - c 0) + (a 1 + b 1) * (a 1 - c 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 c2) (mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)),
      mul_nonneg (sub_nonneg.2 c1) (mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2)),
      mul_pos ha0 hb0, mul_pos (add_pos ha0 hb0) (neg_pos.2 hc0)]
  refine pos_of_mul_pos_right (a := a 0 + b 0) ?_ (add_pos ha0 hb0).le
  have e : (a 0 + b 0) * side a b c =
      (b 1 - a 1) * ((a 0 + b 0) * (a 0 - c 0) + (a 1 + b 1) * (a 1 - c 1)) := by
    unfold side
    linear_combination (c 1 - a 1) * (ha' - hb')
  rw [e]
  exact mul_pos (sub_pos.2 hab) hK

/-- A point on the right and two points on the left of the circle, the second one lower. -/
private theorem side_pos' (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (ha0 : 0 < a 0)
    (hb0 : b 0 < 0) (hc0 : c 0 < 0) (hbc : c 1 < b 1) : 0 < side a b c := by
  have h := side_pos (a := -b) (b := -c) (c := -a) ((norm_neg b).trans hb) ((norm_neg c).trans hc)
    ((norm_neg a).trans ha) (neg_pos.2 hb0) (neg_pos.2 hc0) (neg_neg_iff_pos.2 ha0) (neg_lt_neg hbc)
  refine h.trans_eq ?_
  simp only [side, PiLp.neg_apply]
  ring

/-- A line meets the unit circle in two points at most. -/
private theorem eq_or_eq_of_side (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a 0 ≠ b 0)
    (h : side a b c = 0) : c = a ∨ c = b := by
  have ha' := norm_sq_plane a
  have hb' := norm_sq_plane b
  have hc' := norm_sq_plane c
  rw [ha] at ha'
  rw [hb] at hb'
  rw [hc] at hc'
  unfold side at h
  have hd : b 0 - a 0 ≠ 0 := sub_ne_zero.2 hab.symm
  have hL : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) (sq_nonneg _)).ne'
  have key : (c 0 - a 0) * (c 0 - b 0) * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) = 0 := by
    linear_combination (b 0 - a 0) ^ 2 * (ha' - hc') - (b 0 - a 0) * (c 1 + a 1) * h -
      (c 0 - a 0) * (b 1 - a 1) * h - (c 0 - a 0) * (b 0 - a 0) * (ha' - hb')
  rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hL) with h0 | h0
  · refine .inl (plane_ext (sub_eq_zero.1 h0) (sub_eq_zero.1 (mul_left_cancel₀ hd ?_)))
    linear_combination h + (b 1 - a 1) * h0
  · refine .inr (plane_ext (sub_eq_zero.1 h0) (sub_eq_zero.1 (mul_left_cancel₀ hd ?_)))
    linear_combination h + (b 1 - a 1) * h0

/-- The lower half of the unit circle is connected. -/
private theorem isPreconnected_lower :
    IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} := by
  refine Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_
  have e : Subtype.val '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} =
      (fun x : ℝ => (x : ℂ) - √(1 - x ^ 2) * Complex.I) '' Icc (-1) 1 := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hi⟩, rfl⟩
      have h := Complex.sq_norm_sub_sq_re (z : ℂ)
      rw [hz, one_pow] at h
      refine ⟨(z : ℂ).re, abs_le.1 ((Complex.abs_re_le_norm _).trans hz.le), ?_⟩
      apply Complex.ext
      · simp
      · simp [h, Real.sqrt_sq_eq_abs, abs_of_nonpos hi]
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 hx)
      have hn : ‖(x : ℂ) - √(1 - x ^ 2) * Complex.I‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp [Real.mul_self_sqrt (sub_nonneg.2 hx')]
        ring
      exact ⟨⟨_, mem_closedBall_zero_iff.2 hn.le⟩, ⟨hn, by simp⟩, rfl⟩
  rw [e]
  exact isPreconnected_Icc.image _ (by fun_prop)

/-! ### Two stacked arcs -/

/-- The tangle has two arcs, both lead from one edge of the disc to the other, and one of them ends
below the other on both edges. -/
private def IsStacked (T : Tangle bigon.punctured) : Prop :=
  ∃ (i j : Fin T.numArcs) (b c : Bool), i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧
    ¬SameBoundaryEdge (T.endPoint (i, b)).proj.1 (T.endPoint (i, !b)).proj.1 ∧
    T.IsAbove (i, b) (j, c) ∧ T.IsAbove (i, !b) (j, !c)

private theorem isStacked_iff_of_isotopicVia {T T' : Tangle bigon.punctured}
    {e : Fin T.numArcs ≃ Fin T'.numArcs} {r : Fin T.numArcs → Bool} (h : T.IsotopicVia T' e r) :
    IsStacked T ↔ IsStacked T' := by
  have h₁ : ∀ i b, SameBoundaryEdge (T.endPoint (i, b)).proj.1
      (T'.endPoint (e i, r i ^^ b)).proj.1 := fun i b => h.endEquiv_spec.1 (i, b)
  have h₂ : ∀ i b j c, T.IsAbove (i, b) (j, c) ↔
      T'.IsAbove (e i, r i ^^ b) (e j, r j ^^ c) := fun i b j c => h.endEquiv_spec.2 (i, b) (j, c)
  have hn : ∀ i b, (r i ^^ !b) = !(r i ^^ b) := fun i b => Bool.xor_not ..
  have hr : ∀ i b, (r i ^^ (r i ^^ b)) = b := fun i b => by cases r i <;> simp
  constructor
  · rintro ⟨i, j, b, c, hij, hall, hne, hb, hb'⟩
    refine ⟨e i, e j, r i ^^ b, r j ^^ c, e.injective.ne hij,
      fun k => (hall (e.symm k)).imp e.symm_apply_eq.1 e.symm_apply_eq.1, fun hs => hne ?_,
      (h₂ i b j c).1 hb, ?_⟩
    · rw [← hn] at hs
      exact (h₁ i b).trans (hs.trans (h₁ i !b).symm)
    · rw [← hn, ← hn]
      exact (h₂ i (!b) j !c).1 hb'
  · rintro ⟨i, j, b, c, hij, hall, hne, hb, hb'⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    refine ⟨i, j, r i ^^ b, r j ^^ c, fun h => hij (congrArg e h),
      fun k => (hall (e k)).imp (fun h => e.injective h) fun h => e.injective h,
      fun hs => hne ?_, (h₂ ..).2 ?_, (h₂ ..).2 ?_⟩
    · have h₃ := (h₁ i (r i ^^ b)).symm.trans (hs.trans (h₁ i !(r i ^^ b)))
      rwa [hn, hr] at h₃
    · rwa [hr, hr]
    · rwa [hn, hn, hr, hr]

/-- Isotopic tangles have two stacked arcs or not at the same time. -/
private theorem isStacked_iff {T T' : Tangle bigon.punctured} (h : T.IsIsotopic T') :
    IsStacked T ↔ IsStacked T' := by
  induction h with
  | rel _ _ h =>
    obtain ⟨e, r, h⟩ := h
    exact isStacked_iff_of_isotopicVia h
  | refl _ => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The place of an end on the unit circle. -/
private def place (T : Tangle bigon.punctured) (p : T.End) : EuclideanSpace ℝ (Fin 2) :=
  SmoothDisc.val (T.endPoint p).proj.1.1

private theorem norm_place (T : Tangle bigon.punctured) (p : T.End) : ‖place T p‖ = 1 :=
  SmoothDisc.mem_boundary_iff.1 ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
    (T.isTangleBand.end_boundary p.1 p.2))

/-- In positive order the higher of two ends is further up on the right and further down on the
left. -/
private theorem place_lt {T : Tangle bigon.punctured} (ho : T.IsPositivelyOrdered) {p q : T.End}
    (hne : (T.endPoint p).proj.1 ≠ (T.endPoint q).proj.1) (h : T.IsAbove p q) :
    (0 < place T p 0 ∧ 0 < place T q 0 ∧ place T p 1 < place T q 1) ∨
      (place T p 0 < 0 ∧ place T q 0 < 0 ∧ place T q 1 < place T p 1) :=
  DiscTangle.precedes_sides (P := bigon.marked) DiscTangle.bigon_poles.1
    DiscTangle.bigon_poles.2 ((boundaryPrecedes_or h.1 hne).resolve_right fun hq =>
      lt_asymm h.2 (ho q p hq))

/-- **Stacked arcs are not parallel to the boundary in positive order.** The lower half of the
boundary of the disc under an arc leads along the circle from one end of the arc to the other, and
passes an end of the other arc. -/
private theorem IsStacked.not_isParallel {T : Tangle bigon.punctured} (hT : IsStacked T)
    (ho : T.IsPositivelyOrdered) {k : Fin T.numArcs} {f : closedBall (0 : ℂ) 1 → bigon.carrier}
    (hf : Topology.IsEmbedding f)
    (hup : (fun t => ((T.arc k t).proj.1 : bigon.carrier)) '' Icc 0 1 =
      f '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im})
    (hlow : f '' {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆ bigon.boundary)
    (hfree : ∀ x ∈ T.image, (x.1 : bigon.carrier) ∈ range f →
      x ∈ (fun t => (T.arc k t).proj) '' Icc 0 1) : False := by
  -- the ends of the arc are the points of the disc between the two halves of its boundary
  have hend : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).im = 0 →
      ∃ b, ((T.endPoint (k, b)).proj.1 : bigon.carrier) = f z := fun z hz hi => by
    obtain ⟨t, ht, e⟩ := hup.ge ⟨z, ⟨hz, hi.ge⟩, rfl⟩
    have hbd : (𝓡∂ 2).IsBoundaryPoint (T.arc k t).proj.1 :=
      (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
        ((congrArg (· ∈ bigon.boundary) e).mpr (hlow ⟨z, ⟨hz, hi.le⟩, rfl⟩))
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact ⟨false, e⟩
    · exact ⟨true, e⟩
    · exact absurd hbd ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
        (T.isTangleBand.arc_interior k t h))
  have hk : ∀ b, ∃ z : closedBall (0 : ℂ) 1, (‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0) ∧
      f z = (T.endPoint (k, b)).proj.1 := fun b => by
    obtain ⟨b₁, h₁⟩ := hend ⟨1, by simp⟩ (by simp) (by simp)
    obtain ⟨b₂, h₂⟩ := hend ⟨-1, by simp⟩ (by simp) (by simp)
    have hb : b₁ ≠ b₂ := by
      rintro rfl
      have := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).re)
        (hf.injective (h₁.symm.trans h₂))
      norm_num at this
    rcases (show b = b₁ ∨ b = b₂ by cases b <;> cases b₁ <;> cases b₂ <;> simp_all) with rfl | rfl
    exacts [⟨_, ⟨by simp, by simp⟩, h₁.symm⟩, ⟨_, ⟨by simp, by simp⟩, h₂.symm⟩]
  have hoff : ∀ l b, l ≠ k → ((T.endPoint (l, b)).proj.1 : bigon.carrier) ∉ range f :=
    fun l b hl hr => by
      obtain ⟨t, ht, e⟩ := hfree _
        ⟨_, .inr (mem_iUnion.2 ⟨l, Canon.Skein.endTime b, Bigon.endTime_mem b, rfl⟩), rfl⟩ hr
      exact hl (T.isTangleBand.injective k l t ht _ (Bigon.endTime_mem b) e).1.symm
  -- the line through the ends of another arc does not separate the ends of the arc
  have hside : ∀ l b c, l ≠ k → place T (l, b) 0 ≠ place T (l, !b) 0 →
      ¬(side (place T (l, b)) (place T (l, !b)) (place T (k, c)) < 0 ∧
        0 < side (place T (l, b)) (place T (l, !b)) (place T (k, !c))) := by
    rintro l b c hl hlb ⟨h₁, h₂⟩
    obtain ⟨z, hz, ez⟩ := hk c
    obtain ⟨w, hw, ew⟩ := hk !c
    have hc : Continuous fun z => SmoothDisc.val (f z) :=
      SmoothDisc.continuous_val.comp hf.continuous
    have hcont : Continuous fun z =>
        side (place T (l, b)) (place T (l, !b)) (SmoothDisc.val (f z)) := by
      unfold side
      fun_prop
    obtain ⟨x, hx, hx0⟩ := isPreconnected_lower.intermediate_value hz hw hcont.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [ez]; exact h₁.le, by rw [ew]; exact h₂.le⟩)
    rcases eq_or_eq_of_side (norm_place T _) (norm_place T _)
      (SmoothDisc.mem_boundary_iff.1 (hlow ⟨x, hx, rfl⟩)) hlb hx0 with h | h
    exacts [hoff l b hl ⟨x, SmoothDisc.val_injective h⟩,
      hoff l (!b) hl ⟨x, SmoothDisc.val_injective h⟩]
  obtain ⟨i, j, b, c, hij, hall, hne, hb, hb'⟩ := hT
  have hdis : ∀ b c, (T.endPoint (i, b)).proj.1 ≠ (T.endPoint (j, c)).proj.1 := fun b c e => by
    rcases hall k with rfl | rfl
    · obtain ⟨z, -, ez⟩ := hk b
      exact hoff j c hij.symm ⟨z, ez.trans (congrArg Subtype.val e)⟩
    · obtain ⟨z, -, ez⟩ := hk c
      exact hoff i b hij ⟨z, ez.trans (congrArg Subtype.val e.symm)⟩
  have core : ∀ b c, 0 < place T (i, b) 0 → 0 < place T (j, c) 0 →
      place T (i, b) 1 < place T (j, c) 1 → place T (i, !b) 0 < 0 → place T (j, !c) 0 < 0 →
      place T (j, !c) 1 < place T (i, !b) 1 → False := fun b c h₁ h₂ h₃ h₄ h₅ h₆ => by
    have hn := norm_place T
    have e₁ := side_pos (hn _) (hn _) (hn _) h₁ h₂ h₄ h₃
    have e₂ := side_pos (hn _) (hn _) (hn _) h₁ h₂ h₅ h₃
    have e₃ := side_pos' (hn _) (hn _) (hn _) h₁ h₄ h₅ h₆
    have e₄ := side_pos' (hn _) (hn _) (hn _) h₂ h₄ h₅ h₆
    unfold side at e₁ e₂ e₃ e₄
    rcases hall k with rfl | rfl
    · refine hside j c (!b) hij.symm (h₅.trans h₂).ne' ⟨?_, ?_⟩
      · unfold side; linarith
      · rw [Bool.not_not]; unfold side; linarith
    · refine hside i b c hij (h₄.trans h₁).ne' ⟨?_, ?_⟩
      · unfold side; linarith
      · unfold side; linarith
  have hs : ¬0 < place T (i, b) 0 * place T (i, !b) 0 := fun h => hne
    ((Bigon.sameBoundaryEdge_iff_val (T.isTangleBand.end_boundary i b)
      (T.isTangleBand.end_boundary i !b)).2 h)
  rcases place_lt ho (hdis b c) hb with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
    rcases place_lt ho (hdis (!b) !c) hb' with ⟨h₄, h₅, h₆⟩ | ⟨h₄, h₅, h₆⟩
  · exact hs (mul_pos h₁ h₄)
  · exact core b c h₁ h₂ h₃ h₄ h₅ h₆
  · exact core (!b) (!c) h₄ h₅ h₆ (by rwa [Bool.not_not]) (by rwa [Bool.not_not])
      (by rwa [Bool.not_not, Bool.not_not])
  · exact hs (mul_pos_of_neg_of_neg h₁ h₄)

/-- An arc from edge to edge and a second copy below it are stacked. -/
private theorem isStacked_stack {α : StatedTangle bigon.punctured} (i : Fin α.numArcs)
    (hi : ∀ k, k = i)
    (hne : ¬SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint (i, true)).proj.1) :
    IsStacked (α.stack α).toTangle := by
  have hl : ∀ b, (α.stack α).endPoint (Fin.castAdd _ i, b) =
      heightMap (1 / 2) (1 / 2) (α.endPoint (i, b)) := fun b => by
    simp only [Tangle.endPoint, Fin.append_left]
  have hr : ∀ b, (α.stack α).endPoint (Fin.natAdd _ i, b) =
      heightMap (1 / 2) 0 (α.endPoint (i, b)) := fun b => by
    simp only [Tangle.endPoint, Fin.append_right]
  have habove : ∀ b, (α.stack α).IsAbove (Fin.natAdd _ i, b) (Fin.castAdd _ i, b) := fun b => by
    unfold Tangle.IsAbove
    rw [hl, hr]
    have h := α.isTangleBand.arc_height i _ (Bigon.endTime_mem b)
    refine ⟨α.sameBoundaryEdge_endPoint (i, b), ?_⟩
    show 1 / 2 * (α.endPoint (i, b)).height + 0 < 1 / 2 * (α.endPoint (i, b)).height + 1 / 2
    linarith
  refine ⟨Fin.natAdd _ i, Fin.castAdd _ i, false, false, ?_, fun k => ?_, ?_, habove _, habove _⟩
  · exact fun h => i.pos.ne' (by simpa [Fin.ext_iff] using h)
  · induction k using Fin.addCases with
    | left k => exact .inr (by rw [hi k])
    | right k => exact .inl (by rw [hi k])
  · rw [hr, hr]
    exact hne

/-! ### The example -/

/-- The two points of the circle half way between the marked points are dual to these. -/
private theorem isDual_bigon :
    IsDual bigon {SmoothDisc.point 1 0, SmoothDisc.point (-1) 0} := by
  have hX : ∀ z : SmoothDisc, z ∈ bigon.boundary \ bigon.marked ↔ ‖z.val‖ = 1 ∧ z.val 0 ≠ 0 :=
    fun z => ⟨fun h => ⟨SmoothDisc.mem_boundary_iff.1 h.1, fun h0 =>
      h.2 (Bigon.mem_marked_iff_val_zero.2 ⟨SmoothDisc.mem_boundary_iff.1 h.1, h0⟩)⟩, fun h =>
      ⟨SmoothDisc.mem_boundary_iff.2 h.1, fun h' => h.2 (Bigon.mem_marked_iff_val_zero.1 h').2⟩⟩
  have hconn : ∀ x ∈ bigon.boundary \ bigon.marked, ∀ y ∈ bigon.boundary \ bigon.marked,
      y ∈ connectedComponentIn (bigon.boundary \ bigon.marked) x ↔
        0 < SmoothDisc.val x 0 * SmoothDisc.val y 0 := by
    intro x hx y hy
    have hb : ∀ (z : bigon.carrier) (hz : z ∈ bigon.boundary \ bigon.marked),
        (𝓡∂ 2).IsBoundaryPoint (⟨z, hz.2⟩ : bigon.punctured) := fun z hz =>
      (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 hz.1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hn
      have hc : Continuous fun z : SmoothDisc => x.val 0 * z.val 0 :=
        continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp SmoothDisc.continuous_val)
      obtain ⟨w, hw, hw0⟩ := isPreconnected_connectedComponentIn.intermediate_value h
        (mem_connectedComponentIn hx) hc.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hn, mul_self_nonneg _⟩)
      exact (mul_eq_zero.1 hw0).elim ((hX x).1 hx).2
        ((hX w).1 (connectedComponentIn_subset _ _ hw)).2
    · have hval : (Subtype.val : bigon.punctured → bigon.carrier) ''
          (𝓡∂ 2).boundary bigon.punctured ⊆ bigon.boundary \ bigon.marked := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hz, z.2⟩
      exact (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨⟨x, hx.2⟩, mem_connectedComponentIn (hb x hx), rfl⟩
        ((image_mono (connectedComponentIn_subset _ _)).trans hval)
        ⟨⟨y, hy.2⟩, (Bigon.sameBoundaryEdge_iff_val (hb x hx) (hb y hy)).2 h, rfl⟩
  have h₁ : SmoothDisc.point 1 0 ∈ bigon.boundary \ bigon.marked := (hX _).2 (by
    rw [SmoothDisc.norm_eq_one_iff]; simp)
  have h₂ : SmoothDisc.point (-1) 0 ∈ bigon.boundary \ bigon.marked := (hX _).2 (by
    rw [SmoothDisc.norm_eq_one_iff]; simp)
  refine ⟨fun z hz => SmoothDisc.mem_boundary_iff.2 (Bigon.mem_marked_iff_val_zero.1 hz).1,
    (finite_singleton _).insert _, insert_subset h₁ (singleton_subset_iff.2 h₂), fun b hb =>
    Bigon.exists_marked_mem_connectedComponentIn b ?_, fun x hx _ => ?_⟩
  · rcases hb with rfl | rfl
    exacts [h₁.1, h₂.1]
  · rcases ((hX x).1 hx).2.lt_or_gt with h | h
    · refine ⟨SmoothDisc.point (-1) 0, ⟨.inr rfl, (hconn x hx _ h₂).2 (by simpa using h)⟩, ?_⟩
      rintro y ⟨rfl | rfl, hy⟩
      · have := (hconn x hx _ h₁).1 hy
        simp at this
        exact absurd h this.not_gt
      · rfl
    · refine ⟨SmoothDisc.point 1 0, ⟨.inl rfl, (hconn x hx _ h₁).2 (by simpa using h)⟩, ?_⟩
      rintro y ⟨rfl | rfl, hy⟩
      · rfl
      · have := (hconn x hx _ h₂).1 hy
        simp at this
        exact absurd h this.not_gt

/-- **The condition on framed curves is stronger.** On the disc with two marked points there is a
link of bands with an arc parallel to the boundary such that no framed curves in the corresponding
class have an arc parallel to the boundary in the sense of the proofs. -/
theorem exists_hasBoundaryParallelArc_not : ∃ (S : Canon.MarkedSurface) (B : Set S.carrier)
    (hB : IsDual S B) (L : MarkedLink (𝓡∂ 2) B),
    Published2.MarkedSkein.HasBoundaryParallelArc L ∧
      ∀ (α : Canon.Skein.StatedTangle S.punctured) (h : S.IsLink α),
        classEquiv hB (MarkedLinkClass.mk L) =
            .op ⟨TangleClass.mk α, Submonoid.subset_closure ⟨α, h, rfl⟩⟩ →
          ¬S.HasBoundaryParallelArc α := by
  let α : Canon.Skein.StatedTangle bigon.punctured :=
    Bigon.orientedTangle (fun _ : Fin 1 => 1) fun _ => 1
  have hbd : ∀ p, ((α.endPoint p).proj.1 : bigon.carrier) ∈ bigon.boundary := fun p =>
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary p.1 p.2)
  have hα : bigon.IsLink α := ⟨fun p => by rcases p with ⟨i, _ | _⟩ <;> rfl, fun p =>
    Bigon.exists_marked_mem_connectedComponentIn _ (hbd p)⟩
  have hs := DiscTangle.isSimple_horizontalArcs Fin.revPerm (fun _ : Fin 1 => 1) fun _ => 1
  have hp : bigon.HasBoundaryParallelArc α :=
    MarkedSurface.FlatMulticurve.hasBoundaryParallelArc_of_disc SmoothDisc.toClosedBall
      isDual_bigon.boundaryMarked ⟨α, hα, hs.1, hs.2.1,
        DiscTangle.isPositivelyOrdered_orientedTangle _ _⟩ one_ne_zero
  obtain ⟨L, hL, hc⟩ := exists_hasBoundaryParallelArc isDual_bigon hα hp
  refine ⟨bigon, _, isDual_bigon, L.stack L, MarkedLink.HasBoundaryParallelArc.stack_left hL L,
    fun β hβ he hpar => ?_⟩
  rw [← MarkedLinkClass.mk_mul_mk, map_mul, hc] at he
  have hiso : (α.stack α).IsIsotopic β := Quotient.exact (congrArg (fun q => q.unop.1) he)
  obtain ⟨T, k, f, hT, ho, hf, hup, hlow, -, -, -, hfree⟩ := hpar
  exact ((isStacked_iff (hiso.toTangle.trans _ _ _ hT)).1 (isStacked_stack (0 : Fin 1)
    (fun k => Subsingleton.elim (α := Fin 1) _ _) (Bigon.not_sameBoundaryEdge_horizontalArcs _ _ _
      _))).not_isParallel ho hf hup hlow hfree

end Published2.Links.MarkedSkein
