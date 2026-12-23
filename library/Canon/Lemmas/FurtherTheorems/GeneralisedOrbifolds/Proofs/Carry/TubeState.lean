/-
Figures that are straight in the tubes of a frame of a graph.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.RegionPart
import Canon.Homfly.GraphBasis.Proofs.Spanning.TubeEnds
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.PartRow

/-!
# Figures straight in the tubes

A figure in the neighbourhood of a frame that agrees in the middle of every tube with the graph,
for colours of the ribbons or without them, has straight balls in the columns round the coupons.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.GraphFrame.isStraightBall`.
-/

open CategoryTheory DGGPR.Spanning MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis
open scoped ContDiff

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {O : Set (ℝ × ℝ × ℝ)}

/-- A middle is in its closed middle. -/
theorem tubeCore_subset_window (r : Fin D.graph.ribbons) :
    tubeCore D r ⊆ overSquare (tubeWindow (freeSide D r)) :=
  fun _ h => ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, Or.inr h.2⟩

/-- The points of the ribbons are in the neighbourhood. -/
theorem GraphFrame.mem_V (F : GraphFrame D O)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Fin D.graph.ribbons}
    (hz : z ∈ ribbonPoints D) : z.1 ∈ F.V := by
  obtain ⟨hc, r, s, hs, x, -, y, -, k, rfl⟩ := hz
  exact F.support_subset ⟨D.strand_mem_support r hs, hc⟩

/-- A leg does not turn in its straight end. -/
theorem CouponColumns.deriv_leg_eq_zero (K : CouponColumns D O) (c : Fin D.graph.coupons)
    {top : Bool} (i : Fin (D.graph.legs c top).length) {z : ℝ} (hz : z ∈ endHeights K.δ top) :
    deriv (K.legFst c top i) z = 0 ∧ deriv (K.legSnd c top i) z = 0 := by
  have huniq : UniqueDiffWithinAt ℝ (endHeights K.δ top) z := by
    have h1 := K.δ_pos
    cases top
    · exact uniqueDiffOn_Icc (by linarith) z hz
    · exact uniqueDiffOn_Icc (by linarith) z hz
  have key : ∀ {f : ℝ → ℝ} {a : ℝ}, ContDiff ℝ ∞ f → (∀ w ∈ endHeights K.δ top, f w = a) →
      deriv f z = 0 := fun {f a} hf h => huniq.eq_deriv _
    ((hf.differentiable (by simp)) z).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const z _ a).congr h (h z hz))
  exact ⟨key (K.leg_smooth c top i).1 fun w hw => (K.leg_straight c top i w hw).1,
    key (K.leg_smooth c top i).2.1 fun w hw => (K.leg_straight c top i w hw).2.1⟩

/-- **The free base at the end of a tube** that goes on to a face: the heights in the tube tend to
that of the face. -/
theorem GraphFrame.exists_face (F : GraphFrame D O) {r : Fin D.graph.ribbons} {up : Bool}
    (hr : freeSide D r = some up) : ∃ e top, ∃ a ∈ (if top then B else A).pts,
      D.graph.IsFree (r, e) ∧ D.strand r (level e) = (a.1.1, a.1.2, level top) ∧
        ∀ η > 0, ∃ z₀ ∈ tubeMid (freeSide D r),
          ∀ p ∈ overSquare (tubeHeights (freeSide D r) ∩ beyond up z₀),
            |(F.tube r p).2.2 - level top| < η := by
  obtain ⟨e, he, hup⟩ : ∃ e, D.graph.IsFree (r, e) ∧ (e = D.graph.dir r ↔ up = true) := by
    unfold freeSide at hr
    split_ifs at hr with h h' <;> obtain rfl := Option.some_injective _ hr
    exacts [⟨_, h, by simp⟩, ⟨_, h', by simp⟩]
  obtain ⟨top, a, ha, -, -, h, -⟩ := D.free_end (r, e) he
  refine ⟨e, top, a, ha, he, h, fun η hη => ?_⟩
  obtain ⟨z₀, hz₀, hlim⟩ := F.face_limit r e he η hη
  rw [h] at hlim
  refine ⟨z₀, hz₀, fun p hp => hlim p ⟨hp.1, hp.2.1⟩ ?_⟩
  have := hp.2.2
  cases up <;> simpa [beyond, hup] using this

variable {C' : Type u'} [Category.{v'} C']

omit [Category.{v'} C'] in
/-- In its tube a ribbon with a colour is a straight strand. -/
theorem GraphFrame.mem_colouredPoints_iff (F : GraphFrame D O)
    {col : Fin D.graph.ribbons → Option C'} {r : Fin D.graph.ribbons} {H : Set ℝ}
    (hH : H ⊆ tubeHeights (freeSide D r))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C'} (hz : z.1 ∈ F.tube r '' overSquare H) :
    z ∈ colouredPoints D col ↔ ∃ c ∈ col r, ∃ t ∈ H, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k,
      z = push (F.tube r) ((1 / 2, 1 / 2, t), (0, 0, a), (b, 0, k), c) := by
  constructor
  · rintro ⟨r', h, hX⟩
    obtain ⟨_, ⟨t, ht, a, ha, b, hb, k, rfl⟩, e⟩ := (F.tube_shape r).subset
      ⟨h, image_mono (overSquare_mono hH) hz⟩
    obtain ⟨p, hp, hpz⟩ := hz
    simp only [push, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃, rfl⟩ := e
    obtain rfl : p = (1 / 2, 1 / 2, t) := (F.tube_chart r).2.2.2.1
      ((F.tube_chart r).2.1 (overSquare_mono hH hp)) ((F.tube_chart r).2.1
        ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ht⟩) (hpz.trans e₁.symm)
    exact ⟨_, hX, t, hp.2, a, ha, b, hb, k,
      Prod.ext e₁.symm (Prod.ext e₂.symm (Prod.ext e₃.symm rfl))⟩
  · rintro ⟨c, hc, t, ht, a, ha, b, hb, k, rfl⟩
    exact ⟨r, ((F.tube_shape r).superset ⟨_, ⟨t, hH ht, a, ha, b, hb, k, rfl⟩, rfl⟩).1, hc⟩

/-- A figure is straight in a part of a tube if it is the coloured graph there. -/
theorem GraphFrame.isStraightOver_iff (F : GraphFrame D O) {col : Fin D.graph.ribbons → Option C'}
    {r : Fin D.graph.ribbons} {H : Set ℝ} (hH : H ⊆ tubeHeights (freeSide D r)) {G : Figure C'} :
    IsStraightOver (F.tube r) H (col r) G ↔
      (∀ z, z.1 ∈ F.tube r '' overSquare H → (z ∈ G.1 ↔ z ∈ colouredPoints D col)) ∧
        ∀ w ∈ G.2, ∀ q, w.1 q ∉ F.tube r '' overSquare H :=
  and_congr_left fun _ => forall₂_congr fun _ hz => by rw [F.mem_colouredPoints_iff hH hz]

omit [Category.{v'} C'] in
/-- The points of the row at a base of a coupon are at the places of the legs with a colour. -/
theorem mem_boundary_partRow {col : Fin D.graph.ribbons → Option C'} {c : Fin D.graph.coupons}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C' × Bool} :
    a ∈ (RibbonDiagramB.boundary (partRow D col c top)).pts ↔
      ∃ i, ∃ X ∈ col ((D.graph.legs c top).get i).1, a = ((1 / 2, legPlace _ i), (1, 0), X,
        D.graph.upward ((D.graph.legs c top).get i) !top) := by
  have hl : ((D.graph.legs c top).map fun b =>
      (col b.1).map fun X => (X, D.graph.upward b !top)).length = (D.graph.legs c top).length :=
    List.length_map _
  rw [partRow, mem_boundary_optRow]
  constructor
  · rintro ⟨i, x, hx, rfl⟩
    rw [List.get_eq_getElem, List.getElem_map, Option.mem_map] at hx
    obtain ⟨X, hX, rfl⟩ := hx
    exact ⟨i.cast hl, X, hX, by rw [legPlace_cast hl]; rfl⟩
  · rintro ⟨i, X, hX, rfl⟩
    refine ⟨i.cast hl.symm, (X, _), ?_, by rw [legPlace_cast hl]; rfl⟩
    rw [List.get_eq_getElem, List.getElem_map]
    exact Option.mem_map.2 ⟨X, hX, rfl⟩

omit [Category.{v'} C'] in
/-- The points of the coloured ribbons in the column of a coupon. -/
theorem CouponColumns.push_mem_iff (K : CouponColumns D O) {col : Fin D.graph.ribbons → Option C'}
    {c : Fin D.graph.coupons} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C'}
    (hz : z.1 ∈ columnSlab) : push (K.region c) z ∈ colouredPoints D col ↔
      ∃ top i, ∃ X ∈ col ((D.graph.legs c top).get i).1, ∃ t ∈ legHeights top ∩ Ioo (-1) 2,
        ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ, z = ((K.legFst c top i t, K.legSnd c top i t, t),
          (x * outward (D.graph.upward ((D.graph.legs c top).get i) !top)) •
            ((deriv (K.legFst c top i) t, deriv (K.legSnd c top i) t, 1) : ℝ × ℝ × ℝ),
          y • ((1, K.legSlope c top i t, 0) : ℝ × ℝ × ℝ) +
            k • ((deriv (K.legFst c top i) t, deriv (K.legSnd c top i) t, 1) : ℝ × ℝ × ℝ), X) := by
  constructor
  · rintro ⟨r, h, hX⟩
    obtain ⟨w, ⟨top, i, t, ht, x, hx, y, hy, k, rfl⟩, e⟩ :=
      (K.leg_shape c).subset ⟨h, mem_image_of_mem _ hz⟩
    obtain ⟨h1, h2⟩ := K.leg_mem c top i t ht.1
    have e' := (K.region_chart c).eq_of_push_eq (z' := (z.1, z.2.1, z.2.2.1, r))
      ⟨⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩, Ioo_subset_Icc_self ht.2⟩
      (columnSlab_subset_column hz) e
    simp only [Prod.mk.injEq] at e'
    obtain ⟨e1, e2, e3, rfl⟩ := e'
    exact ⟨top, i, z.2.2.2, hX, t, ht, x, hx, y, hy, k,
      Prod.ext e1.symm (Prod.ext e2.symm (Prod.ext e3.symm rfl))⟩
  · rintro ⟨top, i, X, hX, t, ht, x, hx, y, hy, k, rfl⟩
    exact ⟨_, ((K.leg_shape c).superset
      (mem_image_of_mem _ ⟨top, i, t, ht, x, hx, y, hy, k, rfl⟩)).1, hX⟩

/-- The heights of a straight end are heights of legs. -/
theorem endHeights_subset {δ : ℝ} (h : δ < 1 / 3) (top : Bool) :
    endHeights δ top ⊆ legHeights top := by
  cases top
  · exact Icc_subset_Icc_right h.le
  · exact Icc_subset_Icc_left (by linarith)

/-- What a figure shows in a straight end of the column of a coupon. -/
theorem GraphFrame.mem_end_iff (F : GraphFrame D O) {col : Fin D.graph.ribbons → Option C'}
    {G : Figure C'} (hG : PointsIn G F.V)
    (hs : ∀ r, IsStraightOver (F.tube r) (tubeWindow (freeSide D r)) (col r) G)
    (c : Fin D.graph.coupons) (top : Bool)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C') :
    z ∈ (columnPart G (F.region c)).1 ∧ z.1.2.2 ∈ endHeights F.δ top ↔
      z ∈ rowLines (partRow D col c top) (fun a _ => a) (endHeights F.δ top ∩ Ioo (-1) 2) := by
  have hcore : z.1 ∈ columnSlab → z.1.2.2 ∈ endHeights F.δ top → F.region c z.1 ∈ F.V →
      (push (F.region c) z ∈ G.1 ↔ push (F.region c) z ∈ colouredPoints D col) := by
    intro h1 h2 h3
    obtain ⟨r, hr⟩ := (F.capture c z.1 (columnSlab_subset_column h1) h3).resolve_left fun h => by
      cases top
      · exact absurd h.2.1 (not_lt.2 h2.2)
      · exact absurd h.2.2 (not_lt.2 h2.1)
    exact ((F.isStraightOver_iff (tubeWindow_subset _)).1 (hs r)).1 _
      (image_mono (tubeCore_subset_window r) hr)
  constructor
  · rintro ⟨⟨hz, hzG⟩, hh⟩
    obtain ⟨top', i, X, hX, t, ht, x, hx, y, hy, k, rfl⟩ := (F.push_mem_iff hz).1
      ((hcore hz hh (hG.1 _ hzG)).1 hzG)
    obtain rfl : top' = top := by
      have h1 := F.δ_lt
      have h2 := ht.1
      revert hh h2
      cases top <;> cases top' <;> simp only [endHeights, legHeights, Bool.false_eq_true,
        if_false, if_true, mem_Icc, reduceCtorEq] <;> intro h3 h4 <;> first | trivial | linarith
    obtain ⟨e₁, e₂, e₃⟩ := F.leg_straight c top' i t hh
    obtain ⟨d₁, d₂⟩ := F.deriv_leg_eq_zero c i hh
    refine ⟨_, mem_boundary_partRow.2 ⟨i, X, hX, rfl⟩, t, ⟨hh, ht.2⟩, x, hx, y, hy, k, ?_⟩
    simp [e₁, e₂, e₃, d₁, d₂]
  · rintro ⟨a, ha, t, ⟨ht, ht'⟩, x, hx, y, hy, k, rfl⟩
    obtain ⟨i, X, hX, rfl⟩ := mem_boundary_partRow.1 ha
    obtain ⟨e₁, e₂, e₃⟩ := F.leg_straight c top i t ht
    obtain ⟨d₁, d₂⟩ := F.deriv_leg_eq_zero c i ht
    have htl := endHeights_subset F.δ_lt top ht
    obtain ⟨-, hm⟩ := F.leg_mem c top i t htl
    rw [e₂] at hm
    have hslab : ((1 / 2, legPlace _ i, t) : ℝ × ℝ × ℝ) ∈ columnSlab :=
      ⟨⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self hm⟩, ht'⟩
    have hc := (F.push_mem_iff (col := col) (c := c) (z := ((1 / 2, legPlace _ i, t),
      (x * outward (D.graph.upward ((D.graph.legs c top).get i) !top)) •
        ((0, 0, 1) : ℝ × ℝ × ℝ), y • ((1, 0, 0) : ℝ × ℝ × ℝ) + k • ((0, 0, 1) : ℝ × ℝ × ℝ), X))
      hslab).2 ⟨top, i, X, hX, t, ⟨htl, ht'⟩, x, hx, y, hy, k, by simp [e₁, e₂, e₃, d₁, d₂]⟩
    have hV : F.region c (1 / 2, legPlace _ i, t) ∈ F.V := by
      obtain ⟨r, h, -⟩ := hc
      exact F.mem_V h
    have hg := (hcore hslab ht hV).2 (by simpa [deriv_const] using hc)
    exact ⟨⟨hslab, hg⟩, ht⟩

/-- **The column of a coupon holds a straight ball.** -/
theorem GraphFrame.isStraightBall (F : GraphFrame D O) {col : Fin D.graph.ribbons → Option C'}
    {G : Figure C'} (hG : PointsIn G F.V)
    (hs : ∀ r, IsStraightOver (F.tube r) (tubeWindow (freeSide D r)) (col r) G)
    (c : Fin D.graph.coupons) :
    IsStraightBall (partRow D col c false) (partRow D col c true) F.δ
      (columnPart G (F.region c)) := by
  have h0 := F.δ_pos
  have h1 := F.δ_lt
  have hends : endHeights F.δ false ∩ Ioo (-1) 2 = Ioc (-1) F.δ ∧
      endHeights F.δ true ∩ Ioo (-1) 2 = Ico (1 - F.δ) 2 := by
    constructor <;> ext t <;> simp only [endHeights, Bool.false_eq_true, if_false, if_true,
      mem_inter_iff, mem_Icc, mem_Ioo, mem_Ioc, mem_Ico] <;> constructor
    · exact fun h => ⟨h.2.1, h.1.2⟩
    · exact fun h => ⟨⟨h.1.le, h.2⟩, h.1, by linarith [h.2]⟩
    · exact fun h => ⟨h.1.1, h.2.2⟩
    · exact fun h => ⟨⟨h.1, h.2.le⟩, by linarith [h.1], h.2⟩
  refine ⟨h0, by linarith, fun z => ?_, fun z => ?_, fun z hz hzz => ?_, ?_⟩
  · rw [← hends.1, ← F.mem_end_iff hG hs]
    exact and_congr_right fun h => ⟨fun h' => ⟨h.1.2.1.le, h'⟩, fun h' => h'.2⟩
  · rw [← hends.2, ← F.mem_end_iff hG hs]
    exact and_congr_right fun h => ⟨fun h' => ⟨h', h.1.2.2.le⟩, fun h' => h'.1⟩
  · rcases F.capture c z.1 (columnSlab_subset_column hz.1) (hG.1 _ hz.2) with h | ⟨r, hr⟩
    · exact h
    · obtain ⟨top, i, X, hX, t, ht, x, hx, y, hy, k, rfl⟩ := (F.push_mem_iff hz.1).1
        ((((F.isStraightOver_iff (tubeWindow_subset _)).1 (hs r)).1 _
          (image_mono (tubeCore_subset_window r) hr)).1 hz.2)
      exact ⟨F.leg_mem c top i t ht.1, hzz⟩
  · rintro w ⟨hw, hwG⟩ q
    exact (F.capture c (w.1 q) (hw q) (hG.2 _ hwG q)).resolve_right fun ⟨r, hr⟩ =>
      (hs r).2 _ hwG q (image_mono (tubeCore_subset_window r) hr)

end FurtherTheorems.GeneralisedOrbifolds

end
