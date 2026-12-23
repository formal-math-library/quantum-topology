/-
Walls inside of the parts between walls are long necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Lengthened
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Relative
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PieceTime

/-!
# Walls as long necks

A wall cuts the part of a four-orbifold between other walls into two such parts.  For the metric of
the wall the first part has a long neck, and its halves are the parts on both sides of the wall.

## Main result

* `FurtherProofs.Orbifold.IsPiece.exists_joinsEnds`: the long neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function TopologicalSpace
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.PropertyP (lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The common part of two open parts of a space. -/
private theorem exists_inclusion {X : Type*} [TopologicalSpace X] {O O' : Opens X} [Nonempty O]
    [Nonempty O'] {U : Set X} (hU : IsOpen U) (h : ∀ x ∈ U, x ∈ O' ↔ x ∈ O) :
    ∃ j : OpenPartialHomeomorph O' O, j.source = {x : O' | (x : X) ∈ U} ∧
      j.target = {x : O | (x : X) ∈ U} ∧ ∀ x ∈ j.source, (j x : X) = x := by
  let e := O.openPartialHomeomorphSubtypeCoe ‹_›
  let e' := O'.openPartialHomeomorphSubtypeCoe ‹_›
  have he : e.target = O := O.openPartialHomeomorphSubtypeCoe_target _
  have he' : e'.target = O' := O'.openPartialHomeomorphSubtypeCoe_target _
  have h1 : ((e'.trans (OpenPartialHomeomorph.ofSet U hU)).trans e.symm).source =
      {x : O' | (x : X) ∈ U} := by
    ext x
    exact ⟨fun hx => hx.1.2, fun hx => ⟨⟨mem_univ _, hx⟩, he.superset ((h x hx).1 x.2)⟩⟩
  refine ⟨(e'.trans (OpenPartialHomeomorph.ofSet U hU)).trans e.symm, h1, ?_, fun x hx =>
    e.right_inv (he.superset ((h x (h1.subset hx)).1 x.2))⟩
  ext x
  exact ⟨fun hx => hx.2.1, fun hx => ⟨mem_univ _, hx, he'.superset ((h x hx).2 x.2)⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : QuaternionBundle T} {K : SliceDatum J} {r : ℝ} {w : Wall F K r} {O O' O'' : Opens M}
  {T₁ : MetricFrame I O 4} {T' : MetricFrame I O' 4} {T'' : MetricFrame I O'' 4}
  {F₁ : QuaternionBundle T₁} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}

/-- **One side of a wall** inside of a piece is part of the piece. -/
private theorem isIdentification_side {ι κ : Type*} {N : ι → SliceDatum J} {ε : ι → ℝ}
    {u : ∀ i, Wall F (N i) r} {W : F₁.Ends N ε} (h : IsPiece u W) (f : κ → ι) {δ : ℝ}
    {W' : F'.Ends (Sum.elim (fun _ : Unit => K) fun k => N (f k))
      (Sum.elim (fun _ => δ) fun k => ε (f k))}
    (h' : IsPiece (Sum.rec (fun _ => w) (fun k => u (f k)) :
      ∀ k, Wall F (Sum.elim (fun _ => K) (fun k => N (f k)) k) r) W') (hr : 0 ≤ r)
    (hl : ∀ i ∉ range f, ∀ x, δ * w.place x ≤ r + 3 → ε i * (u i).place x ≤ -(r + 4))
    (hu : ∀ i ∉ range f, ∀ x ∈ (u i).core, r + 4 ≤ δ * w.place x)
    (hd : ∀ i, ∀ x ∈ (u i).core, x ∉ w.core)
    {G : T₁.Stretch} (hG : ∀ x : O, G.toFun x = w.metric.toFun x)
    {j : OpenPartialHomeomorph O' O} (hj : ∀ x ∈ j.source, (j x : M) = x)
    (hjs : ∀ x ∈ j.source, δ * w.place x < r) :
    F'.toMetricBundle.IsIdentification (F₁.stretch G).toMetricBundle j := by
  refine .of_forall_exists fun x hx => ?_
  by_cases hc : ∀ k, ε (f k) * (u (f k)).place x < r + 1
  · obtain ⟨G₁, i₁, h1, h2, h3, h4, h5⟩ := h.exists_isIdentification
    obtain ⟨G₂, i₂, h1', h2', h3', h4', h5'⟩ := h'.exists_isIdentification
    have hs : IsOpen {y : M | δ * w.place y < r} :=
      isOpen_lt (continuous_const.mul w.continuous_place) continuous_const
    -- the metrics of the outer walls are the same
    have h6 {y : M} (hy : δ * w.place y < r) : (G₁.relative G₂).toFun y = w.metric.toFun y := by
      have h7 : G₂.toFun y = w.metric.toFun y * G₁.toFun y := by
        by_cases hw : y ∈ w.core
        · rw [h2 y fun i hi => hd i y hi hw, mul_one]
          exact h1' (.inl ()) y hw
        rw [w.metric_eq_one hw, one_mul]
        by_cases hy' : ∃ k, y ∈ (u (f k)).core
        · obtain ⟨k, hk⟩ := hy'
          exact (h1' (.inr k) y hk).trans (h1 (f k) y hk).symm
        · push Not at hy'
          rw [h2' y (by rintro (k | k); exacts [hw, hy' k]), h2 y fun i hi => ?_]
          by_cases hi' : i ∈ range f
          · obtain ⟨k, rfl⟩ := hi'
            exact hy' k hi
          · linarith [hu i hi' y hi]
      show G₂.toFun y * (G₁.toFun y)⁻¹ = _
      rw [h7, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (G₁.det_pos y).ne'.isUnit, mul_one]
    have h7 : (F.stretch G₂).toMetricBundle.IsIdentification
        ((F.stretch G₁).stretch (G₁.relative G₂)).toMetricBundle (OpenPartialHomeomorph.refl M) :=
      (F.toMetricBundle.isIdentification_relative G₁ G₂).symm
    have h8 {y : M} (hy : y ∈ i₁.target) : (i₁.symm y : M) = y :=
      (h4 _ (i₁.map_target hy)).symm.trans (i₁.right_inv hy)
    have h9 : ((F.stretch G₁).stretch (G₁.relative G₂)).toMetricBundle.IsIdentification
        (F₁.stretch G).toMetricBundle (i₁.symm.restrOpen _ hs) :=
      (h5.symm.restrOpen hs).stretch fun y hy => by
        rw [h6 hy.2, hG]
        exact congrArg w.metric.toFun (h8 hy.1)
    have h10 : x ∈ i₂.source := h3'.superset (by
      rintro (k | k)
      exacts [(hjs x hx).trans (lt_add_one r), hc k])
    have h11 : j x ∈ i₁.source := h3.superset fun i => by
      rw [hj x hx]
      by_cases hi : i ∈ range f
      · obtain ⟨k, rfl⟩ := hi
        exact hc k
      · linarith [hl i hi x (by linarith [hjs x hx])]
    have h12 : x ∈ (i₂.trans ((OpenPartialHomeomorph.refl M).trans
        (i₁.symm.restrOpen _ hs))).source := by
      refine ⟨h10, mem_univ _, ?_⟩
      show i₂ x ∈ i₁.target ∩ _
      rw [h4' x h10]
      exact ⟨hj x hx ▸ h4 _ h11 ▸ i₁.map_source h11, hjs x hx⟩
    refine ⟨_, h5'.trans (h7.trans h9), h12, ?_⟩
    filter_upwards [j.open_source.mem_nhds hx, OpenPartialHomeomorph.open_source _ |>.mem_nhds h12]
      with z hz hz'
    exact Subtype.ext ((hj z hz).trans ((h8 hz'.2.2.1).trans (h4' z hz'.1)).symm)
  · push Not at hc
    obtain ⟨k, hk⟩ := hc
    obtain ⟨i, h1, h2, h3⟩ : ∃ i : OpenPartialHomeomorph (ℝ × (N (f k)).Slice) O',
        (N (f k)).bundle.toMetricBundle.cylinder.IsIdentification F'.toMetricBundle i ∧
          x ∈ i.target ∧ ∀ p ∈ i.source, p ∈ (W.endAt (f k)).map.source ∧
            (i p : M) = (W.endAt (f k)).map p := by
      refine ⟨_, (W'.endAt (.inr k)).isIdentification, (h'.mem_target_iff (.inr k) hr).2 ?_,
        fun p hp => ?_⟩
      · show -(r + 3) < ε (f k) * (u (f k)).place x
        linarith
      · have h3 : 0 < ε (f k) * p.1 := ((W'.endAt (.inr k)).mem_source_map p).1 hp
        exact ⟨((W.endAt (f k)).mem_source_map p).2 h3,
          (h'.coe_map (.inr k) p h3).trans (h.coe_map (f k) p h3).symm⟩
    have h4 := h3 _ (i.map_target h2)
    refine ⟨_, h1.symm.trans ((W.endAt (f k)).isIdentification.trans
      (F₁.toMetricBundle.isIdentification_stretch (G := G) (W.endAt (f k)).map.open_target
        fun z hz => ?_)), ⟨h2, h4.1, (W.endAt (f k)).map.map_source h4.1⟩, ?_⟩
    · rw [hG, w.metric_eq_one (hd _ _ (h.mem_core _ hr hz))]
    filter_upwards [j.open_source.mem_nhds hx, i.open_target.mem_nhds h2] with z hz hz'
    refine Subtype.ext ((hj z hz).trans ?_)
    exact (congrArg Subtype.val (i.right_inv hz')).symm.trans (h3 _ (i.map_target hz')).2

/-- The time on an end at a place on the neck. -/
private theorem endTime_lt_iff {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {u : ∀ k, Wall F (N k) r} {W : F₁.Ends N ε} (h : IsPiece u W) (hr : 0 < r) {k : κ} {s : O → ℝ}
    (hs : IsEndTime (fun _ : Unit => (W.toEnd k).toEnd) s) (x : O) :
    s x < 2 * r ↔ ε k * (u k).place x < r := by
  rw [h.endTime_eq hr.le k hs, placeTime_lt_iff hr (h.mem_iff.1 x.2 k)]

section Neck

variable {κ' κ'' : Type*} {N' : κ' → SliceDatum J} {N'' : κ'' → SliceDatum J} {ε' : κ' → ℝ}
  {ε'' : κ'' → ℝ} {w' : ∀ k, Wall F (N' k) r} {w'' : ∀ k, Wall F (N'' k) r}
  {W : F₁.Ends (Sum.elim N' N'') (Sum.elim ε' ε'')}
  {W' : F'.Ends (Sum.elim (fun _ : Unit => K) N') (Sum.elim (fun _ => 1) ε')}
  {W'' : F''.Ends (Sum.elim (fun _ : Unit => K) N'') (Sum.elim (fun _ => -1) ε'')}
  {s : O' → ℝ} {s' : O'' → ℝ}

/-- **A wall inside of a piece** is a neck of length `2 r`, and the two sides are its halves. -/
theorem IsPiece.exists_joinsEnds [T2Space M] [J.Boundaryless] [Nonempty O'] [Nonempty O'']
    (h : IsPiece (Sum.rec w' w'' : ∀ k, Wall F (Sum.elim N' N'' k) r) W)
    (h' : IsPiece (Sum.rec (fun _ => w) w' : ∀ k, Wall F (Sum.elim (fun _ => K) N' k) r) W')
    (h'' : IsPiece (Sum.rec (fun _ => w) w'' : ∀ k, Wall F (Sum.elim (fun _ => K) N'' k) r) W'')
    (hr : 0 < r) (hl : ∀ x k, w.place x ≤ r + 3 → ε'' k * (w'' k).place x ≤ -(r + 4))
    (hr' : ∀ x k, -(r + 3) ≤ w.place x → ε' k * (w' k).place x ≤ -(r + 4))
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s') :
    ∃ (G : T₁.Stretch) (X : LongNeck T' s T'' s' (T₁.stretch G) r)
      (hG : ∀ x, 0 < W.time x → G.toFun x = 1),
      X.JoinsEnds (F₁.stretch G) W' W'' ∧ X.HasOuterEnds W' W'' (W.stretch le_rfl hG) ∧
        (∀ x ∈ X.left.source, (X.left x : M) = x) ∧ (∀ x ∈ X.right.source, (X.right x : M) = x) ∧
          (∀ x : O, G.toFun x = w.metric.toFun x) ∧ ∀ (S : Slab r) {a : ℝ}, 0 ≤ a → ∀ x,
            IsStraight ((X.longer S a).toFun x * G.toFun x) := by
  have hd : ∀ k, ∀ x ∈ (Sum.rec w' w'' k : Wall F (Sum.elim N' N'' k) r).core, x ∉ w.core := by
    rintro (k | k) x hx hx'
    · exact disjoint_left.1 (h'.disjoint_core (i := .inl ()) (j := .inr k) Sum.inl_ne_inr) hx' hx
    · exact disjoint_left.1 (h''.disjoint_core (i := .inl ()) (j := .inr k) Sum.inl_ne_inr) hx' hx
  have hk : ∀ k, ∀ x ∈ w.core, (Sum.elim ε' ε'' k : ℝ) *
      (Sum.rec w' w'' k : Wall F (Sum.elim N' N'' k) r).place x ≤ -(r + 4) := by
    rintro (k | k) x hx
    · exact h'.place_le (k := .inl ()) (l := .inr k) Sum.inl_ne_inr hx
    · exact h''.place_le (k := .inl ()) (l := .inr k) Sum.inl_ne_inr hx
  obtain ⟨G, hG⟩ : ∃ G : T₁.Stretch, ∀ x : O, G.toFun x = w.metric.toFun x := by
    obtain ⟨G₁, i₁, -, -, h3, h4, h5⟩ := h.exists_isIdentification
    have h6 {x : O} (hx : (x : M) ∈ w.core) : x ∈ i₁.source := h3.superset fun k => by
      linarith [hk k x hx]
    have h8 {y : M} (hy : y ∈ i₁.target) : (i₁.symm y : M) = y :=
      (h4 _ (i₁.map_target hy)).symm.trans (i₁.right_inv hy)
    obtain ⟨G, hG, hG'⟩ := h5.toIsIdentification.symm.exists_stretch
      ⟨w.metric.toFun, w.metric.det_pos, w.metric.contMDiffOn⟩ (C := {x : O | (x : M) ∈ w.core})
      (w.isCompact_core.isClosed.preimage continuous_subtype_val) (fun x hx => h6 hx)
      fun y hy hy' => w.metric_eq_one fun hw =>
        hy' (show (i₁.symm y : M) ∈ w.core from (h8 hy).symm ▸ hw)
    refine ⟨G, fun x => ?_⟩
    by_cases hx : (x : M) ∈ w.core
    · have h7 := hG _ (i₁.map_source (h6 hx))
      rw [i₁.left_inv (h6 hx), h4 _ (h6 hx)] at h7
      exact h7
    · rw [hG' x hx, w.metric_eq_one hx]
  have hG1 : ∀ x, 0 < W.time x → G.toFun x = 1 := fun x hx => by
    obtain ⟨k, hx'⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.superset hx)
    rw [hG, w.metric_eq_one (hd _ _ (h.mem_core k hr.le hx'))]
  -- the two sides of the wall
  have hO' (x : M) : x ∈ O' ↔ x ∈ O ∧ 1 * w.place x < r + 3 := by
    rw [h'.mem_iff, h.mem_iff, Sum.forall, Sum.forall]
    refine ⟨fun hx => ⟨⟨hx.2, fun k => ?_⟩, hx.1 ()⟩, fun hx => ⟨fun _ => hx.2, hx.1.1⟩⟩
    show ε'' k * (w'' k).place x < r + 3
    linarith [hl x k (by linarith [show 1 * w.place x < r + 3 from hx.1 ()])]
  have hO'' (x : M) : x ∈ O'' ↔ x ∈ O ∧ -1 * w.place x < r + 3 := by
    rw [h''.mem_iff, h.mem_iff, Sum.forall, Sum.forall]
    refine ⟨fun hx => ⟨⟨fun k => ?_, hx.2⟩, hx.1 ()⟩, fun hx => ⟨fun _ => hx.2, hx.1.2⟩⟩
    show ε' k * (w' k).place x < r + 3
    linarith [hr' x k (by linarith [show -1 * w.place x < r + 3 from hx.1 ()])]
  have hO : Nonempty O := ⟨⟨_, ((hO' _).1 (Classical.arbitrary O').2).1⟩⟩
  obtain ⟨j, hjs, hjt, hj⟩ := exists_inclusion (O := O) (O' := O') (U := {x | 1 * w.place x < r})
    (isOpen_lt (continuous_const.mul w.continuous_place) continuous_const) fun x hx =>
      (hO' x).trans (and_iff_left (lt_trans hx (by linarith)))
  obtain ⟨j', hjs', hjt', hj'⟩ := exists_inclusion (O := O) (O' := O'')
    (U := {x | -1 * w.place x < r})
    (isOpen_lt (continuous_const.mul w.continuous_place) continuous_const) fun x hx =>
      (hO'' x).trans (and_iff_left (lt_trans hx (by linarith)))
  have h1 : F'.toMetricBundle.IsIdentification (F₁.stretch G).toMetricBundle j := by
    refine isIdentification_side h Sum.inl h' hr.le ?_ ?_ hd hG hj fun x hx => hjs.subset hx
    · rintro (k | k) hk x hx
      exacts [(hk (mem_range_self k)).elim, hl x k (by linarith)]
    · rintro (k | k) hk x hx
      · exact (hk (mem_range_self k)).elim
      · linarith [show -1 * w.place x ≤ -(r + 4) from
          h''.place_le (k := .inr k) (l := .inl ()) Sum.inr_ne_inl hx]
  have h2 : F''.toMetricBundle.IsIdentification (F₁.stretch G).toMetricBundle j' := by
    refine isIdentification_side h Sum.inr h'' hr.le ?_ ?_ hd hG hj' fun x hx => hjs'.subset hx
    · rintro (k | k) hk x hx
      exacts [hr' x k (by linarith), (hk (mem_range_self k)).elim]
    · rintro (k | k) hk x hx
      · linarith [show 1 * w.place x ≤ -(r + 4) from
          h'.place_le (k := .inr k) (l := .inl ()) Sum.inr_ne_inl hx]
      · exact (hk (mem_range_self k)).elim
  -- the points of the neck
  have hwO {p : ℝ × K.Slice} (hp : p ∈ w.map.source) : w.map p ∈ O := h.mem_iff.2 fun k => by
    linarith [hk k _ (w.target_subset (w.map.map_source hp))]
  have hp {t : ℝ} (ht : t ∈ Ioo 0 (2 * r + 6)) (y : K.Slice) :
      (t - (r + 3), y) ∈ w.map.source := by
    rw [w.source_eq]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩
  have h3 {t : ℝ} (ht : t ∈ Ioo 0 (2 * r + 3)) (y : K.Slice) :
      (W'.endAt (.inl ())).map (1 * t, y) ∈ j.source ∧
        (j ((W'.endAt (.inl ())).map (1 * t, y)) : M) = w.map (t - (r + 3), y) := by
    have h3 : endPlace r t = t - (r + 3) := endPlace_of_le hr.le (by linarith [ht.2])
    have h4 : 1 * w.place ((W'.endAt (.inl ())).map (1 * t, y)) = endPlace r t :=
      h'.place_map (.inl ()) hr.le ht.1 y
    have h5 : (W'.endAt (.inl ())).map (1 * t, y) ∈ j.source := hjs.superset <| by
      show 1 * w.place _ < r
      linarith [ht.2]
    refine ⟨h5, (hj _ h5).trans ((h'.coe_map_sign_mul (.inl ()) ht.1 y).trans ?_)⟩
    exact congrArg (fun v => w.map (v, y)) ((one_mul _).trans h3)
  have h4 {t : ℝ} (ht : t ∈ Ioo 3 (2 * r + 6)) (y : K.Slice) :
      (W''.endAt (.inl ())).map (1 * (t - (2 * r + 6)), y) ∈ j'.source ∧
        (j' ((W''.endAt (.inl ())).map (1 * (t - (2 * r + 6)), y)) : M) =
          w.map (t - (r + 3), y) := by
    have h3 : endPlace r (2 * r + 6 - t) = 2 * r + 6 - t - (r + 3) :=
      endPlace_of_le hr.le (by linarith [ht.1])
    have h4 : -1 * w.place ((W''.endAt (.inl ())).map (-1 * (2 * r + 6 - t), y)) =
        endPlace r (2 * r + 6 - t) := h''.place_map (.inl ()) hr.le (by linarith [ht.2]) y
    rw [show 1 * (t - (2 * r + 6)) = -1 * (2 * r + 6 - t) by ring]
    have h5 : (W''.endAt (.inl ())).map (-1 * (2 * r + 6 - t), y) ∈ j'.source := hjs'.superset <| by
      show -1 * w.place _ < r
      linarith [ht.1]
    refine ⟨h5, (hj' _ h5).trans ((h''.coe_map_sign_mul (.inl ()) (by linarith [ht.2]) y).trans ?_)⟩
    refine congrArg (fun v => w.map (v, y)) ?_
    show -1 * endPlace r (2 * r + 6 - t) = _
    rw [h3]
    ring
  have st : IsStretched (fun k => (W'.toEnd (.inl k)).toEnd) (fun k => (W''.toEnd (.inl k)).toEnd)
      (fun _ => Homeomorph.refl K.Slice) j j'
      (fun _ p => (O.openPartialHomeomorphSubtypeCoe hO).symm (w.map (p.1 * (r + 3), p.2))) r j j'
      fun t => (t - (r + 3)) / (r + 3) := by
    have hc {t : ℝ} (ht : t ∈ Ioo 0 (2 * r + 6)) (y : K.Slice) :
        ((O.openPartialHomeomorphSubtypeCoe hO).symm
          (w.map (1 * ((t - (r + 3)) / (r + 3)) * (r + 3), y)) : M) = w.map (t - (r + 3), y) := by
      rw [one_mul, div_mul_cancel₀ _ (by linarith)]
      exact (O.openPartialHomeomorphSubtypeCoe hO).right_inv
        ((O.openPartialHomeomorphSubtypeCoe_target hO).superset (hwO (hp ht y)))
    refine ⟨fun x hx => ⟨hjs.superset ?_, rfl⟩, fun x hx => ⟨hjs'.superset ?_, rfl⟩, fun t ht => ?_,
      fun k t y ht => ⟨(h3 ht y).1, Subtype.ext ((h3 ht y).2.trans
        (hc ⟨ht.1, by linarith [ht.2]⟩ y).symm)⟩,
      fun k t y ht => ⟨(h4 ht y).1, Subtype.ext ((h4 ht y).2.trans
        (hc ⟨by linarith [ht.1], ht.2⟩ y).symm)⟩, fun x hx => ?_⟩
    · have h5 : ¬-(r + 3) < 1 * w.place x := fun h5 =>
        hx (mem_iUnion.2 ⟨(), (h'.mem_target_iff (.inl ()) hr.le).2 h5⟩)
      show 1 * w.place x < r
      linarith
    · have h5 : ¬-(r + 3) < -1 * w.place x := fun h5 =>
        hx (mem_iUnion.2 ⟨(), (h''.mem_target_iff (.inl ()) hr.le).2 h5⟩)
      show -1 * w.place x < r
      linarith
    · rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
      constructor <;> linarith [ht.1, ht.2]
    · have h5 : 1 * w.place x < r := hjs.subset hx.1
      have h6 : -1 * w.place x < r := hj x hx.1 ▸ hjt'.subset hx.2
      obtain ⟨t, ht, y, rfl⟩ := h'.exists_map_eq (.inl ()) hr.le (x := x) (by
        show -(r + 3) < 1 * w.place x
        linarith)
      have h7 : 1 * w.place ((W'.endAt (.inl ())).map (1 * t, y)) = endPlace r t :=
        h'.place_map (.inl ()) hr.le ht y
      have h8 := (endPlace_lt_iff hr ht).1 (h7.symm.trans_lt h5)
      rw [endPlace_of_le hr.le (by linarith)] at h7
      refine ⟨(), t, ⟨?_, h8⟩, y, rfl⟩
      linarith [show -1 * w.place ((W'.endAt (.inl ())).map (1 * t, y)) < r from h6]
  have ho : AreOpposite (fun k => (W'.toEnd (.inl k)).toEnd) (fun k => (W''.toEnd (.inl k)).toEnd)
      fun _ => Homeomorph.refl K.Slice :=
    ⟨fun k l hkl => (hkl rfl).elim, fun k l hkl => (hkl rfl).elim, fun _ => rfl,
      fun _ => K.bundle.toMetricBundle.isIdentification_refl.toIsIdentification⟩
  obtain ⟨X, rfl, rfl⟩ := st.exists_longNeck ho hs hs' hr
    (hjs.trans (ext fun x => (endTime_lt_iff h' hr (k := .inl ()) hs x).symm))
    (hjs'.trans (ext fun x => (endTime_lt_iff h'' hr (k := .inl ()) hs' x).symm))
    h1.toIsIdentification h2.toIsIdentification (eq_univ_of_forall fun x => by
      rcases lt_or_ge (1 * w.place x) r with hx | hx
      · exact .inl (hjt.superset hx)
      · exact .inr (hjt'.superset (show -1 * w.place x < r by linarith)))
  refine ⟨G, X, hG1, ⟨h1, h2, hs, hs', fun k t y ht => ?_⟩, ⟨fun k p hp => ?_, fun k p hp => ?_⟩,
    hj, hj', hG, fun S a ha x => ?_⟩
  · have h5 := h3 (t := t) ⟨by linarith [ht.1], ht.2⟩ y
    have h6 := h4 (t := t) ⟨ht.1, by linarith [ht.2]⟩ y
    rw [one_mul] at h5 h6
    exact Subtype.ext (h5.2.trans h6.2.symm)
  · have h5 : (W'.endAt (.inr k)).map p ∈ X.left.source := by
      have h6 := h'.place_le (k := .inr k) (l := .inl ()) Sum.inr_ne_inl (h'.mem_core (.inr k) hr.le
        ((W'.endAt (.inr k)).map.map_source (((W'.endAt (.inr k)).mem_source_map p).2 hp)))
      refine hjs.superset ?_
      show 1 * w.place _ < r
      linarith [show 1 * w.place ((W'.endAt (.inr k)).map p) ≤ -(r + 4) from h6]
    have h7 : (p.1 + ε' k * 0, p.2) = p := Prod.ext (by simp) rfl
    refine Subtype.ext ((congrArg (fun p => ((W.endAt (.inl k)).map p : M)) h7).trans ?_)
    exact (h.coe_map (.inl k) p hp).trans ((hj _ h5).trans (h'.coe_map (.inr k) p hp)).symm
  · have h5 : (W''.endAt (.inr k)).map p ∈ X.right.source := by
      have h6 := h''.place_le (k := .inr k) (l := .inl ()) Sum.inr_ne_inl
        (h''.mem_core (.inr k) hr.le ((W''.endAt (.inr k)).map.map_source
          (((W''.endAt (.inr k)).mem_source_map p).2 hp)))
      refine hjs'.superset ?_
      show -1 * w.place _ < r
      linarith [show -1 * w.place ((W''.endAt (.inr k)).map p) ≤ -(r + 4) from h6]
    have h7 : (p.1 + ε'' k * 0, p.2) = p := Prod.ext (by simp) rfl
    refine Subtype.ext ((congrArg (fun p => ((W.endAt (.inr k)).map p : M)) h7).trans ?_)
    exact (h.coe_map (.inr k) p hp).trans ((hj' _ h5).trans (h''.coe_map (.inr k) p hp)).symm
  · by_cases hx : X.time x + r ∈ Ioo S.lower S.upper
    · obtain ⟨z, hz, rfl⟩ : ∃ z ∈ X.left.source, X.left z = x := by
        have h5 : x ∈ X.left.target := X.isNeckHalf_left.target_eq.superset
          (show X.time x < r by linarith [hx.2, S.le])
        exact ⟨_, X.left.map_target h5, X.left.right_inv h5⟩
      have h5 : 0 < s z := by
        linarith [hx.1, S.nonneg, X.isNeckHalf_left.apply_eq z
          (X.isNeckHalf_left.source_eq.subset hz)]
      have h6 : z ∈ ⋃ k, (W'.toEnd (.inl k)).toEnd.map.target := by
        by_contra h6
        linarith [hs.eq_neg_one z h6]
      have h7 : -(r + 3) < 1 * w.place z :=
        (h'.mem_target_iff (.inl ()) hr.le).1 (mem_iUnion.1 h6).choose_spec
      have h8 : 1 * w.place z < r := hjs.subset hz
      obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq h6
      rw [hs.apply_map_sign_mul k ht, lateTime_pos_iff] at h5
      rw [X.longer_left S a hz, MetricFrame.IsNeckTime.slowed_toFun, hs.gradientSq_map k, hG,
        hj _ hz]
      · refine w.isStraight_mul ((S.left a).slowness_pos _) (w.mem_target_iff.2 ?_)
        rw [abs_lt]
        constructor <;> linarith
      · show 3 < 1 * (1 * t)
        linarith
    · rw [X.longer_eq_one S ha hx, one_mul, hG]
      exact w.isStraight x

end Neck

end FurtherProofs.Orbifold
