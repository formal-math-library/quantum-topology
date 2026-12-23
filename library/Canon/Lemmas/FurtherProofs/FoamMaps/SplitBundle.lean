/-
Marked bundles over a composite of cobordisms consist of marked bundles over the two parts.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Carried
import Canon.Lemmas.FurtherProofs.FoamMaps.MorePieces
import Canon.Lemmas.FurtherProofs.FoamMaps.PartMarked
import Canon.Lemmas.FurtherProofs.FoamMaps.StaticLifts

/-!
# Splitting a marked bundle over a composite

Every marked bundle over a composite of two cobordisms is isomorphic to one which consists of marked
bundles over the two parts and of a product on the neck.

## Main result

* `FurtherProofs.FoamMaps.Composite.exists_isJoined_of`
-/

open scoped Manifold ContDiff Topology
open Set Function InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FurtherProofs.Orbifold.Official (IsPullBack IsPiece)

noncomputable section

namespace FurtherProofs.FoamMaps.Composite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃} (h : Composite X Y Z)

private theorem isCompatible_symm_one {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] {S : Set W} {A : BifoldAtlas n I W S} {P : BifoldBundle A} {R R' T : Set W}
    {L : SpinLift P R} {L' : SpinLift P R'} (hL : L.IsCompatible L' T fun _ _ => 1) :
    L'.IsCompatible L T fun _ _ => 1 := by
  simpa using isCompatible_symm (isBundleIso_refl P) hL

/-- **In the tube** a marked bundle over a composite is isomorphic to a product. -/
private theorem exists_product (hw : ∀ m ∈ (w' ∩ U') \ S', IsCodimTwoAt 3 (U' \ S') w' m)
    (c : MarkedConnection Z.atlas U₃ w₃) :
    ∃ (β : MarkedConnection A' U' w') (d : MarkedConnection Z.atlas U₃ w₃)
      (τ : FrameZeroForm Z.atlas), c.bundle.IsBundleIso d.bundle τ ∧
      c.spin.IsCompatible d.spin (U₃ \ (S₃ ∪ w₃)) τ ∧
      (∀ p, IsMarkedPullBack d β p.times (h.tube p)) ∧
      (∀ p q i t t' x, A'.IsRegularPoint i x → t ∈ p.times → t' ∈ q.times →
        h.time p t = h.time q t' →
          d.bundle.transition (h.tube p i) (h.tube q i) (timeCons t x) (timeCons t' x) = 1) ∧
      ∀ {S₀ U₀ w₀ : Set M} {A₀ : BifoldAtlas 3 I M S₀} {g₀ : BifoldMetric A₀}
        {α : MarkedConnection A₀ U₀ w₀} {T : Set ℝ} {k : A₀.Index → Z.atlas.Index},
        IsPiece Z.metric g₀ T id k → (∀ i, ∀ z ∈ Z.atlas.domain (k i), ∀ p j, h.tube p j ≠ k i) →
          IsMarkedPullBack c α T k → IsMarkedPullBack d α T k := by
  obtain ⟨r, hr⟩ := exists_isChartChoice A'
  obtain ⟨Q, τ, Q', hQ, hτ, hst⟩ := h.exists_isStatic hr c.isConnection
  obtain ⟨c', rfl, hc'⟩ := exists_isIso_carried c hQ
  have h1 {a b : Z.atlas.Index} {x y : Coord 4} (hx : Z.atlas.IsRegularPoint a x)
      (hy : Z.atlas.IsRegularPoint b y) (e : Z.atlas.chart a x = Z.atlas.chart b y)
      (ha : ∀ p i, h.tube p i ≠ a) (hb : ∀ p i, h.tube p i ≠ b) :
      c'.bundle.transition a b x y = c.bundle.transition a b x y := by
    simpa [hτ a ha, hτ b hb] using hQ.2.2 a b x y hx hy e
  let s : Set (Z.atlas.Index × Set (Coord 4)) :=
    {q | q ∈ c.spin.pieces ∧ ∀ z ∈ q.2, ∀ p i, h.tube p i ≠ q.1}
  obtain ⟨K, hKs, hK⟩ := c.spin.exists_isPulled (P := c'.bundle)
    (R := {m | ∃ q ∈ s, ∃ x ∈ q.2, Z.atlas.chart q.1 x = m}) (a := id) (e := fun _ => id) (s := s)
    (fun q hq => ⟨(c.spin.isOpen_piece q hq.1).1, fun x hx =>
      ⟨((c.spin.isOpen_piece q hq.1).2 x hx).1, q, hq, x, hx, rfl⟩⟩) (fun m hm => hm)
    (fun q hq => hq.1) (fun _ _ => continuousOn_id) (fun q _ => mapsTo_id q.2)
    fun q hq q' hq' x hx y hy e => ⟨e, h1 ((c.spin.isOpen_piece q hq.1).2 x hx).1
      ((c.spin.isOpen_piece q' hq'.1).2 y hy).1 e (hq.2 x hx) (hq'.2 y hy)⟩
  have hs {q} (hq : q ∈ K.pieces) : q ∈ s := hKs.le hq
  have h2 : K.IsCompatible c'.spin {m | ∃ q ∈ s, ∃ x ∈ q.2, Z.atlas.chart q.1 x = m}
      fun _ _ => 1 := by
    refine hK.isCompatible c'.spin.isPulled_refl hc'.2.2 fun q hq q' _ x hx y _ e _ =>
      ⟨e, ((c.spin.isOpen_piece q (hs hq).1).2 x hx).2, ?_⟩
    simp [hτ q.1 ((hs hq).2 x hx)]
  obtain ⟨L₁, h3, h4, -⟩ := SpinLift.exists_union (by
    rintro _ ⟨q, hq, x, hx, rfl⟩
    exact ((c.spin.isOpen_piece q hq.1).2 x hx).2) h2
  have h5 := isMarking_of_isCompatible rfl (isCompatible_symm_one h3) c'.isMarking
  obtain ⟨l, L, hl, hL, h6, h7, h8⟩ := h.exists_slice hw hr hst h5
  obtain ⟨L₂, h9, h10, h11⟩ := SpinLift.exists_union (by
    rintro ⟨_, m⟩ ⟨⟨p, t, ht, rfl⟩, hm⟩
    obtain ⟨h9, h10, h11⟩ := h.mem_marked_tube (m := m) ht
    exact ⟨h9.2 hm.1, fun h12 => hm.2 (h12.imp h10.1 h11.1)⟩) hL
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have h12 (p : TubePart) : IsPullBack c'.bundle Q' p.times (h.tube p) := by
    intro i j x y hx hy e t ht
    exact hst rfl rfl (h.isRegularPoint_tube hx ht) (h.isRegularPoint_tube hy ht)
      (by rw [h.chart_tube ht hx.1, h.chart_tube ht hy.1, e])
  refine ⟨⟨Q', _, (h.isPiece_middle.isConnection_slicePart (h12 .neck) h0 c'.isConnection).2,
    l, hl⟩, ⟨c'.bundle, c'.form, c'.isConnection, L₂, isMarking_of_isCompatible rfl
      (isCompatible_symm_one h9) h5⟩, τ, hQ, ?_, fun p => ⟨h12 p, fun o ho => (h10 _ (h7 p o ho)).1,
        fun o ho o' ho' x hx y hy e t ht => ?_⟩, fun p q i t t' x hx ht ht' e => ?_,
          fun {S₀ U₀ w₀ A₀ g₀ α T k} hk hoff hα => ?_⟩
  · simpa using isCompatible_trans (isBundleIso_refl c'.bundle) Subset.rfl
      (isCompatible_trans (isBundleIso_refl c'.bundle) Subset.rfl hc'.2.2
        (isCompatible_symm_one h3)) (isCompatible_symm_one h9)
  · have h13 : Z.atlas.chart (h.tube p o.1) (timeCons t x) =
        Z.atlas.chart (h.tube p o'.1) (timeCons t y) := by
      rw [h.chart_tube ht ((l.isOpen_piece o ho).2 x hx).1.1,
        h.chart_tube ht ((l.isOpen_piece o' ho').2 y hy).1.1, e]
    exact (congrFun₂ ((h10 _ (h7 p o ho)).2 _ (h7 p o' ho')) _ _).trans
      (h8 p p o ho o' ho' (timeCons t x) ⟨ht, hx⟩ (timeCons t y) ⟨ht, hy⟩ h13)
  · exact (hst rfl rfl (h.isRegularPoint_tube hx ht) (h.isRegularPoint_tube hx ht')
      (by rw [h.chart_tube ht hx.1, h.chart_tube ht' hx.1, e])).trans (Q'.transition_self i x hx)
  · have h13 {i : A₀.Index} {x : Coord 3} (hx : A₀.IsRegularPoint i x) {t : ℝ} (ht : t ∈ T) :
        Z.atlas.IsRegularPoint (k i) (timeCons t x) :=
      ⟨hk.timeCons_mem ht hx.1, hk.isFree_iff.2 hx.2⟩
    have h14 {i j : A₀.Index} {x y : Coord 3} (hx : A₀.IsRegularPoint i x)
        (hy : A₀.IsRegularPoint j y) (e : A₀.chart i x = A₀.chart j y) {t : ℝ} (ht : t ∈ T) :
        Z.atlas.chart (k i) (timeCons t x) = Z.atlas.chart (k j) (timeCons t y) := by
      rw [hk.chart_timeCons i ht hx.1, hk.chart_timeCons j ht hy.1, e]
    have h15 {o : A₀.Index × Set (Coord 3)} (ho : o ∈ α.spin.pieces) :
        (k o.1, {z | z 0 ∈ T ∧ spacePart z ∈ o.2}) ∈ K.pieces :=
      hKs.ge ⟨hα.2.1 o ho, fun z hz => hoff _ z ((hk.domain_eq _).ge ⟨hz.1,
        ((α.spin.isOpen_piece o ho).2 _ hz.2).1.1⟩)⟩
    refine ⟨fun i j x y hx hy e t ht => (h1 (h13 hx ht) (h13 hy ht) (h14 hx hy e ht)
      (hoff i _ (h13 hx ht).1) (hoff j _ (h13 hy ht).1)).trans (hα.1 i j x y hx hy e t ht),
        fun o ho => ?_, fun o ho o' ho' x hx y hy e t ht => ?_⟩
    · by_cases h16 : (k o.1, {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ o.2}) ∈ L.pieces
      exacts [(h10 _ h16).1, (h11 _ ⟨(h4 _ (h15 ho)).1, h16⟩).1]
    · have h16 {o : A₀.Index × Set (Coord 3)} (ho : o ∈ α.spin.pieces) {x : Coord 3}
          (hx : x ∈ o.2) : (k o.1, {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ o.2}) ∈
            L₁.pieces \ L.pieces := by
        refine ⟨(h4 _ (h15 ho)).1, fun h16 => ?_⟩
        obtain ⟨p, i, e⟩ := h6 _ h16
        exact hoff _ _ (h13 ((α.spin.isOpen_piece o ho).2 x hx).1 ht).1 p i e
      have h17 := h14 ((α.spin.isOpen_piece o ho).2 x hx).1 ((α.spin.isOpen_piece o' ho').2 y hy).1
        e ht
      refine (congrFun₂ ((h11 _ (h16 ho hx)).2 _ (h16 ho' hy)) _ _).trans ((congrFun₂
        ((h4 _ (h15 ho)).2 _ (h15 ho')) _ _).trans ?_)
      rw [hK.lift_eq (h15 ho) (h15 ho') (x := timeCons t x) ⟨ht, hx⟩ (y := timeCons t y)
        ⟨ht, hy⟩ h17]
      exact hα.2.2 o ho o' ho' x hx y hy e t ht

/-- **Every marked bundle over a composite** is isomorphic to a joined one. -/
theorem exists_isJoined_of (hw : ∀ m ∈ (w' ∩ U') \ S', IsCodimTwoAt 3 (U' \ S') w' m)
    {c : MarkedConnection Z.atlas U₃ w₃} {α : MarkedConnection A U w}
    {γ : MarkedConnection A'' U'' w''} (hα : IsMarkedPullBack c α (Iio 0) Z.left.index)
    (hγ : IsMarkedPullBack c γ (Ioi 1) Z.right.index) :
    ∃ c₁ β c₂ d τ, c.bundle.IsBundleIso d.bundle τ ∧
      c.spin.IsCompatible d.spin (U₃ \ (S₃ ∪ w₃)) τ ∧ h.IsJoined c₁ β c₂ d ∧
      IsMarkedPullBack c₁ α (Iio 0) X.left.index ∧ IsMarkedPullBack c₁ β (Ioi 1) X.right.index ∧
      IsMarkedPullBack c₂ β (Iio 0) Y.left.index ∧
      IsMarkedPullBack c₂ γ (Ioi 1) Y.right.index := by
  obtain ⟨β, d, τ, h1, h2, h3, h4, h5⟩ := h.exists_product hw c
  have h6 (p : TubePart) {t : ℝ} (ht : t ∈ p.times) {m : M}
      (hm : (h.time p t, m) ∈ U₃ \ (S₃ ∪ w₃)) : ∃ i x D, (h.tube p i, D) ∈ d.spin.pieces ∧
        timeCons t x ∈ D ∧ x ∈ A'.domain i ∧ A'.chart i x = m := by
    obtain ⟨h7, h8, h9⟩ := h.mem_marked_tube (m := m) ht
    obtain ⟨o, ho, x, hx, e⟩ := β.spin.exists_piece m ⟨h7.1 hm.1, fun h10 =>
      hm.2 (h10.imp h8.2 h9.2)⟩
    exact ⟨o.1, x, _, (h3 p).2.1 o ho, ⟨ht, hx⟩, ((β.spin.isOpen_piece o ho).2 x hx).1.1, e⟩
  obtain ⟨c₁, h7, h8⟩ := h.isPart_early.exists_isMarkedPart d h.isStacked_marking.1
    h.isStacked_dual.1 (by
      rintro ⟨t, m⟩ hm
      by_cases ht : 1 < t
      · obtain ⟨i, x, D, h7, h8, h9, rfl⟩ := h6 .early ht hm
        exact ⟨_, D, h7, _, h8, X.right.chart_index i t ht x h9⟩
      · obtain ⟨⟨b, D⟩, hq, z, hz, e⟩ := d.spin.exists_piece _ hm
        have hb := ((d.spin.isOpen_piece _ hq).2 z hz).1.1
        obtain ⟨b | b | b, rfl⟩ := h.index.surjective b
        · exact ⟨b, D, hq, z, hz, h.isPart_early.injective ((h.isPart_early.chart_eq b
            ((h.isPart_early.domain_eq b).le hb)).symm.trans e)⟩
        · rw [h.isPart_late.chart_eq b ((h.isPart_late.domain_eq b).le hb)] at e
          exact absurd (congrArg Prod.fst e) ((h.early_lt t).trans (h.lt_late _)).ne'
        · obtain ⟨h7, h8⟩ := (h.domain_tube (p := .neck)).le hb
          exact absurd (one_lt_two.trans (h.neckTime_early m h7 (congrArg Prod.fst
            ((h.chart_tube_eq (p := .neck) h7 h8).symm.trans e))).1) ht)
  obtain ⟨c₂, h9, h10⟩ := h.isPart_late.exists_isMarkedPart d h.isStacked_marking.2.1
    h.isStacked_dual.2.1 (by
      rintro ⟨t, m⟩ hm
      by_cases ht : t < 0
      · obtain ⟨i, x, D, h7, h8, h9, rfl⟩ := h6 .late ht hm
        exact ⟨_, D, h7, _, h8, Y.left.chart_index i t ht x h9⟩
      · obtain ⟨⟨b, D⟩, hq, z, hz, e⟩ := d.spin.exists_piece _ hm
        have hb := ((d.spin.isOpen_piece _ hq).2 z hz).1.1
        obtain ⟨b | b | b, rfl⟩ := h.index.surjective b
        · rw [h.isPart_early.chart_eq b ((h.isPart_early.domain_eq b).le hb)] at e
          exact absurd (congrArg Prod.fst e) ((h.early_lt _).trans (h.lt_late t)).ne
        · exact ⟨b, D, hq, z, hz, h.isPart_late.injective ((h.isPart_late.chart_eq b
            ((h.isPart_late.domain_eq b).le hb)).symm.trans e)⟩
        · obtain ⟨h7, h8⟩ := (h.domain_tube (p := .neck)).le hb
          exact absurd ((h.neckTime_late m h7 (congrArg Prod.fst
            ((h.chart_tube_eq (p := .neck) h7 h8).symm.trans e))).1.trans (by norm_num)) ht)
  refine ⟨c₁, β, c₂, d, τ, h1, h2, ⟨h7, h9, h3 .neck, fun i s x hs hx => ?_, fun i s x hs hx => ?_⟩,
    h7.isMarkedPullBack h8 (X.left.isPiece isOpen_Iio) ?_,
    h7.isMarkedPullBack h8 (X.right.isPiece isOpen_Ioi) (h3 .early),
    h9.isMarkedPullBack h10 (Y.left.isPiece isOpen_Iio) (h3 .late),
    h9.isMarkedPullBack h10 (Y.right.isPiece isOpen_Ioi) ?_⟩
  · obtain ⟨h11, h12⟩ := h.middle_eq_early hs
    exact h4 .neck .early i s _ x hx ⟨hs.1, hs.2.trans one_pos⟩ (one_lt_two.trans h11) h12
  · obtain ⟨h11, h12⟩ := h.middle_eq_late hs
    exact h4 .neck .late i s _ x hx ⟨neg_one_lt_zero.trans hs.1, hs.2⟩
      (h11.trans neg_one_lt_zero) h12
  · refine (funext h.index_left : Z.left.index = _) ▸ h5 (Z.left.isPiece isOpen_Iio)
      (fun i z hz p j e => ?_) hα
    have h11 := e.trans (h.index_left i)
    have h12 : z 0 < 0 := ((Z.left.domain_index i).le hz).1
    have h13 := (h.domain_tube.le (e ▸ hz)).1
    cases p
    exacts [Sum.inr_ne_inl (h.index.injective h11), lt_asymm h12 (one_pos.trans (mem_Ioi.1 h13)),
      Sum.inr_ne_inl (h.index.injective h11)]
  · refine (funext h.index_right : Z.right.index = _) ▸ h5 (Z.right.isPiece isOpen_Ioi)
      (fun i z hz p j e => ?_) hγ
    have h11 := e.trans (h.index_right i)
    have h12 : 1 < z 0 := ((Z.right.domain_index i).le hz).1
    have h13 := (h.domain_tube.le (e ▸ hz)).1
    cases p
    exacts [Sum.inr_ne_inl (Sum.inr_injective (h.index.injective h11)),
      Sum.inl_ne_inr (h.index.injective h11), lt_asymm (one_pos.trans h12) (mem_Iio.1 h13)]

end FurtherProofs.FoamMaps.Composite
