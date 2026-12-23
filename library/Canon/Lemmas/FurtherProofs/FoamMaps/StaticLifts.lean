/-
Lifts to the unit quaternions over the tube in a composite of cobordisms.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.PartMap
import Canon.Lemmas.FurtherProofs.FoamMaps.PulledLifts
import Canon.Lemmas.FurtherProofs.FoamMaps.StaticSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FreeAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedLifts

/-!
# Lifts over the tube

A marking of a bundle over a composite which does not depend on the time in the tube has a slice,
and over the tube it is isomorphic to the product with this slice.

## Main definitions

* `FurtherProofs.FoamMaps.Composite.tubeTimes`: the times of the tube.
* `FurtherProofs.FoamMaps.Composite.tubePiece`: pieces of products.

## Main result

* `FurtherProofs.FoamMaps.Composite.exists_slice`: the slice.
-/

open scoped Manifold ContDiff Topology
open Set Function InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FurtherProofs.Orbifold.Official (timeEquiv isCompatible_of_homotopy isOpen_of_spinLift)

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
include h

/-- Sets in a composite which are products at the inner ends are products on the tube. -/
private theorem mem_tube {R₁ R₂ R : Set (ℝ × M)} {R' : Set M}
    (hR : IsStacked h.early h.late (h.middle 0) R₁ R' R₂ R)
    (h₁ : ∀ t : ℝ, 1 < t → {m | (t, m) ∈ R₁} = R') (h₂ : ∀ t : ℝ, t < 0 → {m | (t, m) ∈ R₂} = R')
    {p : TubePart} {t : ℝ} (ht : t ∈ p.times) {m : M} : (h.time p t, m) ∈ R ↔ m ∈ R' := by
  have h1 {t : ℝ} (ht : 1 < t) : (h.early t, m) ∈ R ↔ m ∈ R' := by
    rw [← h₁ t ht, ← hR.1]
    rfl
  have h2 {t : ℝ} (ht : t < 0) : (h.late t, m) ∈ R ↔ m ∈ R' := by
    rw [← h₂ t ht, ← hR.2.1]
    rfl
  cases p
  · rcases lt_trichotomy t 0 with h3 | rfl | h3
    · obtain ⟨h4, h5⟩ := h.middle_eq_early ⟨ht.1, h3⟩
      rw [time, h5]
      exact h1 (one_lt_two.trans h4)
    · rw [← hR.2.2]
      rfl
    · obtain ⟨h4, h5⟩ := h.middle_eq_late ⟨h3, ht.2⟩
      rw [time, h5]
      exact h2 (h4.trans (by norm_num))
  · exact h1 ht
  · exact h2 ht

/-- The regular points of the tube off the dual curves. -/
theorem mem_marked_tube {p : TubePart} {t : ℝ} (ht : t ∈ p.times) {m : M} :
    ((h.time p t, m) ∈ U₃ ↔ m ∈ U') ∧ ((h.time p t, m) ∈ S₃ ↔ m ∈ S') ∧
      ((h.time p t, m) ∈ w₃ ↔ m ∈ w') := by
  refine ⟨h.mem_tube h.isStacked_marking (fun t ht => (X.marking_right t ht).1)
    (fun t ht => (Y.marking_left t ht).1) ht, ?_, h.mem_tube h.isStacked_dual
      (fun t ht => (X.marking_right t ht).2) (fun t ht => (Y.marking_left t ht).2) ht⟩
  obtain ⟨i, x, hx, rfl⟩ := A'.exists_chart m
  rw [← h.chart_tube ht hx, Z.atlas.chart_mem_iff _ _ (h.domain_tube.ge ⟨ht, hx⟩), h.isFree_tube,
    A'.chart_mem_iff i x hx]
  rfl

/-- The times of the tube. -/
def tubeTimes : Set ℝ := {u | ∃ p : TubePart, ∃ t ∈ p.times, h.time p t = u}

private theorem continuousOn_time [Nonempty M] (p : TubePart) :
    ContinuousOn (h.time p) p.times := by
  obtain ⟨m⟩ := ‹Nonempty M›
  cases p
  · intro t ht
    have h1 : ContinuousAt (Prod.map h.middle id) (t, m) := (h.isPiece_middle.nhds_eq ht m).ge
    exact (h1.fst.comp (f := fun t => (t, m)) (by fun_prop)).continuousWithinAt
  · exact (continuous_fst.comp (h.isPart_early.isOpenEmbedding.continuous.comp
      (.prodMk_left m))).continuousOn
  · exact (continuous_fst.comp (h.isPart_late.isOpenEmbedding.continuous.comp
      (.prodMk_left m))).continuousOn

/-- The tube is a product with an interval. -/
private theorem convex_tubeTimes [Nonempty M] : Convex ℝ h.tubeTimes := by
  have h1 (p : TubePart) : IsPreconnected (h.time p '' p.times) :=
    p.convex_times.isPreconnected.image _ (h.continuousOn_time p)
  have h2 (p : TubePart) : IsPreconnected (h.time .neck '' TubePart.neck.times ∪
      h.time p '' p.times) := by
    obtain ⟨t, ht⟩ := p.nonempty_inner
    exact (h1 .neck).union (h.time p t) ⟨_, p.mapsTo_neckTime ht, (h.time_eq_middle ht).symm⟩
      ⟨t, p.inner_subset ht, rfl⟩ (h1 p)
  have h3 : h.tubeTimes = ⋃ p, (h.time .neck '' TubePart.neck.times ∪ h.time p '' p.times) := by
    ext u
    simp only [mem_iUnion]
    exact ⟨fun ⟨p, t, ht, e⟩ => ⟨p, .inr ⟨t, ht, e⟩⟩, fun ⟨p, hp⟩ => hp.elim (fun h => ⟨_, h⟩)
      fun h => ⟨_, h⟩⟩
  rw [h3]
  exact (isPreconnected_iUnion ⟨h.middle 0, mem_iInter.2 fun p => .inl ⟨0, ⟨by norm_num,
    by norm_num⟩, rfl⟩⟩ h2).ordConnected.convex

/-- The product of the times of a part of the tube with a piece of a lift over the slice. -/
def tubePiece (p : TubePart) (o : A'.Index × Set (Coord 3)) : Z.atlas.Index × Set (Coord 4) :=
  (h.tube p o.1, {z | z 0 ∈ p.times ∧ spacePart z ∈ o.2})

variable {r : A'.Index → A'.Index} {P : BifoldBundle Z.atlas} {Q : BifoldBundle A'}

private theorem chart_tubePiece {V : Set M} {l : SpinLift Q V} {p : TubePart}
    {o : A'.Index × Set (Coord 3)} (ho : o ∈ l.pieces) {q : Z.atlas.Index × Set (Coord 4)}
    (hq : h.tubePiece p o = q) {z : Coord 4} (hz : z ∈ q.2) : h.tube p o.1 = q.1 ∧
      (z 0 ∈ p.times ∧ spacePart z ∈ o.2) ∧ Z.atlas.IsRegularPoint q.1 z ∧
        Z.atlas.chart q.1 z = (h.time p (z 0), A'.chart o.1 (spacePart z)) := by
  subst hq
  have h1 := ((l.isOpen_piece o ho).2 _ hz.2).1
  exact ⟨rfl, hz, h.isRegularPoint_tube_iff.2 ⟨hz.1, h1⟩, h.chart_tube_eq hz.1 h1.1⟩

/-- **Products of lifts** with the times of the tube. -/
private theorem exists_tubeLift [Nonempty A'.Index] (hPQ : h.IsStatic r P Q) {V : Set M}
    (l : SpinLift Q V) : ∃ (L : SpinLift P {y | y.1 ∈ h.tubeTimes ∧ y.2 ∈ V})
      (a : Z.atlas.Index × Set (Coord 4) → A'.Index × Set (Coord 3)),
        L.IsPulled l a (fun _ => spacePart) ∧ (∀ p, ∀ o ∈ l.pieces, h.tubePiece p o ∈ L.pieces) ∧
          ∀ q ∈ L.pieces, ∃ p, h.tubePiece p (a q) = q := by
  have : Nonempty TubePart := ⟨.neck⟩
  let s : Set (Z.atlas.Index × Set (Coord 4)) := {q | ∃ p, ∃ o ∈ l.pieces, h.tubePiece p o = q}
  choose! p a ha hpa using fun (q : Z.atlas.Index × Set (Coord 4)) (hq : q ∈ s) => hq
  obtain ⟨L, hL, hLl⟩ := l.exists_isPulled (P := P) (R := {y | y.1 ∈ h.tubeTimes ∧ y.2 ∈ V})
    (a := a) (e := fun _ => spacePart) (s := s)
    (fun q hq => ⟨by
      rw [← hpa q hq]
      exact ((p q).isOpen_times.prod (l.isOpen_piece _ (ha q hq)).1).preimage
        timeEquiv.symm.continuous, fun z hz => by
      obtain ⟨-, h1, h2, h3⟩ := h.chart_tubePiece (ha q hq) (hpa q hq) hz
      exact h3 ▸ ⟨h2, ⟨_, _, h1.1, rfl⟩, ((l.isOpen_piece _ (ha q hq)).2 _ h1.2).2⟩⟩)
    (by
      rintro ⟨_, m⟩ ⟨⟨p, t, ht, rfl⟩, hm⟩
      obtain ⟨o, ho, x, hx, rfl⟩ := l.exists_piece m hm
      exact ⟨_, ⟨p, o, ho, rfl⟩, timeCons t x, ⟨ht, hx⟩, h.chart_tube ht
        ((l.isOpen_piece o ho).2 x hx).1.1⟩)
    ha (fun _ _ => (continuous_snd.comp timeEquiv.symm.continuous).continuousOn)
    (fun q hq z hz => (h.chart_tubePiece (ha q hq) (hpa q hq) hz).2.1.2)
    fun q hq q' hq' z hz z' hz' e => by
      obtain ⟨h1, -, h2, h3⟩ := h.chart_tubePiece (ha q hq) (hpa q hq) hz
      obtain ⟨h1', -, h2', h3'⟩ := h.chart_tubePiece (ha q' hq') (hpa q' hq') hz'
      refine ⟨congrArg Prod.snd (h3.symm.trans (e.trans h3')), ?_⟩
      rw [← h1, ← h1'] at e ⊢
      exact hPQ rfl rfl (h1 ▸ h2) (h1' ▸ h2') e
  exact ⟨L, a, hLl, fun p o ho => hL.ge ⟨p, o, ho, rfl⟩, fun q hq => ⟨p q, hpa q (hL.le hq)⟩⟩

/-- Charts of the composite over the slice are charts of the neck. -/
private theorem exists_tube_eq {b : Z.atlas.Index} {z : Coord 4} (hz : z ∈ Z.atlas.domain b)
    (e : (Z.atlas.chart b z).1 = h.middle 0) :
    ∃ i x, h.tube .neck i = b ∧ x ∈ A'.domain i ∧ timeCons 0 x = z := by
  obtain ⟨b | b | i, rfl⟩ := h.index.surjective b
  · rw [h.isPart_early.chart_eq b (h.isPart_early.domain_eq b ▸ hz)] at e
    exact absurd e (h.early_lt _).ne
  · rw [h.isPart_late.chart_eq b (h.isPart_late.domain_eq b ▸ hz)] at e
    exact absurd e (h.lt_late _).ne'
  · obtain ⟨h1, h2⟩ := (h.domain_tube (p := .neck)).le hz
    have h3 := (congrArg Prod.fst (h.chart_tube_eq (p := .neck) h1 h2)).symm.trans e
    have h4 : z 0 = 0 := by
      rcases h.time_eq_time (p := .neck) (q := .neck) (A'.chart i (spacePart z)) h1
        (t' := 0) (by exact ⟨by norm_num, by norm_num⟩) h3 with h4 | h4
      exacts [h4.2, h4.2.2]
    exact ⟨i, spacePart z, rfl, h2, h4 ▸ timeEquiv.apply_symm_apply z⟩

/-- **The slice of a lift.** -/
private theorem exists_sliceLift [Nonempty A'.Index] (hr : IsChartChoice A' r)
    (hPQ : h.IsStatic r P Q) (L : SpinLift P (U₃ \ (S₃ ∪ w₃))) :
    ∃ (l : SpinLift Q (U' \ (S' ∪ w')))
      (a : A'.Index × Set (Coord 3) → A'.Index × Set (Coord 4)),
        l.IsPulled L (fun o => (h.tube .neck (a o).1, (a o).2)) (fun _ => timeCons 0) ∧
          ∀ o ∈ l.pieces, r (a o).1 = o.1 := by
  have h0 : (0 : ℝ) ∈ TubePart.neck.times := ⟨by norm_num, by norm_num⟩
  let s : Set (A'.Index × Set (Coord 3)) := {o | ∃ b : A'.Index × Set (Coord 4),
    (h.tube .neck b.1, b.2) ∈ L.pieces ∧ (r b.1, timeCons 0 ⁻¹' b.2) = o}
  choose! a ha hao using fun (o : A'.Index × Set (Coord 3)) (ho : o ∈ s) => ho
  have h1 {o} (ho : o ∈ s) : r (a o).1 = o.1 := congrArg Prod.fst (hao o ho)
  have h2 {o} (ho : o ∈ s) {x} (hx : x ∈ o.2) : timeCons 0 x ∈ (a o).2 := by
    rw [← hao o ho] at hx
    exact hx
  have h3 {o} (ho : o ∈ s) {x} (hx : x ∈ o.2) : A'.IsRegularPoint (a o).1 x := by
    have h3 : Z.atlas.IsRegularPoint (h.tube .neck (a o).1) (timeCons 0 x) :=
      ((L.isOpen_piece _ (ha o ho)).2 _ (h2 ho hx)).1
    exact (h.isRegularPoint_tube_iff.1 h3).2
  have h4 {o} (ho : o ∈ s) {x} (hx : x ∈ o.2) :
      Z.atlas.chart (h.tube .neck (a o).1) (timeCons 0 x) = (h.middle 0, A'.chart o.1 x) := by
    rw [h.chart_tube h0 (h3 ho hx).1, ← h1 ho, hr.chart_eq _ (h3 ho hx).1]
    rfl
  have h5 {m : M} : (h.middle 0, m) ∈ U₃ \ (S₃ ∪ w₃) ↔ m ∈ U' \ (S' ∪ w') := by
    obtain ⟨h5, h6, h7⟩ := h.mem_marked_tube (m := m) h0
    exact and_congr h5 (not_congr (or_congr h6 h7))
  obtain ⟨l, hl, hlL⟩ := L.exists_isPulled (P := Q) (R := U' \ (S' ∪ w')) (s := s)
    (a := fun o => (h.tube .neck (a o).1, (a o).2)) (e := fun _ => timeCons 0)
    (fun o ho => ⟨by
      rw [← hao o ho]
      exact (L.isOpen_piece _ (ha o ho)).1.preimage
        (timeEquiv.continuous.comp (Continuous.prodMk_right 0)), fun x hx => ⟨by
      rw [← h1 ho, hr.isRegularPoint_iff]
      exact h3 ho hx, h5.1 (h4 ho hx ▸ ((L.isOpen_piece _ (ha o ho)).2 _ (h2 ho hx)).2)⟩⟩)
    (fun m hm => by
      obtain ⟨q, hq, z, hz, e⟩ := L.exists_piece _ (h5.2 hm)
      obtain ⟨i, x, hi, hx, rfl⟩ := h.exists_tube_eq ((L.isOpen_piece q hq).2 z hz).1.1
        (congrArg Prod.fst e)
      refine ⟨(r i, timeCons 0 ⁻¹' q.2), ⟨(i, q.2), hi ▸ hq, rfl⟩, x, hz,
        (hr.chart_eq i hx).trans ?_⟩
      rw [← hi, h.chart_tube h0 hx] at e
      exact congrArg Prod.snd e)
    ha (fun _ _ => (timeEquiv.continuous.comp (Continuous.prodMk_right 0)).continuousOn)
    (fun o ho x hx => h2 ho hx) fun o ho o' ho' x hx y hy e => by
      have h6 {o} (ho : o ∈ s) : r (a o).1 = r o.1 := by
        rw [← h1 ho, hr.apply_apply]
      have h7 : Z.atlas.chart (h.tube .neck (a o).1) (timeCons 0 x) =
          Z.atlas.chart (h.tube .neck (a o').1) (timeCons 0 y) := by
        rw [h4 ho hx, h4 ho' hy, e]
      exact ⟨h7, (hPQ (h6 ho) (h6 ho') (h.isRegularPoint_tube (h3 ho hx) h0)
        (h.isRegularPoint_tube (h3 ho' hy) h0) h7).symm⟩
  exact ⟨l, a, hlL, fun o ho => h1 (hl.le ho)⟩

/-- Without points there is a lift without pieces. -/
private def emptyLift {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsEmpty W] {S : Set W} {A : BifoldAtlas n I W S} (P : BifoldBundle A)
    (R : Set W) : SpinLift P R where
  pieces := ∅
  isOpen_piece _ hp := hp.elim
  exists_piece m := isEmptyElim m
  lift _ _ _ _ := 0
  liftsRotation _ hp := hp.elim
  lift_comp _ hp := hp.elim
  continuousOn_lift _ hp := hp.elim

/-- **The slice of a marking.** -/
theorem exists_slice (hw : ∀ m ∈ (w' ∩ U') \ S', IsCodimTwoAt 3 (U' \ S') w' m)
    (hr : IsChartChoice A' r) (hPQ : h.IsStatic r P Q) {L : SpinLift P (U₃ \ (S₃ ∪ w₃))}
    (hL : L.IsMarking U₃ w₃) :
    ∃ (l : SpinLift Q (U' \ (S' ∪ w')))
      (L' : SpinLift P {y | y.1 ∈ h.tubeTimes ∧ y.2 ∈ U' \ (S' ∪ w')}), l.IsMarking U' w' ∧
        L'.IsCompatible L {y | y.1 ∈ h.tubeTimes ∧ y.2 ∈ U' \ (S' ∪ w')} (fun _ _ => 1) ∧
          (∀ q ∈ L'.pieces, ∃ p i, h.tube p i = q.1) ∧
            (∀ p, ∀ o ∈ l.pieces, h.tubePiece p o ∈ L'.pieces) ∧
              ∀ p p', ∀ o ∈ l.pieces, ∀ o' ∈ l.pieces, ∀ z ∈ (h.tubePiece p o).2,
                ∀ z' ∈ (h.tubePiece p' o').2,
                  Z.atlas.chart (h.tube p o.1) z = Z.atlas.chart (h.tube p' o'.1) z' →
                    L'.lift (h.tubePiece p o) (h.tubePiece p' o') z z' =
                      l.lift o o' (spacePart z) (spacePart z') := by
  rcases isEmpty_or_nonempty M
  · exact ⟨emptyLift _ _, emptyLift _ _, ⟨rfl, fun m => isEmptyElim m⟩, ⟨fun _ _ _ _ => 0,
      fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩, fun _ h => h.elim,
        fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩
  have : Nonempty A'.Index := ⟨(A'.exists_chart (Classical.arbitrary M)).choose⟩
  obtain ⟨l, a, hl, hra⟩ := h.exists_sliceLift hr hPQ L
  obtain ⟨L', b, hL', h1, h2⟩ := h.exists_tubeLift hPQ l
  have h0 : (0 : ℝ) ∈ TubePart.neck.times := ⟨by norm_num, by norm_num⟩
  have h3 : L'.IsCompatible L {y | y.1 = h.middle 0} fun _ _ => 1 := by
    refine (hL'.trans hl).isCompatible L.isPulled_refl (isCompatible_refl L (T := univ))
      fun q hq q' hq' z hz z' hz' e hm => ?_
    obtain ⟨p, hp⟩ := h2 q hq
    obtain ⟨h3, h4, h5, h6⟩ := h.chart_tubePiece (hL'.mem_pieces hq) hp hz
    have h4 := ((l.isOpen_piece _ (hL'.mem_pieces hq)).2 _ h4.2).1
    have h7 := hra _ (hL'.mem_pieces hq)
    have h8 : A'.IsRegularPoint (a (b q)).1 (spacePart z) := by
      rwa [← hr.isRegularPoint_iff, h7]
    have h9 := h.isRegularPoint_tube h8 h0
    have h10 : Z.atlas.chart q.1 z =
        Z.atlas.chart (h.tube .neck (a (b q)).1) (timeCons 0 (spacePart z)) := by
      rw [h.chart_tube h0 h8.1, ← hr.chart_eq _ h8.1, h7]
      exact Prod.ext hm (congrArg Prod.snd h6 :)
    refine ⟨h10.symm.trans e, trivial, ?_⟩
    rw [id, id, mul_one, mul_one, ← P.transition_comp q.1 _ q'.1 z _ z' h5 h9
      ((L.isOpen_piece q' hq').2 z' hz').1 h10 (h10.symm.trans e)]
    have h11 := hPQ (p := p) (q := .neck) (i := (b q).1) (j := (a (b q)).1) (i' := (b q).1)
      (j' := (b q).1) rfl (by rw [← h7, hr.apply_apply]) (h3 ▸ h5) h9 (h3 ▸ h10)
    rw [← h3, h11]
    exact (congrArg _ (Q.transition_self _ _ h4)).trans (mul_one _)
  have h4 : L'.IsCompatible L {y | y.1 ∈ h.tubeTimes ∧ y.2 ∈ U' \ (S' ∪ w')} fun _ _ => 1 := by
    refine isCompatible_of_homotopy (isBundleIso_refl P) (isOpen_of_spinLift L')
      (subset_inter Subset.rfl ?_) h3 (h := fun q : ℝ × (ℝ × M) =>
        ((1 - q.1) • q.2.1 + q.1 • h.middle 0, q.2.2)) (by fun_prop) ?_ (by simp) (by simp)
    · rintro ⟨_, m⟩ ⟨⟨p, t, ht, rfl⟩, hm⟩
      obtain ⟨h5, h6, h7⟩ := h.mem_marked_tube (m := m) ht
      exact ⟨h5.2 hm.1, fun h8 => hm.2 (h8.imp h6.1 h7.1)⟩
    · rintro ⟨s, u, m⟩ ⟨hs, hu, hm⟩
      exact ⟨h.convex_tubeTimes hu ⟨.neck, 0, h0, rfl⟩ (sub_nonneg.2 hs.2) hs.1
        (sub_add_cancel _ _), hm⟩
  have h5 {o} (ho : o ∈ l.pieces) : r o.1 = o.1 := by rw [← hra o ho, hr.apply_apply]
  have h6 (p) {o} (ho : o ∈ l.pieces) : b (h.tubePiece p o) = o := by
    have h6 := hL'.mem_pieces (h1 p o ho)
    obtain ⟨p', hp'⟩ := h2 _ (h1 p o ho)
    obtain ⟨rfl, h7⟩ := h.eq_of_tube_eq hr (congrArg Prod.fst hp')
    obtain ⟨t, ht⟩ := p'.nonempty_inner
    have ht := p'.inner_subset ht
    refine Prod.ext ((h5 h6).symm.trans (h7.trans (h5 ho))) (Set.ext fun x => ?_)
    have h8 := Set.ext_iff.1 (congrArg Prod.snd hp') (timeCons t x)
    exact ⟨fun hx => (h8.1 ⟨ht, hx⟩).2, fun hx => (h8.2 ⟨ht, hx⟩).2⟩
  refine ⟨l, L', ⟨rfl, fun m hm => ⟨hw m hm, fun N hN hmN hNU K hu => ?_⟩⟩, h4, fun q hq => ?_, h1,
    fun p p' o ho o' ho' z hz z' hz' e => ?_⟩
  rotate_left
  · obtain ⟨p, hp⟩ := h2 q hq
    exact ⟨p, _, congrArg Prod.fst hp⟩
  · rw [hL'.lift_eq (h1 p o ho) (h1 p' o' ho') hz hz' e, h6 p ho, h6 p' ho']
  obtain ⟨K', b', hK', -, h5⟩ := h.exists_tubeLift hPQ K
  have h6 : ∀ y ∈ {y : ℝ × M | y.1 ∈ h.tubeTimes ∧ y.2 ∈ N} \ w₃,
      y.1 ∈ h.tubeTimes ∧ y.2 ∈ N \ w' := by
    rintro ⟨_, m⟩ ⟨⟨⟨p, t, ht, rfl⟩, hm⟩, hw⟩
    exact ⟨⟨p, t, ht, rfl⟩, hm, fun h6 => hw ((h.mem_marked_tube ht).2.2.2 h6)⟩
  have h7 : L'.IsCompatible K' ({y : ℝ × M | y.1 ∈ h.tubeTimes ∧ y.2 ∈ N} \ w₃) fun _ _ => 1 := by
    refine hL'.isCompatible hK' hu fun q hq q' hq' z hz z' hz' e hy => ?_
    obtain ⟨p, hp⟩ := h2 q hq
    obtain ⟨p', hp'⟩ := h5 q' hq'
    obtain ⟨h7, -, h8, h9⟩ := h.chart_tubePiece (hL'.mem_pieces hq) hp hz
    obtain ⟨h7', -, h8', h9'⟩ := h.chart_tubePiece (hK'.mem_pieces hq') hp' hz'
    have h10 := (h6 _ hy).2
    rw [h9] at h10
    refine ⟨congrArg Prod.snd (h9.symm.trans (e.trans h9')), h10, congrArg (· * 1) ?_⟩
    rw [← h7, ← h7'] at e ⊢
    exact hPQ rfl rfl (h7 ▸ h8) (h7' ▸ h8') e
  have h8 : {y : ℝ × M | y.1 ∈ h.tubeTimes ∧ y.2 ∈ N} \ w₃ ⊆
      {y | y.1 ∈ h.tubeTimes ∧ y.2 ∈ U' \ (S' ∪ w')} := fun y hy => ⟨(h6 y hy).1,
    (hNU (h6 y hy).2.1).1, fun h8 => h8.elim (hNU (h6 y hy).2.1).2 (h6 y hy).2.2⟩
  have h9 := isCompatible_trans (isBundleIso_refl P) h8 (isCompatible_mono h8
    (isCompatible_symm (isBundleIso_refl P) h4)) h7
  obtain ⟨h10, h11, h12⟩ := h.mem_marked_tube (m := m) h0
  refine (hL.2 (h.middle 0, m) ⟨⟨h12.2 hm.1.1, h10.2 hm.1.2⟩, fun h13 => hm.2 (h11.1 h13)⟩).2 _
    (isOpen_of_spinLift K') ⟨⟨.neck, 0, h0, rfl⟩, hmN⟩ ?_ K' (by simpa using h9)
  rintro ⟨_, m⟩ ⟨⟨p, t, ht, rfl⟩, hm⟩
  obtain ⟨h13, h14, -⟩ := h.mem_marked_tube (m := m) ht
  exact ⟨h13.2 (hNU hm).1, fun h15 => (hNU hm).2 (h14.1 h15)⟩

end FurtherProofs.FoamMaps.Composite
