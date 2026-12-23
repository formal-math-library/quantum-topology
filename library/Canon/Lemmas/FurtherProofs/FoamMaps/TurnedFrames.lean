/-
Bifold bundles in other frames.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Carried
import Canon.Lemmas.FurtherProofs.FoamMaps.UnionAtlas
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange

/-!
# Bifold bundles in other frames

A bifold bundle is given by its changes of frames in the charts of an atlas.  The frames may be
turned by rotations which are smooth on the charts.  So every marked connection is isomorphic to one
with the same frames and lifts in all copies of one chart.

## Main definition

* `InstantonWeb.BifoldBundle.turn`: a bundle in other frames.

## Main result

* `InstantonWeb.MarkedConnection.exists_isReduced`: such frames and lifts exist.
-/

open scoped ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open FurtherProofs.Orbifold.Official (exists_isFrameChange)

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}

section Turn

variable (P : BifoldBundle A) {τ : FrameZeroForm A} (hs : ∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i))
  (hr : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x))

/-- The bundle `P` in the frames turned by `τ`. -/
def InstantonWeb.BifoldBundle.turn : BifoldBundle A where
  transition i j x y := τ j y * P.transition i j x y * star (τ i x)
  isRotation i j x y hx hy e := isRotation_mul (isRotation_mul (hr j y hy.1)
    (P.isRotation i j x y hx hy e)) (isRotation_star (hr i x hx.1))
  transition_self i x hx := by
    rw [P.transition_self i x hx, mul_one, mul_star_of_isRotation (hr i x hx.1)]
  transition_comp i j l x y z hx hy hz e e' := by
    rw [← P.transition_comp i j l x y z hx hy hz e e']
    simp only [mul_assoc]
    rw [← mul_assoc (star (τ j y)), (hr j y hy.1).1, one_mul]
  exists_extension i j U ψ hl := by
    obtain ⟨h, hh, he⟩ := P.exists_extension i j U ψ hl
    exact ⟨fun r => τ j (ψ r) * h r * star (τ i r), (((hs j).comp hl.2.2.2.1 hl.2.2.1).clm_comp
      hh).clm_comp (contDiff_star.comp_contDiffOn ((hs i).mono hl.2.1)), fun r hr hf => by
        rw [← he r hr hf]⟩
  nontrivial_action i x hx s hs' h1 hsx hst U h hU hxU hh he h0 := by
    have hm := A.stable_domain i s hs'
    refine P.nontrivial_action i x hx s hs' h1 hsx hst (U ∩ A.domain i)
      (fun r => star (τ i (signAct s r)) * h r * τ i r) (hU.inter (A.isOpen_domain i)) ⟨hxU, hx⟩
      (((contDiff_star.continuous.comp_continuousOn ((hs i).continuousOn.comp
        (contDiff_signAct s).continuous.continuousOn fun r hr => hm hr.2)).mul
        (hh.mono inter_subset_left)).mul ((hs i).continuousOn.mono inter_subset_right))
      (fun r hrU hreg => ?_) ?_
    · rw [he r hrU.1 hreg]
      simp only [mul_assoc]
      rw [(hr i r hrU.2).1, mul_one, ← mul_assoc, (hr i _ (hm hrU.2)).1, one_mul]
    · rw [h0, hsx, mul_one, (hr i x hx).1]

theorem InstantonWeb.BifoldBundle.isBundleIso_turn : P.IsBundleIso (P.turn hs hr) τ :=
  ⟨hs, hr, fun i j x y hx _ _ => by
    rw [BifoldBundle.turn, mul_assoc, (hr i x hx.1).1, mul_one]⟩

end Turn

namespace InstantonWeb.BifoldAtlas.IsCopy

variable {A' A'' : BifoldAtlas n I M S} {i : A.Index} {j : A'.Index}

theorem refl (i : A.Index) : A.IsCopy A i i :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem symm (h : A.IsCopy A' i j) : A'.IsCopy A j i :=
  ⟨h.axes_eq.symm, h.domain_eq.symm, h.domain_eq ▸ h.eqOn_chart.symm⟩

theorem trans {k : A''.Index} (h : A.IsCopy A' i j) (h' : A'.IsCopy A'' j k) : A.IsCopy A'' i k :=
  ⟨h.axes_eq.trans h'.axes_eq, h.domain_eq.trans h'.domain_eq, fun _ hx =>
    (h.eqOn_chart hx).trans (h'.eqOn_chart (h.domain_eq ▸ hx))⟩

theorem isRegularPoint (h : A.IsCopy A' i j) {x : Coord n} (hx : A.IsRegularPoint i x) :
    A'.IsRegularPoint j x :=
  ⟨h.domain_eq ▸ hx.1, h.axes_eq ▸ hx.2⟩

/-- Changes of charts between copies. -/
theorem isLift {i i' j j' : A.Index} (h : A.IsCopy A i i') (h' : A.IsCopy A j j')
    {V : Set (Coord n)} {ψ : Coord n → Coord n} (hψ : A.IsLift i j V ψ) : A.IsLift i' j' V ψ :=
  ⟨hψ.1, h.domain_eq ▸ hψ.2.1, h'.domain_eq ▸ hψ.2.2.1, hψ.2.2.2.1, fun r hr =>
    (h'.eqOn_chart (hψ.2.2.1 hr)).symm.trans
      ((hψ.2.2.2.2 r hr).trans (h.eqOn_chart (hψ.2.1 hr)))⟩

end InstantonWeb.BifoldAtlas.IsCopy

/-- **The frames and lifts in copies of one chart** may be made the same. -/
theorem InstantonWeb.MarkedConnection.exists_isReduced (c : MarkedConnection A U w) :
    ∃ c' τ, c.IsIso c' τ ∧ c'.IsReduced := by
  -- one chart of each kind
  obtain ⟨r, hr, hrr⟩ : ∃ r : A.Index → A.Index, (∀ i, A.IsCopy A i (r i)) ∧
      ∀ {i j}, A.IsCopy A i j → r i = r j :=
    let s : Setoid A.Index := ⟨A.IsCopy A, .refl, .symm, .trans⟩
    ⟨fun i => (Quotient.mk s i).out, fun i => (Quotient.mk_out (s := s) i).symm, fun h =>
      congrArg Quotient.out (Quotient.sound (s := s) h)⟩
  have hl (i) : A.IsLift i (r i) (A.domain i) id :=
    ⟨A.isOpen_domain i, Subset.rfl, (hr i).domain_eq ▸ mapsTo_id _, contDiff_id.contDiffOn,
      fun x hx => ((hr i).eqOn_chart hx).symm⟩
  choose τ hτ using fun i => exists_isFrameChange c.bundle (hl i)
  obtain ⟨⟨Q, B, hB, L, hL⟩, hQ, hc⟩ := exists_isIso_carried c
    (c.bundle.isBundleIso_turn (fun i => (hτ i).contDiffOn) fun i x hx => (hτ i).isRotation hx)
  have hQ (i j x y) : Q.transition i j x y =
      τ j y * c.bundle.transition i j x y * star (τ i x) := by
    rw [show Q = _ from hQ, BifoldBundle.turn]
  have h1 {i j : A.Index} (h : A.IsCopy A i j) {x} (hx : A.IsRegularPoint i x) :
      Q.transition i j x x = 1 := by
    have hx' := h.isRegularPoint hx
    have hri := (hr i).isRegularPoint hx
    rw [hQ, (hτ i).apply_eq hx.1 hx.2, (hτ j).apply_eq hx'.1 hx'.2, ← hrr h]
    show c.bundle.transition j (r i) x x * _ * star (c.bundle.transition i (r i) x x) = 1
    rw [c.bundle.transition_comp i j (r i) x x x hx hx' hri (h.eqOn_chart hx.1)
      ((h.eqOn_chart hx.1).symm.trans ((hr i).eqOn_chart hx.1)),
      mul_star_of_isRotation (c.bundle.isRotation i (r i) x x hx hri ((hr i).eqOn_chart hx.1))]
  have h2 {i i' j j' : A.Index} (h : A.IsCopy A i i') (h' : A.IsCopy A j j') {x y}
      (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y) (e : A.chart i x = A.chart j y) :
      Q.transition i j x y = Q.transition i' j' x y := by
    have hx' := h.isRegularPoint hx
    have hy' := h'.isRegularPoint hy
    have e1 := (h.eqOn_chart hx.1).symm.trans e
    rw [← Q.transition_comp i' j j' x y y hx' hy hy' e1 (h'.eqOn_chart hy.1), h1 h' hy, one_mul,
      ← Q.transition_comp i i' j x x y hx hx' hy (h.eqOn_chart hx.1) e1, h1 h hx, mul_one]
  -- the pieces of the charts `r i`
  let K : Set (A.Index × Set (Coord n)) :=
    {q | r q.1 = q.1 ∧ ∃ p ∈ L.pieces, A.IsCopy A p.1 q.1 ∧ p.2 = q.2}
  have hK (q) : ∃ p, q ∈ K → p ∈ L.pieces ∧ A.IsCopy A p.1 q.1 ∧ p.2 = q.2 := by
    by_cases hq : q ∈ K
    exacts [hq.2.imp fun p hp _ => hp, ⟨q, fun h => absurd h hq⟩]
  choose s hs using hK
  have hreg {q} (hq : q ∈ K) {x} (hx : x ∈ q.2) : x ∈ (s q).2 ∧ A.IsRegularPoint (s q).1 x ∧
      A.chart (s q).1 x = A.chart q.1 x := by
    obtain ⟨hp, h, e⟩ := hs q hq
    have hx' := ((L.isOpen_piece _ hp).2 x (e ▸ hx)).1
    exact ⟨e ▸ hx, hx', h.eqOn_chart hx'.1⟩
  have hch {q q'} (hq : q ∈ K) (hq' : q' ∈ K) {x y} (hx : x ∈ q.2) (hy : y ∈ q'.2)
      (e : A.chart q.1 x = A.chart q'.1 y) : A.chart (s q).1 x = A.chart (s q').1 y :=
    (hreg hq hx).2.2.trans (e.trans (hreg hq' hy).2.2.symm)
  let L' : SpinLift Q (U \ (S ∪ w)) :=
    { pieces := K
      isOpen_piece := fun q hq => ⟨(hs q hq).2.2 ▸ (L.isOpen_piece _ (hs q hq).1).1, fun x hx =>
        ⟨(hs q hq).2.1.isRegularPoint (hreg hq hx).2.1, (hreg hq hx).2.2 ▸
          ((L.isOpen_piece _ (hs q hq).1).2 x (hreg hq hx).1).2⟩⟩
      exists_piece := fun m hm => by
        obtain ⟨p, hp, x, hx, e⟩ := L.exists_piece m hm
        exact ⟨(r p.1, p.2), ⟨(hrr (hr p.1)).symm, p, hp, hr p.1, rfl⟩, x, hx,
          ((hr p.1).eqOn_chart ((L.isOpen_piece p hp).2 x hx).1.1).symm.trans e⟩
      lift := fun q q' => L.lift (s q) (s q')
      liftsRotation := fun q hq q' hq' x hx y hy e => by
        rw [← h2 (hs q hq).2.1 (hs q' hq').2.1 (hreg hq hx).2.1 (hreg hq' hy).2.1
          (hch hq hq' hx hy e)]
        exact L.liftsRotation _ (hs q hq).1 _ (hs q' hq').1 x (hreg hq hx).1 y (hreg hq' hy).1
          (hch hq hq' hx hy e)
      lift_comp := fun q hq q' hq' o ho x hx y hy z hz e e' =>
        L.lift_comp _ (hs q hq).1 _ (hs q' hq').1 _ (hs o ho).1 x (hreg hq hx).1 y (hreg hq' hy).1 z
          (hreg ho hz).1 (hch hq hq' hx hy e) (hch hq' ho hy hz e')
      continuousOn_lift := fun q hq q' hq' V ψ hψ => by
        obtain ⟨h3, h4, e⟩ := hs q hq
        obtain ⟨h3', h4', e'⟩ := hs q' hq'
        rw [← e, ← e']
        exact L.continuousOn_lift _ h3 _ h3' V ψ (h4.symm.isLift h4'.symm hψ) }
  have hL' : L.IsCompatible L' (U \ (S ∪ w)) fun _ _ => 1 := by
    refine ⟨fun p q => L.lift p (s q), fun p hp q hq x hx y hy e _ => ?_,
      fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' _ => ?_,
      fun p hp q hq V ψ hψ => ?_⟩
    · have e1 := e.trans (hreg hq hy).2.2.symm
      rw [mul_one, ← h2 (.refl _) (hs q hq).2.1 ((L.isOpen_piece p hp).2 x hx).1
        (hreg hq hy).2.1 e1]
      exact L.liftsRotation p hp _ (hs q hq).1 x hx y (hreg hq hy).1 e1
    · have e1 := e'.trans (hreg hq hy).2.2.symm
      have e2 := e''.trans (hreg hq' hy').2.2.symm
      exact (L.lift_comp p hp p' hp' _ (hs q' hq').1 x hx x' hx' y' (hreg hq' hy').1 e
        (e.symm.trans e2)).trans (L.lift_comp p hp _ (hs q hq).1 _ (hs q' hq').1 x hx y
          (hreg hq hy).1 y' (hreg hq' hy').1 e1 (e1.symm.trans e2)).symm
    · obtain ⟨h3, h4, e⟩ := hs q hq
      rw [← e]
      exact (L.continuousOn_lift p hp _ h3 V ψ ((BifoldAtlas.IsCopy.refl _).isLift h4.symm
        hψ)).mono fun x hx => ⟨hx.1, hx.2.1⟩
  refine ⟨⟨Q, B, hB, L', isMarking_of_carried (isBundleIso_refl Q) hL' hL⟩, _, isIso_trans hc
    ⟨isBundleIso_refl Q, carries_refl B, hL'⟩, fun h hx => h1 h hx, fun {p q} x hp hq h h' hx => ?_⟩
  obtain rfl : p = q := Prod.ext (hp.1.symm.trans ((hrr h).trans hq.1)) h'
  exact lift_self L' hp hx
