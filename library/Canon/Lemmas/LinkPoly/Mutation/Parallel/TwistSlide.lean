/-
Twists of two parallel strands of a doubled code slide along the strand beneath.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.CableSlide
import Canon.Lemmas.LinkPoly.Mutation.Parallel.DoubleCircle
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Layering
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TwistCommute
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TwistOutside

/-!
# Twists slide along doubled strands

In a doubled code the two copies of a strand run beside each other through square grids of
crossings.  A crossing put between them on one side of a grid or at one end of an arc has the same
value at the other, wherever the code on that side of the circle lies in a larger one.  So a
twist at one end of an arc inside, or outside, can be exchanged for a twist at its other end.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.CarriesDoubledSide`: a diagram with one side of a doubled code.

## Main statements

* `LinkPoly.Mutation.MarkedCode.value_twist_doubled_outside`: the slide outside.
* `LinkPoly.Mutation.MarkedCode.value_twist_doubled_inside`,
  `LinkPoly.Mutation.MarkedCode.value_twist_twist_doubled_inside`: the slide inside.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

namespace MarkedCode

variable (T : MarkedCode 4) (b : Bool)

/-- Two darts at the beginnings of the two copies on the side `d` of a grid, or at a mark, in
their order from that side. -/
def IsSidePair (d : T.code.Dart) (u v : T.doubled.code.Dart) : Prop :=
  T.code.cableCoord T.doubleMult u = (d, T.code.copyNumber T.doubleMult d 1, 0) ∧
    T.code.cableCoord T.doubleMult v = (d, T.code.copyNumber T.doubleMult d 0, 0)

/-- The diagram `X` contains the crossings and arcs of the doubled code of `T` on the side `b`
through the map `g` of darts. -/
structure CarriesDoubledSide (X : Σ D : PD, D.Orientation)
    (g : T.doubled.code.Dart → X.1.Dart) : Prop where
  /-- The arcs on the side. -/
  edge : ∀ x, T.doubled.region x = some b → X.1.edge (g x) = g (T.doubled.code.edge x)
  /-- The turns at the crossings on the side. -/
  rot : ∀ x, T.doubled.OnSide b x.1 → g (T.doubled.code.rot x) = X.1.rot (g x)
  /-- Different crossings stay different. -/
  fst_ne : ∀ x y, T.doubled.OnSide b x.1 → T.doubled.OnSide b y.1 → x.1 ≠ y.1 →
    (g x).1 ≠ (g y).1
  /-- The over strands. -/
  isOver : ∀ x, T.doubled.OnSide b x.1 → X.1.isOver (g x) = T.doubled.code.isOver x
  /-- The directions. -/
  out : ∀ x, T.doubled.region x = some b → X.2.out (g x) = T.doubled.ori.out x
  /-- The two copies are parallel. -/
  parallel : ∀ d u v, T.region d = some b → T.IsSidePair d u v →
    X.1.ParallelArcs X.2 (g u) (g v)

variable {T b}

/-- The copies off the circle are two. -/
theorem strandMult_of_region {d : T.code.Dart} (hd : T.region d = some b) :
    T.code.strandMult T.doubleMult d = 2 := by
  rw [strandMult_doubleMult, if_neg (by rw [hd]; simp)]

/-- The two numbers of copies. -/
theorem copyNumber_of_region {d : T.code.Dart} (hd : T.region d = some b) :
    T.code.copyNumber T.doubleMult d 0 = (if T.code.isOver d then 0 else 1) ∧
      T.code.copyNumber T.doubleMult d 1 = if T.code.isOver d then 1 else 0 := by
  simp [PD.copyNumber, strandMult_of_region hd]

/-- Every side off the circle has its pair. -/
theorem exists_isSidePair {d : T.code.Dart} (hd : T.region d = some b) :
    ∃ u v, T.IsSidePair d u v := by
  have hp : ∀ p, p < 2 → p < T.code.strandMult T.doubleMult d := fun p hp => by
    rwa [strandMult_of_region hd]
  exact ⟨_, _,
    PD.cableCoord_cableDart_cableEntry (T.inCable_doubleMult _) (hp 1 (by omega))
      (T.code.cableEntry_valid _ _ _ (T.inCable_doubleMult _) (hp 1 (by omega))),
    PD.cableCoord_cableDart_cableEntry (T.inCable_doubleMult _) (hp 0 (by omega))
      (T.code.cableEntry_valid _ _ _ (T.inCable_doubleMult _) (hp 0 (by omega)))⟩

/-- A crossing over a crossing on a side lies on that side. -/
theorem onSide_doubled {x : T.doubled.code.Dart} {c : T.code.Crossing} (hc : T.OnSide b c)
    (hx : (T.code.cableCoord T.doubleMult x).1.1 = c) : T.doubled.OnSide b x.1 := by
  have h : (T.code.cableTriple T.doubleMult x.1).1 = c := hx
  exact ⟨fun h' => hc.1 (h ▸ (T.isMarked_doubled_iff _).1 h'),
    (congrArg T.inner h).trans hc.2⟩

/-- The arcs of a pair lead to the pair at the other end. -/
theorem IsSidePair.edge {d : T.code.Dart} {u v : T.doubled.code.Dart} (hd : T.region d = some b)
    (h : T.IsSidePair d u v) :
    T.IsSidePair (T.code.edge d) (T.doubled.code.edge v) (T.doubled.code.edge u) := by
  obtain ⟨hu, hv⟩ := h
  obtain ⟨c0, c1⟩ := copyNumber_of_region hd
  obtain ⟨e0, e1⟩ := copyNumber_of_region (d := T.code.edge d) (b := b)
    (by rw [T.region_edge, hd])
  constructor
  · rw [T.cableCoord_doubled_edge v (by rw [hv]), hv]
    simp only [strandMult_of_region hd, c0, e1, Prod.mk.injEq, and_true, true_and]
    cases T.code.isOver d <;> cases T.code.isOver (T.code.edge d) <;> rfl
  · rw [T.cableCoord_doubled_edge u (by rw [hu]), hu]
    simp only [strandMult_of_region hd, c1, e0, Prod.mk.injEq, and_true, true_and]
    cases T.code.isOver d <;> cases T.code.isOver (T.code.edge d) <;> rfl

namespace CarriesDoubledSide

variable {X : Σ D : PD, D.Orientation} {g : T.doubled.code.Dart → X.1.Dart}
  (H : T.CarriesDoubledSide b X g)

include H

/-- Turning twice leads to the opposite dart. -/
theorem opp {x : T.doubled.code.Dart} (hx : T.doubled.OnSide b x.1) :
    g (T.doubled.code.opp x) = X.1.opp (g x) := by
  have h2 : ∀ i : ZMod 4, i + 1 + 1 = i + 2 := by decide
  have e : T.doubled.code.opp x = T.doubled.code.rot (T.doubled.code.rot x) :=
    Prod.ext rfl (h2 _).symm
  have e' : X.1.opp (g x) = X.1.rot (X.1.rot (g x)) := Prod.ext rfl (h2 _).symm
  rw [e, H.rot (T.doubled.code.rot x) hx, H.rot x hx, e']

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R} (ov : Bool)

/-- A crossing between the copies at the two ends of an arc has one value. -/
theorem homflyValue_edge (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {d : T.code.Dart}
    {u v u' v' : T.doubled.code.Dart} (hd : T.region d = some b) (h : T.IsSidePair d u v)
    (h' : T.IsSidePair (T.code.edge d) u' v') (hP : X.1.ParallelArcs X.2 (g u) (g v))
    (hP' : X.1.ParallelArcs X.2 (g u') (g v')) :
    homflyValue a z δ (inserted X hP ov) = homflyValue a z δ (inserted X hP' ov) := by
  obtain ⟨e1, e2⟩ := h.edge hd
  obtain rfl : u' = T.doubled.code.edge v :=
    T.code.cableCoord_injective _ (h'.1.trans e1.symm)
  obtain rfl : v' = T.doubled.code.edge u :=
    T.code.cableCoord_injective _ (h'.2.trans e2.symm)
  have hr : ∀ {x : T.doubled.code.Dart} {r : ℕ},
      T.code.cableCoord T.doubleMult x = (d, r, 0) → T.doubled.region x = some b := fun hx => by
    rw [T.region_doubled, hx, hd]
  refine (homflyValue_inserted_reverse hδ X hP hP.reverse ov).trans ?_
  exact congrArg _ (inserted_congr X _ hP' ov (H.edge v (hr h.2)) (H.edge u (hr h.1)))

/-- One push of a crossing between the copies through the grid. -/
theorem exists_push (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {d : T.code.Dart}
    (hs : T.OnSide b d.1) {s : ℕ} {u v : T.doubled.code.Dart}
    (hu : T.code.cableCoord T.doubleMult u = (d, T.code.copyNumber T.doubleMult d 1, s))
    (hv : T.code.cableCoord T.doubleMult v = (d, T.code.copyNumber T.doubleMult d 0, s))
    (hP : X.1.ParallelArcs X.2 (g u) (g v)) :
    ∃ hQ : X.1.ParallelArcs X.2 (g (T.doubled.code.opp v)) (g (T.doubled.code.opp u)),
      homflyValue a z δ (inserted X hP ov) = homflyValue a z δ (inserted X hQ ov) := by
  have hd : T.region d = some b := T.region_of_onSide hs
  obtain ⟨c, hc, hce, -, hov, hne⟩ := PD.exists_edge_rot_of_cableCoord (q := 0)
    (by rw [strandMult_of_region hd]; omega) hu hv
  subst hc
  have su : T.doubled.OnSide b c.1 :=
    onSide_doubled (x := T.doubled.code.rot c) hs (by rw [hu])
  have sv : T.doubled.OnSide b v.1 := onSide_doubled hs (by rw [hv])
  have h₂ : X.1.edge (X.1.rot (g v)) = g c := by
    rw [← H.rot v sv, H.edge _ (T.doubled.region_of_onSide (d := T.doubled.code.rot v) sv)]
    exact congrArg g hce
  have hbc : (g v).1 ≠ (g c).1 := H.fst_ne v c sv su hne
  have hout : X.2.out (X.1.rot (g c)) = X.2.out (g v) := by
    rw [← H.rot c su]
    exact hP.out_eq
  have hQ := PD.ParallelArcs.across (o := X.2) hbc h₂ hout
  have hP' : X.1.ParallelArcs X.2 (X.1.rot (g c)) (g v) :=
    PD.ParallelArcs.of_edge_rot hbc h₂ hout
  have e1 := H.opp sv
  have e2 : g (T.doubled.code.opp (T.doubled.code.rot c)) = X.1.opp (X.1.rot (g c)) := by
    rw [H.opp (x := T.doubled.code.rot c) su, H.rot c su]
  refine ⟨e1 ▸ e2 ▸ hQ, ?_⟩
  refine ((congrArg _ (inserted_congr X hP hP' ov (H.rot c su) rfl)).trans
    (homflyValue_inserted_push hδ X hbc h₂ ?_ hP' hQ ov)).trans
    (congrArg _ (inserted_congr X hQ _ ov e1.symm e2.symm))
  rw [H.isOver v sv, H.isOver c su]
  exact hov

/-- A crossing between the copies on two opposite sides of a grid has one value. -/
theorem homflyValue_opp (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {d : T.code.Dart}
    {u v u' v' : T.doubled.code.Dart} (hs : T.OnSide b d.1) (h : T.IsSidePair d u v)
    (h' : T.IsSidePair (T.code.opp d) u' v') (hP : X.1.ParallelArcs X.2 (g u) (g v))
    (hP' : X.1.ParallelArcs X.2 (g u') (g v')) :
    homflyValue a z δ (inserted X hP ov) = homflyValue a z δ (inserted X hP' ov) := by
  have hd : T.region d = some b := T.region_of_onSide hs
  have ho : T.region (T.code.opp d) = some b := T.region_of_onSide (d := T.code.opp d) hs
  have hr : T.region (T.code.rot d) = some b := T.region_of_onSide (d := T.code.rot d) hs
  obtain ⟨c0, c1⟩ := copyNumber_of_region hd
  obtain ⟨o0, o1⟩ := copyNumber_of_region ho
  have hov : T.code.isOver (T.code.opp d) = T.code.isOver d := by
    have key : ∀ (i : ZMod 4) (t : Bool), (decide (i + 2 = 1 ∨ i + 2 = 3) == t) =
        (decide (i = 1 ∨ i = 3) == t) := by decide
    rw [T.code.isOver_eq, T.code.isOver_eq]
    exact key d.2 _
  -- the first push ends inside the grid, one arc further the second one starts
  have cross : ∀ {w : T.doubled.code.Dart} {r : ℕ},
      T.code.cableCoord T.doubleMult w = (d, r, 0) →
      T.code.cableCoord T.doubleMult (T.doubled.code.edge (T.doubled.code.opp w)) = (d, r, 1) ∧
        X.1.edge (g (T.doubled.code.opp w)) =
          g (T.doubled.code.edge (T.doubled.code.opp w)) := by
    intro w r hw
    have hwlt := (T.code.cableCoord_lt T.doubleMult w).1
    rw [hw, strandMult_of_region hd] at hwlt
    simp only at hwlt
    have hc : T.code.cableCoord T.doubleMult (T.doubled.code.opp w) =
        (T.code.opp d, 1 - r, 1) := by
      rw [T.code.cableCoord_opp, hw]
      simp only [strandMult_of_region hd, strandMult_of_region hr]
    have sw : T.doubled.OnSide b (T.doubled.code.opp w).1 :=
      onSide_doubled (x := T.doubled.code.opp w) hs (by rw [hc]; rfl)
    refine ⟨?_, H.edge _ (T.doubled.region_of_onSide sw)⟩
    rw [T.code.cableCoord_edge_of_ne_zero _ _ (by rw [hc]; exact one_ne_zero), hc]
    simp only [T.code.opp_opp, T.code.strandMult_smooth, strandMult_of_region ho,
      strandMult_of_region (b := b) (d := T.code.rot (T.code.opp d))
        (T.region_of_onSide (d := T.code.rot (T.code.opp d)) hs),
      Prod.mk.injEq, true_and]
    exact ⟨by omega, trivial⟩
  obtain ⟨hQ, e⟩ := H.exists_push ov hδ hs h.1 h.2 hP
  obtain ⟨hu1, eu⟩ := cross h.1
  obtain ⟨hv1, ev⟩ := cross h.2
  have hQ1 : X.1.ParallelArcs X.2 (g (T.doubled.code.edge (T.doubled.code.opp u)))
      (g (T.doubled.code.edge (T.doubled.code.opp v))) := eu ▸ ev ▸ hQ.reverse
  obtain ⟨hQ2, e'⟩ := H.exists_push ov hδ hs hu1 hv1 hQ1
  refine e.trans (((homflyValue_inserted_reverse hδ X hQ hQ.reverse ov).trans
    (congrArg _ (inserted_congr X _ hQ1 ov eu ev))).trans (e'.trans ?_))
  refine congrArg _ (inserted_congr X hQ2 hP' ov (congrArg g ?_) (congrArg g ?_)) <;>
    refine T.code.cableCoord_injective _ ?_
  · rw [T.code.cableCoord_opp, hv1, h'.1]
    simp only [strandMult_of_region hd, strandMult_of_region hr, c0, o1, hov, Prod.mk.injEq,
      true_and]
    cases T.code.isOver d <;> simp
  · rw [T.code.cableCoord_opp, hu1, h'.2]
    simp only [strandMult_of_region hd, strandMult_of_region hr, c1, o0, hov, Prod.mk.injEq,
      true_and]
    cases T.code.isOver d <;> simp

omit H in
/-- A value at every pair on a side `d`. -/
def HasSideValue (g : T.doubled.code.Dart → X.1.Dart) (ov : Bool) (a : Rˣ) (z δ w : R)
    (d : T.code.Dart) : Prop :=
  ∀ u v, T.IsSidePair d u v → ∀ hP : X.1.ParallelArcs X.2 (g u) (g v),
    homflyValue a z δ (inserted X hP ov) = w

/-- The two ends of an arc have the same values. -/
theorem hasSideValue_edge (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (w : R) {d : T.code.Dart}
    (hd : T.region d = some b) :
    HasSideValue g ov a z δ w (T.code.edge d) ↔ HasSideValue g ov a z δ w d := by
  have he : T.region (T.code.edge d) = some b := by rw [T.region_edge, hd]
  obtain ⟨u, v, h⟩ := exists_isSidePair hd
  obtain ⟨u', v', h'⟩ := exists_isSidePair he
  exact ⟨fun k p q hpq hP => (H.homflyValue_edge ov hδ hd hpq h' hP
      (H.parallel _ _ _ he h')).trans (k _ _ h' _),
    fun k p q hpq hP => ((H.homflyValue_edge ov hδ hd h hpq (H.parallel _ _ _ hd h) hP).symm).trans
      (k _ _ h _)⟩

/-- The two sides of a grid have the same values. -/
theorem hasSideValue_opp (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (w : R) {d : T.code.Dart}
    (hs : T.OnSide b d.1) :
    HasSideValue g ov a z δ w (T.code.opp d) ↔ HasSideValue g ov a z δ w d := by
  have hd : T.region d = some b := T.region_of_onSide hs
  have he : T.region (T.code.opp d) = some b := T.region_of_onSide (d := T.code.opp d) hs
  obtain ⟨u, v, h⟩ := exists_isSidePair hd
  obtain ⟨u', v', h'⟩ := exists_isSidePair he
  exact ⟨fun k p q hpq hP => (H.homflyValue_opp ov hδ hs hpq h' hP
      (H.parallel _ _ _ he h')).trans (k _ _ h' _),
    fun k p q hpq hP => ((H.homflyValue_opp ov hδ hs h hpq (H.parallel _ _ _ hd h) hP).symm).trans
      (k _ _ h _)⟩

end CarriesDoubledSide

/-- The point after a first copy is the second copy of the same group. -/
theorem double_pair {p : ZMod 8} (hp : doubleCopy p = 1) :
    doubleGroup (p + 1) = doubleGroup p ∧ doubleCopy (p + 1) = 0 := by
  obtain ⟨h1, h2⟩ := (double_add_one p).1 (by omega)
  exact ⟨h1, by omega⟩

/-- The two copies at a mark can be twisted. -/
theorem canTwist_doubled {p : ZMod 8} (hp : doubleCopy p = 1) : T.doubled.CanTwist p where
  ne e := by
    have h := (double_pair hp).2
    rw [e, hp] at h
    exact one_ne_zero h
  dir_eq := by rw [dir_doubled, dir_doubled, (double_pair hp).1]

/-- The coordinates of the outward dart of a doubled mark. -/
theorem cableCoord_doubleMark_two (q : ZMod 8) :
    T.code.cableCoord T.doubleMult (T.doubleMark q, 2) =
      ((T.mark (doubleGroup q), 2), doubleCopy q, 0) := by
  have h := T.code.cableCoord_opp T.doubleMult (T.doubleMark q, 0)
  rw [T.cableCoord_doubleMark_zero q] at h
  refine h.trans ?_
  have hc := doubleCopy_lt q
  simp only [T.strandMult_mark_zero, Prod.mk.injEq]
  refine ⟨rfl, by omega, ?_⟩
  rw [show T.code.rot (T.mark (doubleGroup q), 0) = (T.mark (doubleGroup q), 1) from rfl,
    T.strandMult_mark_one]

/-- The darts at the two copies at a mark, on either side of the circle, are the pairs. -/
theorem isSidePair_mark {p : ZMod 8} (hp : doubleCopy p = 1) :
    T.IsSidePair (T.mark (doubleGroup p), 0) (T.doubleMark p, 0) (T.doubleMark (p + 1), 0) ∧
      T.IsSidePair (T.mark (doubleGroup p), 2) (T.doubleMark (p + 1), 2) (T.doubleMark p, 2) := by
  have hov : ∀ i : ZMod 4, T.code.isOver (T.mark (doubleGroup p), i) = decide (i = 1 ∨ i = 3) :=
    fun i => by
      rw [T.code.isOver_eq, show T.code.oddOver _ = true from T.circle_over _]
      cases decide (i = 1 ∨ i = 3) <;> rfl
  have h0 : T.region (T.mark (doubleGroup p), 0) = some true := by rw [T.region_mark]; rfl
  have h2 : T.region (T.mark (doubleGroup p), 2) = some false := by rw [T.region_mark]; rfl
  obtain ⟨a0, a1⟩ := copyNumber_of_region h0
  obtain ⟨b0, b1⟩ := copyNumber_of_region h2
  obtain ⟨e1, e2⟩ := double_pair hp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [T.cableCoord_doubleMark_zero, a1, hov, hp]
    rfl
  · rw [T.cableCoord_doubleMark_zero, a0, hov, e1, e2]
    rfl
  · rw [cableCoord_doubleMark_two, b1, hov, e1, e2]
    rfl
  · rw [cableCoord_doubleMark_two, b0, hov, hp]
    rfl

/-- The pair at an inward dart of a mark lies over two neighbouring marks. -/
theorem eq_mark_of_isSidePair_zero {k : ZMod 4} {u v : T.doubled.code.Dart}
    (h : T.IsSidePair (T.mark k, 0) u v) :
    ∃ p, doubleCopy p = 1 ∧ u = (T.doubleMark p, 0) ∧ v = (T.doubleMark (p + 1), 0) := by
  obtain ⟨p, hp, hp'⟩ := exists_double k 1
  have hp' : doubleCopy p = 1 := hp'
  obtain ⟨h1, h2⟩ := (isSidePair_mark (T := T) hp').1
  rw [hp] at h1 h2
  exact ⟨p, hp', T.code.cableCoord_injective _ (h.1.trans h1.symm),
    T.code.cableCoord_injective _ (h.2.trans h2.symm)⟩

/-- The pair at an outward dart of a mark lies over two neighbouring marks. -/
theorem eq_mark_of_isSidePair_two {k : ZMod 4} {u v : T.doubled.code.Dart}
    (h : T.IsSidePair (T.mark k, 2) u v) :
    ∃ p, doubleCopy p = 1 ∧ u = (T.doubleMark (p + 1), 2) ∧ v = (T.doubleMark p, 2) := by
  obtain ⟨p, hp, hp'⟩ := exists_double k 1
  have hp' : doubleCopy p = 1 := hp'
  obtain ⟨h1, h2⟩ := (isSidePair_mark (T := T) hp').2
  rw [hp] at h1 h2
  exact ⟨p, hp', T.code.cableCoord_injective _ (h.1.trans h1.symm),
    T.code.cableCoord_injective _ (h.2.trans h2.symm)⟩

/-- The copies at a crossing on a side are parallel in any code with this grid. -/
theorem parallelArcs_of_grid {X : Σ D : PD, D.Orientation} {g : T.doubled.code.Dart → X.1.Dart}
    (hedge : ∀ x, T.doubled.region x = some b → X.1.edge (g x) = g (T.doubled.code.edge x))
    (hrot : ∀ x, T.doubled.OnSide b x.1 → g (T.doubled.code.rot x) = X.1.rot (g x))
    (hne : ∀ x y, T.doubled.OnSide b x.1 → T.doubled.OnSide b y.1 → x.1 ≠ y.1 →
      (g x).1 ≠ (g y).1)
    (hout : ∀ x, T.doubled.region x = some b → X.2.out (g x) = T.doubled.ori.out x)
    {d : T.code.Dart} (hs : T.OnSide b d.1) {u v : T.doubled.code.Dart}
    (h : T.IsSidePair d u v) : X.1.ParallelArcs X.2 (g u) (g v) := by
  obtain ⟨c, hc, hce, -, -, hne'⟩ := PD.exists_edge_rot_of_cableCoord (q := 0)
    (by rw [strandMult_of_region (T.region_of_onSide hs)]; omega) h.1 h.2
  have sv : T.doubled.OnSide b v.1 := onSide_doubled hs (by rw [h.2])
  have su : T.doubled.OnSide b u.1 := onSide_doubled hs (by rw [h.1])
  have sc : T.doubled.OnSide b c.1 := by rw [← hc] at su; exact su
  have e : g u = X.1.rot (g c) := by rw [← hc]; exact hrot c sc
  rw [e]
  refine PD.ParallelArcs.of_edge_rot (hne v c sv sc hne') ?_ ?_
  · rw [← hrot v sv, hedge _ (T.doubled.region_of_onSide (d := T.doubled.code.rot v) sv)]
    exact congrArg g hce
  · rw [← e, hout u (T.doubled.region_of_onSide su), hout v (T.doubled.region_of_onSide sv)]
    show T.ori.out (T.code.cableCoord T.doubleMult u).1 =
      T.ori.out (T.code.cableCoord T.doubleMult v).1
    rw [h.1, h.2]

section Glue

variable (A B : MarkedCode 8)

open Classical in
/-- The darts of the glued code from those inside the first code. -/
noncomputable def innerImage (x : A.code.Dart) :
    Fin (Fintype.card (GlueCrossing A B)) × ZMod 4 :=
  if hx : A.region x ≠ some false then glueInner A B x hx
  else ((glueNumber A B).symm (.inr (.inl 0)), 0)

open Classical in
/-- The darts of the glued code from those outside the second code. -/
noncomputable def outerImage (x : B.code.Dart) :
    Fin (Fintype.card (GlueCrossing A B)) × ZMod 4 :=
  if hx : B.region x = some false then glueOuter A B x hx
  else ((glueNumber A B).symm (.inr (.inl 0)), 0)

end Glue

/-- **A glued doubled inside carries the inside of the doubled code.** -/
theorem carriesDoubledSide_inner {U : MarkedCode 8} (h : T.doubled.Matches U) :
    T.CarriesDoubledSide true (T.doubled.glue U h).diagram (innerImage T.doubled U) := by
  let G := T.doubled.glue U h
  have hr : ∀ x, T.doubled.region x = some true → T.doubled.region x ≠ some false :=
    fun x hx => by rw [hx]; simp
  have hg : ∀ x hx, innerImage T.doubled U x = glueInner T.doubled U x hx :=
    fun x hx => dif_pos hx
  have hon : ∀ x : T.doubled.code.Dart, ∀ hx : T.doubled.OnSide true x.1,
      innerImage T.doubled U x = ((glueNumber T.doubled U).symm (.inl ⟨x.1, hx⟩), x.2) :=
    fun x hx => (hg x (hr x (T.doubled.region_of_onSide hx))).trans
      (glueInner_of_onSide T.doubled U hx _)
  have hedge : ∀ x, T.doubled.region x = some true → G.code.edge (innerImage T.doubled U x) =
      innerImage T.doubled U (T.doubled.code.edge x) := fun x hx => by
    rw [hg x (hr x hx), hg _ (hr _ ((T.doubled.region_edge x).trans hx))]
    exact glueEdge_inner T.doubled U x _
  have hrot : ∀ x, T.doubled.OnSide true x.1 → innerImage T.doubled U (T.doubled.code.rot x) =
      G.code.rot (innerImage T.doubled U x) := fun x hx => by
    rw [hon x hx, hon (T.doubled.code.rot x) hx]
    rfl
  have hne : ∀ x y, T.doubled.OnSide true x.1 → T.doubled.OnSide true y.1 → x.1 ≠ y.1 →
      (innerImage T.doubled U x).1 ≠ (innerImage T.doubled U y).1 := fun x y hx hy hxy e => by
    rw [hon x hx, hon y hy] at e
    exact hxy (congrArg Subtype.val (Sum.inl_injective ((glueNumber T.doubled U).symm.injective e)))
  have hout : ∀ x, T.doubled.region x = some true →
      G.ori.out (innerImage T.doubled U x) = T.doubled.ori.out x := fun x hx => by
    rw [hg x (hr x hx)]
    show glueOut T.doubled U (glueEquiv T.doubled U (glueInner T.doubled U x _)) = _
    simp [glueInner, glueOut]
  refine ⟨hedge, hrot, hne, fun x hx => ?_, hout, fun d u v hd huv => ?_⟩
  · rw [hg x (hr x (T.doubled.region_of_onSide hx))]
    show glueOver T.doubled U (glueEquiv T.doubled U (glueInner T.doubled U x _)) = _
    simp [glueInner, glueOver]
  · rcases eq_mark_or_onSide hd with hs | ⟨k, rfl⟩
    · exact parallelArcs_of_grid hedge hrot hne hout hs huv
    · obtain ⟨p, hp, rfl, rfl⟩ := eq_mark_of_isSidePair_zero huv
      have e : ∀ q, innerImage T.doubled U (T.doubleMark q, 0) = (G.mark q, 0) := fun q =>
        (hg _ (hr _ (T.doubled.region_mark q 0))).trans (glueInner_mark T.doubled U _)
      rw [e, e]
      exact parallelArcs_mark_zero ((canTwist_doubled hp).glue h)

/-- **A glued doubled outside carries the outside of the doubled code.** -/
theorem carriesDoubledSide_outer {A : MarkedCode 8} (h : A.Matches T.doubled) :
    T.CarriesDoubledSide false (A.glue T.doubled h).diagram (outerImage A T.doubled) := by
  let G := A.glue T.doubled h
  have hg : ∀ x hx, outerImage A T.doubled x = glueOuter A T.doubled x hx :=
    fun x hx => dif_pos hx
  have hon : ∀ x : T.doubled.code.Dart, ∀ hx : T.doubled.OnSide false x.1,
      outerImage A T.doubled x = ((glueNumber A T.doubled).symm (.inr (.inr ⟨x.1, hx⟩)), x.2) :=
    fun x hx => (hg x (T.doubled.region_of_onSide hx)).trans
      (glueOuter_of_onSide A T.doubled hx _)
  have hedge : ∀ x, T.doubled.region x = some false → G.code.edge (outerImage A T.doubled x) =
      outerImage A T.doubled (T.doubled.code.edge x) := fun x hx => by
    rw [hg x hx, hg _ ((T.doubled.region_edge x).trans hx)]
    exact glueEdge_outer A T.doubled x _
  have hrot : ∀ x, T.doubled.OnSide false x.1 → outerImage A T.doubled (T.doubled.code.rot x) =
      G.code.rot (outerImage A T.doubled x) := fun x hx => by
    rw [hon x hx, hon (T.doubled.code.rot x) hx]
    rfl
  have hne : ∀ x y, T.doubled.OnSide false x.1 → T.doubled.OnSide false y.1 → x.1 ≠ y.1 →
      (outerImage A T.doubled x).1 ≠ (outerImage A T.doubled y).1 := fun x y hx hy hxy e => by
    rw [hon x hx, hon y hy] at e
    exact hxy (congrArg Subtype.val
      (Sum.inr_injective (Sum.inr_injective ((glueNumber A T.doubled).symm.injective e))))
  have hout : ∀ x, T.doubled.region x = some false →
      G.ori.out (outerImage A T.doubled x) = T.doubled.ori.out x := fun x hx => by
    rw [hg x hx]
    show glueOut A T.doubled (glueEquiv A T.doubled (glueOuter A T.doubled x _)) = _
    simp [glueOuter, glueOut]
  refine ⟨hedge, hrot, hne, fun x hx => ?_, hout, fun d u v hd huv => ?_⟩
  · rw [hg x (T.doubled.region_of_onSide hx)]
    show glueOver A T.doubled (glueEquiv A T.doubled (glueOuter A T.doubled x _)) = _
    simp [glueOuter, glueOver]
  · rcases T.outer_cases hd with hs | ⟨k, rfl⟩
    · exact parallelArcs_of_grid hedge hrot hne hout hs huv
    · obtain ⟨p, hp, rfl, rfl⟩ := eq_mark_of_isSidePair_two huv
      have e : ∀ q, outerImage A T.doubled (T.doubleMark q, 2) = (G.mark q, 2) := fun q =>
        (hg _ (T.doubled.region_mark q 2)).trans (glueOuter_mark A T.doubled _)
      rw [e, e]
      have hA : A.CanTwist p :=
        ⟨(canTwist_doubled (T := T) hp).ne, by rw [h, h, (canTwist_doubled hp).dir_eq]⟩
      exact parallelArcs_mark_two (hA.glue h)

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R} {p p' : ZMod 8} (ov : Bool)

/-- **The slide outside.**  If a strand of the code beneath runs outside from the group of `p` to
that of `p'`, twists just inside at the two groups have one value against the doubled code. -/
theorem value_twist_doubled_outside (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hp : doubleCopy p = 1)
    (hp' : doubleCopy p' = 1)
    (he : T.flip.exitPoint (T.flip.mark (doubleGroup p), 0) = doubleGroup p') {A : MarkedCode 8}
    (hA : A.CanTwist p) (hA' : A.CanTwist p') :
    value a z δ (A.twist p ov hA) T.doubled = value a z δ (A.twist p' ov hA') T.doubled := by
  by_cases h : A.Matches T.doubled
  swap
  · have h0 : ∀ X : MarkedCode 8, ¬ X.Matches T.doubled → value a z δ X T.doubled = 0 :=
      fun X hX => dif_neg hX
    rw [h0 _ (mt (matches_twist_iff ov hA).1 h), h0 _ (mt (matches_twist_iff ov hA').1 h)]
  have H := carriesDoubledSide_outer (T := T) h
  -- the value of a twist is that of a crossing between the two darts outside at the marks
  have hv : ∀ {q : ZMod 8} (hq : A.CanTwist q), doubleCopy q = 1 → ∀ {u v}
      (_ : T.IsSidePair (T.mark (doubleGroup q), 2) u v)
      (hP : (A.glue T.doubled h).code.ParallelArcs (A.glue T.doubled h).ori
        (outerImage A T.doubled u) (outerImage A T.doubled v)),
      homflyValue a z δ (inserted (A.glue T.doubled h).diagram hP ov) =
        value a z δ (A.twist q ov hq) T.doubled := by
    intro q hq hc u v huv hP
    obtain ⟨h1, h2⟩ := (isSidePair_mark (T := T) hc).2
    obtain rfl : u = (T.doubleMark (q + 1), 2) :=
      T.code.cableCoord_injective _ (huv.1.trans h1.symm)
    obtain rfl : v = (T.doubleMark q, 2) := T.code.cableCoord_injective _ (huv.2.trans h2.symm)
    have e : ∀ r, outerImage A T.doubled (T.doubleMark r, 2) = ((A.glue T.doubled h).mark r, 2) :=
      fun r => (dif_pos (T.doubled.region_mark r 2)).trans (glueOuter_mark A T.doubled _)
    rw [value_twist ov hq h hδ, homflyValue_twist_diagram ov hδ (hq.glue h),
      homflyValue_inserted_mark ov hδ (hq.glue h)]
    exact congrArg _ (inserted_congr _ hP _ ov (e _) (e _))
  let w := value a z δ (A.twist p ov hA) T.doubled
  let f : T.flip.code.Dart → Prop := fun d =>
    CarriesDoubledSide.HasSideValue (X := (A.glue T.doubled h).diagram) (outerImage A T.doubled)
      ov a z δ w (T.reflectDart d)
  have hside : ∀ x : T.flip.code.Dart,
      T.flip.region x = some true → T.region (T.reflectDart x) = some false := fun x hx => by
    rw [T.region_flip] at hx
    rcases hr : T.region (T.reflectDart x) with _ | r <;> simp [hr] at hx
    rw [hx]
  have hf : T.flip.IsStrandFun f := by
    refine ⟨fun x hx => propext ?_, fun x hx => propext ?_⟩
    · show CarriesDoubledSide.HasSideValue _ ov a z δ w
        (T.reflectDart (T.reflectDart (T.code.edge (T.reflectDart x)))) ↔ _
      rw [T.reflectDart_reflectDart]
      exact H.hasSideValue_edge ov hδ w (hside x hx)
    · have hs : T.OnSide false (T.reflectDart x).1 := ⟨hx.1, by
        have := hx.2
        simp only [Bool.not_eq_true'] at this
        exact this⟩
      show CarriesDoubledSide.HasSideValue _ ov a z δ w (T.reflectDart (T.flip.code.opp x)) ↔ _
      have e : T.reflectDart (T.flip.code.opp x) = T.code.opp (T.reflectDart x) := by
        have key : ∀ c i : ZMod 4, c - (i + 2) = c - i + 2 := by decide
        exact Prod.ext rfl (key _ _)
      rw [e]
      exact H.hasSideValue_opp ov hδ w hs
  have e2 : ∀ k, T.reflectDart (T.flip.mark k, 0) = (T.mark k, 2) := fun k => by
    simp [reflectDart, T.isMarked_mark k]
  have hstart : f (T.flip.mark (doubleGroup p), 0) := fun u v huv hP => by
    rw [e2] at huv
    exact hv hA hp huv hP
  have hend : f (T.flip.mark (doubleGroup p'), 0) := by
    rw [← he, hf.apply_exitPoint (region_mark_zero _) (onArc_mark _)]
    exact hstart
  have hh := (isSidePair_mark (T := T) hp').2
  have := hend _ _ (by rw [e2]; exact hh) (H.parallel _ _ _ (by rw [T.region_mark]; rfl) hh)
  exact this.symm.trans (hv hA' hp' hh _)

/-- **The slide inside.**  If a strand of the code beneath runs inside from the group of `p` to
that of `p'`, twists at the two groups of the doubled code have one value against every
outside. -/
theorem value_twist_doubled_inside (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hp : doubleCopy p = 1)
    (hp' : doubleCopy p' = 1)
    (he : T.exitPoint (T.mark (doubleGroup p), 0) = doubleGroup p') (U : MarkedCode 8) :
    value a z δ (T.doubled.twist p' ov (canTwist_doubled hp')) U =
      value a z δ (T.doubled.twist p ov (canTwist_doubled hp)) U := by
  by_cases h : T.doubled.Matches U
  swap
  · have h0 : ∀ X : MarkedCode 8, ¬ X.Matches U → value a z δ X U = 0 := fun X hX => dif_neg hX
    rw [h0 _ (mt (matches_twist_iff ov (canTwist_doubled hp')).1 h),
      h0 _ (mt (matches_twist_iff ov (canTwist_doubled hp)).1 h)]
  have H := carriesDoubledSide_inner (T := T) h
  have hv : ∀ {q : ZMod 8} (hc : doubleCopy q = 1) {u v}
      (_ : T.IsSidePair (T.mark (doubleGroup q), 0) u v)
      (hP : (T.doubled.glue U h).code.ParallelArcs (T.doubled.glue U h).ori
        (innerImage T.doubled U u) (innerImage T.doubled U v)),
      homflyValue a z δ (inserted (T.doubled.glue U h).diagram hP ov) =
        value a z δ (T.doubled.twist q ov (canTwist_doubled hc)) U := by
    intro q hc u v huv hP
    obtain ⟨h1, h2⟩ := (isSidePair_mark (T := T) hc).1
    obtain rfl : u = (T.doubleMark q, 0) := T.code.cableCoord_injective _ (huv.1.trans h1.symm)
    obtain rfl : v = (T.doubleMark (q + 1), 0) :=
      T.code.cableCoord_injective _ (huv.2.trans h2.symm)
    have hr : ∀ r, T.doubled.region (T.doubleMark r, 0) ≠ some false := fun r => by
      rw [show T.doubled.region (T.doubleMark r, 0) = _ from T.doubled.region_mark r 0]
      simp
    have e : ∀ r, innerImage T.doubled U (T.doubleMark r, 0) = ((T.doubled.glue U h).mark r, 0) :=
      fun r => (dif_pos (hr r)).trans (glueInner_mark T.doubled U _)
    rw [value_twist ov (canTwist_doubled hc) h hδ,
      homflyValue_twist_diagram ov hδ ((canTwist_doubled hc).glue h)]
    exact congrArg _ (inserted_congr _ hP _ ov (e _) (e _))
  let w := value a z δ (T.doubled.twist p ov (canTwist_doubled hp)) U
  let f : T.code.Dart → Prop :=
    CarriesDoubledSide.HasSideValue (X := (T.doubled.glue U h).diagram) (innerImage T.doubled U)
      ov a z δ w
  have hf : T.IsStrandFun f :=
    ⟨fun x hx => propext (H.hasSideValue_edge ov hδ w hx),
      fun x hx => propext (H.hasSideValue_opp ov hδ w hx)⟩
  have hend : f (T.mark (doubleGroup p'), 0) := by
    rw [← he, hf.apply_exitPoint (region_mark_zero _) (onArc_mark _)]
    exact fun u v huv hP => hv hp huv hP
  have hh := (isSidePair_mark (T := T) hp').1
  exact ((hv hp' hh (H.parallel _ _ _ (region_mark_zero _) hh)).symm.trans
    (hend _ _ hh _))

/-- **The slide inside a doubled code twisted once** at the start of the strand. -/
theorem value_twist_twist_doubled_inside (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (ov₁ : Bool)
    (hp : doubleCopy p = 1) (hp' : doubleCopy p' = 1)
    (he : T.exitPoint (T.mark (doubleGroup p), 0) = doubleGroup p') (U : MarkedCode 8) :
    value a z δ ((T.doubled.twist p ov₁ (canTwist_doubled hp)).twist p' ov
        (CanTwist.twist ov₁ (canTwist_doubled hp) (canTwist_doubled hp'))) U =
      value a z δ ((T.doubled.twist p ov₁ (canTwist_doubled hp)).twist p ov
        (CanTwist.twist ov₁ (canTwist_doubled hp) (canTwist_doubled hp))) U := by
  by_cases hpp : p' = p
  · subst hpp
    rfl
  have n2 : p' ≠ p + 1 := fun e => by
    have := (double_pair hp).2
    rw [← e, hp'] at this
    exact one_ne_zero this
  have n3 : p' + 1 ≠ p := fun e => by
    have := (double_pair hp').2
    rw [e, hp] at this
    exact one_ne_zero this
  obtain ⟨U₁, -, hU₁⟩ := exists_value_twist_eq ov₁ hδ p U
  rw [value_twist_comm ov₁ ov (canTwist_doubled hp) (canTwist_doubled hp') hδ hpp n2 n3 U,
    hU₁, value_twist_doubled_inside ov hδ hp hp' he U₁, ← hU₁]
  -- two twists at one place do not depend on their order
  by_cases ho : ov = ov₁
  · subst ho
    rfl
  obtain rfl : ov₁ = !ov := by cases ov <;> cases ov₁ <;> simp_all
  rw [value_twist_twist ov (canTwist_doubled hp) hδ]
  have hr := value_twist_twist (!ov) (canTwist_doubled (T := T) hp) hδ U
  simp only [Bool.not_not] at hr
  exact hr.symm

end MarkedCode

end Mutation

end LinkPoly
