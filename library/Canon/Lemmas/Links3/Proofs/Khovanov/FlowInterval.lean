import Canon.Lemmas.Links3.Proofs.Khovanov.Cube
import Canon.Lemmas.Links3.Proofs.Khovanov.Ladybug
import Canon.Lemmas.Links3.Proofs.Khovanov.SlotStep
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovSquares
import Canon.Published3.Khovanov.FlowInterval

/-!
# The squares of the cube of smoothings as intervals of the Khovanov flow category

The proofs pair the two sides of every square of the cube of smoothings: a chain of three Khovanov
generators over one side has one partner over the other side.  These are the pairs of ends of the
intervals in the Khovanov flow category.

## Main results

* `Published3.Links.FlowInterval.partner_khovanovSteps_iff`: the pairs of generators.
* `Published3.Links.FlowInterval.isSlotPartner_iff`: the pairs of labellings of the slots.
-/

open Canon.LinkHomology Canon.LinkHomology.SquareModel Canon.LinkHomology.KhovanovGenerator
open Diagram Diagram.PD KhovanovB

namespace Published3.Links.FlowInterval

variable {E : Canon.UnorientedDiagram} (hE : E.IsPlanar)

/-- The official differential joins two enhanced states exactly when a step of the proofs joins
their generators. -/
theorem differentialCoeff_ne_zero_iff {x y : EnhancedState (ofUnoriented E hE)} :
    differentialCoeff (ofUnoriented E hE) y x ≠ 0 ↔
      ∃ c, (khovanovSteps E).Step c (generatorEquiv E hE x) (generatorEquiv E hE y) := by
  have key {c : Fin E.numCrossings}
      (h : x.state c = false ∧ y.state = Function.update x.state c true) :
      differentialCoeff (ofUnoriented E hE) y x ≠ 0 ↔
        edgeCoeff (0 : ℤ) 0 c (generatorEquiv E hE x) (generatorEquiv E hE y) ≠ 0 := by
    obtain ⟨hc, hy⟩ := (KhovanovCube.edge_generatorEquiv_iff E hE x y c).2 h
    rw [← bracketDifferential_generatorEquiv_ne_zero_iff E hE h.1 h.2, bracketDifferential_single,
      differentialCoeff_of_insert hc hy, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (by decide))]
  constructor
  · intro h
    rw [KhovanovB.differentialCoeff, incidence, cubeIncidence] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have he : x.state c = false ∧ y.state = Function.update x.state c true := by
      by_contra hne
      exact right_ne_zero_of_mul hc (if_neg fun H => hne ⟨H.1, H.2.1⟩)
    have h' := (KhovanovCube.edge_generatorEquiv_iff E hE x y c).2 he
    exact ⟨c, h'.1, h'.2, (key he).1 h⟩
  · rintro ⟨c, hc, hy, hne⟩
    exact (key ((KhovanovCube.edge_generatorEquiv_iff E hE x y c).1 ⟨hc, hy⟩)).2 hne

/-- At a crossing with the `0`-smoothing the darts `0` and `2` are those that the smoothing joins to
their counterclockwise neighbours. -/
theorem smooth_eq_iff {s : (ofUnoriented E hE).State} {a : (ofUnoriented E hE).Crossing}
    (ha : s a = false) (i : ZMod 4) :
    (ofUnoriented E hE).smooth s (a, i) = (a, i + 1) ↔ i = 0 ∨ i = 2 := by
  have key : ∀ i : ZMod 4, (if (decide (i = 1 ∨ i = 3) == true) = false then i + 1 else i - 1) =
      i + 1 ↔ i = 0 ∨ i = 2 := by decide
  refine Iff.trans ?_ (key i)
  rw [← ha]
  refine Iff.trans ?_ (Prod.mk_right_injective a).eq_iff
  rw [apply_ite (Prod.mk a)]
  rfl

/-- The choice of partners agrees with the ladybug matching. -/
theorem pairs_iff {s : (ofUnoriented E hE).State} {a b : (ofUnoriented E hE).Crossing}
    (ha : s a = false) (x : (ofUnoriented E hE).Circle (Function.update s a true) → Bool)
    (y : (ofUnoriented E hE).Circle (Function.update s b true) → Bool) :
    (khovanovSteps E).pairs a b (generatorEquiv E hE ⟨_, x⟩) (generatorEquiv E hE ⟨_, y⟩) ↔
      (KhovanovB.IsLadybug (ofUnoriented E hE) s a b →
        ∀ Z₁ Z₂, LadybugMatched (ofUnoriented E hE) s a b Z₁ Z₂ → x Z₁ = y Z₂) := by
  have hs : (generatorEquiv E hE ⟨_, x⟩).state.erase a = trueSet (n := E.numCrossings) s :=
    (congrArg (Finset.erase · a) (trueSet_update (n := E.numCrossings) s a)).trans
      (Finset.erase_insert fun h => Bool.false_ne_true
        (ha.symm.trans ((EnhancedState.mem_trueSet (n := E.numCrossings) s a).1 h)))
  show (Canon.LinkHomology.IsLadybug E ((generatorEquiv E hE ⟨_, x⟩).state.erase a) a b → _) ↔ _
  rw [hs, ← Ladybug.isLadybug_ofUnoriented_iff E hE s a b]
  refine imp_congr_right fun _ => ?_
  rw [label_generatorEquiv, label_generatorEquiv, label_generatorEquiv, label_generatorEquiv,
    labelEquiv.injective.eq_iff, labelEquiv.injective.eq_iff]
  constructor
  · rintro ⟨h0, h2⟩ _ _ ⟨i, hi, rfl, rfl⟩
    rcases (smooth_eq_iff hE ha i).1 hi with rfl | rfl
    exacts [h0, h2]
  · exact fun h => ⟨h _ _ ⟨0, (smooth_eq_iff hE ha 0).2 (Or.inl rfl), rfl, rfl⟩,
      h _ _ ⟨2, (smooth_eq_iff hE ha 2).2 (Or.inr rfl), rfl, rfl⟩⟩

/-- **The partners in a square of the cube** are the two ends of an interval of the Khovanov flow
category. -/
theorem partner_khovanovSteps_iff {s : (ofUnoriented E hE).State}
    {a b : (ofUnoriented E hE).Crossing} (w : (ofUnoriented E hE).Circle s → Bool)
    (x : (ofUnoriented E hE).Circle (Function.update s a true) → Bool)
    (y : (ofUnoriented E hE).Circle (Function.update s b true) → Bool)
    (z : EnhancedState (ofUnoriented E hE)) :
    (khovanovSteps E).Partner (generatorEquiv E hE ⟨s, w⟩) a b (generatorEquiv E hE ⟨_, x⟩)
        (generatorEquiv E hE z) (generatorEquiv E hE ⟨_, y⟩) ↔
      IsFlowInterval (ofUnoriented E hE) s a b w x y z := by
  have edge (u v : EnhancedState (ofUnoriented E hE)) (c : (ofUnoriented E hE).Crossing)
      (h : (khovanovSteps E).Step c (generatorEquiv E hE u) (generatorEquiv E hE v)) :
      u.state c = false ∧ v.state = Function.update u.state c true :=
    (KhovanovCube.edge_generatorEquiv_iff E hE u v c).1 ⟨h.1, h.2.1⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ⟨(differentialCoeff_ne_zero_iff hE).2 ⟨a, h1⟩,
      (differentialCoeff_ne_zero_iff hE).2 ⟨b, h2⟩⟩, ⟨(differentialCoeff_ne_zero_iff hE).2 ⟨b, h3⟩,
      (differentialCoeff_ne_zero_iff hE).2 ⟨a, h4⟩⟩, (pairs_iff hE (edge _ _ _ h1).1 x y).1 h5⟩
    rintro rfl
    simpa using (edge _ _ _ h2).1
  · rintro ⟨hab, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    obtain ⟨c1, h1⟩ := (differentialCoeff_ne_zero_iff hE).1 h1
    obtain ⟨c2, h2⟩ := (differentialCoeff_ne_zero_iff hE).1 h2
    obtain ⟨c3, h3⟩ := (differentialCoeff_ne_zero_iff hE).1 h3
    obtain ⟨c4, h4⟩ := (differentialCoeff_ne_zero_iff hE).1 h4
    have e1 := edge _ _ _ h1
    have e2 := edge _ _ _ h2
    have e3 := edge _ _ _ h3
    have e4 := edge _ _ _ h4
    have upd {t : (ofUnoriented E hE).State} {c d : (ofUnoriented E hE).Crossing} :
        Function.update t c true d = true ↔ d = c ∨ t d = true := by
      rw [Function.update_apply]
      split_ifs with h <;> simp [h]
    have new {t : (ofUnoriented E hE).State} {c d : (ofUnoriented E hE).Crossing} (hd : t d = false)
        (h : Function.update t c true d = true) : d = c :=
      (upd.1 h).resolve_right (Bool.eq_false_iff.1 hd)
    obtain rfl : c1 = a := new e1.1 ((congrFun e1.2 c1).trans (Function.update_self ..))
    obtain rfl : c3 = b := new e3.1 ((congrFun e3.2 c3).trans (Function.update_self ..))
    obtain rfl : c3 = c2 := new ((Function.update_of_ne (Ne.symm hab) _ _).trans e3.1)
      ((congrFun (e2.2.symm.trans e4.2) c3).trans (upd.2 (Or.inr (Function.update_self ..))))
    obtain rfl : c1 = c4 := new ((Function.update_of_ne hab _ _).trans e1.1)
      ((congrFun (e4.2.symm.trans e2.2) c1).trans (upd.2 (Or.inr (Function.update_self ..))))
    exact ⟨h1, h2, h3, h4, (pairs_iff hE e1.1 x y).2 h5⟩

/-- The choice of partners, read on the slots of the diagram. -/
theorem pairs_iff_isPair {B : Finset (Fin E.numCrossings)} {a b : Fin E.numCrossings}
    {h k : KhovanovGenerator E} (hab : a ≠ b) (ha : a ∉ B) (hb : b ∉ B)
    (hh : h.state = insert a B) :
    (khovanovSteps E).pairs a b h k ↔ IsPair E B a b (slotLabels h) (slotLabels k) := by
  have he : h.state.erase a = B := by rw [hh, Finset.erase_insert ha]
  show (Canon.LinkHomology.IsLadybug E (h.state.erase a) a b → _) ↔ _
  rw [he]
  refine imp_congr_left (Iff.symm ?_)
  refine (and_congr (E.circleThrough_eq_iff _).symm (and_congr (E.circleThrough_eq_iff _).symm
    (and_congr (E.circleThrough_eq_iff _).symm (not_congr (E.circleThrough_eq_iff _).symm)))).trans
      ⟨fun H => ⟨hab, ha, hb, H⟩, fun H => H.2.2.2⟩

/-- Partners in a square of the cube, with the same labels on the free circles, are partners on the
slots of the diagram. -/
theorem partner_iff_isSlotPartner {B : Finset (Fin E.numCrossings)} {a b : Fin E.numCrossings}
    {g h z k : KhovanovGenerator E} (hg : g.state = B) (hh : h.state = insert a B)
    (hz : z.state = insert b (insert a B)) (hk : k.state = insert b B)
    (h1 : ∀ i, g.label (.inr i) = h.label (.inr i)) (h2 : ∀ i, h.label (.inr i) = z.label (.inr i))
    (h3 : ∀ i, g.label (.inr i) = k.label (.inr i)) :
    (khovanovSteps E).Partner g a b h z k ↔
      IsSlotPartner E B a b (slotLabels g) (slotLabels h) (slotLabels z) (slotLabels k) := by
  have step {C : Finset (Fin E.numCrossings)} {c : Fin E.numCrossings} {u v : KhovanovGenerator E}
      (hu : u.state = C) (hv : v.state = insert c C)
      (hi : ∀ i, u.label (.inr i) = v.label (.inr i)) : (khovanovSteps E).Step c u v ↔
        IsSlotStep E C c (slotLabels u) (slotLabels v) := by
    subst hu
    refine ⟨fun H => ((SlotStep.edgeCoeff_ne_zero_iff H.1 hv).1 H.2.2).1, fun H =>
      ⟨H.notMem, hv, (SlotStep.edgeCoeff_ne_zero_iff H.notMem hv).2 ⟨H, hi⟩⟩⟩
  have e1 := step hg hh h1
  have e2 := step hh hz h2
  have e3 := step hg hk h3
  have e4 := step hk (hz.trans (Finset.insert_comm ..)) fun i =>
    (h3 i).symm.trans ((h1 i).trans (h2 i))
  have e5 (p1 : IsSlotStep E B a (slotLabels g) (slotLabels h))
      (p2 : IsSlotStep E (insert a B) b (slotLabels h) (slotLabels z)) :=
    pairs_iff_isPair (k := k) (fun e : a = b => p2.notMem (e ▸ Finset.mem_insert_self a B))
      p1.notMem (fun m => p2.notMem (Finset.mem_insert_of_mem m)) hh
  exact ⟨fun ⟨p1, p2, p3, p4, p5⟩ =>
      ⟨e1.1 p1, e2.1 p2, e3.1 p3, e4.1 p4, (e5 (e1.1 p1) (e2.1 p2)).1 p5⟩,
    fun ⟨p1, p2, p3, p4, p5⟩ => ⟨e1.2 p1, e2.2 p2, e3.2 p3, e4.2 p4, (e5 p1 p2).2 p5⟩⟩

/-- **The partners on the slots of a diagram** are the labels of the two ends of an interval of the
Khovanov flow category. -/
theorem isSlotPartner_iff {B : Finset (Fin E.numCrossings)} {a b : Fin E.numCrossings}
    {G H Y K : Fin E.numCrossings × Fin 4 → KhovanovLabel} :
    IsSlotPartner E B a b G H Y K ↔ ∃ (s : (ofUnoriented E hE).State)
      (w : (ofUnoriented E hE).Circle s → Bool)
      (x : (ofUnoriented E hE).Circle (Function.update s a true) → Bool)
      (y : (ofUnoriented E hE).Circle (Function.update s b true) → Bool)
      (z : EnhancedState (ofUnoriented E hE)), trueSet s = B ∧
        slotLabels (generatorEquiv E hE ⟨s, w⟩) = G ∧ slotLabels (generatorEquiv E hE ⟨_, x⟩) = H ∧
        slotLabels (generatorEquiv E hE z) = Y ∧ slotLabels (generatorEquiv E hE ⟨_, y⟩) = K ∧
        IsFlowInterval (ofUnoriented E hE) s a b w x y z := by
  constructor
  · intro h
    obtain ⟨⟨s, w⟩, hs, hw, hw1⟩ := SlotStep.exists_enhancedState hE h.1.const
    obtain ⟨⟨t, x⟩, ht, hx, hx1⟩ := SlotStep.exists_enhancedState hE h.1.const'
    obtain ⟨⟨u, y⟩, hu, hy, hy1⟩ := SlotStep.exists_enhancedState hE h.2.2.1.const'
    obtain ⟨z, hz, hz', hz1⟩ := SlotStep.exists_enhancedState hE h.2.1.const'
    obtain rfl : t = Function.update s a true := trueSet_injective
      (ht.trans ((congrArg (insert a) hs.symm).trans (trueSet_update _ _).symm))
    obtain rfl : u = Function.update s b true := trueSet_injective
      (hu.trans ((congrArg (insert b) hs.symm).trans (trueSet_update _ _).symm))
    subst hw hx hy hz'
    exact ⟨s, w, x, y, z, hs, rfl, rfl, rfl, rfl, (partner_khovanovSteps_iff hE w x y z).1
      ((partner_iff_isSlotPartner hs ht hz hu (fun i => (hw1 i).trans (hx1 i).symm)
        (fun i => (hx1 i).trans (hz1 i).symm) fun i => (hw1 i).trans (hy1 i).symm).2 h)⟩
  · rintro ⟨s, w, x, y, z, rfl, rfl, rfl, rfl, rfl, h⟩
    have h := (partner_khovanovSteps_iff hE w x y z).2 h
    have free {c : Fin E.numCrossings} {u v : KhovanovGenerator E}
        (H : (khovanovSteps E).Step c u v) := ((SlotStep.edgeCoeff_ne_zero_iff H.1 H.2.1).1 H.2.2).2
    exact (partner_iff_isSlotPartner rfl h.1.2.1 (h.2.1.2.1.trans (congrArg (insert b) h.1.2.1))
      h.2.2.1.2.1 (free h.1) (free h.2.1) (free h.2.2.1)).1 h

end Published3.Links.FlowInterval
