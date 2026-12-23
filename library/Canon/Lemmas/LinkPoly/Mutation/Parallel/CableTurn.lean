/-
Maps of darts that turn some crossings over, and the maps that they induce on cables.
-/
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.CableArc

/-!
# Turning crossings and their cables

A turn of darts matches the darts of two codes so that at every crossing the cyclic order is kept
or reflected and over and under are kept or exchanged.  It induces such a turn between the cables
with equal numbers of copies: a dart keeps its depth in the grid, and its copy is counted from
the other end where exactly one of the two changes happens.  Where arcs go to arcs whose two
crossings are reflected alike, the arcs of the cables go to arcs.

## Main definitions

* `Diagram.PD.DartTurn`: turns of darts.
* `Diagram.PD.DartTurn.cable`: the induced turn of the cables.

## Main statements

* `Diagram.PD.DartTurn.cableCoord_cable`: the coordinates of an image.
* `Diagram.PD.DartTurn.cable_edge`: arcs go to arcs.
-/

namespace Diagram

namespace PD

/-- A bijection of darts that at each crossing keeps or reflects the cyclic order and keeps or
exchanges over and under. -/
structure DartTurn (P Q : PD) where
  /-- The map of darts. -/
  dart : P.Dart ≃ Q.Dart
  /-- Whether the cyclic order at a crossing is reflected. -/
  reflect : P.Crossing → Bool
  /-- Whether over and under are exchanged at a crossing. -/
  exch : P.Crossing → Bool
  /-- The next dart goes to the next or, where reflected, to the previous dart. -/
  dart_rot : ∀ d, dart (P.rot d) =
    if reflect d.1 then ((dart d).1, (dart d).2 - 1) else Q.rot (dart d)
  /-- Over strands. -/
  isOver_dart : ∀ d, Q.isOver (dart d) = (P.isOver d != exch d.1)

namespace DartTurn

variable {P Q : PD} (Φ : DartTurn P Q)

/-- The place of the dart before. -/
theorem dart_sub_one (c : P.Crossing) (i : ZMod 4) :
    Φ.dart (c, i - 1) = ((Φ.dart (c, i)).1,
      if Φ.reflect c then (Φ.dart (c, i)).2 + 1 else (Φ.dart (c, i)).2 - 1) := by
  have e := Φ.dart_rot (c, i - 1)
  rw [show P.rot (c, i - 1) = (c, i) from Prod.ext rfl (sub_add_cancel i 1)] at e
  dsimp only at e
  cases h : Φ.reflect c
  · rw [h, if_neg (by decide)] at e
    rw [e]
    exact Prod.ext rfl (add_sub_cancel_right _ _).symm
  · rw [h, if_pos rfl] at e
    rw [e]
    exact Prod.ext rfl (sub_add_cancel _ _).symm

/-- The places at a crossing. -/
theorem dart_place (c : P.Crossing) (i : ZMod 4) :
    Φ.dart (c, i) =
      ((Φ.dart (c, 0)).1, (if Φ.reflect c then -i else i) + (Φ.dart (c, 0)).2) := by
  have step : ∀ j, Φ.dart (c, j) =
      ((Φ.dart (c, 0)).1, (if Φ.reflect c then -j else j) + (Φ.dart (c, 0)).2) →
      Φ.dart (c, j + 1) =
        ((Φ.dart (c, 0)).1, (if Φ.reflect c then -(j + 1) else j + 1) + (Φ.dart (c, 0)).2) :=
    fun j e => by
      refine (Φ.dart_rot (c, j)).trans ?_
      rw [e]
      cases Φ.reflect c
      · exact Prod.ext rfl (add_right_comm j _ 1)
      · refine Prod.ext rfl ?_
        show -j + _ - 1 = -(j + 1) + _
        abel
  have h0 : Φ.dart (c, 0) =
      ((Φ.dart (c, 0)).1, (if Φ.reflect c then -0 else 0) + (Φ.dart (c, 0)).2) := by simp
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 0 + 1 ∨ i = 0 + 1 + 1 ∨ i = 0 + 1 + 1 + 1 := by decide
  rcases key i with rfl | rfl | rfl | rfl
  exacts [h0, step _ h0, step _ (step _ h0), step _ (step _ (step _ h0))]

/-- Whether the two smoothings of a crossing are exchanged. -/
def mirror (c : P.Crossing) : Bool :=
  Φ.reflect c != Φ.exch c

/-- Smoothings go to smoothings. -/
theorem dart_smooth (b : Bool) (d : P.Dart) :
    Φ.dart (P.smooth (fun _ => b) d) =
      Q.smooth (fun _ => b != Φ.mirror d.1) (Φ.dart d) := by
  obtain ⟨c, i⟩ := d
  have e1 := Φ.dart_rot (c, i)
  have e2 := Φ.dart_sub_one c i
  have ho := Φ.isOver_dart (c, i)
  unfold smooth mirror
  rw [ho]
  dsimp only at e1 ⊢
  cases hr : Φ.reflect c <;> cases he : Φ.exch c <;> cases hp : P.isOver (c, i) <;> cases b <;>
    simp_all [rot]

/-- Opposite darts go to opposite darts. -/
theorem dart_opp (d : P.Dart) : Φ.dart (P.opp d) = Q.opp (Φ.dart d) := by
  obtain ⟨c, i⟩ := d
  have e := Φ.dart_place c (i + 2)
  have e' := Φ.dart_place c i
  refine e.trans ?_
  rw [e']
  refine Prod.ext rfl ?_
  have key : ∀ (b : Bool) (i r : ZMod 4),
      (if b then -(i + 2) else i + 2) + r = (if b then -i else i) + r + 2 := by decide
  exact key _ _ _

section Cable

variable {m : P.Component → ℕ} {m' : Q.Component → ℕ}
  (hm : ∀ d, Q.strandMult m' (Φ.dart d) = P.strandMult m d)

include hm in
/-- The copies of the other strand at the image of a dart. -/
theorem strandMult_smooth_dart (b : Bool) (d : P.Dart) :
    Q.strandMult m' (Q.smooth (fun _ => b) (Φ.dart d)) = P.strandMult m (P.rot d) := by
  rw [← P.strandMult_smooth m (fun _ => b != Φ.mirror d.1), ← hm, Φ.dart_smooth,
    Q.strandMult_smooth, Q.strandMult_smooth]

/-- The coordinates of the image of a dart of the cable. -/
def coordImage (m : P.Component → ℕ) (w : P.Dart × ℕ × ℕ) : Q.Dart × ℕ × ℕ :=
  (Φ.dart w.1, if Φ.mirror w.1.1 then P.strandMult m w.1 - 1 - w.2.1 else w.2.1, w.2.2)

include hm in
/-- Every image is the coordinate triple of a dart. -/
theorem coordImage_mem (x : (P.cable m).Dart) :
    Φ.coordImage m (P.cableCoord m x) ∈ Set.range (Q.cableCoord m') := by
  obtain ⟨hr, hs⟩ := P.cableCoord_lt m x
  refine (Q.mem_range_cableCoord m' _).2 ⟨?_, ?_⟩
  · unfold coordImage
    dsimp only
    rw [hm]
    split <;> omega
  · unfold coordImage
    dsimp only
    rw [Φ.strandMult_smooth_dart hm]
    exact hs

/-- The map of the darts of the cables. -/
noncomputable def cableMap (x : (P.cable m).Dart) : (Q.cable m').Dart :=
  (Φ.coordImage_mem hm x).choose

/-- The coordinates of an image. -/
theorem cableCoord_cableMap (x : (P.cable m).Dart) :
    Q.cableCoord m' (Φ.cableMap hm x) = Φ.coordImage m (P.cableCoord m x) :=
  (Φ.coordImage_mem hm x).choose_spec

/-- The map of the darts of the cables is bijective. -/
theorem cableMap_bijective : Function.Bijective (Φ.cableMap hm) := by
  constructor
  · intro x y e
    have h := congrArg (Q.cableCoord m') e
    simp only [Φ.cableCoord_cableMap, coordImage, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hd := Φ.dart.injective h1
    have hx := (P.cableCoord_lt m x).1
    have hy := (P.cableCoord_lt m y).1
    rw [← hd] at h2 hy
    refine P.cableCoord_injective m (Prod.ext hd (Prod.ext ?_ h3))
    cases hc : Φ.mirror (P.cableCoord m x).1.1 <;>
      simp only [hc, Bool.false_eq_true, if_false, if_true] at h2 <;> omega
  · intro y
    obtain ⟨hr, hs⟩ := (Q.mem_range_cableCoord m' _).1 ⟨y, rfl⟩
    generalize hz : Q.cableCoord m' y = z at hr hs
    obtain ⟨d', r, s⟩ := z
    obtain ⟨d, rfl⟩ := Φ.dart.surjective d'
    rw [hm] at hr
    rw [Φ.strandMult_smooth_dart hm] at hs
    obtain ⟨x, hx⟩ := (P.mem_range_cableCoord m
      (d, (if Φ.mirror d.1 then P.strandMult m d - 1 - r else r), s)).2
      ⟨by dsimp only at hr ⊢; split <;> omega, by rwa [P.strandMult_smooth]⟩
    refine ⟨x, Q.cableCoord_injective m' ?_⟩
    rw [Φ.cableCoord_cableMap, hx, hz]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    unfold coordImage
    dsimp only at hr ⊢
    split <;> omega

/-- Smoothings of the cables go to smoothings. -/
theorem cableMap_smooth (b : Bool) (x : (P.cable m).Dart) :
    Φ.cableMap hm ((P.cable m).smooth (fun _ => b) x) =
      (Q.cable m').smooth (fun _ => b != Φ.mirror (P.cableCoord m x).1.1) (Φ.cableMap hm x) := by
  refine Q.cableCoord_injective m' ?_
  obtain ⟨hr, hs⟩ := P.cableCoord_lt m x
  have hmi : ∀ s : P.State, Φ.mirror (P.smooth s (P.cableCoord m x).1).1 =
      Φ.mirror (P.cableCoord m x).1.1 := fun s => by
    unfold smooth
    split <;> rfl
  rw [Φ.cableCoord_cableMap]
  cases b <;> cases hc : Φ.mirror (P.cableCoord m x).1.1 <;>
    simp only [P.cableCoord_smooth_false, P.cableCoord_smooth_true, Q.cableCoord_smooth_false,
      Q.cableCoord_smooth_true, Bool.bne_false, Bool.bne_true, Bool.not_true, Bool.not_false,
      Φ.cableCoord_cableMap, coordImage, hmi, hc, Φ.dart_smooth, Φ.strandMult_smooth_dart hm, hm,
      P.strandMult_smooth, if_true, if_false, Bool.false_eq_true, Prod.mk.injEq, true_and,
      and_true] <;>
    omega

/-- **The turn of the cables.** -/
noncomputable def cable : DartTurn (P.cable m) (Q.cable m') where
  dart := Equiv.ofBijective (Φ.cableMap hm) (Φ.cableMap_bijective hm)
  reflect x := Φ.reflect (P.cableTriple m x).1
  exch x := Φ.exch (P.cableTriple m x).1
  dart_rot x := by
    simp only [Equiv.ofBijective_apply]
    have hrot : (P.cable m).rot x = (P.cable m).smooth (fun _ => (P.cable m).isOver x) x :=
      (if_pos rfl).symm
    rw [hrot, Φ.cableMap_smooth hm]
    have ho : (Q.cable m').isOver (Φ.cableMap hm x) =
        ((P.cable m).isOver x != Φ.exch (P.cableTriple m x.1).1) := by
      rw [Q.cable_isOver_eq, P.cable_isOver_eq, Φ.cableCoord_cableMap]
      exact Φ.isOver_dart _
    show (Q.cable m').smooth
      (fun _ => (P.cable m).isOver x != Φ.mirror (P.cableTriple m x.1).1) _ = _
    unfold smooth mirror
    rw [ho]
    cases (P.cable m).isOver x <;> cases Φ.reflect (P.cableTriple m x.1).1 <;>
      cases Φ.exch (P.cableTriple m x.1).1 <;> rfl
  isOver_dart x := by
    simp only [Equiv.ofBijective_apply]
    rw [Q.cable_isOver_eq, P.cable_isOver_eq, Φ.cableCoord_cableMap]
    exact Φ.isOver_dart _

/-- The coordinates of an image under the turn of the cables. -/
theorem cableCoord_cable (x : (P.cable m).Dart) :
    Q.cableCoord m' ((Φ.cable hm).dart x) = Φ.coordImage m (P.cableCoord m x) :=
  Φ.cableCoord_cableMap hm x

/-- **Arcs of the cables go to arcs**, where arcs go to arcs between crossings reflected alike. -/
theorem cable_edge (hP : ∀ c, P.InCable m c) (hQ : ∀ c, Q.InCable m' c) (x : (P.cable m).Dart)
    (he : (P.cableCoord m x).2.2 = 0 →
      Q.edge (Φ.dart (P.cableCoord m x).1) = Φ.dart (P.edge (P.cableCoord m x).1) ∧
        Φ.reflect (P.edge (P.cableCoord m x).1).1 = Φ.reflect (P.cableCoord m x).1.1) :
    (Φ.cable hm).dart ((P.cable m).edge x) = (Q.cable m').edge ((Φ.cable hm).dart x) := by
  refine Q.cableCoord_injective m' ?_
  obtain ⟨hr, hs⟩ := P.cableCoord_lt m x
  rw [Φ.cableCoord_cable hm]
  have hy := Φ.cableCoord_cable hm x
  by_cases h0 : (P.cableCoord m x).2.2 = 0
  · obtain ⟨e1, e2⟩ := he h0
    rw [P.cableCoord_edge_of_eq_zero m x h0,
      Q.cableCoord_edge_of_eq_zero m' _ (by rw [hy]; exact h0), hy,
      P.nextInCable_eq_edge _ _ (hP _), Q.nextInCable_eq_edge _ _ (hQ _)]
    unfold coordImage
    dsimp only
    rw [e1, Φ.isOver_dart, Φ.isOver_dart, hm, P.strandMult_edge]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    unfold mirror
    dsimp only
    rw [e2]
    generalize P.isOver (P.cableCoord m x).1 = u
    generalize P.isOver (P.edge (P.cableCoord m x).1) = v
    generalize Φ.exch (P.cableCoord m x).1.1 = p
    generalize Φ.exch (P.edge (P.cableCoord m x).1).1 = q
    cases u <;> cases v <;> cases p <;> cases q <;> cases Φ.reflect (P.cableCoord m x).1.1 <;>
      simp <;> omega
  · rw [P.cableCoord_edge_of_ne_zero m x h0,
      Q.cableCoord_edge_of_ne_zero m' _ (by rw [hy]; exact h0), hy]
    unfold coordImage
    dsimp only
    rw [Φ.strandMult_smooth_dart hm, hm, P.strandMult_smooth, P.strandMult_opp, Φ.dart_opp]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show (if Φ.mirror (P.cableCoord m x).1.1 then _ else _) = _
    dsimp only
    split <;> omega

end Cable

end DartTurn

end PD

end Diagram
