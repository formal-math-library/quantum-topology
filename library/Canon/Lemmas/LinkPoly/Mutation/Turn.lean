/-
Orientations, crossing changes, layouts and components under a turn of a disc.
-/
import Canon.Lemmas.LinkPoly.Mutation.Completion
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.Component

/-!
# A turn of a disc and what it carries

A turn of a disc carries orientations, keeping all signs, crossing changes, curls, layouts of the
strands in the disc, and the number of components.  A turn that reverses the plane turns a layout
upside down, so that over strands stay above.

## Main definitions

* `Diagram.PD.DiscMutation.Carries`: an orientation of the turned code comes from one of the code.
* `Diagram.PD.DiscMutation.crossingChange`: the turn of a code with a crossing changed.
* `Diagram.PD.DiscMutation.turnHeight`, `Diagram.PD.DiscMutation.turnZone`: the turned layout.

## Main statements

* `Diagram.PD.DiscMutation.sign_crossing`: the signs are kept.
* `Diagram.PD.DiscMutation.isLayout_turn`: the turned layout is a layout.
* `Diagram.PD.DiscMutation.numComponentsB_eq`: the number of components is kept.
-/

namespace Diagram

namespace PD

namespace CutDisc

/-- The three pairings commute. -/
theorem pairing_comm : ∀ (a i : Fin 3) (k : ZMod 4),
    pairing a (pairing i k) = pairing i (pairing a k) := by
  decide

/-- The layers of the ends after a turn: a turn that reverses the plane puts the upper arc
below. -/
theorem pairing_zone : ∀ (a i : Fin 3) (k₁ k₂ k : ZMod 4), k₂ ≠ k₁ → k₂ ≠ pairing i k₁ →
    (if decide (a ≠ 0) = true then
        Fin.rev (if pairing a k = k₁ ∨ pairing a k = pairing i k₁ then 1 else 2 : Fin 4)
      else (if pairing a k = k₁ ∨ pairing a k = pairing i k₁ then 1 else 2)) =
    if k = pairing a (if decide (a ≠ 0) = true then pairing i k₂ else k₁) ∨
        k = pairing i (pairing a (if decide (a ≠ 0) = true then pairing i k₂ else k₁)) then
      (1 : Fin 4) else 2 := by
  decide

end CutDisc

/-- The passage on top has the smaller height exactly when the crossing agrees with the target of
the heights. -/
theorem oddOver_eq_target_iff {D : PD} {h : D.Dart → ℕ} (hopp : ∀ d, h (D.opp d) = h d)
    {c : D.Crossing} (hne : h (c, 0) ≠ h (c, 1)) :
    D.oddOver c = LinkPoly.KauffmanDescent.target D h c ↔
      ∀ i : ZMod 4, D.isOver (c, i) = true → h (c, i) < h (c, i + 1) := by
  have h2 : h (c, 2) = h (c, 0) := hopp (c, 0)
  have h3 : h (c, 3) = h (c, 1) := hopp (c, 1)
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have e0 : (0 : ZMod 4) + 1 = 1 := rfl
  have e1 : (1 : ZMod 4) + 1 = 2 := rfl
  have e2 : (2 : ZMod 4) + 1 = 3 := rfl
  have e3 : (3 : ZMod 4) + 1 = 0 := rfl
  unfold LinkPoly.KauffmanDescent.target
  constructor
  · intro ho i hi
    rw [D.isOver_eq, ho] at hi
    rcases h4 i with rfl | rfl | rfl | rfl <;>
      simp only [e0, e1, e2, e3, h2, h3] <;> simp +decide at hi <;> omega
  · intro hall
    have a0 := hall 0
    have a1 := hall 1
    rw [D.isOver_eq, e0] at a0
    rw [D.isOver_eq, e1, h2] at a1
    cases ho : D.oddOver c
    · refine (decide_eq_false ?_).symm
      exact lt_asymm (a0 (by rw [ho]; decide))
    · exact (decide_eq_true (a1 (by rw [ho]; decide))).symm

namespace DiscMutation

variable {D D' : PD} (M : DiscMutation D D')

/-- The axis as one of the three pairings. -/
theorem exists_axis : ∃ a : Fin 3, (∀ k, M.perm k = CutDisc.pairing a k) ∧
    M.reverses = decide (a ≠ 0) := by
  rcases M.axis with ⟨e, e'⟩ | ⟨e, e' | e'⟩ <;> rw [e, e']
  · exact ⟨0, fun _ => rfl, rfl⟩
  · exact ⟨1, fun _ => rfl, rfl⟩
  · exact ⟨2, fun _ => rfl, rfl⟩

/-- The permutation of the four points commutes with every pairing of them. -/
theorem perm_comm {m : ZMod 4 → ZMod 4} (hm : ∀ k, m (m k) = k ∧ m k ≠ k) (k : ZMod 4) :
    M.perm (m k) = m (M.perm k) := by
  obtain ⟨a, ha, -⟩ := M.exists_axis
  obtain ⟨i, hi⟩ := CutDisc.exists_pairing m hm
  rw [ha, ha, hi, hi]
  exact CutDisc.pairing_comm a i k

/-- The inside of the turned code. -/
theorem symm_inside_crossing (c : D.Crossing) :
    M.symm.cutDisc.inside (M.crossing c) = M.inside c := by
  show M.inside (M.crossing.symm (M.crossing c)) = _
  rw [M.crossing.symm_apply_apply]

/-- The inside of the turned code, at a dart. -/
theorem symm_inside_dart (d : D.Dart) :
    M.symm.cutDisc.inside (M.dart d).1 = M.inside d.1 := by
  rw [M.dart_fst, M.symm_inside_crossing]

/-- The turn carries the cut arcs to the cut arcs. -/
theorem cutEdge_dart (d : D.Dart) :
    M.symm.cutDisc.cutEdge (M.dart d) = M.dart (M.cutDisc.cutEdge d) := by
  by_cases h : M.inside (D.edge d).1 = M.inside d.1
  · rw [CutDisc.cutEdge, CutDisc.cutEdge, M.edge_dart d h, M.symm_inside_dart,
      M.symm_inside_dart, if_pos h, if_pos h]
  · rw [CutDisc.cutEdge, CutDisc.cutEdge, M.symm_inside_dart, if_neg h]
    refine if_neg ?_
    obtain ⟨k, rfl | rfl⟩ := M.edge_crossing d h
    · rw [M.edge_dart_innerEnd, M.symm_inside_dart, M.inside_innerEnd, M.inside_outerEnd]
      decide
    · have e := M.edge_dart_innerEnd (M.perm k)
      rw [M.perm_perm] at e
      rw [← e, D'.edge_edge, M.symm_inside_dart, M.inside_innerEnd, M.inside_outerEnd]
      decide

/-- The turn carries cut strands to cut strands. -/
theorem joined_dart {x y : D.Dart} (h : M.cutDisc.joinedSetoid x y) :
    M.symm.cutDisc.joinedSetoid (M.dart x) (M.dart y) := by
  induction h with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inl (M.cutEdge_dart u).symm)
    · exact Relation.EqvGen.rel _ _ (Or.inr (M.dart_opp u))
  | refl u => exact Setoid.refl' _ _
  | symm u v _ ih => exact Setoid.symm' _ ih
  | trans u v w _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂

/-- The pairing of the four points in the turned code is the one in the code. -/
theorem joined_symm_iff {m : ZMod 4 → ZMod 4} (hm : ∀ k, m (m k) = k ∧ m k ≠ k)
    (hj : ∀ k j, M.cutDisc.joinedSetoid (M.innerEnd k) (M.innerEnd j) ↔ j = k ∨ j = m k)
    (o : D'.Orientation) (k j : ZMod 4) :
    M.symm.cutDisc.joinedSetoid (M.symm.cutDisc.innerEnd k) (M.symm.cutDisc.innerEnd j) ↔
      j = k ∨ j = m k := by
  obtain ⟨n, hn, hjn⟩ := M.symm.cutDisc.exists_mate o
  have h : M.symm.cutDisc.joinedSetoid (M.dart (M.innerEnd (M.perm k)))
      (M.dart (M.innerEnd (M.perm (m k)))) :=
    M.joined_dart ((hj _ _).2 (Or.inr (M.perm_comm hm k)))
  have e : n k = m k := ((hjn k (m k)).1 h).elim (fun e => absurd e (hm k).2) fun e => e.symm
  rw [hjn k j, e]

/-- The turn carries curls to curls. -/
theorem isCurlAt_crossing {c : D.Crossing} (h : D.IsCurlAt c) : D'.IsCurlAt (M.crossing c) := by
  obtain ⟨j, hj⟩ := h
  have e : D'.edge (M.dart (c, j)) = M.dart (D.rot (c, j)) := by
    rw [M.edge_dart (c, j) (by rw [hj]), hj]
    rfl
  rw [M.dart_rot] at e
  have hd : M.dart (c, j) = (M.crossing c, (M.dart (c, j)).2) := Prod.ext (M.dart_fst _) rfl
  split_ifs at e
  · refine ⟨(M.dart (c, j)).2 - 1, ?_⟩
    have e' := congrArg D'.edge e
    rw [D'.edge_edge, show (M.dart (c, j)).1 = M.crossing c from M.dart_fst _] at e'
    rw [sub_add_cancel, ← e', ← hd]
  · refine ⟨(M.dart (c, j)).2, ?_⟩
    rw [← hd, e]
    exact Prod.ext (M.dart_fst _) rfl

/-- An orientation of the turned code comes from an orientation of the code: it is the same
outside and the same, or everywhere the reversed one, inside. -/
def Carries (o : D.Orientation) (o' : D'.Orientation) : Prop :=
  ∃ flip : Bool, ∀ d, o'.out (M.dart d) = (o.out d != (M.inside d.1 && flip))

/-- **The signs are kept.** -/
theorem sign_crossing {o : D.Orientation} {o' : D'.Orientation} (h : M.Carries o o')
    (c : D.Crossing) : D'.sign o' (M.crossing c) = D.sign o c := by
  obtain ⟨flip, hf⟩ := h
  have e0 : M.dart (c, 0) = (M.crossing c, (M.dart (c, 0)).2) := Prod.ext (M.dart_fst _) rfl
  have e1 := M.dart_rot (c, 0)
  rw [show D.rot (c, 0) = (c, 1) from rfl] at e1
  have key : ∀ a b v g : Bool, ((((a != g) == (b != g))) != v) = ((a == b) != v) ∧
      ((((b != g) == (a != g))) != v) = ((a == b) != v) := by decide
  rw [D.sign_eq_ite o c 0, zero_add]
  cases hb : M.inside c && M.reverses
  · rw [if_neg (by rw [hb]; decide)] at e1
    have e1' : M.dart (c, 1) = (M.crossing c, (M.dart (c, 0)).2 + 1) :=
      e1.trans (Prod.ext (M.dart_fst _) rfl)
    rw [D'.sign_eq_ite o' (M.crossing c) (M.dart (c, 0)).2, ← e1', ← e0, hf, hf,
      M.isOver_dart, hb, Bool.bne_false]
    exact if_congr (by rw [(key _ _ _ _).1]) rfl rfl
  · rw [if_pos hb] at e1
    have e1' : M.dart (c, 1) = (M.crossing c, (M.dart (c, 0)).2 - 1) :=
      e1.trans (Prod.ext (M.dart_fst _) rfl)
    rw [D'.sign_eq_ite o' (M.crossing c) ((M.dart (c, 0)).2 - 1), sub_add_cancel, ← e1', ← e0,
      hf, hf, M.isOver_dart, hb]
    have hov : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
    have hv : (D.isOver (c, 0) != true) = D.isOver (c, 1) := by
      rw [hov]; cases D.isOver (c, 0) <;> rfl
    rw [hv]
    exact if_congr (by rw [(key _ _ _ _).2]) rfl rfl

/-- A turn of a code with a crossing changed. -/
@[reducible]
def crossingChange (c : D.Crossing) :
    DiscMutation (D.crossingChange c) (D'.crossingChange (M.crossing c)) where
  crossing := M.crossing
  dart := M.dart
  inside := M.inside
  innerEnd := M.innerEnd
  outerEnd := M.outerEnd
  perm := M.perm
  reverses := M.reverses
  axis := M.axis
  dart_fst := M.dart_fst
  dart_rot := M.dart_rot
  isOver_dart := fun (d : D.Dart) => by
    show (if (M.dart d).1 = M.crossing c then !D'.isOver (M.dart d) else D'.isOver (M.dart d)) =
      ((if d.1 = c then !D.isOver d else D.isOver d) != (M.inside d.1 && M.reverses))
    rw [M.isOver_dart, M.dart_fst, if_congr M.crossing.apply_eq_iff_eq rfl rfl]
    split_ifs
    · cases D.isOver d <;> cases M.inside d.1 && M.reverses <;> rfl
    · rfl
  innerEnd_injective := M.innerEnd_injective
  inside_innerEnd := M.inside_innerEnd
  inside_outerEnd := M.inside_outerEnd
  edge_innerEnd := M.edge_innerEnd
  edge_crossing := M.edge_crossing
  edge_dart_innerEnd := M.edge_dart_innerEnd
  edge_dart := M.edge_dart
  exists_colouring := M.exists_colouring
  sameFace := M.sameFace
  sameFace_dart := M.sameFace_dart
  loops_eq := M.loops_eq

section Layout

variable (h : D.Dart → ℕ) (zone : D.Dart → Fin 4)

/-- The heights of a turned layout: upside down when the turn reverses the plane. -/
def turnHeight (y : D'.Dart) : ℕ :=
  if M.reverses then Finset.univ.sup h - h (M.dart.symm y) else h (M.dart.symm y)

/-- The layers of a turned layout. -/
def turnZone (y : D'.Dart) : Fin 4 :=
  if M.reverses then Fin.rev (zone (M.dart.symm y)) else zone (M.dart.symm y)

/-- The heights of a turned layout on a corresponding dart. -/
theorem turnHeight_dart (d : D.Dart) :
    M.turnHeight h (M.dart d) = if M.reverses then Finset.univ.sup h - h d else h d := by
  rw [turnHeight, M.dart.symm_apply_apply]

/-- The layers of a turned layout on a corresponding dart. -/
theorem turnZone_dart (d : D.Dart) :
    M.turnZone zone (M.dart d) = if M.reverses then Fin.rev (zone d) else zone d := by
  rw [turnZone, M.dart.symm_apply_apply]

variable {m : ZMod 4 → ZMod 4} {k₁ k₂ : ZMod 4} {h zone}

/-- **The turned layout is a layout.** -/
theorem isLayout_turn (hL : M.cutDisc.IsLayout m k₁ k₂ h zone)
    (hm : ∀ k, m (m k) = k ∧ m k ≠ k) (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁) :
    M.symm.cutDisc.IsLayout m (M.perm (if M.reverses then m k₂ else k₁))
      (M.perm (if M.reverses then m k₁ else k₂)) (M.turnHeight h) (M.turnZone zone) := by
  classical
  have hsup : ∀ d, h d ≤ Finset.univ.sup h := fun d => Finset.le_sup (Finset.mem_univ d)
  have hedge : ∀ x : D.Dart, M.symm.cutDisc.inside (M.dart x).1 = true →
      M.symm.cutDisc.inside (D'.edge (M.dart x)).1 = true →
      M.inside x.1 = true ∧ M.inside (D.edge x).1 = true ∧
        D'.edge (M.dart x) = M.dart (D.edge x) := by
    intro x hx hxe
    rw [M.symm_inside_dart] at hx
    by_cases hc : M.inside (D.edge x).1 = M.inside x.1
    · exact ⟨hx, hc.trans hx, M.edge_dart x hc⟩
    · exfalso
      obtain ⟨k, rfl | rfl⟩ := M.edge_crossing x hc
      · rw [M.edge_dart_innerEnd, M.symm_inside_dart, M.inside_outerEnd] at hxe
        exact Bool.false_ne_true hxe
      · rw [M.inside_outerEnd] at hx
        exact Bool.false_ne_true hx
  have hcut : ∀ z t, ∃ z' t', (z = 1 ∨ z = 2 → z' = 1 ∨ z' = 2) ∧
      (z = 0 ∨ z = 3 → z' = 0 ∨ z' = 3) ∧
      (Finset.univ.filter fun y : D'.Dart => M.symm.cutDisc.inside y.1 = true ∧
        M.symm.cutDisc.inside (D'.edge y).1 = true ∧ M.turnZone zone y = z ∧
        M.turnHeight h (D'.edge y) < t ∧ t ≤ M.turnHeight h y).card ≤
      (Finset.univ.filter fun x : D.Dart => M.inside x.1 = true ∧
        M.inside (D.edge x).1 = true ∧ zone x = z' ∧ h (D.edge x) < t' ∧ t' ≤ h x).card := by
    intro z t
    refine ⟨if M.reverses then Fin.rev z else z,
      if M.reverses then Finset.univ.sup h + 1 - t else t, ?_, ?_, ?_⟩
    · revert z; cases M.reverses <;> decide
    · revert z; cases M.reverses <;> decide
    refine Finset.card_le_card_of_injOn
      (fun y => if M.reverses then D.edge (M.dart.symm y) else M.dart.symm y) ?_ ?_
    · intro y hy
      obtain ⟨x, rfl⟩ := M.dart.surjective y
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and,
        M.dart.symm_apply_apply] at hy ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hy
      obtain ⟨a1, a2, a3⟩ := hedge x h1 h2
      rw [a3, M.turnHeight_dart] at h4
      rw [M.turnHeight_dart] at h5
      rw [M.turnZone_dart] at h3
      cases hr : M.reverses <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at h3 h4 h5 ⊢
      · exact ⟨a1, a2, h3, h4, h5⟩
      · have := hsup x
        have := hsup (D.edge x)
        refine ⟨a2, by rw [D.edge_edge]; exact a1,
          by rw [hL.zone_edge x a1 a2, ← h3, Fin.rev_rev], ?_, by omega⟩
        rw [D.edge_edge]
        omega
    · intro y _ y' _ e
      dsimp only at e
      split_ifs at e
      · exact M.dart.symm.injective (D.edgePerm.injective e)
      · exact M.dart.symm.injective e
  have hlow : ∀ d, M.inside d.1 = true → ∀ z : Fin 4, (z = 1 ∨ z = 2) →
      M.turnZone zone (M.dart d) = z →
      M.turnHeight h (M.dart (M.innerEnd (if M.reverses then if z = 1 then m k₂ else m k₁
          else if z = 1 then k₁ else k₂))) ≤ M.turnHeight h (M.dart d) ∧
        M.turnHeight h (M.dart d) ≤ M.turnHeight h (M.dart (M.innerEnd (if M.reverses then
          if z = 1 then k₂ else k₁ else if z = 1 then m k₁ else m k₂))) := by
    intro d hd z hz e
    rw [M.turnZone_dart] at e
    simp only [M.turnHeight_dart]
    cases hr : M.reverses <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at e ⊢ <;>
      rcases hz with rfl | rfl
    · exact hL.between₁ d hd e
    · exact hL.between₂ d hd e
    · have := hL.between₂ d hd (Fin.rev_injective (e.trans (by decide)))
      simp only [if_true] at this ⊢
      omega
    · have := hL.between₁ d hd (Fin.rev_injective (e.trans (by decide)))
      simp only [show ¬ ((2 : Fin 4) = 1) by decide, if_false] at this ⊢
      omega
  have hpp := M.perm_perm
  refine ⟨fun y => ?_, fun y y' hy hy' e => ?_, fun y y' hy hy' hlt => ?_, fun y hy hye => ?_,
    fun k => ?_, fun y hy e => ?_, fun y hy e => ?_, fun z hz t => ?_, fun z hz t => ?_⟩
  · obtain ⟨x, rfl⟩ := M.dart.surjective y
    rw [← M.dart_opp, M.turnHeight_dart, M.turnHeight_dart, M.turnZone_dart, M.turnZone_dart,
      (hL.opp x).1, (hL.opp x).2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨x, rfl⟩ := M.dart.surjective y
    obtain ⟨x', rfl⟩ := M.dart.surjective y'
    rw [M.symm_inside_dart] at hy hy'
    rw [M.turnHeight_dart, M.turnHeight_dart] at e
    have := hsup x
    have := hsup x'
    rw [← M.dart_opp]
    refine (hL.injective x x' hy hy' ?_).imp (congrArg _) (congrArg _)
    split_ifs at e <;> omega
  · obtain ⟨x, rfl⟩ := M.dart.surjective y
    obtain ⟨x', rfl⟩ := M.dart.surjective y'
    rw [M.symm_inside_dart] at hy hy'
    rw [M.turnZone_dart, M.turnZone_dart] at hlt
    rw [M.turnHeight_dart, M.turnHeight_dart]
    have := hsup x
    split_ifs at hlt ⊢
    · have := hL.lt_of_zone_lt x' x hy' hy (Fin.rev_lt_rev.1 hlt)
      omega
    · exact hL.lt_of_zone_lt x x' hy hy' hlt
  · obtain ⟨x, rfl⟩ := M.dart.surjective y
    obtain ⟨a1, a2, a3⟩ := hedge x hy hye
    rw [a3, M.turnZone_dart, M.turnZone_dart, hL.zone_edge x a1 a2]
  · show M.turnZone zone (M.dart (M.innerEnd (M.perm k))) = _
    rw [M.turnZone_dart, hL.zone_innerEnd]
    obtain ⟨a, ha, hr⟩ := M.exists_axis
    obtain ⟨i, hi⟩ := CutDisc.exists_pairing m hm
    rw [hi] at h2m
    simp only [hr, ha, hi]
    exact CutDisc.pairing_zone a i k₁ k₂ k h21 h2m
  · obtain ⟨x, rfl⟩ := M.dart.surjective y
    rw [M.symm_inside_dart] at hy
    have := hlow x hy 1 (Or.inl rfl) e
    simp only [if_true] at this
    show M.turnHeight h (M.dart (M.innerEnd (M.perm (M.perm _)))) ≤ _ ∧
      _ ≤ M.turnHeight h (M.dart (M.innerEnd (M.perm (m (M.perm _)))))
    rw [← M.perm_comm hm, hpp, hpp]
    convert this using 7
    split_ifs <;> simp only [(hm _).1]
  · obtain ⟨x, rfl⟩ := M.dart.surjective y
    rw [M.symm_inside_dart] at hy
    have := hlow x hy 2 (Or.inr rfl) e
    simp only [show ¬ ((2 : Fin 4) = 1) by decide, if_false] at this
    show M.turnHeight h (M.dart (M.innerEnd (M.perm (M.perm _)))) ≤ _ ∧
      _ ≤ M.turnHeight h (M.dart (M.innerEnd (M.perm (m (M.perm _)))))
    rw [← M.perm_comm hm, hpp, hpp]
    convert this using 7
    split_ifs <;> simp only [(hm _).1]
  · obtain ⟨z', t', ha, -, hle⟩ := hcut z t
    exact hle.trans (hL.arc_cut z' (ha hz) t')
  · obtain ⟨z', t', -, ha, hle⟩ := hcut z t
    exact hle.trans (hL.circle_cut z' (ha hz) t')

/-- Over strands stay above: the turned code agrees with the target of the turned layout. -/
theorem oddOver_eq_target_turn (hL : M.cutDisc.IsLayout m k₁ k₂ h zone) {c : D.Crossing}
    (hc : M.inside c = true) (ho : D.oddOver c = LinkPoly.KauffmanDescent.target D h c) :
    D'.oddOver (M.crossing c) =
      LinkPoly.KauffmanDescent.target D' (M.turnHeight h) (M.crossing c) := by
  have hsup : ∀ d, h d ≤ Finset.univ.sup h := fun d => Finset.le_sup (Finset.mem_univ d)
  have hne : ∀ i : ZMod 4, h (c, i) ≠ h (c, i + 1) := fun i e => by
    have k1 : ∀ i : ZMod 4, i + 1 ≠ i ∧ i + 1 ≠ i + 2 := by decide
    rcases hL.injective (c, i) (c, i + 1) hc hc e with g | g
    · exact (k1 i).1 (congrArg Prod.snd g)
    · exact (k1 i).2 (congrArg Prod.snd g)
  have hall := (oddOver_eq_target_iff (fun d => (hL.opp d).1) (hne 0)).1 ho
  refine (oddOver_eq_target_iff (fun y => ?_) ?_).2 fun i hi => ?_
  · obtain ⟨x, rfl⟩ := M.dart.surjective y
    rw [← M.dart_opp, M.turnHeight_dart, M.turnHeight_dart, (hL.opp x).1]
  all_goals
    have hsub : ∀ i : ZMod 4, M.dart.symm (M.crossing c, i + 1) =
        if M.reverses then ((M.dart.symm (M.crossing c, i)).1, (M.dart.symm (M.crossing c, i)).2 - 1)
        else D.rot (M.dart.symm (M.crossing c, i)) := fun i => by
      have e := M.symm.dart_rot ((M.crossing c, i) : D'.Dart)
      rw [show M.symm.inside (M.crossing c) = true from (M.symm_inside_crossing c).trans hc,
        Bool.true_and] at e
      exact e
    have hfst : ∀ i : ZMod 4, (M.dart.symm (M.crossing c, i)).1 = c := fun i =>
      M.crossing.injective ((M.dart_fst _).symm.trans (by rw [M.dart.apply_symm_apply]))
  · unfold turnHeight
    have e := hsub 0
    rw [zero_add] at e
    rw [e]
    obtain ⟨⟨c', j⟩, hj⟩ : ∃ x, M.dart.symm (M.crossing c, 0) = x := ⟨_, rfl⟩
    have hc' := hfst 0
    rw [hj] at hc'
    subst hc'
    rw [hj]
    have := hsup (c', j)
    have h1 := hne j
    have h2 := hne (j - 1)
    rw [sub_add_cancel] at h2
    have := hsup (c', j - 1)
    split_ifs
    · dsimp only at *
      omega
    · exact h1
  · unfold turnHeight
    rw [hsub i]
    have hov : D'.isOver (M.crossing c, i) =
        (D.isOver (M.dart.symm (M.crossing c, i)) != M.reverses) := by
      have e := M.isOver_dart (M.dart.symm (M.crossing c, i))
      rwa [M.dart.apply_symm_apply, hfst, hc, Bool.true_and] at e
    rw [hov] at hi
    obtain ⟨⟨c', j⟩, hj⟩ : ∃ x, M.dart.symm (M.crossing c, i) = x := ⟨_, rfl⟩
    have hc' := hfst i
    rw [hj] at hi hc' ⊢
    subst hc'
    cases hr : M.reverses <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at hi ⊢
    · rw [Bool.bne_false] at hi
      exact hall j hi
    · have hover : D.isOver (c', j - 1) = true := by
        have e := D.isOver_rot c' (j - 1)
        rw [sub_add_cancel] at e
        cases hq : D.isOver (c', j - 1) <;> simp [hq] at e <;> simp [e] at hi ⊢
      have h1 := hall (j - 1) hover
      rw [sub_add_cancel] at h1
      have := hsup (c', j)
      dsimp only at *
      omega

end Layout

include M in
/-- Each component of the turned code meets the image of the code outside or of a closed curve
inside. -/
theorem numComponentsB_le : D'.numComponentsB ≤ D.numComponentsB := by
  classical
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨o'⟩ := D'.nonempty_orientation
  obtain ⟨m, hm, hj⟩ := M.cutDisc.exists_mate o
  have hmm := CutDisc.mate_spec hm hj
  have edgeRel : ∀ d, D'.componentSetoid d (D'.edge d) := fun d =>
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hJ : ∀ {x y}, M.cutDisc.joinedSetoid x y →
      D'.componentSetoid (M.dart x) (M.dart y) := by
    intro x y hxy
    have hle : M.symm.cutDisc.joinedSetoid ≤ D'.componentSetoid := by
      refine Setoid.eqvGen_le ?_
      rintro u v (rfl | rfl)
      · rw [CutDisc.cutEdge]
        split_ifs
        · exact edgeRel u
        · exact Setoid.refl' _ _
      · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    exact hle (M.joined_dart hxy)
  have hgate : ∀ k, D'.componentSetoid (M.dart (M.innerEnd k)) (M.dart (M.outerEnd (M.perm k))) :=
    fun k => M.edge_dart_innerEnd k ▸ edgeRel _
  let f : D.Dart → Quotient D'.componentSetoid := fun d =>
    if h : ∃ k, M.cutDisc.joinedSetoid d (M.innerEnd k) then ⟦M.dart (M.outerEnd h.choose)⟧
    else ⟦M.dart d⟧
  have houter : ∀ k j, ¬ M.cutDisc.joinedSetoid (M.outerEnd k) (M.innerEnd j) := fun k j hh => by
    have := M.cutDisc.inside_eq_of_joined hh
    rw [show M.cutDisc.inside (M.outerEnd k).1 = false from M.inside_outerEnd k,
      show M.cutDisc.inside (M.innerEnd j).1 = true from M.inside_innerEnd j] at this
    exact Bool.false_ne_true this
  have hpair : ∀ k j, M.cutDisc.joinedSetoid (M.innerEnd k) (M.innerEnd j) →
      D'.componentSetoid (M.dart (M.outerEnd k)) (M.dart (M.outerEnd j)) := by
    intro k j hkj
    have h' : M.cutDisc.joinedSetoid (M.innerEnd (M.perm k)) (M.innerEnd (M.perm j)) :=
      (hj _ _).2 (((hj k j).1 hkj).imp (fun e => by rw [e]) fun e => by rw [e, M.perm_comm hmm])
    have g1 := hgate (M.perm k)
    have g2 := hgate (M.perm j)
    rw [M.perm_perm] at g1 g2
    exact Setoid.trans' _ (Setoid.symm' _ g1) (Setoid.trans' _ (hJ h') g2)
  have hf : ∀ d, ∀ k, M.cutDisc.joinedSetoid d (M.innerEnd k) →
      f d = ⟦M.dart (M.outerEnd k)⟧ := by
    intro d k hk
    have h : ∃ k, M.cutDisc.joinedSetoid d (M.innerEnd k) := ⟨k, hk⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    exact Quotient.sound (hpair _ _ (Setoid.trans' _ (Setoid.symm' _ h.choose_spec) hk))
  have hsame : ∀ x y, M.cutDisc.joinedSetoid x y → f x = f y := by
    intro x y hxy
    by_cases hy : ∃ k, M.cutDisc.joinedSetoid y (M.innerEnd k)
    · obtain ⟨k, hk⟩ := hy
      rw [hf y k hk, hf x k (Setoid.trans' _ hxy hk)]
    · have hx : ¬ ∃ k, M.cutDisc.joinedSetoid x (M.innerEnd k) := fun ⟨k, hk⟩ =>
        hy ⟨k, Setoid.trans' _ (Setoid.symm' _ hxy) hk⟩
      show dite _ _ _ = dite _ _ _
      rw [dif_neg hx, dif_neg hy]
      exact Quotient.sound (hJ hxy)
  have hinv : ∀ x y, D.componentSetoid x y → f x = f y := by
    have hle : D.componentSetoid ≤ Setoid.ker f := by
      refine Setoid.eqvGen_le ?_
      rintro u v (rfl | rfl)
      · by_cases hu : M.inside (D.edge u).1 = M.inside u.1
        · exact hsame _ _ (Relation.EqvGen.rel _ _ (Or.inl (if_pos hu).symm))
        · show f u = f (D.edge u)
          have e : ∀ k, f (M.innerEnd k) = f (M.outerEnd k) := fun k => by
            rw [hf _ k (Setoid.refl' _ _)]
            show _ = dite _ _ _
            rw [dif_neg fun ⟨j, hj'⟩ => houter k j hj']
          obtain ⟨k, rfl | rfl⟩ := M.edge_crossing u hu
          · rw [M.edge_innerEnd]
            exact e k
          · rw [M.edge_outerEnd]
            exact (e k).symm
      · exact hsame _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
    exact fun x y hxy => hle hxy
  rw [← card_component, ← card_component]
  refine Fintype.card_le_of_surjective
    (fun X : D.Component => (Sum.map (Quotient.lift f hinv) (Fin.cast M.loops_eq.symm) X :
      D'.Component)) ?_
  rintro (q | i)
  · obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    obtain ⟨d, rfl⟩ := M.dart.surjective y
    by_cases hd : ∃ k, M.cutDisc.joinedSetoid d (M.innerEnd k)
    · obtain ⟨k, hk⟩ := hd
      refine ⟨Sum.inl ⟦M.outerEnd (M.perm k)⟧, congrArg Sum.inl ?_⟩
      show f _ = _
      show dite _ _ _ = _
      rw [dif_neg fun ⟨j, hj'⟩ => houter _ j hj']
      exact Quotient.sound (Setoid.symm' _ (Setoid.trans' _ (hJ hk) (hgate k)))
    · refine ⟨Sum.inl ⟦d⟧, congrArg Sum.inl ?_⟩
      show dite _ _ _ = _
      rw [dif_neg hd]
  · exact ⟨Sum.inr (Fin.cast M.loops_eq i), rfl⟩

include M in
/-- **A turn keeps the number of components.** -/
theorem numComponentsB_eq : D'.numComponentsB = D.numComponentsB :=
  le_antisymm M.numComponentsB_le M.symm.numComponentsB_le

end DiscMutation

end PD

end Diagram
