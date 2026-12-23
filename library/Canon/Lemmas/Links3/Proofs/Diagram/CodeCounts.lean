import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Diagram.SeifertCircles
import Canon.Lemmas.CombinatorialMap.Turning
import Canon.Lemmas.Diagram.CutCrossing
import Canon.Lemmas.Graph.TruncationPlanar

/-!
# Counts and properties of planar diagram codes

A code `Canon.UnorientedDiagram` may describe a virtual link diagram.  The planar ones among them
are the codes `Diagram.PD`, up to relabelling: a planar code is read as a code with labelled darts
by `Diagram.PD.ofUnoriented`, and every code with labelled darts is a relabelling of one that arises
so.  On planar codes the two definitions of the circles of a state, of Seifert circles, adequacy,
nugatory crossings and mirror images agree.

## Main results

* `Published3.Links.CodeCounts.exists_iso_ofUnoriented`: every code with labelled darts arises.
* `Published3.Links.CodeCounts.stateCircles_eq_numCircles`: the circles of a state.
* `Published3.Links.CodeCounts.numSeifertCircles_eq`: the Seifert circles.
* `Published3.Links.CodeCounts.isBAdequate_iff`: `B`-adequate diagrams.
* `Published3.Links.CodeCounts.isNugatory_iff`: nugatory crossings.
* `Published3.Links.CodeCounts.mirror_toLinkDiagram`: mirror images.
-/

open Equiv Diagram

namespace Published3.Links.CodeCounts

/-- Every code with labelled darts is a relabelling of one read from a planar code. -/
theorem exists_iso_ofUnoriented (P : PD) :
    ∃ (D : Canon.UnorientedDiagram) (h : D.IsPlanar), (PD.ofUnoriented D h).Iso P :=
  ⟨P.toUnoriented, P.isPlanar_toUnoriented, P.iso_ofUnoriented_toUnoriented⟩

/-! ### Circles -/

/-- A planar code has as many circles in a state, given by the set of its `B`-smoothings, as the
code with labelled darts read from it. -/
theorem stateCircles_eq_numCircles (D : Canon.UnorientedDiagram) (h : D.IsPlanar)
    (B : Finset (Fin D.numCrossings)) :
    D.stateCircles B =
      (PD.ofUnoriented D h).numCircles fun c : Fin D.numCrossings => decide (c ∈ B) :=
  ((PD.numCircles_ofUnoriented D h _).trans
    (congrArg D.stateCircles (PD.trueSet_decide_mem B))).symm

/-- A planar oriented code has as many Seifert circles as the code with labelled darts and
directions read from it. -/
theorem numSeifertCircles_eq (D : Canon.LinkDiagram) (h : D.IsPlanar) :
    D.numSeifertCircles = (PD.ofUnoriented D.toUnorientedDiagram h).numSeifertCircles
      (PD.ofLinkOrientation D h) :=
  (PD.numCircles_seifertResolution_ofLinkOrientation D h).symm

/-- A planar code is `B`-adequate exactly when the code with labelled darts read from it is. -/
theorem isBAdequate_iff (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    D.IsBAdequate ↔ (PD.ofUnoriented D h).IsBAdequate :=
  (PD.isBAdequate_ofUnoriented_iff D h).symm

/-! ### Nugatory crossings -/

/-- When all crossings but one are turned round, different slots still have different images. -/
theorem injective_turnExcept (D : Canon.UnorientedDiagram) (c : Fin D.numCrossings) :
    Function.Injective (D.turnExcept c) := by
  intro a b hab
  unfold Canon.UnorientedDiagram.turnExcept Canon.UnorientedDiagram.turn at hab
  split_ifs at hab with ha hb hb
  · exact hab
  · exact absurd ((congrArg Prod.fst hab).symm.trans ha) hb
  · exact absurd ((congrArg Prod.fst hab).trans hb) ha
  · simpa [Prod.ext_iff] using hab

/-- Slots joined by edges and by turning round all crossings but one are joined by edges and by
turning round all crossings. -/
theorem generatedSetoid_turnExcept_le (D : Canon.UnorientedDiagram) (c : Fin D.numCrossings) :
    Canon.generatedSetoid D.edge (D.turnExcept c) ≤ Canon.generatedSetoid D.edge D.turn := by
  refine Setoid.eqvGen_le ?_
  rintro a b (hab | hab)
  · exact .rel _ _ (Or.inl hab)
  · unfold Canon.UnorientedDiagram.turnExcept at hab
    split_ifs at hab
    · exact hab ▸ .refl _
    · exact .rel _ _ (Or.inr hab)

/-- A crossing is nugatory for the cut test exactly when some two neighbouring slots at it are not
joined any more once it is cut out. -/
theorem isNugatory_iff_exists_not_rel (D : Canon.UnorientedDiagram) (c : Fin D.numCrossings) :
    D.IsNugatory c ↔
      ∃ s : Fin 4, ¬ Canon.generatedSetoid D.edge (D.turnExcept c) (c, s) (c, s + 1) := by
  have hturn : Function.Injective D.turn := fun a b hab => by
    simpa [Canon.UnorientedDiagram.turn, Prod.ext_iff] using hab
  rw [Canon.UnorientedDiagram.IsNugatory,
    Canon.numClassesUnder_eq_card_quotient D.edge.injective hturn,
    Canon.numClassesUnder_eq_card_quotient D.edge.injective (injective_turnExcept D c)]
  constructor
  · intro hlt
    by_contra! hrel
    refine absurd hlt (not_lt.2 (Setoid.card_quotient_le_of_le_o (Setoid.eqvGen_le ?_)))
    rintro a b (hab | hab)
    · exact .rel _ _ (Or.inl hab)
    · by_cases ha : a.1 = c
      · subst ha hab
        exact hrel a.2
      · exact .rel _ _ (Or.inr ((if_neg ha).trans hab))
  · rintro ⟨s, hs⟩
    exact Setoid.card_quotient_lt_of_rel (generatedSetoid_turnExcept_le D c) hs
      (.rel _ _ (Or.inr rfl))

/-- The turn round every crossing of a code except one, whose darts stay in place. -/
def rotExcept (P : PD) (c : P.Crossing) (d : P.Dart) : P.Dart := if d.1 = c then d else P.rot d

/-- A crossing of a code is nugatory exactly when some two neighbouring darts at it are not joined
any more once the crossing is cut out: two corners in one face are separated by a circle that meets
the diagram in the crossing alone. -/
theorem isNugatory_iff_exists_not_eqvGen (P : PD) (c : P.Crossing) :
    P.IsNugatory c ↔ ∃ i : ZMod 4,
      ¬ Relation.EqvGen (fun a b => P.edge a = b ∨ rotExcept P c a = b) (c, i) (c, i + 1) := by
  have hα : ∀ d, P.edgePerm (P.edgePerm d) = d := P.edge_edge
  constructor
  · rintro ⟨i, j, hij, hs⟩
    set x : P.Dart := (c, i - 1) with hx
    set y : P.Dart := (c, j - 1) with hy
    have hσ : ∀ k : ZMod 4, P.rotPerm (c, k - 1) = (c, k) := fun k =>
      Prod.ext rfl (sub_add_cancel k 1)
    have hxy : x ≠ y := fun he => hij (sub_left_injective (congrArg Prod.snd he))
    have hface : (P.rotPerm * P.edgePerm).SameCycle (P.edgePerm x) (P.edgePerm y) := by
      rw [← Perm.sameCycle_apply_left, ← Perm.sameCycle_apply_right]
      simpa only [Perm.mul_apply, hα, hx, hy, hσ] using hs
    have hsep := (CombinatorialMapB.IsTurning.split_face hα P.isGenusZero hxy
      (P.sameCycle_rotPerm_of_fst_eq c _ _) hface).2
    by_contra! hrel
    have hall : ∀ k : ℕ, ∀ i : ZMod 4,
        Relation.EqvGen (fun a b => P.edge a = b ∨ rotExcept P c a = b) (c, i) (c, i + k) := by
      intro k i
      induction k with
      | zero => simpa using Relation.EqvGen.refl _
      | succ k ih =>
        have := hrel (i + k)
        rw [add_assoc] at this
        exact_mod_cast ih.trans _ _ _ this
    refine hsep ?_
    have hle : Relation.EqvGen.setoid (fun a b => P.edge a = b ∨ rotExcept P c a = b) ≤
        Perm.SameCycle.setoid (P.rotPerm * swap x y) ⊔ Perm.SameCycle.setoid P.edgePerm := by
      refine Setoid.eqvGen_le ?_
      rintro a b (rfl | rfl)
      · exact (le_sup_right : Perm.SameCycle.setoid P.edgePerm ≤ _) ⟨1, rfl⟩
      · unfold rotExcept
        split_ifs with ha
        · exact Setoid.refl' _ _
        · refine (le_sup_left : Perm.SameCycle.setoid (P.rotPerm * swap x y) ≤ _) ⟨1, ?_⟩
          rw [zpow_one, Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => ha (congrArg Prod.fst e))
            fun e => ha (congrArg Prod.fst e)]
          rfl
    have hk := hall (j - i).val (i - 1)
    rw [ZMod.natCast_zmod_val, show i - 1 + (j - i) = j - 1 by ring] at hk
    exact hle hk
  · rintro ⟨s, hs⟩
    by_contra hn
    refine hs (.symm _ _ ?_)
    set φ : Perm P.Dart := P.rotPerm * P.edgePerm with hφ
    set x : P.Dart := (c, s + 1) with hx
    have hex : ∃ m, ((φ ^ (m + 1)) x).1 = c := ⟨orderOf φ - 1, by
      rw [Nat.sub_add_cancel (orderOf_pos φ), pow_orderOf_eq_one]; rfl⟩
    obtain ⟨m, hm, hmin⟩ : ∃ m, ((φ ^ (m + 1)) x).1 = c ∧ ∀ k < m, ((φ ^ (k + 1)) x).1 ≠ c :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    have hback : (φ ^ (m + 1)) x = x := by
      by_contra hne
      refine hn ⟨((φ ^ (m + 1)) x).2, x.2, fun he => hne (Prod.ext hm he), ?_⟩
      have hsame : φ.SameCycle ((φ ^ (m + 1)) x) x :=
        (Perm.sameCycle_pow_left (n := m + 1)).2 (Perm.SameCycle.refl φ x)
      rwa [show (φ ^ (m + 1)) x = (c, ((φ ^ (m + 1)) x).2) from Prod.ext hm rfl] at hsame
    have along : ∀ k ≤ m, Relation.EqvGen (fun a b => P.edge a = b ∨ rotExcept P c a = b) x
        ((φ ^ k) x) := by
      intro k
      induction k with
      | zero => exact fun _ => .refl _
      | succ k ih =>
        intro hk
        refine .trans _ _ _ (ih (by omega)) (.trans _ _ _ (.rel _ _ (Or.inl rfl))
          (.rel _ _ (Or.inr ?_)))
        have hne := hmin k (by omega)
        rw [pow_succ'] at hne ⊢
        exact if_neg hne
    refine .trans _ _ _ (along m le_rfl) (.rel _ _ (Or.inl ?_))
    rw [pow_succ'] at hback
    exact P.rotPerm.injective hback

/-- A crossing of a planar code is nugatory for the cut test exactly when fewer than four faces of
the code with labelled darts meet at it. -/
theorem isNugatory_iff (D : Canon.UnorientedDiagram) (h : D.IsPlanar) (c : Fin D.numCrossings) :
    D.IsNugatory c ↔ (PD.ofUnoriented D h).IsNugatory c :=
  (isNugatory_iff_exists_not_rel D c).trans
    (isNugatory_iff_exists_not_eqvGen (PD.ofUnoriented D h) c).symm

/-! ### Mirror images -/

/-- Codes with the same crossings, free circles, edges and signs are equal. -/
theorem linkDiagram_ext {n l : ℕ} {e e' : Perm (Fin n × Fin 4)} {p p' : Fin n → Bool}
    (he : e = e') (hp : p = p') {h₁ h₂ h₃ h₁' h₂' h₃'} :
    (⟨⟨n, l, e, h₁, h₂⟩, p, h₃⟩ : Canon.LinkDiagram) = ⟨⟨n, l, e', h₁', h₂'⟩, p', h₃'⟩ := by
  subst he hp
  rfl

/-- The mirror image of an oriented code, read with the slot `0` of every crossing at the incoming
end of the lower strand, is the mirror image of the code read in this way. -/
theorem mirror_toLinkDiagram (P : PD) (o : P.Orientation) (o' : P.mirror.Orientation)
    (h : ∀ d, o'.out d = o.out d) : P.mirror.toLinkDiagram o' = (P.toLinkDiagram o).mirror := by
  have hpos : ∀ c : P.Crossing, P.mirror.isPositiveAt o' c = !P.isPositiveAt o c := fun c => by
    have key : ∀ a b v : Bool, ((a == b) != !v) = !((a == b) != v) := by decide
    exact (congrArg₂ (fun a b => (a == b) != !P.isOver (c, 1)) (h (c, 0)) (h (c, 1))).trans
      (key _ _ _)
  have hslot : ∀ x : Fin P.numCrossings × Fin 4, P.mirror.slotDart o' x =
      P.slotDart o ((P.toLinkDiagram o).rotateSlots
        (fun c => if P.isPositiveAt o c then 3 else 1) x) := fun x => by
    have key : ∀ (a b v : Bool) (s : Fin 4),
        (bif !v then (bif a then (2 : ZMod 4) else 0) else (bif b then 3 else 1)) +
          (ZMod.finEquiv 4) s =
        (bif v then (bif a then (2 : ZMod 4) else 0) else (bif b then 3 else 1)) +
          (ZMod.finEquiv 4) (s + if ((a == b) != v) = true then 3 else 1) := by decide
    exact Prod.ext rfl ((congrArg₂ (fun a b =>
      (bif !P.isOver (x.1, 1) then (bif a then (2 : ZMod 4) else 0) else (bif b then 3 else 1)) +
        (ZMod.finEquiv 4) x.2) (h (x.1, 0)) (h (x.1, 1))).trans (key _ _ _ _))
  refine linkDiagram_ext (Equiv.ext fun x => ?_) (funext hpos)
  refine (P.mirror.slotDart o').injective ((P.mirror.slotDart_toLinkDiagram_edge o' x).trans
    ((congrArg P.edge (hslot x)).trans (Eq.symm ((hslot _).trans ?_))))
  exact (congrArg (P.slotDart o) (((P.toLinkDiagram o).rotateSlots _).apply_symm_apply _)).trans
    (P.slotDart_toLinkDiagram_edge o _)

end Published3.Links.CodeCounts
