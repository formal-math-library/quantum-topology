import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Lemmas.Jacobi.ConwayState.WheelBase
import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Published3.Diagram.SplitUnion
import Canon.Published3.Diagram.TorusLinkDiagram

/-!
# The codes of small link diagrams

The codes of the closed two-strand braids, of the curl and the Hopf link among them, and of two
curls drawn apart, are the standard diagrams of the torus links `T(2, n)` and their split union.

## Main results

* `Published3.Links.toLinkDiagram_torusLinkDiagram_two`: the closure of `σ₁ⁿ` on two strands.
* `Published3.Links.toLinkDiagram_torusLinkDiagram_two_one`: the curl.
* `Published3.Links.toLinkDiagram_torusLinkDiagram_two_two`: the Hopf link.
* `Published3.Links.toLinkDiagram_orientedSplitUnion_curl`: two curls drawn apart.
-/

open Diagram

namespace Published3.Links

/-- Codes with the same number of crossings are equal when they have as many free circles, the same
edges and the same signs. -/
theorem code_ext {n l l' : ℕ} {e e' : Equiv.Perm (Fin n × Fin 4)} {p p' : Fin n → Bool}
    (hl : l = l') (he : ∀ x, e x = e' x) (hp : ∀ c, p c = p' c) {h₁ h₂ h₃ h₁' h₂' h₃'} :
    (⟨⟨n, l, e, h₁, h₂⟩, p, h₃⟩ : Canon.LinkDiagram) = ⟨⟨n, l', e', h₁', h₂'⟩, p', h₃'⟩ := by
  obtain rfl := Equiv.ext he
  obtain rfl := funext hp
  subst hl
  rfl

/-- The word of the standard diagram of `T(2, n)` repeats the only generator `n` times. -/
theorem flatten_replicate_map_finRange (n : ℕ) :
    (List.replicate n ((List.finRange (2 - 1)).map fun i => (i, true))).flatten =
      List.replicate n ((0 : Fin (2 - 1)), true) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl

/-- Every letter of a word on two strands crosses at both positions, so that the next letter at
either of them is the next letter of the word. -/
theorem nextLetterAt_two (w : List (Fin (2 - 1) × Bool)) {p : ℕ} (hp : p < 2) :
    Braid.nextLetterAt (n := 2) w p = finRotate w.length := by
  rw [Braid.nextLetterAt, Braid.lettersAt, List.filter_eq_self.2 fun j _ => ?_,
    Jacobi.formPerm_finRange]
  have : (w.get j).1.val = 0 := by omega
  simp only [this, decide_eq_true_eq]
  omega

/-- The rotation of the numbers below `n` adds one. -/
theorem finRotate_eq_add_one {n : ℕ} [NeZero n] (i : Fin n) : finRotate n i = i + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact finRotate_apply i

/-- The inverse rotation of the numbers below `n` subtracts one. -/
theorem finRotate_symm_eq_sub_one {n : ℕ} [NeZero n] (i : Fin n) :
    (finRotate n).symm i = i - 1 := by
  rw [Equiv.symm_apply_eq, finRotate_eq_add_one, sub_add_cancel]

/-- The arcs of a closed braid on two strands: each end below a crossing is joined to the end above
the next crossing, on the same side. -/
theorem closureEdge_two (w : List (Fin (2 - 1) × Bool)) (c : Fin w.length) (i : ZMod 4) :
    Braid.closureEdge (n := 2) w (c, i) =
      (if i = 0 ∨ i = 3 then finRotate w.length c else (finRotate w.length).symm c, 1 - i) := by
  have h0 : ∀ c : Fin w.length, (w.get c).1.val = 0 := fun c => by omega
  have hp : Braid.dartPosition (n := 2) w (c, i) = if i = 0 ∨ i = 1 then 1 else 0 := by
    rw [Braid.dartPosition, h0]
  have hn : Braid.nextLetterAt (n := 2) w (Braid.dartPosition (n := 2) w (c, i)) =
      finRotate w.length := nextLetterAt_two w (by rw [hp]; split_ifs <;> omega)
  have hd : ∀ (j : Fin w.length) (b : Bool),
      Braid.dartAt (n := 2) w j (Braid.dartPosition (n := 2) w (c, i)) b =
        if i = 0 ∨ i = 1 then (if b then 0 else 1) else if b then 3 else 2 := fun j b => by
    rw [Braid.dartAt, hp, h0]
    by_cases hi : i = 0 ∨ i = 1 <;> simp [hi]
  have key : ∀ i : ZMod 4,
      (if i = 0 ∨ i = 1 then (if (!decide (i = 0 ∨ i = 3)) = true then 0 else 1)
        else if (!decide (i = 0 ∨ i = 3)) = true then 3 else 2) = 1 - i := by decide
  rw [Braid.closureEdge, hn, ← key]
  by_cases hi : i = 0 ∨ i = 3 <;> simp [hi, hd]

/-- A non-empty word in the only generator of the braids on two strands closes up to the code of
the closed two-strand braid. -/
theorem toLinkDiagram_closureDiagram_two (w : List (Fin (2 - 1) × Bool)) [NeZero w.length]
    (hw : ∀ a ∈ w, a.2 = true) :
    (Braid.closureDiagram (n := 2) w).toLinkDiagram (Braid.closureOrientation w) =
      Canon.LinkDiagram.twoBraid w.length := by
  have hb : ∀ c : Fin w.length, (w.get c).2 = true := fun c => hw _ (w.get_mem c)
  have h0 : ∀ c : Fin w.length, (w.get c).1.val = 0 := fun c => by omega
  have hodd : ∀ c : Fin w.length, (Braid.closureDiagram (n := 2) w).oddOver c = true := fun c =>
    congrArg (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == ·) (hb c)
  have hslot : ∀ x : Fin w.length × Fin 4,
      (Braid.closureDiagram (n := 2) w).slotDart (Braid.closureOrientation w) x =
        (x.1, 2 + (ZMod.finEquiv 4) x.2) := fun x => by
    refine Prod.ext rfl (congrArg (· + (ZMod.finEquiv 4) x.2) ?_)
    exact congrArg (fun b => bif b then _ else _) (hodd x.1)
  have hedge : ∀ x : Fin w.length × Fin 4,
      (Braid.closureDiagram (n := 2) w).edge (x.1, 2 + (ZMod.finEquiv 4) x.2) =
        (((Canon.LinkDiagram.twoBraid w.length).edge x).1,
          2 + (ZMod.finEquiv 4) ((Canon.LinkDiagram.twoBraid w.length).edge x).2) := by
    rintro ⟨c, s⟩
    have key : ∀ s : Fin 4, 1 - (2 + (ZMod.finEquiv 4) s) =
      2 + (ZMod.finEquiv 4) ((![1, 0, 3, 2] : Fin 4 → Fin 4) s) := by decide
    have key' : ∀ s : Fin 4, (2 + (ZMod.finEquiv 4) s = 0 ∨ 2 + (ZMod.finEquiv 4) s = 3) ↔
      (s = 1 ∨ s = 2) := by decide
    refine (closureEdge_two w c _).trans ?_
    rw [finRotate_eq_add_one, finRotate_symm_eq_sub_one, key]
    simp only [key']
    fin_cases s <;> rfl
  have hloops : (Braid.closureDiagram (n := 2) w).loops = 0 := by
    change (Finset.univ.filter fun p : Fin 2 =>
      ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card = 0
    rw [Finset.card_filter_eq_zero_iff]
    intro p _ hp
    have := hp (w.get 0) (w.get_mem 0)
    rw [h0] at this
    omega
  have hpos : (Braid.closureDiagram (n := 2) w).isPositiveAt (Braid.closureOrientation w) =
      fun _ => true := funext fun c => congrArg ((true == false) != ·) (hodd c)
  refine code_ext hloops (fun x => ?_) fun c => congrFun hpos c
  refine ((Braid.closureDiagram (n := 2) w).slotDart (Braid.closureOrientation w)).injective ?_
  refine ((Braid.closureDiagram (n := 2) w).slotDart_toLinkDiagram_edge
    (Braid.closureOrientation w) x).trans ?_
  exact (congrArg (Braid.closureDiagram (n := 2) w).edge (hslot x)).trans
    ((hedge x).trans (hslot _).symm)

/-- The standard diagram of the torus link `T(2, n)` has the code of the closure of the braid `σ₁ⁿ`
on two strands. -/
theorem toLinkDiagram_torusLinkDiagram_two (n : ℕ) [NeZero n] :
    (torusLinkDiagram 2 n).1.toLinkDiagram (torusLinkDiagram 2 n).2 =
      Canon.LinkDiagram.twoBraid n := by
  have hw := flatten_replicate_map_finRange n
  set w := (List.replicate n ((List.finRange (2 - 1)).map fun i => (i, true))).flatten
  have hl : w.length = n := by rw [hw, List.length_replicate]
  have : NeZero w.length := ⟨by rw [hl]; exact NeZero.ne n⟩
  have heq : ∀ {m : ℕ} [NeZero m], m = n →
      Canon.LinkDiagram.twoBraid m = Canon.LinkDiagram.twoBraid n := by
    rintro m _ rfl
    rfl
  refine (toLinkDiagram_closureDiagram_two w fun a ha => ?_).trans (heq hl)
  rw [hw] at ha
  rw [List.eq_of_mem_replicate ha]

/-- The standard diagram of `T(2, 1)` has the code of the positive curl. -/
theorem toLinkDiagram_torusLinkDiagram_two_one :
    (torusLinkDiagram 2 1).1.toLinkDiagram (torusLinkDiagram 2 1).2 = Canon.LinkDiagram.curl :=
  toLinkDiagram_torusLinkDiagram_two 1

/-- The standard diagram of `T(2, 2)` has the code of the positive Hopf link. -/
theorem toLinkDiagram_torusLinkDiagram_two_two :
    (torusLinkDiagram 2 2).1.toLinkDiagram (torusLinkDiagram 2 2).2 =
      Canon.LinkDiagram.hopfLink :=
  toLinkDiagram_torusLinkDiagram_two 2

/-- The split union of two diagrams of `T(2, 1)` has the code of two positive curls drawn apart. -/
theorem toLinkDiagram_orientedSplitUnion_curl :
    (orientedSplitUnion (torusLinkDiagram 2 1) (torusLinkDiagram 2 1)).1.toLinkDiagram
      (orientedSplitUnion (torusLinkDiagram 2 1) (torusLinkDiagram 2 1)).2 =
        Canon.LinkDiagram.twoCurls := by
  refine code_ext (n := 2) rfl ?_ ?_
  · decide
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

end Published3.Links
