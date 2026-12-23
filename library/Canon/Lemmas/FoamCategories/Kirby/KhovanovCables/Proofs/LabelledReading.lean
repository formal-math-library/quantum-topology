/-
Readings of labelled words as codes.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CodeLines
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.WordLabels

/-!
# Readings from labels

A closed planar word whose places are labelled by the arcs of a code, level by level, is read as
this code, if places with the same arc are joined.  For this it is enough that the arcs carry names,
kept by the strands of crossings, such that places with the same name are on one closed curve of the
word.

## Main results

* `FoamCat.exists_wordReading_of_isLabelled`: readings from labels.
-/

open Canon (LinkDiagram)
open Canon.LinkHomology (MarkedPoint)

namespace FoamCat

open PlanarPiece

variable {β : Type*} {cr : Bool → (Fin 4 → β) → Prop} {p : PlanarPiece} {X Y : List β}

theorem PieceLabels.length (h : PieceLabels cr p X Y) : Y.length = p.after X.length := by
  rcases p with i | i | ⟨i, o⟩
  · obtain ⟨U, V, e, -, rfl, rfl⟩ := h
    simp [PlanarPiece.after]; omega
  · obtain ⟨U, V, e, -, rfl, rfl⟩ := h
    simp [PlanarPiece.after]; omega
  · obtain ⟨U, V, e, -, rfl, rfl, -⟩ := h
    simp [PlanarPiece.after]

/-- The number of labels at a level. -/
theorem IsLabelled.length {cr : ℕ → Bool → (Fin 4 → β) → Prop} {w : List PlanarPiece}
    {L : ℕ → List β} (h : IsLabelled cr w L) :
    ∀ l ≤ w.length, (L l).length = wordAfter (L 0).length (w.take l)
  | 0, _ => by simp [wordAfter]
  | l + 1, hl => by
    rw [List.take_succ_eq_append_getElem hl, wordAfter_append, ← h.length l (by omega),
      (h l _ (List.getElem?_eq_getElem hl)).length]
    rfl

/-- The two strands more at a turnback. -/
theorem getElem?_append_cons_cons (U V : List β) (a b : β) (x : ℕ) :
    (U ++ a :: b :: V)[if x < U.length then x else x + 2]? = (U ++ V)[x]? := by
  split_ifs with hx
  · rw [List.getElem?_append_left hx, List.getElem?_append_left hx]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      show x + 2 - U.length = x - U.length + 2 by omega]
    rfl

/-- The labels at a turnback on the side `s`. -/
theorem getElem?_turnPartner (s : Bool) (U V : List β) (a : β) (e : Bool × ℕ) :
    (if (turnPartner s U.length e).1 = s then U ++ a :: a :: V else U ++ V)[
        (turnPartner s U.length e).2]? =
      (if e.1 = s then U ++ a :: a :: V else U ++ V)[e.2]? := by
  obtain ⟨b, x⟩ := e
  by_cases hb : b = s
  · subst hb
    by_cases h₁ : x = U.length
    · simp [turnPartner, h₁]
    by_cases h₂ : x = U.length + 1
    · simp [turnPartner, h₂]
    have h := getElem?_append_cons_cons U V a a (if x < U.length then x else x - 2)
    rw [show (if (if x < U.length then x else x - 2) < U.length then
      if x < U.length then x else x - 2 else (if x < U.length then x else x - 2) + 2) = x by
        split_ifs <;> omega] at h
    simpa [turnPartner, h₁, h₂] using h.symm
  · simp only [turnPartner, hb, if_false, if_true]
    exact getElem?_append_cons_cons U V a a x

/-- **Strands that take no part in a crossing keep their labels.** -/
theorem PieceLabels.partner (h : PieceLabels cr p X Y) {e : Bool × ℕ}
    (he : p.partner true e = p.partner false e) :
    (if (p.partner true e).1 then Y else X)[(p.partner true e).2]? =
      (if e.1 then Y else X)[e.2]? := by
  rcases p with i | i | ⟨i, o⟩
  · obtain ⟨U, V, a, rfl, rfl, rfl⟩ := h
    exact getElem?_turnPartner true U V a e
  · obtain ⟨U, V, a, rfl, rfl, rfl⟩ := h
    have h := getElem?_turnPartner false U V a e
    simp only [← Bool.not_eq_true, ite_not] at h
    exact h
  · obtain ⟨U, V, a, rfl, rfl, rfl, -⟩ := h
    obtain ⟨b, x⟩ := e
    have h₁ : x ≠ U.length := by
      rintro rfl
      cases o <;> simp [PlanarPiece.partner] at he
    have h₂ : x ≠ U.length + 1 := by
      rintro rfl
      cases o <;> simp [PlanarPiece.partner] at he
    have h := (getElem?_append_cons_cons U V (a 0) (a 1)
      (if x < U.length then x else x - 2)).trans (getElem?_append_cons_cons U V (a 3) (a 2)
      (if x < U.length then x else x - 2)).symm
    rw [show (if (if x < U.length then x else x - 2) < U.length then
      if x < U.length then x else x - 2 else (if x < U.length then x else x - 2) + 2) = x by
        split_ifs <;> omega] at h
    cases b <;> simp [PlanarPiece.partner, h₁, h₂, h]

variable {w : List PlanarPiece} {L : ℕ → List β} {ν : Type*} {name : β → ν} {χ : ℕ × ℕ → Prop}

/-- **Properties of places kept by runs are straight labels**, if the corners of crossings do not
have them, together with names of the labels that the strands of crossings keep. -/
theorem IsLabelled.straight {cr : ℕ → Bool → (Fin 4 → β) → Prop} (h : IsLabelled cr w L)
    (h₀ : L 0 = [])
    (hname : ∀ l o e, cr l o e → name (e 2) = name (e 0) ∧ name (e 3) = name (e 1))
    (hχ : ∀ s t, IsRun w s t → (χ s ↔ χ t))
    (hcorner : ∀ l i o e, w[l]? = some (.cross i o) → e.2 = i ∨ e.2 = i + 1 →
      ¬ χ (wordEndPlace l e)) :
    IsLabelled IsStraight w fun l => (L l).mapIdx fun a x => (χ (l, a), name x) := by
  intro l p hp
  have hlen := (List.getElem?_eq_some_iff.1 hp).1
  have hrun : ∀ e : Bool × ℕ, e.2 < (L (l + e.1.toNat)).length →
      p.partner true e = p.partner false e →
      (χ (wordEndPlace l e) ↔ χ (wordEndPlace l (p.partner true e))) := fun e he he' => by
    have hb : l + e.1.toNat ≤ w.length := by have := e.1.toNat_le; omega
    rw [h.length _ hb, h₀] at he
    exact hχ _ _ ⟨⟨hb, he⟩, l, p, e, hp, he', rfl, rfl⟩
  have hmap : ∀ (V : List β) (f g : ℕ → Prop), (∀ a < V.length, f a ↔ g a) →
      V.mapIdx (fun a x => (f a, name x)) = V.mapIdx fun a x => (g a, name x) :=
    fun V f g h => List.ext_getElem (by simp) fun a h₁ _ => by simp [h a (by simpa using h₁)]
  have h := h l p hp
  dsimp only
  rcases p with i | i | ⟨i, o⟩
  · obtain ⟨U, V, a, rfl, hX, hY⟩ := h
    refine ⟨U.mapIdx fun a x => (χ (l, a), name x),
      V.mapIdx fun a x => (χ (l, a + U.length), name x),
      (χ (l + 1, U.length), name a), by simp, by rw [hX, List.mapIdx_append], ?_⟩
    simp only [hY, List.mapIdx_append, List.mapIdx_cons]
    rw [hmap U (fun a => χ (l + 1, a)) (fun a => χ (l, a)) fun x hx => ?_,
      hmap V _ (fun a => χ (l, a + U.length)) fun x hx => ?_]
    · have := hrun (true, U.length) (by simp [hY]) rfl
      simp [wordEndPlace, PlanarPiece.partner, turnPartner] at this
      simp [this, Nat.add_comm 1]
    · have := hrun (false, x + U.length) (by simp [hX]; omega) rfl
      simp [wordEndPlace, PlanarPiece.partner, turnPartner] at this
      rw [this]
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · have := hrun (false, x) (by simp [hX]; omega) rfl
      simp [wordEndPlace, PlanarPiece.partner, turnPartner, hx] at this
      exact this.symm
  · obtain ⟨U, V, a, rfl, hX, hY⟩ := h
    refine ⟨U.mapIdx fun a x => (χ (l + 1, a), name x),
      V.mapIdx fun a x => (χ (l + 1, a + U.length), name x),
      (χ (l, U.length), name a), by simp, ?_, by rw [hY, List.mapIdx_append]⟩
    simp only [hX, List.mapIdx_append, List.mapIdx_cons]
    rw [hmap U (fun a => χ (l, a)) (fun a => χ (l + 1, a)) fun x hx => ?_,
      hmap V _ (fun a => χ (l + 1, a + U.length)) fun x hx => ?_]
    · have := hrun (false, U.length) (by simp [hX]) rfl
      simp [wordEndPlace, PlanarPiece.partner, turnPartner] at this
      simp [this, Nat.add_comm 1]
    · have := hrun (true, x + U.length) (by simp [hY]; omega) rfl
      simp [wordEndPlace, PlanarPiece.partner, turnPartner] at this
      rw [this]
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · have := hrun (true, x) (by simp [hY]; omega) rfl
      simp [wordEndPlace, PlanarPiece.partner, turnPartner, hx] at this
      exact this.symm
  · obtain ⟨U, V, a, rfl, hX, hY, ha⟩ := h
    have hc : ∀ (b : Bool) (x : ℕ), x = U.length ∨ x = U.length + 1 →
        χ (l + b.toNat, x) = False := fun b x hx => eq_false (hcorner l _ o (b, x) hp hx)
    have h₁ := hc false U.length (Or.inl rfl)
    have h₂ := hc false (U.length + 1) (Or.inr rfl)
    have h₃ := hc true U.length (Or.inl rfl)
    have h₄ := hc true (U.length + 1) (Or.inr rfl)
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at h₁ h₂ h₃ h₄
    have hpass : ∀ (b : Bool) (x : ℕ), x ≠ U.length → x ≠ U.length + 1 →
        PlanarPiece.partner b (.cross U.length o) (false, x) = (true, x) := fun b x h h' => by
      simp [PlanarPiece.partner, h, h']
    refine ⟨U.mapIdx fun a x => (χ (l, a), name x),
      V.mapIdx fun a x => (χ (l, a + 1 + 1 + U.length), name x), fun j => (False, name (a j)),
      by simp, ?_, ?_, by simp [hname l o a ha], by simp [hname l o a ha]⟩
    · simp only [hX, List.mapIdx_append, List.mapIdx_cons, Nat.zero_add, Nat.add_comm 1, h₁, h₂]
    · simp only [hY, List.mapIdx_append, List.mapIdx_cons, Nat.zero_add, Nat.add_comm 1, h₃, h₄]
      rw [hmap U (fun a => χ (l + 1, a)) (fun a => χ (l, a)) fun x hx => ?_,
        hmap V _ (fun a => χ (l, a + 1 + 1 + U.length)) fun x hx => ?_]
      · have := hrun (false, x + 1 + 1 + U.length) (by simp [hX]; omega)
          (by rw [hpass _ _ (by omega) (by omega), hpass _ _ (by omega) (by omega)])
        rw [hpass _ _ (by omega) (by omega)] at this
        exact this.symm
      · have := hrun (false, x) (by simp [hX]; omega)
          (by rw [hpass _ _ (by omega) (by omega), hpass _ _ (by omega) (by omega)])
        rw [hpass _ _ (by omega) (by omega)] at this
        exact this.symm

/-- **Readings from labels.**  A closed word whose places are labelled by the arcs of a code is read
as the code, if places whose arcs have the same name have the same straight labels. -/
theorem exists_wordReading_of_isLabelled {D : LinkDiagram} {L : ℕ → List (CodeArc D)}
    (piece : Fin D.numCrossings → ℕ) (hinj : Function.Injective piece)
    (slot : Fin D.numCrossings → Fin 4)
    (hL : IsLabelled (fun l o e => ∃ c, piece c = l ∧ IsCornered D c (slot c) o e) w L)
    (h₀ : L 0 = [])
    (hpiece : ∀ c, ∃ i o, w[piece c]? = some (.cross i o))
    (hfree : ∀ k, ∃ l ≤ w.length, codeArc D (.inr k) ∈ L l) (name : CodeArc D → ν)
    (hname : ∀ c s, name (codeArc D (.inl (c, s + 2))) = name (codeArc D (.inl (c, s))))
    (hjoin : ∀ Λ : ℕ → List (Prop × ν), IsLabelled IsStraight w Λ →
      (∀ l, (Λ l).map Prod.snd = (L l).map name) → ∀ l l' x x', l ≤ w.length → l' ≤ w.length →
        x ∈ Λ l → x' ∈ Λ l' → x.2 = x'.2 → x.1 → x'.1) :
    ∃ R : WordReading w D, (∀ s q, R.LiesOn s q ↔ (L s.1)[s.2]? = some (codeArc D q)) ∧
      R.piece = piece ∧ R.slot = slot := by
  let A (s : ℕ × ℕ) (q : MarkedPoint D.toUnorientedDiagram) : Prop :=
    (L s.1)[s.2]? = some (codeArc D q)
  have hplace : ∀ s, IsPlace 0 w s ↔ s.1 ≤ w.length ∧ ∃ q, A s q := by
    refine fun s => and_congr_right fun hs => ?_
    rw [← List.length_nil, ← h₀, ← hL.length _ hs]
    refine ⟨fun h => ?_, fun ⟨q, hq⟩ => (List.getElem?_eq_some_iff.1 hq).1⟩
    obtain ⟨q, hq⟩ := Quotient.exists_rep (L s.1)[s.2]
    exact ⟨q, (List.getElem?_eq_getElem h).trans (congrArg some hq.symm)⟩
  -- the arcs at the corners of a crossing
  have hslot : ∀ c, ∃ (i : ℕ) (o : Bool), w[piece c]? = some (.cross i o) ∧
      (o = true ↔ slot c = 1 ∨ slot c = 3) ∧ ∀ j : Fin 4, A (wordEndPlace (piece c)
        (![(false, i), (false, i + 1), (true, i + 1), (true, i)] j)) (.inl (c, slot c + j)) := by
    intro c
    obtain ⟨i, o, hw⟩ := hpiece c
    obtain ⟨U, V, e, rfl, hX, hY, c', hc, ht, he⟩ := hL _ _ hw
    obtain rfl := hinj hc
    refine ⟨_, o, hw, ht, fun j => ?_⟩
    rw [show A = fun s q => (L s.1)[s.2]? = some (codeArc D q) from rfl]
    beta_reduce
    rw [← he]
    fin_cases j <;> simp [wordEndPlace, hX, hY]
  have hrun : ∀ s t q, IsRun w s t → (A t q ↔ A s q) := by
    rintro _ _ q ⟨-, l, p, e, hp, he, rfl, rfl⟩
    have h : ∀ e : Bool × ℕ, (L (wordEndPlace l e).1)[(wordEndPlace l e).2]? =
        (if e.1 then L (l + 1) else L l)[e.2]? := by
      rintro ⟨_ | _, x⟩ <;> rfl
    simp only [A, h, (hL l p hp).partner he]
  refine ⟨⟨A, piece, slot, hinj, fun l i o h => ?_, fun s hs => ((hplace s).1 hs).2,
    fun s q q' _ h => ?_, hslot, fun k => ?_, fun s t q hst => (hrun s t q hst).2,
    fun s hs => or_iff_not_imp_left.2 fun hc => ?_⟩, fun _ _ => Iff.rfl, rfl, rfl⟩
  · obtain ⟨U, V, e, -, -, -, c, hc, -⟩ := hL _ _ h
    exact ⟨c, hc⟩
  · rw [show A s q' ↔ (L s.1)[s.2]? = some (codeArc D q') from Iff.rfl, h, Option.some.injEq]
    exact Quotient.eq
  · obtain ⟨l, hl, h⟩ := hfree k
    obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 h
    exact ⟨(l, a), (hplace (l, a)).2 ⟨hl, _, ha⟩, ha⟩
  · -- no strand of a crossing is joined to this place
    have hχ := hL.straight (name := name) (χ := Relation.EqvGen (IsRun w) s) h₀
      (fun l o e ⟨c, _, _, he⟩ => by
        have h₁ := hname c (slot c)
        have h₂ := hname c (slot c + 1)
        rw [add_assoc, show (1 : Fin 4) + 2 = 3 from rfl] at h₂
        simp only [he, add_zero, h₁, h₂, and_self])
      (fun t u h => ⟨fun h' => h'.trans _ _ _ (.rel _ _ h),
        fun h' => h'.trans _ _ _ (.symm _ _ (.rel _ _ h))⟩)
      fun l i o e hw he h => hc ⟨l, i, o, e, hw, he, h⟩
    obtain ⟨hs', q, hq⟩ := (hplace s).1 hs
    have hmem : ∀ t, A t q → (Relation.EqvGen (IsRun w) s t, name (codeArc D q)) ∈
        (L t.1).mapIdx fun a x => (Relation.EqvGen (IsRun w) s (t.1, a), name x) := fun t ht =>
      List.mem_iff_getElem?.2 ⟨t.2, by rw [List.getElem?_mapIdx, ht]; rfl⟩
    have key : ∀ t, t.1 ≤ w.length → A t q → Relation.EqvGen (IsRun w) s t := fun t ht h =>
      hjoin _ hχ (fun l => List.ext_getElem (by simp) (by simp)) _ _ _ _ hs' ht (hmem s hq)
        (hmem t h) rfl (.refl s)
    rcases q with ⟨c, j⟩ | k
    · exfalso
      obtain ⟨i, o, hw, -, h⟩ := hslot c
      have h := h (j - slot c)
      rw [add_sub_cancel] at h
      have hl := (List.getElem?_eq_some_iff.1 hw).1
      generalize he : (![(false, i), (false, i + 1), (true, i + 1), (true, i)] : Fin 4 → Bool × ℕ)
        (j - slot c) = e at h
      refine hc ⟨_, i, o, e, hw, ?_, key _ ?_ h⟩
      · rw [← he]
        generalize j - slot c = d
        fin_cases d <;> simp
      · have := e.1.toNat_le
        simp only [wordEndPlace]
        omega
    · exact ⟨k, hq, fun t ht h => key t ht.1 h⟩

end FoamCat
