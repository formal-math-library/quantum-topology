/-
The linking word with the first cable left empty.
-/
import Canon.Lemmas.Homfly.LinkingCable
import Canon.Lemmas.Braid.GridPosition

/-!
# The linking word around nothing

The linking word is pure, and when the cable of its first strand is empty it becomes the trivial
braid on the other strands (`Homfly.cableBraid_linkingWord_empty`): parallel circles.
-/

noncomputable section

namespace Homfly

open Braid Garside.Perm

variable {j : ℕ}

/-- The strands of the cables: none in the first one, one in each of the others. -/
def circleSizes (j : ℕ) : Fin (j + 1) → ℕ := fun a => if (a : ℕ) = 0 then 0 else 1

/-- The number of all strands of the cables. -/
theorem sum_circleSizes (j : ℕ) : ∑ a, circleSizes j a = j := by
  rw [Fin.sum_univ_succ]
  simp [circleSizes]

/-- With the first cable empty in the first slot, every other strand moves down by one slot. -/
theorem cableSlot_circleSizes_val (e : Fin (j + 1) ≃ Fin (j + 1))
    (x : Σ a, Fin (circleSizes j a)) :
    (cableSlot (circleSizes j) (sum_circleSizes j) e x : ℕ) + (if (e 0 : ℕ) < e x.1 then 1 else 0) =
      e x.1 := by
  classical
  obtain ⟨a, i⟩ := x
  have ha : (a : ℕ) ≠ 0 := fun h => by
    have := i.isLt
    simp [circleSizes, h] at this
  have hi : (i : ℕ) = 0 := by
    have := i.isLt
    simp only [circleSizes, if_neg ha] at this
    omega
  rw [cableSlot_val, cableOffset, hi, add_zero]
  have hs : ∀ k : Fin (e a : ℕ), circleSizes j (e.symm (Fin.castLE (e a).isLt.le k)) +
      (if (k : ℕ) = (e 0 : ℕ) then 1 else 0) = 1 := fun k => by
    have hiff : ((e.symm (Fin.castLE (e a).isLt.le k) : Fin (j + 1)) : ℕ) = 0 ↔
        (k : ℕ) = (e 0 : ℕ) := by
      show _ = ((0 : Fin (j + 1)) : ℕ) ↔ _
      rw [Fin.val_inj, Equiv.symm_apply_eq, Fin.ext_iff, Fin.val_castLE]
    simp only [circleSizes, hiff]
    split_ifs <;> omega
  have h := Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun k (_ : k ∈ Finset.univ) => hs k
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at h
  refine Eq.trans ?_ h
  congr 1
  by_cases hlt : (e 0 : ℕ) < e a
  · rw [if_pos hlt, Finset.sum_eq_single ⟨(e 0 : ℕ), hlt⟩ (fun k _ hk => if_neg fun hk' => hk
      (Fin.ext hk')) (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
  · rw [if_neg hlt]
    exact (Finset.sum_eq_zero fun k _ => if_neg fun hk => by omega).symm

/-- The braid of a piece on the strands other than the first. -/
def circlePieceBraid {j : ℕ} : Option (Fin j × Bool) → BraidGroup j
  | none => 1
  | some l => if h : (l.1 : ℕ) = 0 then 1 else
      cond l.2 (BraidGroup.σ ⟨l.1 - 1, by omega⟩) (BraidGroup.σ ⟨l.1 - 1, by omega⟩)⁻¹

/-- Crossings with an empty cable move nothing. -/
theorem cableStep_circle_zero (e : Fin (j + 1) ≃ Fin (j + 1)) (he : (e 0 : ℕ) ≤ 1) (h : 0 < j)
    (b : Bool) : cableStep (circleSizes j) (sum_circleSizes j) e (⟨0, h⟩, b) = 1 := by
  have hs : cableSlot (circleSizes j) (sum_circleSizes j) (e.trans (slotSwap ⟨0, h⟩)) =
      cableSlot (circleSizes j) (sum_circleSizes j) e := by
    refine Equiv.ext fun x => Fin.ext ?_
    have h1 := cableSlot_circleSizes_val e x
    have h2 := cableSlot_circleSizes_val (e.trans (slotSwap ⟨0, h⟩)) x
    have hne : (e x.1 : ℕ) ≠ e 0 := fun hh => by
      have hx : x.1 = 0 := e.injective (Fin.ext hh)
      have := x.2.isLt
      simp [circleSizes, hx] at this
    have hv : ∀ a, ((e.trans (slotSwap ⟨0, h⟩)) a : ℕ) = if (e a : ℕ) = 0 then (1 : ℕ) else
        if (e a : ℕ) = 1 then (0 : ℕ) else (e a : ℕ) := fun a => by
      simp only [Equiv.trans_apply, slotSwap_eq_adjSwap, BraidGroup.adjSwap, Equiv.swap_apply_def,
        apply_ite Fin.val, Fin.ext_iff]
    rw [hv, hv] at h2
    split_ifs at h1 h2 <;> omega
  have h1 : ∀ n, Hecke.positivePermBraid (1 : Equiv.Perm (Fin n)) = 1 := fun n => by
    cases n with
    | zero => rfl
    | succ m => exact permBraid_one (braidRel_σ m)
  rw [cableStep, hs, Equiv.symm_trans_self, show Equiv.refl (Fin j) = 1 from rfl, h1]
  cases b <;> simp

/-- The pieces become their braids on the strands other than the first. -/
theorem cableBraid_flatMap_circle : ∀ (T : List (Option (Fin j × Bool)))
    (e : Fin (j + 1) ≃ Fin (j + 1)), e 0 = 0 → (∀ t ∈ T, IsLinkingPiece t) →
    cableBraid (circleSizes j) (sum_circleSizes j) (T.flatMap linkingPieceWord) e =
      (T.map circlePieceBraid).prod := by
  intro T
  induction T with
  | nil => intros; rfl
  | cons t T ih =>
    intro e he hT
    rw [List.flatMap_cons, cableBraid_append, List.map_cons, List.prod_cons]
    have ht := hT t (by simp)
    cases t with
    | none =>
      have h : 0 < j := ht
      rw [linkingPieceWord, dif_pos h, slotsAfter, slotsAfter, slotsAfter,
        show (e.trans (slotSwap ⟨0, h⟩)).trans (slotSwap ⟨0, h⟩) = e from
          Equiv.ext fun a => by simp [slotSwap],
        ih e he fun u hu => hT u (by simp [hu]), cableBraid, cableBraid, cableBraid, mul_one,
        cableStep_circle_zero e (by simp [he]) h, cableStep_circle_zero _ (by
          simp [he, slotSwap_eq_adjSwap, BraidGroup.adjSwap]) h]
      rfl
    | some l =>
      obtain ⟨i, b⟩ := l
      have hi : 0 < (i : ℕ) := ht
      have he' : (e.trans (slotSwap i)) 0 = 0 := by
        rw [Equiv.trans_apply, he]
        exact Equiv.swap_apply_of_ne_of_ne (fun hc => by simp [Fin.ext_iff] at hc; omega)
          (fun hc => by simp [Fin.ext_iff] at hc)
      rw [linkingPieceWord, slotsAfter, slotsAfter, ih _ he' fun u hu => hT u (by simp [hu]),
        cableBraid, cableBraid, mul_one, circlePieceBraid, dif_neg (Nat.ne_of_gt hi)]
      congr 1
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by have := i.isLt; omega⟩
      set c : Fin k := ⟨i - 1, by have := i.isLt; omega⟩
      have hσ : ∀ e₁ e₂ : Fin (k + 1 + 1) ≃ Fin (k + 1 + 1), e₁ 0 = 0 →
          (∀ a, (e₂ a : ℕ) = if (e₁ a : ℕ) = i then (i : ℕ) + 1 else
            if (e₁ a : ℕ) = i + 1 then (i : ℕ) else e₁ a) →
          (cableSlot (circleSizes (k + 1)) (sum_circleSizes (k + 1)) e₂).symm.trans
            (cableSlot (circleSizes (k + 1)) (sum_circleSizes (k + 1)) e₁) =
              Garside.Perm.adjSwap c := by
        intro e₁ e₂ h₁ h₂
        refine Equiv.ext fun y => ?_
        obtain ⟨x, rfl⟩ :=
          (cableSlot (circleSizes (k + 1)) (sum_circleSizes (k + 1)) e₂).surjective y
        rw [Equiv.trans_apply, Equiv.symm_apply_apply]
        apply Fin.ext
        have hne : (e₁ x.1 : ℕ) ≠ 0 := fun hh => by
          have hx : x.1 = 0 := e₁.injective ((Fin.ext hh).trans h₁.symm)
          have := x.2.isLt
          simp [circleSizes, hx] at this
        have v1 := cableSlot_circleSizes_val e₁ x
        have v2 := cableSlot_circleSizes_val e₂ x
        have z2 := h₂ 0
        have zx := h₂ x.1
        rw [h₁, Fin.val_zero, if_neg (by omega), if_neg (by omega)] at z2
        rw [h₁, Fin.val_zero, if_pos (Nat.pos_of_ne_zero hne)] at v1
        rw [z2] at v2
        rw [adjSwap, Equiv.swap_apply_def]
        simp only [apply_ite Fin.val, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, c]
        split_ifs at zx v2 ⊢ <;> omega
      have hval : ∀ a, ((e.trans (slotSwap i)) a : ℕ) = if (e a : ℕ) = i then (i : ℕ) + 1 else
          if (e a : ℕ) = i + 1 then (i : ℕ) else e a := fun a => by
        simp only [Equiv.trans_apply, slotSwap_eq_adjSwap, BraidGroup.adjSwap,
          Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff]
      have hs := hσ e _ he hval
      cases b with
      | true =>
        rw [cableStep, cond_true, hs]
        exact permBraid_adjSwap (braidRel_σ k) _
      | false =>
        rw [cableStep, cond_false,
          show (cableSlot (circleSizes (k + 1)) (sum_circleSizes (k + 1)) e).symm.trans
              (cableSlot (circleSizes (k + 1)) (sum_circleSizes (k + 1)) (e.trans (slotSwap i))) =
            ((cableSlot (circleSizes (k + 1)) (sum_circleSizes (k + 1))
                (e.trans (slotSwap i))).symm.trans
              (cableSlot (circleSizes (k + 1)) (sum_circleSizes (k + 1)) e)).symm from rfl, hs]
        exact congrArg (·⁻¹) ((congrArg (permBraid _) (Equiv.symm_swap _ _)).trans
          (permBraid_adjSwap (braidRel_σ k) _))

/-- A piece with one more strand is the braid with one more strand. -/
theorem circlePieceBraid_map_castSucc {j : ℕ} (t : Option (Fin j × Bool)) :
    circlePieceBraid (t.map (Prod.map Fin.castSucc id)) =
      BraidGroup.inclSucc j (circlePieceBraid t) := by
  cases t with
  | none => exact (map_one _).symm
  | some l =>
    obtain ⟨i, b⟩ := l
    by_cases h : (i : ℕ) = 0
    · simp [circlePieceBraid, h]
    · cases b <;> simp [circlePieceBraid, h, BraidGroup.inclSucc]

/-- Pieces with one more strand multiply to the braid with one more strand. -/
theorem prod_circle_map_castSucc {j : ℕ} (T : List (Option (Fin j × Bool))) :
    ((T.map (Option.map (Prod.map Fin.castSucc id))).map circlePieceBraid).prod =
      BraidGroup.inclSucc j ((T.map circlePieceBraid).prod) := by
  rw [map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun t _ => circlePieceBraid_map_castSucc t)

/-- Without the first strand the last one returns without linking. -/
theorem prod_circle_encirclingPieces :
    ∀ k : ℕ, ((encirclingPieces k).map circlePieceBraid).prod = 1
  | 0 => rfl
  | k + 1 => by
    rw [encirclingPieces, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
      prod_circle_map_castSucc, prod_circle_encirclingPieces k, map_one, one_mul,
      List.map_singleton, List.prod_singleton, circlePieceBraid, circlePieceBraid]
    simp

/-- Without the first strand the pieces multiply to the trivial braid. -/
theorem prod_circle_linkingPieces :
    ∀ j : ℕ, ((linkingPieces j).map circlePieceBraid).prod = 1
  | 0 => rfl
  | k + 1 => by
    rw [linkingPieces, List.map_append, List.prod_append, prod_circle_map_castSucc,
      prod_circle_linkingPieces k, prod_circle_encirclingPieces, map_one, one_mul]

/-- **The linking word around an empty cable is the trivial braid.** -/
theorem cableBraid_linkingWord_empty (j : ℕ) :
    cableBraid (circleSizes j) (sum_circleSizes j) (linkingWord j) (Equiv.refl _) = 1 := by
  rw [linkingWord, cableBraid_flatMap_circle _ _ rfl (isLinkingPiece_linkingPieces j),
    prod_circle_linkingPieces]

/-- A pair of equal crossings does not permute the strands. -/
theorem strandPerm_pair {n : ℕ} (l : Fin (n - 1) × Bool) : strandPerm [l, l] = 1 :=
  Equiv.ext fun a => by simp [strandPerm, BraidGroup.adjSwap]

/-- Pieces with one more strand keep the last strand and act as before on the others. -/
theorem strandPerm_map_castSucc : ∀ (k : ℕ) (T : List (Option (Fin k × Bool))),
    (∀ t ∈ T, IsLinkingPiece t) → ∀ a : Fin (k + 1),
      strandPerm ((T.map (Option.map (Prod.map Fin.castSucc id))).flatMap linkingPieceWord)
          a.castSucc = (strandPerm (T.flatMap linkingPieceWord) a).castSucc ∧
      strandPerm ((T.map (Option.map (Prod.map Fin.castSucc id))).flatMap linkingPieceWord)
          (Fin.last (k + 1)) = Fin.last (k + 1) := by
  intro k T
  induction T with
  | nil => exact fun _ a => ⟨rfl, rfl⟩
  | cons t T ih =>
    intro hT a
    have hrec := fun b => ih (fun u hu => hT u (List.mem_cons_of_mem _ hu)) b
    simp only [List.map_cons, List.flatMap_cons, strandPerm_append, Equiv.Perm.coe_mul,
      Function.comp_apply]
    have ht := hT t (by simp)
    have key : ∀ a : Fin (k + 1),
        strandPerm (linkingPieceWord (t.map (Prod.map Fin.castSucc id))) a.castSucc =
            (strandPerm (linkingPieceWord t) a).castSucc ∧
          strandPerm (linkingPieceWord (t.map (Prod.map Fin.castSucc id))) (Fin.last (k + 1)) =
            Fin.last (k + 1) := by
      intro a
      cases t with
      | none =>
        have h : 0 < k := ht
        simp only [Option.map_none, linkingPieceWord, dif_pos h, dif_pos (Nat.succ_pos k),
          strandPerm_pair]
        exact ⟨rfl, rfl⟩
      | some l =>
        obtain ⟨i, b⟩ := l
        have := i.isLt
        simp only [Option.map_some, Prod.map_apply, linkingPieceWord, strandPerm_cons,
          strandPerm_nil, one_mul, BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff,
          apply_ite Fin.val, Fin.val_castSucc, Fin.val_last, id]
        refine ⟨trivial, ?_⟩
        split_ifs <;> omega
    exact ⟨by rw [(key a).1, (hrec _).1], by rw [(key a).2, (hrec a).2]⟩

/-- The encircling pieces do not permute the strands. -/
theorem strandPerm_encirclingPieces : ∀ k : ℕ,
    strandPerm ((encirclingPieces k).flatMap linkingPieceWord) = 1
  | 0 => by
    simp only [encirclingPieces, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      linkingPieceWord, dif_pos Nat.one_pos]
    exact strandPerm_pair _
  | k + 1 => by
    have hcs := strandPerm_map_castSucc (k + 1) _ (isLinkingPiece_encirclingPieces k)
    have hmid : strandPerm (((encirclingPieces k).map
        (Option.map (Prod.map Fin.castSucc id))).flatMap linkingPieceWord) = 1 :=
      Equiv.ext fun a => by
        refine Fin.lastCases ?_ (fun a => ?_) a
        · exact (hcs 0).2
        · rw [(hcs a).1, strandPerm_encirclingPieces k]
          rfl
    rw [encirclingPieces, List.flatMap_cons, List.flatMap_append, strandPerm_append,
      strandPerm_append, hmid]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, linkingPieceWord, mul_one]
    refine Equiv.ext fun a => ?_
    simp [strandPerm, BraidGroup.adjSwap]

/-- **The linking word is pure.** -/
theorem strandPerm_linkingWord : ∀ j : ℕ, strandPerm (linkingWord j) = 1
  | 0 => rfl
  | k + 1 => by
    have hcs := strandPerm_map_castSucc k _ (isLinkingPiece_linkingPieces k)
    rw [linkingWord, linkingPieces, List.flatMap_append, strandPerm_append,
      strandPerm_encirclingPieces, one_mul]
    refine Equiv.ext fun a => ?_
    refine Fin.lastCases ?_ (fun a => ?_) a
    · exact (hcs 0).2
    · rw [(hcs a).1]
      exact congrArg (fun p : Equiv.Perm _ => (p a).castSucc) (strandPerm_linkingWord k)

end Homfly
