import Canon.Lemmas.Braid.Cable.Holonomy
import Canon.Lemmas.Garside.Runs
import Canon.Lemmas.Homfly.SkeinHeckeValue
import Canon.Lemmas.Homfly.SkeinOfHecke

/-!
# The linking braids as cabled braids

The braid in which `j` strands go once around the first strand, one after another, becomes the
linking braid `Homfly.linkingBraid m j` when the first strand is replaced by a cable of `m + 1`
strands (`Homfly.cableBraid_linkingWord`).  The word is made of single letters beside the first
strand and of pairs of letters in which the first strand is encircled.
-/

noncomputable section

namespace Homfly

open Braid Garside.Perm

/-- The strands of the cables: `m + 1` in the first one, one in each of the others. -/
def linkingSizes (m j : ℕ) : Fin (j + 1) → ℕ := fun a => if (a : ℕ) = 0 then m + 1 else 1

/-- The number of all strands of the cables. -/
theorem sum_linkingSizes (m j : ℕ) : ∑ a, linkingSizes m j a = m + j + 1 := by
  rw [Fin.sum_univ_succ]
  simp [linkingSizes]
  omega

/-- The word of a piece: a letter, or the two crossings by which the first strand is encircled. -/
def linkingPieceWord {j : ℕ} : Option (Fin j × Bool) → List (Fin (j + 1 - 1) × Bool)
  | none => if h : 0 < j then [(⟨0, h⟩, true), (⟨0, h⟩, true)] else []
  | some l => [l]

/-- The pieces by which the last of `k + 2` strands goes once around the first one. -/
def encirclingPieces : (k : ℕ) → List (Option (Fin (k + 1) × Bool))
  | 0 => [none]
  | k + 1 => some (Fin.last (k + 1), true) ::
      ((encirclingPieces k).map (Option.map (Prod.map Fin.castSucc id)) ++
        [some (Fin.last (k + 1), false)])

/-- The pieces by which `j` strands go once around the first one, one after another. -/
def linkingPieces : (j : ℕ) → List (Option (Fin j × Bool))
  | 0 => []
  | k + 1 => (linkingPieces k).map (Option.map (Prod.map Fin.castSucc id)) ++ encirclingPieces k

/-- The word by which `j` strands go once around the first one, one after another. -/
def linkingWord (j : ℕ) : List (Fin (j + 1 - 1) × Bool) :=
  (linkingPieces j).flatMap linkingPieceWord

/-- A piece does not move the first strand. -/
def IsLinkingPiece {j : ℕ} : Option (Fin j × Bool) → Prop
  | none => 0 < j
  | some l => 0 < (l.1 : ℕ)

/-- The last strand circles by pieces that do not move the first one. -/
theorem isLinkingPiece_encirclingPieces :
    ∀ (k : ℕ), ∀ t ∈ encirclingPieces k, IsLinkingPiece t
  | 0, t, ht => by
    rw [encirclingPieces, List.mem_singleton] at ht
    subst ht
    exact Nat.one_pos
  | k + 1, t, ht => by
    simp only [encirclingPieces, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at ht
    rcases ht with rfl | ⟨u, hu, rfl⟩ | rfl
    · exact Nat.succ_pos k
    · have := isLinkingPiece_encirclingPieces k u hu
      cases u with
      | none => exact Nat.succ_pos _
      | some l => exact this
    · exact Nat.succ_pos k

/-- All pieces of the linking word keep the first strand in place. -/
theorem isLinkingPiece_linkingPieces : ∀ (j : ℕ), ∀ t ∈ linkingPieces j, IsLinkingPiece t
  | 0, t, ht => by simp [linkingPieces] at ht
  | k + 1, t, ht => by
    simp only [linkingPieces, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨u, hu, rfl⟩ | ht
    · have := isLinkingPiece_linkingPieces k u hu
      cases u with
      | none => exact Nat.succ_pos _
      | some l => exact this
    · exact isLinkingPiece_encirclingPieces k t ht

/-- The braid of a piece on the cables. -/
def linkingPieceBraid (m : ℕ) {j : ℕ} : Option (Fin j × Bool) → BraidGroup (m + j + 1)
  | none => if h : 0 < j then
      SkeinAlgebra.castBraid (show m + 1 + 1 ≤ m + j + 1 by omega) (jmBraid (m + 1)) else 1
  | some l => cond l.2 (BraidGroup.σ ⟨m + l.1, by have := l.1.isLt; omega⟩)
      (BraidGroup.σ ⟨m + l.1, by have := l.1.isLt; omega⟩)⁻¹

/-- The encircling of the first strands is a descending and an ascending run. -/
theorem jmBraid_eq_runs : ∀ m : ℕ, jmBraid m =
    (((List.finRange m).reverse).map (BraidGroup.σ (n := m + 1))).prod *
      ((List.finRange m).map (BraidGroup.σ (n := m + 1))).prod
  | 0 => by simp [jmBraid]
  | m + 1 => by
    have e : (List.finRange (m + 1)).map (BraidGroup.σ (n := m + 2)) =
        (List.finRange m).map (fun i => BraidGroup.inclSucc (m + 1) (BraidGroup.σ i)) ++
          [BraidGroup.σ (n := m + 2) ⟨m, Nat.lt_succ_self m⟩] := by
      rw [List.finRange_succ_last, List.map_append, List.map_map]
      refine congrArg₂ _ (List.map_congr_left fun i _ => ?_) rfl
      rw [Function.comp_apply, BraidGroup.inclSucc, BraidGroup.lift_σ]
      rfl
    rw [List.map_reverse, e, List.reverse_append, List.prod_append, List.prod_append,
      ← List.map_reverse, List.reverse_singleton, List.prod_singleton, jmBraid,
      jmBraid_eq_runs m, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map]
    simp only [mul_assoc, Function.comp_def]

/-- The braid of a pair is the two runs. -/
theorem linkingPieceBraid_none (m : ℕ) {j : ℕ} (h : 0 < j) :
    linkingPieceBraid m (j := j) none =
      ((initialRun (show m + 1 ≤ m + j by omega)).reverse.map
          fun i => BraidGroup.σ (n := m + j + 1) i).prod *
        ((initialRun (show m + 1 ≤ m + j by omega)).map
          fun i => BraidGroup.σ (n := m + j + 1) i).prod := by
  rw [linkingPieceBraid, dif_pos h, jmBraid_eq_runs, map_mul, map_list_prod, map_list_prod,
    List.map_map, List.map_map, initialRun, ← List.map_reverse, List.map_map, List.map_map]
  refine congrArg₂ (fun a b => List.prod a * List.prod b) ?_ ?_ <;>
    (refine List.map_congr_left fun i _ => ?_
     rw [Function.comp_apply, Function.comp_apply, SkeinAlgebra.castBraid, BraidGroup.lift_σ])

variable {m j : ℕ}

/-- The slot of a strand of the cables. -/
theorem cableSlot_linkingSizes_val (e : Fin (j + 1) ≃ Fin (j + 1))
    (x : Σ a, Fin (linkingSizes m j a)) :
    (cableSlot (linkingSizes m j) (sum_linkingSizes m j) e x : ℕ) =
      (e x.1 : ℕ) + (if (e 0 : ℕ) < e x.1 then m else 0) + x.2 := by
  classical
  obtain ⟨a, i⟩ := x
  rw [cableSlot_val, cableOffset]
  congr 1
  have hs : ∀ k : Fin (e a : ℕ), linkingSizes m j (e.symm (Fin.castLE (e a).isLt.le k)) =
      1 + if (k : ℕ) = (e 0 : ℕ) then m else 0 := fun k => by
    have hiff : ((e.symm (Fin.castLE (e a).isLt.le k) : Fin (j + 1)) : ℕ) = 0 ↔
        (k : ℕ) = (e 0 : ℕ) := by
      show _ = ((0 : Fin (j + 1)) : ℕ) ↔ _
      rw [Fin.val_inj, Equiv.symm_apply_eq, Fin.ext_iff, Fin.val_castLE]
    simp only [linkingSizes, hiff]
    split_ifs <;> omega
  simp only [hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  congr 1
  by_cases h : (e 0 : ℕ) < e a
  · rw [if_pos h, Finset.sum_eq_single ⟨(e 0 : ℕ), h⟩ (fun k _ hk => if_neg fun hk' => hk
      (Fin.ext hk')) (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun k _ => if_neg fun hk => by omega

/-- The strand of a cable that is not the first has no others beside it. -/
theorem linkingSizes_fin_eq_zero {a : Fin (j + 1)} (ha : a ≠ 0)
    (i : Fin (linkingSizes m j a)) : (i : ℕ) = 0 := by
  have h := i.isLt
  have : (a : ℕ) ≠ 0 := fun h' => ha (Fin.ext h')
  simp only [linkingSizes, if_neg this] at h
  omega

/-- A letter beside the first cable moves by `m`. -/
theorem cableSlot_swap_of_pos (e : Fin (j + 1) ≃ Fin (j + 1)) (he : e 0 = 0) {i : Fin j}
    (hi : 0 < (i : ℕ)) :
    (cableSlot (linkingSizes m j) (sum_linkingSizes m j) (e.trans (slotSwap i))).symm.trans
        (cableSlot (linkingSizes m j) (sum_linkingSizes m j) e) =
      adjSwap (m := m + j) ⟨m + i, by have := i.isLt; omega⟩ := by
  refine Equiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ :=
    (cableSlot (linkingSizes m j) (sum_linkingSizes m j) (e.trans (slotSwap i))).surjective y
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  apply Fin.ext
  rw [adjSwap, Equiv.swap_apply_def]
  simp only [apply_ite Fin.val, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
    cableSlot_linkingSizes_val, Equiv.trans_apply, he, slotSwap_eq_adjSwap, BraidGroup.adjSwap,
    Equiv.swap_apply_def, Fin.val_zero]
  by_cases hx : x.1 = 0
  · have hlt := x.2.isLt
    have : linkingSizes m j x.1 = m + 1 := by simp [hx, linkingSizes]
    simp only [hx, he, Fin.val_zero]
    split_ifs <;> first | omega | contradiction
  · have h0 := linkingSizes_fin_eq_zero hx x.2
    have h1 : (e x.1 : ℕ) ≠ 0 := fun h => hx (e.injective ((Fin.ext h).trans he.symm))
    split_ifs <;> first | omega | contradiction

/-- The first crossing of a pair carries the next strand to the first slot. -/
theorem cableSlot_swap_zero (e : Fin (j + 1) ≃ Fin (j + 1)) (he : e 0 = 0) (h : 0 < j) :
    (cableSlot (linkingSizes m j) (sum_linkingSizes m j)
        (e.trans (slotSwap ⟨0, h⟩))).symm.trans
        (cableSlot (linkingSizes m j) (sum_linkingSizes m j) e) =
      wordPerm (initialRun (show m + 1 ≤ m + j by omega)).reverse := by
  refine Equiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (cableSlot (linkingSizes m j) (sum_linkingSizes m j)
    (e.trans (slotSwap ⟨0, h⟩))).surjective y
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  apply Fin.ext
  rw [wordPerm_initialRun_reverse_val]
  simp only [apply_ite Fin.val, Fin.ext_iff, cableSlot_linkingSizes_val, Equiv.trans_apply, he,
    slotSwap_eq_adjSwap, BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.val_zero]
  by_cases hx : x.1 = 0
  · have hlt := x.2.isLt
    have : linkingSizes m j x.1 = m + 1 := by simp [hx, linkingSizes]
    simp only [hx, he, Fin.val_zero]
    split_ifs <;> omega
  · have h0 := linkingSizes_fin_eq_zero hx x.2
    have h1 : (e x.1 : ℕ) ≠ 0 := fun h => hx (e.injective ((Fin.ext h).trans he.symm))
    split_ifs <;> omega

/-- **A pair becomes the encircling of the cable.** -/
theorem cableStep_pair (e : Fin (j + 1) ≃ Fin (j + 1)) (he : e 0 = 0) (h : 0 < j) :
    cableStep (linkingSizes m j) (sum_linkingSizes m j) e (⟨0, h⟩, true) *
      cableStep (linkingSizes m j) (sum_linkingSizes m j) (e.trans (slotSwap ⟨0, h⟩))
        (⟨0, h⟩, true) = linkingPieceBraid m none := by
  have hrr : (e.trans (slotSwap ⟨0, h⟩)).trans (slotSwap ⟨0, h⟩) = e :=
    Equiv.ext fun a => by simp [slotSwap]
  have h1 := cableSlot_swap_zero (m := m) e he h
  have hp := pairwise_initialRun (show m + 1 ≤ m + j by omega)
  rw [linkingPieceBraid_none m h, cableStep, cableStep, cond_true, cond_true, hrr, h1]
  refine congrArg₂ (· * ·)
    (permBraid_wordPerm (braidRel_σ (m + j)) (isReduced_of_decreasing _ (List.pairwise_reverse.2 hp)))
    ?_
  have h2 : (cableSlot (linkingSizes m j) (sum_linkingSizes m j) e).symm.trans
      (cableSlot (linkingSizes m j) (sum_linkingSizes m j) (e.trans (slotSwap ⟨0, h⟩))) =
      wordPerm (initialRun (show m + 1 ≤ m + j by omega)) := by
    rw [← Equiv.symm_symm (cableSlot (linkingSizes m j) (sum_linkingSizes m j)
      (e.trans (slotSwap ⟨0, h⟩))), ← List.reverse_reverse (initialRun _), wordPerm_reverse, ← h1]
    rfl
  rw [h2]
  exact permBraid_wordPerm (braidRel_σ (m + j)) (isReduced_of_increasing _ hp)

/-- The pieces become their braids on the cables. -/
theorem cableBraid_flatMap_linkingPieceWord : ∀ (T : List (Option (Fin j × Bool)))
    (e : Fin (j + 1) ≃ Fin (j + 1)), e 0 = 0 → (∀ t ∈ T, IsLinkingPiece t) →
    cableBraid (linkingSizes m j) (sum_linkingSizes m j) (T.flatMap linkingPieceWord) e =
      (T.map (linkingPieceBraid m)).prod := by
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
        cableStep_pair e he h]
    | some l =>
      obtain ⟨i, b⟩ := l
      have hi : 0 < (i : ℕ) := ht
      have he' : (e.trans (slotSwap i)) 0 = 0 := by
        rw [Equiv.trans_apply, he]
        exact Equiv.swap_apply_of_ne_of_ne (fun hc => by simp [Fin.ext_iff] at hc; omega)
          (fun hc => by simp [Fin.ext_iff] at hc)
      rw [linkingPieceWord, slotsAfter, slotsAfter, ih _ he' fun u hu => hT u (by simp [hu]),
        cableBraid, cableBraid, mul_one]
      congr 1
      cases b with
      | true =>
        rw [cableStep, cond_true, cableSlot_swap_of_pos e he hi]
        exact permBraid_adjSwap (braidRel_σ (m + j)) _
      | false =>
        rw [cableStep, cond_false, ← Equiv.symm_symm
          (cableSlot (linkingSizes m j) (sum_linkingSizes m j) (e.trans (slotSwap i))),
          show (cableSlot (linkingSizes m j) (sum_linkingSizes m j) e).symm.trans
              ((cableSlot (linkingSizes m j) (sum_linkingSizes m j)
                (e.trans (slotSwap i))).symm.symm) =
            ((cableSlot (linkingSizes m j) (sum_linkingSizes m j)
                (e.trans (slotSwap i))).symm.trans
              (cableSlot (linkingSizes m j) (sum_linkingSizes m j) e)).symm from rfl,
          cableSlot_swap_of_pos e he hi]
        exact congrArg (·⁻¹) ((congrArg (permBraid _) (Equiv.symm_swap _ _)).trans
          (permBraid_adjSwap (braidRel_σ (m + j)) _))

/-- A piece with one more strand is the braid with one more strand. -/
theorem linkingPieceBraid_map_castSucc (m : ℕ) {j : ℕ} (t : Option (Fin j × Bool))
    (ht : IsLinkingPiece t) :
    linkingPieceBraid m (t.map (Prod.map Fin.castSucc id)) =
      BraidGroup.inclSucc (m + j + 1) (linkingPieceBraid m t) := by
  cases t with
  | none =>
    have h : 0 < j := ht
    rw [Option.map_none, linkingPieceBraid, linkingPieceBraid, dif_pos h,
      dif_pos (Nat.succ_pos j)]
    refine (DFunLike.congr_fun (BraidGroup.hom_ext
      (φ := SkeinAlgebra.castBraid (show m + 1 + 1 ≤ m + j + 1 + 1 by omega))
      (ψ := (BraidGroup.inclSucc (m + j + 1)).comp
        (SkeinAlgebra.castBraid (show m + 1 + 1 ≤ m + j + 1 by omega))) fun i => ?_) _)
    rw [MonoidHom.comp_apply, SkeinAlgebra.castBraid, SkeinAlgebra.castBraid, BraidGroup.lift_σ,
      BraidGroup.lift_σ, BraidGroup.inclSucc, BraidGroup.lift_σ]
    rfl
  | some l =>
    obtain ⟨i, b⟩ := l
    cases b <;>
      simp [linkingPieceBraid, BraidGroup.inclSucc]

/-- Pieces with one more strand multiply to the braid with one more strand. -/
theorem prod_map_castSucc (m : ℕ) {j : ℕ} : ∀ T : List (Option (Fin j × Bool)),
    (∀ t ∈ T, IsLinkingPiece t) →
    ((T.map (Option.map (Prod.map Fin.castSucc id))).map (linkingPieceBraid m)).prod =
      BraidGroup.inclSucc (m + j + 1) ((T.map (linkingPieceBraid m)).prod)
  | [], _ => (map_one _).symm
  | t :: T, h => by
    simp only [List.map_cons, List.prod_cons, map_mul]
    rw [linkingPieceBraid_map_castSucc m t (h t (by simp)),
      prod_map_castSucc m T fun u hu => h u (by simp [hu])]

/-- The last strand goes once around the cable. -/
theorem prod_encirclingPieces (m : ℕ) : ∀ k : ℕ,
    ((encirclingPieces k).map (linkingPieceBraid m)).prod = encirclingBraid m k
  | 0 => by
    rw [encirclingPieces, List.map_singleton, List.prod_singleton, linkingPieceBraid,
      dif_pos Nat.one_pos, encirclingBraid]
    exact DFunLike.congr_fun (BraidGroup.hom_ext (φ := SkeinAlgebra.castBraid _)
      (ψ := MonoidHom.id _) fun i => by simp [SkeinAlgebra.castBraid]) _
  | k + 1 => by
    rw [encirclingPieces, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
      prod_map_castSucc m _ (isLinkingPiece_encirclingPieces k), prod_encirclingPieces m k,
      List.map_singleton, List.prod_singleton, encirclingBraid, mul_assoc]
    rfl

/-- The pieces give the linking braid. -/
theorem prod_linkingPieces (m : ℕ) : ∀ j : ℕ,
    ((linkingPieces j).map (linkingPieceBraid m)).prod = linkingBraid m j
  | 0 => rfl
  | k + 1 => by
    rw [linkingPieces, List.map_append, List.prod_append,
      prod_map_castSucc m _ (isLinkingPiece_linkingPieces k), prod_linkingPieces m k,
      prod_encirclingPieces, linkingBraid]

/-- **The linking braid is the cabled linking word.** -/
theorem cableBraid_linkingWord (m j : ℕ) :
    cableBraid (linkingSizes m j) (sum_linkingSizes m j) (linkingWord j) (Equiv.refl _) =
      linkingBraid m j := by
  rw [linkingWord, cableBraid_flatMap_linkingPieceWord _ _ rfl (isLinkingPiece_linkingPieces j),
    prod_linkingPieces]

end Homfly
