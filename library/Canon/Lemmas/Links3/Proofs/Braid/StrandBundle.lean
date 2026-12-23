import Canon.Lemmas.Links3.Braid.CabledWord
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandCable

/-!
# One strand replaced by a bundle, as a cabled word

The word in which the strand that starts at the place `p` is replaced by `c` parallel strands is
the official cabled word for the label `c` on that strand and `1` on the others.  Words are read
from their last letter here and from their first letter there, so the strand that starts at `p`
here is the one that ends at `p` there.

## Main results

* `Published3.Links.StrandBundle.cableWord_eq_labelledCableWord`: with the word turned around.
* `Published3.Links.StrandBundle.cableWord_eq_map_cast`: for the same word.
-/

namespace Published3.Links.StrandBundle

open Canon Canon.SlicedTangle QuantumInvariant Braid Garside
open KnotsQuivers (labelledCableWord)

variable {N M c : ℕ}

/-- The strands before a place, when the strand at `p` is a bundle of `c` strands. -/
theorem bundleOffset_update (p : Fin N) {i : ℕ} (hi : i ≤ N) :
    bundleOffset id (Function.update (1 : Fin N → ℕ) p c) i =
      if (p : ℕ) < i then i - 1 + c else i := by
  induction i with
  | zero => simp [bundleOffset]
  | succ i ih =>
    have hs := bundleOffset_succ id (Function.update (1 : Fin N → ℕ) p c) ⟨i, hi⟩
    rw [ih (by omega)] at hs
    refine hs.trans ?_
    by_cases hp : (p : ℕ) = i
    · obtain rfl : p = ⟨i, hi⟩ := Fin.ext hp
      simp
    · rw [Function.update_of_ne fun e => hp (congrArg Fin.val e).symm]
      simp only [id_eq, Pi.one_apply]
      split_ifs <;> omega

/-- The letters of a block, as natural numbers. -/
theorem map_val_blockWord (i c : ℕ) (h : i + c ≤ M - 1) (o : Bool) :
    (blockWord i c h o).map (fun x => (x.1.val, x.2)) = (List.range' i c).map fun j => (j, o) := by
  rw [blockWord, List.map_ofFn]
  exact List.ext_getElem (by simp) fun k _ _ => by simp

/-- One strand carried across a bundle on its right. -/
theorem blockCrossingWord_one_right (a c : ℕ) : blockCrossingWord a c 1 = ascWord a c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [blockCrossingWord_succ_left, ih, ascWord_succ]; rfl

/-- A label on one strand, moved by a permutation. -/
theorem update_comp_perm (e : Equiv.Perm (Fin N)) (p : Fin N) :
    Function.update (1 : Fin N → ℕ) p c ∘ e = Function.update (1 : Fin N → ℕ) (e.symm p) c := by
  funext q
  by_cases hq : e q = p
  · subst hq
    simp
  · rw [Function.comp_apply, Function.update_of_ne hq,
      Function.update_of_ne fun h => hq (by rw [h, e.apply_symm_apply])]
    rfl

/-- The word of one letter, with one strand replaced by a bundle. -/
theorem map_val_cableLetter (h : M + 1 = N + c) (p : Fin N) (x : Fin (N - 1) × Bool) :
    (cableLetter h p x).map (fun x => (x.1.val, x.2)) =
      (letterWord (Function.update (1 : Fin N → ℕ) p c) x).reverse := by
  obtain ⟨⟨i, hi⟩, o⟩ := x
  obtain ⟨p, hp⟩ := p
  have hl : i < N := by omega
  have hr : i + 1 < N := by omega
  rw [cableLetter, letterWord]
  simp only [update_comp_perm]
  by_cases h₁ : p = i
  · subst h₁
    have hs : (slotSwap (⟨p, hi⟩ : Fin (N - 1))).symm ⟨p, hp⟩ = ⟨p + 1, hr⟩ :=
      Equiv.swap_apply_left _ _
    rw [dif_pos rfl, map_val_blockWord, hs, bundleOffset_update _ hl.le,
      bundleOffset_update _ hl.le]
    cases o
    · simp [blockCrossingWord_one_right, invWord, ascWord]
    · simp [blockCrossingWord, descWord, List.map_reverse]
  rw [dif_neg h₁]
  by_cases h₂ : p = i + 1
  · subst h₂
    have hs : (slotSwap (⟨i, hi⟩ : Fin (N - 1))).symm ⟨i + 1, hp⟩ = ⟨i, hl⟩ :=
      Equiv.swap_apply_right _ _
    rw [dif_pos rfl, List.map_reverse, map_val_blockWord, hs, bundleOffset_update _ hl.le,
      bundleOffset_update _ hl.le]
    cases o
    · simp [blockCrossingWord, invWord, descWord, List.map_reverse]
    · simp [blockCrossingWord_one_right, ascWord]
  have hs : (slotSwap (⟨i, hi⟩ : Fin (N - 1))).symm ⟨p, hp⟩ = ⟨p, hp⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simpa using h₁) (by simpa using h₂)
  rw [dif_neg h₂, hs, bundleOffset_update _ hl.le]
  have e₁ : Function.update (1 : Fin N → ℕ) ⟨p, hp⟩ c ⟨i, hl⟩ = 1 :=
    Function.update_of_ne (by simpa using Ne.symm h₁) _ _
  have e₂ : Function.update (1 : Fin N → ℕ) ⟨p, hp⟩ c ⟨i + 1, hr⟩ = 1 :=
    Function.update_of_ne (by simpa using Ne.symm h₂) _ _
  rw [e₁, e₂]
  by_cases h₃ : p < i
  · rw [dif_pos h₃, if_pos h₃]
    cases o <;> simp [blockCrossingWord, invWord, descWord, Nat.sub_add_comm (Nat.one_le_of_lt h₃)]
  · rw [dif_neg h₃, if_neg h₃]
    cases o <;> simp [blockCrossingWord, invWord, descWord]

/-- The permutation of a letter exchanges its two places. -/
theorem toPerm_ofWord_singleton (x : Fin (N - 1) × Bool) :
    BraidGroup.toPerm (BraidGroup.ofWord [x]) = slotSwap x.1 := by
  obtain ⟨i, o⟩ := x
  rw [BraidGroup.ofWord_cons, BraidGroup.ofWord_nil, mul_one]
  cases o
  · rw [cond_false, map_inv, Canon.BraidGroup.toPerm_σ, Equiv.swap_inv]
    rfl
  · exact Canon.BraidGroup.toPerm_σ i

/-- The letters of the word with one strand replaced by a bundle, as natural numbers. -/
theorem map_val_cableWord (h : M + 1 = N + c) (p : Fin N) (w : BraidWord N) :
    (cableWord h p w.reverse).map (fun x => (x.1.val, x.2)) =
      ((labelledCableWord (Function.update 1 p c) w).map fun x => (x.1.val, x.2)).reverse := by
  induction w generalizing p with
  | nil => rfl
  | cons x w ih =>
    rw [List.reverse_cons, cableWord_append, List.map_append, ih, toPerm_ofWord_singleton,
      CabledWord.map_val_labelledCableWord_cons, List.reverse_append, update_comp_perm,
      cableWord, cableWord, List.append_nil, map_val_cableLetter]
    rfl

/-- The strands in all, when the strand at `p` is a bundle of `c` strands. -/
theorem sum_update (h : M + 1 = N + c) (p : Fin N) :
    ∑ k, Function.update (1 : Fin N → ℕ) p c k = M := by
  have := Finset.sum_update_of_mem (Finset.mem_univ p) (1 : Fin N → ℕ) c
  simp only [Pi.one_apply, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ_sdiff,
    Finset.card_singleton, Fintype.card_fin] at this
  have := p.isLt
  omega

/-- **One strand replaced by a bundle.**  The word in which the strand that starts at the place `p`
becomes `c` parallel strands is the official cabled word with the label `c` on that strand and `1`
on the others; words are read from their last letter here, and from their first letter there. -/
theorem cableWord_eq_labelledCableWord (h : M + 1 = N + c) (p : Fin N) (w : BraidWord N) :
    cableWord h p w = ((labelledCableWord (Function.update 1 p c) w.reverse).map fun x =>
      (Fin.cast (congrArg (· - 1) (sum_update h p)) x.1, x.2)).reverse := by
  have hf : Function.Injective fun x : Fin (M - 1) × Bool => (x.1.val, x.2) :=
    Fin.val_injective.prodMap Function.injective_id
  refine List.map_injective_iff.2 hf ?_
  have := map_val_cableWord h p w.reverse
  rw [List.reverse_reverse] at this
  rw [this, List.map_reverse, List.map_map]
  rfl

/-! ### Labels at the ends of the strands -/

/-- Reading a letter of the cables upside down. -/
theorem letterWord_comp_slotSwap (κ : Fin N → ℕ) (i : Fin (N - 1)) (b : Bool) :
    letterWord (κ ∘ slotSwap i) (i, b) = invWord (letterWord κ (i, !b)) := by
  cases b
  · have h : (κ ∘ slotSwap i) ∘ slotSwap i = κ :=
      funext fun k => congrArg κ (Equiv.swap_apply_self _ _ k)
    simp only [letterWord, h]
    rfl
  · simp [letterWord, invWord, List.map_reverse, Function.comp_def]

/-- The word of a letter, with the strand that ends at the place `p` replaced by a bundle. -/
theorem map_val_cableLetter_swap (h : M + 1 = N + c) (p : Fin N) (x : Fin (N - 1) × Bool) :
    (cableLetter h p x).map (fun x => (x.1.val, x.2)) =
      letterWord (Function.update (1 : Fin N → ℕ) (slotSwap x.1 p) c) x := by
  obtain ⟨i, b⟩ := x
  have hκ : Function.update (1 : Fin N → ℕ) (slotSwap i p) c =
      Function.update (1 : Fin N → ℕ) p c ∘ slotSwap i := (update_comp_perm (slotSwap i) p).symm
  have hb : (cableLetter h p (i, b)).map (fun x => (x.1.val, x.2)) =
      ((cableLetter h p (i, !b)).map fun x => (x.1.val, x.2)).map fun x => (x.1, !x.2) := by
    simp only [cableLetter, blockWord]
    split_ifs <;> simp [List.map_reverse, List.map_ofFn, Function.comp_def]
  rw [hκ, letterWord_comp_slotSwap, hb, map_val_cableLetter, invWord, List.map_reverse]

/-- The word with the strand that ends at the place `p` replaced by a bundle is the official cabled
word, the label being on the place where the strand starts. -/
theorem map_val_cableWord_eq (h : M + 1 = N + c) (p : Fin N) (w : BraidWord N) :
    (cableWord h p w).map (fun x => (x.1.val, x.2)) =
      (labelledCableWord (Function.update 1
        (BraidGroup.toPerm (BraidGroup.ofWord w) p) c) w).map
          fun x => (x.1.val, x.2) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [cableWord, List.map_append, ih, map_val_cableLetter_swap,
      CabledWord.map_val_labelledCableWord_cons, update_comp_perm]
    have hx : BraidGroup.toPerm (BraidGroup.ofWord (x :: w)) p =
        slotSwap x.1 (BraidGroup.toPerm (BraidGroup.ofWord w) p) := by
      rw [← List.singleton_append, BraidGroup.ofWord_append, map_mul,
        toPerm_ofWord_singleton]
      rfl
    have hs : (slotSwap x.1).symm (slotSwap x.1
        (BraidGroup.toPerm (BraidGroup.ofWord w) p)) =
        BraidGroup.toPerm (BraidGroup.ofWord w) p := Equiv.symm_apply_apply _ _
    rw [hx, hs]


/-- **The strand that ends at a place replaced by a bundle.**  The word in which the strand that
ends at the place `p` becomes `c` parallel strands is the official cabled word with the label `c`
where this strand starts and `1` on the others. -/
theorem cableWord_eq_map_cast (h : M + 1 = N + c) (p : Fin N) (w : BraidWord N) :
    cableWord h p w = (labelledCableWord (Function.update 1
      (BraidGroup.toPerm (BraidGroup.ofWord w) p) c) w).map fun x =>
        (Fin.cast (congrArg (· - 1) (sum_update h _)) x.1, x.2) := by
  have hf : Function.Injective fun x : Fin (M - 1) × Bool => (x.1.val, x.2) :=
    Fin.val_injective.prodMap Function.injective_id
  refine List.map_injective_iff.2 hf ?_
  rw [map_val_cableWord_eq, List.map_map]
  rfl

end Published3.Links.StrandBundle
