import Canon.Lemmas.FoamCategories.KRSS.BlockConjugation
import Canon.Lemmas.FoamCategories.KRSS.Curl
import Canon.Lemmas.Soergel.Symmetrizer.HMTransport

/-!
# Sliding a braid inside one block round a knot

A braid among the strands of one cable passes through the cable of a word and comes out in the
cable to which the word carries it. By the trace at the base block it therefore moves along the
closure until it reaches the base block, whose symmetrizer absorbs it.

## Main results

* `FoamCat.mk_word_shiftWord_mul_cableWord`: passing through the cable of a word.
* `FoamCat.nonempty_reducedBlockHomology_cableBlockWord`: absorption along the closure.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer KnotsQuivers Garside Braid
  Braid.BraidGroup

variable {n r : ℕ}

/-- A word in the crossings of one strand fewer than `r`, read in the block `p`. -/
def cableBlockWord (n r p : ℕ) (g : List (ℕ × Bool)) : List (Fin (n * r - 1) × Bool) :=
  word (n * r) (shiftWord (p * r) g)

/-- A crossing inside a block passes through the crossing of two blocks. -/
theorem σNat_mul_cableLetter (x : Fin (n - 1)) (p : Fin n) {i : ℕ} (hi : i + 1 < r) :
    σNat (n * r) (p.val * r + i) * BraidGroup.mk (n * r) (FreeGroup.mk (cableLetter r n x)) =
      BraidGroup.mk (n * r) (FreeGroup.mk (cableLetter r n x)) *
        σNat (n * r) ((adjSwap n x p).val * r + i) := by
  rw [mk_cableLetter]
  have hx : r * (x.val + 2) ≤ n * r - 1 + 1 := by
    have : (x.val + 2) * r ≤ n * r := Nat.mul_le_mul_right r (by omega)
    rw [Nat.mul_comm]
    omega
  have h := σNat_rel (n * r)
  have hp : (p.val + 1) * r ≤ n * r := Nat.mul_le_mul_right r p.isLt
  rw [Nat.succ_mul] at hp
  simp only [adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs with h₁ h₂
  · rw [h₁, Nat.succ_mul, Nat.mul_comm (x.val) r]
    exact h.mul_cableGen' hi hx
  · rw [h₂, Nat.succ_mul, Nat.mul_comm (x.val) r]
    exact h.mul_cableGen hi hx
  · rcases Nat.lt_or_gt_of_ne h₁ with hlt | hlt
    · refine h.commute_cableGen_of_lt ?_ hx
      have : (p.val + 1) * r ≤ x.val * r := Nat.mul_le_mul_right r hlt
      rw [Nat.succ_mul] at this
      rw [Nat.mul_comm r]
      omega
    · refine h.commute_cableGen_of_le ?_ (by omega)
      have : (x.val + 2) * r ≤ p.val * r := Nat.mul_le_mul_right r (by omega)
      rw [Nat.mul_comm r]
      omega

/-- A crossing inside a block passes through the cable of a word. -/
theorem σNat_mul_cableWord {i : ℕ} (hi : i + 1 < r) :
    ∀ (w : List (Fin (n - 1) × Bool)) (p : Fin n),
      σNat (n * r) (p.val * r + i) * BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r w)) =
        BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r w)) *
          σNat (n * r) ((strandPerm w p).val * r + i)
  | [], p => by
    change _ * BraidGroup.mk (n * r) 1 = BraidGroup.mk (n * r) 1 * _
    rw [map_one, mul_one, one_mul]
    rfl
  | (x, e) :: w, p => by
    have ih := σNat_mul_cableWord hi w (adjSwap n x p)
    have hxe : BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r ((x, e) :: w))) =
        (if e then BraidGroup.mk (n * r) (FreeGroup.mk (cableLetter r n x))
          else (BraidGroup.mk (n * r) (FreeGroup.mk (cableLetter r n x)))⁻¹) *
          BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r w)) := by
      have h1 := mk_cableWord_invRev (r := r) [(x, true)]
      rw [show cableWord r ((x, e) :: w) = cableWord r [(x, e)] ++ cableWord r w by
        simp [cableWord], ← FreeGroup.mul_mk, map_mul]
      cases e
      · rw [show [(x, false)] = FreeGroup.invRev [(x, true)] from rfl, h1]
        simp [cableWord]
      · simp [cableWord]
    have hstep : σNat (n * r) (p.val * r + i) *
        (if e then BraidGroup.mk (n * r) (FreeGroup.mk (cableLetter r n x))
          else (BraidGroup.mk (n * r) (FreeGroup.mk (cableLetter r n x)))⁻¹) =
        (if e then BraidGroup.mk (n * r) (FreeGroup.mk (cableLetter r n x))
          else (BraidGroup.mk (n * r) (FreeGroup.mk (cableLetter r n x)))⁻¹) *
          σNat (n * r) ((adjSwap n x p).val * r + i) := by
      cases e
      · have h := σNat_mul_cableLetter (r := r) x (adjSwap n x p) hi
        rw [show adjSwap n x (adjSwap n x p) = p from Equiv.swap_apply_self _ _ _] at h
        rw [if_neg Bool.false_ne_true, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h,
          mul_inv_cancel_right]
      · exact σNat_mul_cableLetter x p hi
    rw [hxe, ← mul_assoc, hstep, mul_assoc, ih, ← mul_assoc]
    rfl

/-- **A word inside a block passes through the cable of a word** and comes out in the block to
which the word carries the strand. -/
theorem mk_word_shiftWord_mul_cableWord (w : List (Fin (n - 1) × Bool)) (p : Fin n)
    {g : List (ℕ × Bool)} (hg : ∀ x ∈ g, x.1 + 1 < r) :
    BraidGroup.mk (n * r) (FreeGroup.mk (cableBlockWord n r p.val g ++ cableWord r w)) =
      BraidGroup.mk (n * r)
        (FreeGroup.mk (cableWord r w ++ cableBlockWord n r (strandPerm w p).val g)) := by
  simp only [cableBlockWord, ← FreeGroup.mul_mk, map_mul, mk_word]
  induction g with
  | nil => simp [shiftWord]
  | cons x g ih =>
    obtain ⟨i, e⟩ := x
    have hi : i + 1 < r := hg (i, e) List.mem_cons_self
    have h := σNat_mul_cableWord (n := n) hi w p
    simp only [shiftWord_cons, evalWord_cons, mul_assoc,
      ih fun y hy => hg y (List.mem_cons_of_mem _ hy)]
    rw [← mul_assoc, ← mul_assoc, Nat.add_comm i, Nat.add_comm i]
    refine congrArg (· * _) ?_
    cases e
    · rw [evalLetter_false, evalLetter_false, inv_mul_eq_iff_eq_mul, ← mul_assoc, h,
        mul_inv_cancel_right]
    · exact h

/-- The exponent sum of a word read in a block. -/
theorem wordExp_cableBlockWord {p : ℕ} (hp : p < n) {g : List (ℕ × Bool)}
    (hg : ∀ x ∈ g, x.1 + 1 < r) :
    wordExp (cableBlockWord n r p g) = wordExp (word r g) := by
  have hle : (p + 1) * r ≤ n * r := Nat.mul_le_mul_right r hp
  rw [Nat.succ_mul] at hle
  rw [cableBlockWord, wordExp_word_eq_sum, wordExp_word_eq_sum hg]
  · simp [shiftWord, Function.comp_def]
  · intro x hx
    simp only [shiftWord, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := hg y hy
    show y.1 + p * r + 1 < n * r
    omega

/-- The symmetrizer on the base block absorbs a word inside it. -/
theorem htpyEquiv_tensor_cableBlockWord_zero {k : Type} [CommRing k] {L : BimoduleComplex k r}
    (hL : ∀ i : Fin (r - 1), Contractible ((soergel k r i).tensor L)) (hn : 0 < n)
    (u : List (Fin (n * r - 1) × Bool)) {g : List (ℕ × Bool)} (hg : ∀ x ∈ g, x.1 + 1 < r) :
    HtpyEquiv ((rouquierEH k (n * r) (u ++ cableBlockWord n r 0 g)).tensor (L.extendTo (n * r)))
      (((rouquierEH k (n * r) u).tensor (L.extendTo (n * r))).shift (-wordExp (word r g))
        (wordExp (word r g))) := by
  have h : HtpyEquiv (wordTensor (cableBlockWord n r 0 g) (L.extendTo (n * r)))
      ((L.extendTo (n * r)).shift (-wordExp (cableBlockWord n r 0 g))
        (wordExp (cableBlockWord n r 0 g))) := htpyEquiv_wordTensor_of_contractible fun x hx => by
    refine contractible_soergel_tensor_extendTo hL (Nat.le_mul_of_pos_left r hn) x.1 ?_
    simp only [cableBlockWord, Symmetrizer.word, List.mem_filterMap, shiftWord, List.mem_map] at hx
    obtain ⟨_, ⟨y, hy, rfl⟩, hx⟩ := hx
    split at hx
    · cases hx
      have := hg y hy
      show y.1 + 0 * r + 1 < r
      omega
    · cases hx
  rw [← wordExp_cableBlockWord (n := n) hn hg]
  refine (htpyEquiv_wordTensor _ _).symm.trans ?_
  rw [wordTensor_append]
  exact ((Soergel.HtpyEquiv.wordTensor u h).trans (htpyEquiv_wordTensor_shift _ u _ _)).trans
    ((htpyEquiv_wordTensor _ u).shift _ _)

/-- **A word inside one block of the cable of a knot is absorbed**: it moves the reduced homology
by its exponent sum. -/
theorem nonempty_reducedBlockHomology_cableBlockWord {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) (hfree : (K r).RightFree) (hr : 1 ≤ r)
    (w : List (Fin (n - 1) × Bool)) {g : List (ℕ × Bool)} (hg : ∀ x ∈ g, x.1 + 1 < r) :
    ∀ (t : ℕ) (p : Fin n), ((strandPerm w ^ t) p).val = 0 → ∀ a j b : ℤ,
      Nonempty (ReducedBlockHomology ((rouquierEH ℚ (n * r)
          (cableWord r w ++ cableBlockWord n r p.val g)).tensor ((K r).extendTo (n * r)))
            r a j b ≃ₗ[ℚ]
        ReducedBlockHomology (colouredComplex K r w) r (a + wordExp (word r g)) j
          (b - wordExp (word r g)))
  | t, p, ht, a, j, b => by
    rcases p.val.eq_zero_or_pos with hp | hp
    · rw [hp]
      obtain ⟨e⟩ := nonempty_reducedBlockHomology_equiv
        (htpyEquiv_tensor_cableBlockWord_zero (fun i => (hK.2.1 r i).1) p.pos (cableWord r w) hg)
        r a j b
      let e' := e.trans (reducedBlockHomologyShiftEquiv r _ _ _ a j b)
      rw [sub_neg_eq_add] at e'
      exact ⟨e'⟩
    · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
        fun h => hp.ne' (by simpa [h] using ht))).symm⟩
      have hN : r ≤ n * r := Nat.le_mul_of_pos_left r p.pos
      obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_conj_extendTo hr hfree hN
        (cableBlockWord n r p.val g) (cableWord r w ++ cableBlockWord n r p.val g) (fun x hx => by
          simp only [cableBlockWord, Symmetrizer.word, List.mem_filterMap, shiftWord,
            List.mem_map] at hx
          obtain ⟨_, ⟨y, -, rfl⟩, hx⟩ := hx
          split at hx
          · cases hx
            exact (Nat.le_mul_of_pos_left r hp).trans (Nat.le_add_left _ _)
          · cases hx) a j b
      obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_equiv ((rouquierEH_htpyEquiv_of_mk_eq ℚ (n * r)
        (cableBlockWord n r p.val g ++ (cableWord r w ++ cableBlockWord n r p.val g) ++
          FreeGroup.invRev (cableBlockWord n r p.val g))
        (cableWord r w ++ cableBlockWord n r (strandPerm w p).val g) (by
          rw [← mk_word_shiftWord_mul_cableWord w p hg]
          simp only [← FreeGroup.mul_mk, map_mul, ← FreeGroup.inv_mk, mul_assoc, mul_inv_cancel,
            mul_one])).tensor (HtpyEquiv.refl ((K r).extendTo (n * r)))) r a j b
      obtain ⟨e₃⟩ :=
        nonempty_reducedBlockHomology_cableBlockWord hK hfree hr w hg t (strandPerm w p)
        (by rwa [pow_succ, Equiv.Perm.mul_apply] at ht) a j b
      exact ⟨e₁.symm.trans (e₂.trans e₃)⟩

end FoamCat
