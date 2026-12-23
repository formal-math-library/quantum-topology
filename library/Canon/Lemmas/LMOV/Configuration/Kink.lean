/-
Kinks on the bundles of a labelled word.
-/
import Canon.Lemmas.LMOV.Cable.Refinement
import Canon.Lemmas.LMOV.Configuration.GeneralLemmas
import Canon.Lemmas.LMOV.Congruence.KinkExpectation

/-!
# Kinks on bundles

`LMOV.Configuration.Bundled.addKink` adds a position on top that is a positive kink on the bundle at
a given position: that bundle is carried to the last position, crosses the new one and is carried
back.  The value gains `(circle s⁻¹ p) ^ g` and the full twist on the decoration of the class, `g`
the size of the bundle.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Bundled.value_addKink`: the value with one kink more.
* `LMOV.Configuration.Bundled.value_addKinks`: the value with several kinks.
-/

noncomputable section

namespace LMOV.Configuration

open Congruence Cable HeckeAlgebraB

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- Adding strands on top keeps the element of a word. -/
theorem incl_crossHom_wordBraid {n N k : ℕ} (h : n ≤ N) : ∀ {w : List (ℕ × Bool)},
    IsWordOn k w → ∀ {sz : ℕ → ℕ}, offset sz k ≤ n →
      incl _ _ h (crossHom s n (wordBraid n w sz) : Hk s n) =
        (crossHom s N (wordBraid N w sz) : Hk s N)
  | [], _, _, _ => by simp only [wordBraid, map_one, Units.val_one]
  | (i, σ) :: w, hw, sz, hn => by
    obtain ⟨hi, hw⟩ := isWordOn_cons.1 hw
    dsimp only at hi
    have h1 := offset_add_le sz hi
    rw [offset_succ] at h1
    simp only [wordBraid, map_mul, Units.val_mul,
      incl_crossHom_wordBraid h hw ((offset_comp_swapPos sz i k hi.ne').trans_le hn)]
    rw [Flip.crossHom_letterBraid s rfl σ (show offset sz i + (sz i + sz (i + 1)) ≤ n by omega),
      Flip.crossHom_letterBraid s rfl σ (show offset sz i + (sz i + sz (i + 1)) ≤ N by omega),
      Congruence.incl_slot (by omega) h]

/-- The letters that carry the position `p` to the position `p + d`. -/
def moveUp (p d : ℕ) : List (ℕ × Bool) :=
  (List.range d).map fun j => (p + j, true)

/-- One step further. -/
theorem moveUp_succ (p d : ℕ) : moveUp p (d + 1) = moveUp p d ++ [(p + d, true)] := by
  simp [moveUp, List.range_succ]

/-- The position at the top of the carried one. -/
theorem wordPerm_moveUp_top (p : ℕ) : ∀ d, wordPerm (moveUp p d) (p + d) = p
  | 0 => rfl
  | d + 1 => by
    rw [moveUp_succ, wordPerm_append, Equiv.Perm.mul_apply,
      show wordPerm [(p + d, true)] (p + (d + 1)) = p + d by
        rw [wordPerm_cons, Equiv.Perm.mul_apply, swapPos_apply, if_neg (by simp [wordPerm]),
          if_pos (by simp [wordPerm]; omega)],
      wordPerm_moveUp_top p d]

/-- The positions above stay. -/
theorem wordPerm_moveUp_of_lt {p d q : ℕ} (h : p + d < q) : wordPerm (moveUp p d) q = q := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [moveUp_succ, wordPerm_append, Equiv.Perm.mul_apply,
      show wordPerm [(p + d, true)] q = q by
        rw [wordPerm_cons, Equiv.Perm.mul_apply, swapPos_apply, if_neg (by simp [wordPerm]; omega),
          if_neg (by simp [wordPerm]; omega)]
        rfl,
      ih (by omega)]

/-- The letters of a positive kink at the position `p` with the new position `k`. -/
def kinkWord (k p : ℕ) : List (ℕ × Bool) :=
  moveUp p (k - 1 - p) ++ (k - 1, true) :: invLetters (moveUp p (k - 1 - p))

/-- The kink lives on one position more. -/
theorem isWordOn_kinkWord {k p : ℕ} (hp : p < k) : IsWordOn (k + 1) (kinkWord k p) := by
  have h : IsWordOn (k + 1) (moveUp p (k - 1 - p)) := fun l hl => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    simp only [List.mem_range] at hj
    show p + j + 1 < k + 1
    omega
  exact isWordOn_append.2 ⟨h, isWordOn_cons.2 ⟨by show k - 1 + 1 < k + 1; omega, h.invLetters⟩⟩

/-- The kink exchanges its position with the new one. -/
theorem wordPerm_kinkWord {k p : ℕ} (hp : p < k) :
    wordPerm (kinkWord k p) = Equiv.swap p k := by
  rw [kinkWord, wordPerm_append, wordPerm_cons, wordPerm_invLetters, ← mul_assoc]
  have h1 := wordPerm_moveUp_top p (k - 1 - p)
  rw [show p + (k - 1 - p) = k - 1 by omega] at h1
  have h2 : wordPerm (moveUp p (k - 1 - p)) k = k := wordPerm_moveUp_of_lt (by omega)
  dsimp only [swapPos]
  rw [show k - 1 + 1 = k by omega, ← Equiv.swap_apply_apply, h1, h2]

/-- **The braid of a kink** when the new bundle is as large as that of its position. -/
theorem wordBraid_kinkWord (N : ℕ) {k p : ℕ} (hp : p < k) {f : ℕ → ℕ} (hf : f k = f p) :
    wordBraid N (kinkWord k p) f = wordBraid N (moveUp p (k - 1 - p)) f *
      letterBraid N (sizesAfter (moveUp p (k - 1 - p)) f) (k - 1, true) *
        (wordBraid N (moveUp p (k - 1 - p)) f)⁻¹ := by
  set U := moveUp p (k - 1 - p) with hU
  set h := sizesAfter U f with hh
  have h1 := wordPerm_moveUp_top p (k - 1 - p)
  rw [show p + (k - 1 - p) = k - 1 by omega, ← hU] at h1
  have h2 : wordPerm U k = k := wordPerm_moveUp_of_lt (by omega)
  have e : h ∘ swapPos (k - 1) = h := funext fun q => by
    rw [Function.comp_apply, hh, sizesAfter_eq, Function.comp_apply, Function.comp_apply,
      swapPos_apply, show k - 1 + 1 = k by omega]
    split_ifs with e1 e2
    · rw [e1, h1, h2, hf]
    · rw [e2, h1, h2, hf]
    · rfl
  rw [kinkWord, wordBraid_append, ← hU, ← hh, wordBraid]
  dsimp only
  rw [e, hh, wordBraid_invLetters, mul_assoc]

namespace Bundled

variable (B : Bundled)

/-- One more position, a positive kink on the bundle at the position `p`. -/
def addKink (p : ℕ) : Bundled where
  k := B.k + 1
  word := kinkWord B.k p ++ B.word
  lab q := if q = B.k then B.lab p else B.lab q
  size := B.size

variable {B} {p : ℕ}

/-- The labels of the old positions stay. -/
theorem lab_addKink_of_lt {q : ℕ} (hq : q < B.k) : (B.addKink p).lab q = B.lab q :=
  if_neg hq.ne

/-- The label of the new position. -/
theorem lab_addKink_self : (B.addKink p).lab B.k = B.lab p :=
  if_pos rfl

/-- A kink keeps the classes. -/
theorem classes_addKink (hp : p < B.k) : (B.addKink p).classes = B.classes := by
  refine Finset.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
    have hq' : q < B.k + 1 := Finset.mem_range.1 hq
    rcases (Nat.le_of_lt_succ hq').eq_or_lt with rfl | h
    · rw [lab_addKink_self]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hp)
    · rw [lab_addKink_of_lt h]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.2 h)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
    rw [← lab_addKink_of_lt (p := p) (Finset.mem_range.1 hq)]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hq)))

/-- A kink keeps a valid word valid. -/
theorem IsValid.addKink (hB : B.IsValid) (hp : p < B.k) : (B.addKink p).IsValid := by
  have hperm : ∀ q, wordPerm (B.addKink p).word q = Equiv.swap p B.k (wordPerm B.word q) :=
    fun q => by
      show wordPerm (kinkWord B.k p ++ B.word) q = _
      rw [wordPerm_append, Equiv.Perm.mul_apply, wordPerm_kinkWord hp]
  have hfix : wordPerm B.word B.k = B.k := wordPerm_of_le hB le_rfl
  have hlab : ∀ q < B.k + 1, (B.addKink p).lab (wordPerm (B.addKink p).word q) =
      (B.addKink p).lab q := fun q hq => by
    rw [hperm]
    rcases (Nat.le_of_lt_succ hq).eq_or_lt with rfl | h
    · rw [hfix, Equiv.swap_apply_right, lab_addKink_of_lt hp, lab_addKink_self]
    · have hπ := wordPerm_lt hB.isWordOn h
      rcases eq_or_ne (wordPerm B.word q) p with e | e
      · rw [e, Equiv.swap_apply_left, lab_addKink_self, lab_addKink_of_lt h, ← hB.lab_perm q h, e]
      · rw [Equiv.swap_apply_of_ne_of_ne e hπ.ne, lab_addKink_of_lt hπ, lab_addKink_of_lt h,
          hB.lab_perm q h]
  refine ⟨?_, hlab, ?_⟩
  · exact isWordOn_append.2 ⟨isWordOn_kinkWord hp,
      fun l hl => (hB.isWordOn l hl).trans (Nat.lt_succ_self _)⟩
  set σ := wordPerm (B.addKink p).word with hσ
  have hk : σ.SameCycle B.k p := ⟨1, by rw [zpow_one, hσ, hperm, hfix, Equiv.swap_apply_right]⟩
  have hstep : ∀ q, σ.SameCycle q (wordPerm B.word q) := fun q => by
    rcases eq_or_ne (wordPerm B.word q) p with e | e
    · refine Equiv.Perm.SameCycle.trans ⟨1, ?_⟩ (e ▸ hk)
      rw [zpow_one, hσ, hperm, e, Equiv.swap_apply_left]
    rcases eq_or_ne (wordPerm B.word q) B.k with e' | e'
    · rw [e', (wordPerm B.word).injective (e'.trans hfix.symm)]
    · exact ⟨1, by rw [zpow_one, hσ, hperm, Equiv.swap_apply_of_ne_of_ne e e']⟩
  have hpow : ∀ (i : ℤ) q, σ.SameCycle q ((wordPerm B.word ^ i) q) := fun i => by
    induction i using Int.induction_on with
    | zero => exact fun q => Equiv.Perm.SameCycle.refl _ _
    | succ i ih =>
      intro q
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      exact (hstep q).trans (ih _)
    | pred i ih =>
      intro q
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      have h := hstep ((wordPerm B.word)⁻¹ q)
      rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
      exact (h.symm).trans (ih _)
  have hold : ∀ q < B.k + 1, ∃ r < B.k, σ.SameCycle q r ∧
      (B.addKink p).lab q = B.lab r := fun q hq => by
    rcases (Nat.le_of_lt_succ hq).eq_or_lt with rfl | h
    · exact ⟨p, hp, hk, lab_addKink_self⟩
    · exact ⟨q, h, Equiv.Perm.SameCycle.refl _ _, lab_addKink_of_lt h⟩
  intro a ha b hb hab
  obtain ⟨a', ha', hca, hla⟩ := hold a ha
  obtain ⟨b', hb', hcb, hlb⟩ := hold b hb
  obtain ⟨i, hi⟩ := hB.sameCycle a' ha' b' hb' (hla.symm.trans (hab.trans hlb))
  exact hca.trans ((hi ▸ hpow i a').trans hcb.symm)

/-- The sizes of the old positions stay. -/
theorem sizes_addKink_of_lt (S : Finset ℕ) {q : ℕ} (hq : q < B.k) :
    (B.addKink p).sizes S q = B.sizes S q := by
  rw [sizes, sizes, lab_addKink_of_lt hq]
  simp only [show q < (B.addKink p).k from Nat.lt_succ_of_lt hq, hq, true_and]
  rfl

/-- The size of the new bundle. -/
theorem sizes_addKink_self (S : Finset ℕ) (hp : p < B.k) :
    (B.addKink p).sizes S B.k = B.sizes S p := by
  rw [sizes, sizes, lab_addKink_self]
  simp only [show B.k < (B.addKink p).k from Nat.lt_succ_self _, hp, true_and]
  rfl

/-- The strands of a sublink with one kink more. -/
theorem strands_addKink (S : Finset ℕ) (hp : p < B.k) :
    (B.addKink p).strands S = B.strands S + B.sizes S p := by
  show ∑ q ∈ Finset.range (B.k + 1), (B.addKink p).sizes S q = _
  rw [Finset.sum_range_succ, sizes_addKink_self S hp]
  exact congrArg (· + _)
    (Finset.sum_congr rfl fun q hq => sizes_addKink_of_lt S (Finset.mem_range.1 hq))

variable (circle param : R) {s}

/-- The old decorations with the top strands added. -/
theorem incl_decoProd {M N : ℕ} (h : M ≤ N) (S : Finset ℕ) (hM : B.strands S ≤ M)
    (D : ∀ c, Hk s (B.size c)) :
    incl _ _ h (B.decoProd s M S D) = B.decoProd s N S D := by
  rw [decoProd, decoProd, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  rw [Function.comp_apply]
  split_ifs with e
  · exact Congruence.incl_slot (offset_add_size_le hM (List.mem_range.1 hq) e.1) h _
  · exact map_one _

/-- **The value does not depend on the number of strands.** -/
theorem value_eq_value_of_le (hB : IsWordOn B.k B.word) {M N : ℕ} (h : M ≤ N) (S : Finset ℕ)
    (hM : B.strands S ≤ M) (D : ∀ c, Hk s (B.size c)) :
    B.value s circle param N D S = B.value s circle param M D S := by
  rw [value, value, ← incl_decoProd h S hM D, ← incl_crossHom_wordBraid s h hB hM, ← map_mul,
    compatible_of_succ _ _ _ (Induced.family_incl param)]

/-- The decorations do not change with a kink. -/
theorem decoProd_addKink (hp : p < B.k) (N : ℕ) (S : Finset ℕ) (D : ∀ c, Hk s (B.size c)) :
    (B.addKink p).decoProd s N S D = B.decoProd s N S D := by
  unfold decoProd
  show ((List.range (B.k + 1)).map _).prod = _
  rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    if_neg fun h => h.2 p hp ((lab_addKink_of_lt hp).trans lab_addKink_self.symm), mul_one]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  have hq' := List.mem_range.1 hq
  have hlab : ∀ r ≤ q, (B.addKink p).lab r = B.lab r :=
    fun r hr => lab_addKink_of_lt (hr.trans_lt hq')
  have hoff : offset ((B.addKink p).sizes S) q = offset (B.sizes S) q :=
    offset_congr fun r hr => sizes_addKink_of_lt S (hr.trans hq')
  rw [hoff]
  have hh : ∀ c c', c = c' → (c ∈ S ∧ ∀ r < q, (B.addKink p).lab r ≠ c) →
      slot _ _ N (offset (B.sizes S) q) (D c) = slot _ _ N (offset (B.sizes S) q) (D c') := by
    rintro c c' rfl -
    rfl
  by_cases e : B.lab q ∈ S ∧ ∀ r < q, B.lab r ≠ B.lab q
  · have e' : (B.addKink p).lab q ∈ S ∧ ∀ r < q, (B.addKink p).lab r ≠ (B.addKink p).lab q := by
      rw [hlab q le_rfl]
      exact ⟨e.1, fun r hr => by rw [hlab r hr.le]; exact e.2 r hr⟩
    rw [if_pos e, if_pos e']
    exact hh _ _ (hlab q le_rfl) e'
  · rw [if_neg e, if_neg]
    rw [hlab q le_rfl]
    exact fun e' => e ⟨e'.1, fun r hr => by rw [← hlab r hr.le]; exact e'.2 r hr⟩

/-- The trace of the word with one kink more. -/
theorem family_addKink (hB : B.IsValid) (hp : p < B.k) (S : Finset ℕ)
    (D : ∀ c, Hk s (B.size c)) {g : ℕ} (hg : B.sizes S p = g) :
    Induced.family param (B.strands S + g) ((B.addKink p).decoProd s (B.strands S + g) S D *
        (crossHom s (B.strands S + g)
          (wordBraid (B.strands S + g) (B.addKink p).word ((B.addKink p).sizes S)) :
            Hk s (B.strands S + g))) =
      crossValue s param ^ g * Induced.family param (B.strands S) (B.decoProd s (B.strands S) S D *
        slot _ _ (B.strands S) (offset (B.sizes S) p) (bundleTwist s g : Hk s g) *
          (crossHom s (B.strands S) (wordBraid (B.strands S) B.word (B.sizes S)) :
            Hk s (B.strands S))) := by
  set M := B.strands S with hM
  set N := M + g with hN
  set f := (B.addKink p).sizes S with hf
  set U := moveUp p (B.k - 1 - p) with hU
  set h := sizesAfter U f with hh
  have hUon : IsWordOn B.k U := fun l hl => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    simp only [List.mem_range] at hj
    show p + j + 1 < B.k
    omega
  have hfB : ∀ q < B.k, f q = B.sizes S q := fun q hq => sizes_addKink_of_lt S hq
  have hfk : f B.k = f p := (sizes_addKink_self S hp).trans (hfB p hp).symm
  have hM' : offset f B.k = M := (offset_congr hfB).trans rfl
  have hU1 : wordPerm U (B.k - 1) = p := by
    have := wordPerm_moveUp_top p (B.k - 1 - p)
    rwa [show p + (B.k - 1 - p) = B.k - 1 by omega] at this
  have hU2 : wordPerm U B.k = B.k := wordPerm_moveUp_of_lt (by omega)
  have hh1 : h (B.k - 1) = g := by
    rw [hh, sizesAfter_eq, Function.comp_apply, hU1, hfB p hp, hg]
  have hh2 : h (B.k - 1 + 1) = g := by
    rw [show B.k - 1 + 1 = B.k by omega, hh, sizesAfter_eq, Function.comp_apply, hU2, hfk, hfB p hp,
      hg]
  have hk : offset h (B.k - 1) + g = M := by
    rw [← hh1, ← offset_succ, show B.k - 1 + 1 = B.k by omega, hh, offset_sizesAfter hUon, hM']
  have hsucc : sizesAfter (kinkWord B.k p) f = f := by
    rw [sizesAfter_eq, wordPerm_kinkWord hp]
    refine funext fun q => ?_
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with e1 e2
    · rw [e1, hfk]
    · rw [e2, hfk]
    · rfl
  have hle : M ≤ N := Nat.le_add_right M g
  have hcrossU := incl_crossHom_wordBraid s hle hUon (sz := f) hM'.le
  have hcrossW := incl_crossHom_wordBraid s hle hB.isWordOn (sz := f) hM'.le
  have hUinv : (((crossHom s N (wordBraid N U f))⁻¹ : (Hk s N)ˣ) : Hk s N) =
      incl _ _ hle (((crossHom s M (wordBraid M U f))⁻¹ : (Hk s M)ˣ) : Hk s M) := by
    refine (left_inv_eq_right_inv ?_ (Units.mul_inv _)).symm
    rw [← hcrossU, ← map_mul, Units.inv_mul, map_one]
  have hslide := crossHom_wordBraid_mul_slot s (N := M) hUon (sz := f) hM'.le
    (show B.k - 1 < B.k by omega) hh1 (bundleTwist s g : Hk s g)
  rw [hU1, ← hh, offset_congr (k := p) fun q hq => hfB q (hq.trans hp)] at hslide
  rw [show (B.addKink p).word = kinkWord B.k p ++ B.word from rfl, wordBraid_append, hsucc,
    wordBraid_kinkWord N hp hfk, ← hU, ← hh, decoProd_addKink hp,
    ← incl_decoProd hle S hM.ge D]
  simp only [map_mul, map_inv, Units.val_mul]
  rw [hUinv, ← hcrossU, ← hcrossW,
    Flip.crossHom_letterBraid s (m := g + g) (by rw [hh1, hh2]) true (by omega)]
  simp only [Flip.crossPair, hh1, hh2]
  simp only [← mul_assoc, ← map_mul]
  rw [mul_assoc, ← map_mul,
    family_mul_slot_bundleCross s param hk (show offset h (B.k - 1) + (g + g) ≤ N by omega)]
  rw [wordBraid_congr M hB.isWordOn hfB]
  congr 2
  rw [mul_assoc (B.decoProd s M S D), hslide]
  simp only [mul_assoc, Units.mul_inv_cancel_left]

/-- The decoration at the first position of a class takes the element on that bundle. -/
theorem decoProd_mul_slot (hp : p < B.k) (hfirst : ∀ q < p, B.lab q ≠ B.lab p) (N : ℕ)
    {S : Finset ℕ} (hN : B.strands S ≤ N) (hcS : B.lab p ∈ S) (D : ∀ c, Hk s (B.size c))
    (x : Hk s (B.size (B.lab p))) :
    B.decoProd s N S D * slot _ _ N (offset (B.sizes S) p) x =
      B.decoProd s N S (Function.update D (B.lab p) (D (B.lab p) * x)) := by
  have hfp : B.firstPos (B.lab p) = p := (firstPos_lab_eq_iff p).2 hfirst
  have hg : B.firstPos (B.lab p) < B.k ∧ B.lab (B.firstPos (B.lab p)) = B.lab p := by
    rw [hfp]
    exact ⟨hp, rfl⟩
  rw [decoProd_eq, decoProd_eq, decoProdAt_eq_mul s hcS hg D,
    decoProdAt_eq_mul s hcS hg (Function.update D (B.lab p) (D (B.lab p) * x)),
    Function.update_idem, Function.update_self,
    hfp, Flip.slot_mul _ _ (offset_add_size_le hN hp hcS), mul_assoc]

/-- **The value with one kink more** on a class of the sublink. -/
theorem value_addKink (hB : B.IsValid) (hp : p < B.k) (hfirst : ∀ q < p, B.lab q ≠ B.lab p)
    {N : ℕ} {S : Finset ℕ} (hN : (B.addKink p).strands S ≤ N) (hcS : B.lab p ∈ S)
    (D : ∀ c, Hk s (B.size c)) :
    (B.addKink p).value s circle param N D S =
      (circle * crossValue s param) ^ B.size (B.lab p) * B.value s circle param N
        (Function.update D (B.lab p) ((bundleTwist s (B.size (B.lab p)) : Hk s _) * D (B.lab p)))
        S := by
  have hg : B.sizes S p = B.size (B.lab p) := sizes_eq_size hp hcS
  have hst : (B.addKink p).strands S = B.strands S + B.size (B.lab p) := by
    rw [strands_addKink S hp, hg]
  rw [hst] at hN
  obtain ⟨τ, hτ, hcomm⟩ := exists_trace_eq_value_update s circle param hB
    (show B.strands S ≤ N by omega) (Finset.mem_image_of_mem _ (Finset.mem_range.2 hp)) hcS D
  have hL : (B.addKink p).value s circle param N D S =
      (B.addKink p).value s circle param (B.strands S + B.size (B.lab p)) D S :=
    value_eq_value_of_le (B := B.addKink p) circle param (hB.addKink hp).isWordOn hN S hst.le D
  rw [hτ, hcomm, ← hτ, hL,
    value_eq_value_of_le circle param hB.isWordOn (show B.strands S ≤ N by omega) S le_rfl]
  unfold value
  rw [hst, ← decoProd_mul_slot hp hfirst _ le_rfl hcS]
  refine (congrArg (_ * ·) (family_addKink param hB hp S D hg)).trans ?_
  ring

/-- A kink on a class outside the sublink does not change the value. -/
theorem value_addKink_of_notMem (hB : B.IsValid) (hp : p < B.k) {N : ℕ} {S : Finset ℕ}
    (hN : (B.addKink p).strands S ≤ N) (hcS : B.lab p ∉ S) (D : ∀ c, Hk s (B.size c)) :
    (B.addKink p).value s circle param N D S = B.value s circle param N D S := by
  have hg : B.sizes S p = 0 := if_neg fun h => hcS h.2
  have hst : (B.addKink p).strands S = B.strands S := by rw [strands_addKink S hp, hg, add_zero]
  rw [hst] at hN
  have hL : (B.addKink p).value s circle param N D S =
      (B.addKink p).value s circle param (B.strands S) D S :=
    value_eq_value_of_le (B := B.addKink p) circle param (hB.addKink hp).isWordOn hN S hst.le D
  rw [hL, value_eq_value_of_le circle param hB.isWordOn hN S le_rfl]
  unfold value
  rw [hst]
  congr 1
  refine (family_addKink param hB hp S D hg).trans ?_
  rw [pow_zero, one_mul, show (bundleTwist s 0 : Hk s 0) = 1 by
    rw [bundleTwist, pow_zero, Units.val_one], slot_one_eq, mul_one]

variable (B) in
/-- Kinks on the bundles at the positions of a list, one for each entry. -/
def addKinks (L : List ℕ) : Bundled :=
  { L.foldr (fun p B' => B'.addKink p) B with size := B.size }

/-- One kink more. -/
theorem addKinks_cons (p : ℕ) (L : List ℕ) : B.addKinks (p :: L) = (B.addKinks L).addKink p := rfl

/-- The positions and their labels under kinks at old positions. -/
theorem addKinks_old {L : List ℕ} (hL : ∀ p ∈ L, p < B.k) :
    B.k ≤ (B.addKinks L).k ∧ (∀ q < B.k, (B.addKinks L).lab q = B.lab q) ∧
      (B.addKinks L).k = B.k + L.length := by
  induction L with
  | nil => exact ⟨le_rfl, fun _ _ => rfl, rfl⟩
  | cons p L ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    refine ⟨h1.trans (Nat.le_succ _), fun q hq => ?_, ?_⟩
    · rw [addKinks_cons, lab_addKink_of_lt (hq.trans_le h1), h2 q hq]
    · show (B.addKinks L).k + 1 = _
      rw [h3, List.length_cons, add_assoc]

/-- Kinks keep a valid word valid. -/
theorem IsValid.addKinks (hB : B.IsValid) : ∀ {L : List ℕ}, (∀ p ∈ L, p < B.k) →
    (B.addKinks L).IsValid
  | [], _ => hB
  | p :: L, hL => by
    have hL' : ∀ q ∈ L, q < B.k := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    exact (IsValid.addKinks hB hL').addKink
      ((hL p List.mem_cons_self).trans_le (addKinks_old hL').1)

/-- Kinks keep the classes. -/
theorem classes_addKinks : ∀ {L : List ℕ}, (∀ p ∈ L, p < B.k) →
    (B.addKinks L).classes = B.classes
  | [], _ => rfl
  | p :: L, hL => by
    have hL' : ∀ q ∈ L, q < B.k := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    rw [addKinks_cons, classes_addKink ((hL p List.mem_cons_self).trans_le (addKinks_old hL').1),
      classes_addKinks hL']

/-- **The value with kinks.** -/
theorem value_addKinks (hB : B.IsValid) {N : ℕ} {S : Finset ℕ} : ∀ {L : List ℕ},
    (∀ p ∈ L, p < B.k ∧ ∀ q < p, B.lab q ≠ B.lab p) → (B.addKinks L).strands S ≤ N →
    ∀ D : ∀ c, Hk s (B.size c),
      (B.addKinks L).value s circle param N D S =
        (circle * crossValue s param) ^
            (L.map fun p => if B.lab p ∈ S then B.size (B.lab p) else 0).sum *
          B.value s circle param N (fun c =>
            ((bundleTwist s (B.size c) ^ (L.map B.lab).count c : (Hk s (B.size c))ˣ) :
              Hk s (B.size c)) * D c) S
  | [], _, _, D => by
    simp only [List.map_nil, List.sum_nil, pow_zero, one_mul, List.count_nil, Units.val_one]
    rfl
  | p :: L, hL, hN, D => by
    have hL' : ∀ q ∈ L, q < B.k ∧ ∀ r < q, B.lab r ≠ B.lab q :=
      fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨hk, hlab, -⟩ := addKinks_old fun q hq => (hL' q hq).1
    have hv := hB.addKinks fun q hq => (hL' q hq).1
    obtain ⟨hp, hfirst⟩ := hL p List.mem_cons_self
    have hp' : p < (B.addKinks L).k := hp.trans_le hk
    have hfirst' : ∀ q < p, (B.addKinks L).lab q ≠ (B.addKinks L).lab p := fun q hq => by
      rw [hlab q (hq.trans hp), hlab p hp]
      exact hfirst q hq
    rw [addKinks_cons] at hN
    change ((B.addKinks L).addKink p).value s circle param N D S = _
    have hN' : (B.addKinks L).strands S ≤ N := by
      rw [strands_addKink S hp'] at hN
      omega
    rw [List.map_cons, List.sum_cons, List.map_cons]
    by_cases hcS : B.lab p ∈ S
    · rw [if_pos hcS, pow_add]
      have key : ((B.addKinks L).addKink p).value s circle param N D S =
          (circle * crossValue s param) ^ B.size (B.lab p) * (B.addKinks L).value s circle param N
            (Function.update D (B.lab p)
              ((bundleTwist s (B.size (B.lab p)) : Hk s _) * D (B.lab p))) S := by
        have h := value_addKink (B := B.addKinks L) circle param hv hp' hfirst' hN
          (by rw [hlab p hp]; exact hcS) D
        revert h
        have e := hlab p hp
        generalize (B.addKinks L).lab p = c at e ⊢
        subst e
        exact id
      set D' : ∀ c, Hk s (B.size c) := Function.update D (B.lab p)
        ((bundleTwist s (B.size (B.lab p)) : Hk s (B.size (B.lab p))) * D (B.lab p)) with hD'
      have ih := value_addKinks hB hL' hN' D'
      refine key.trans ((congrArg (fun y => (circle * crossValue s param) ^ B.size (B.lab p) * y)
        ih).trans ?_)
      rw [mul_assoc]
      refine congrArg (_ * ·) (congrArg (_ * ·) (value_congr s circle param fun c _ _ => ?_))
      rw [List.count_cons]
      rcases eq_or_ne c (B.lab p) with rfl | hc
      · rw [hD', Function.update_self, if_pos (by simp),
          pow_succ (bundleTwist s (B.size (B.lab p))), Units.val_mul, mul_assoc]
      · rw [hD', Function.update_of_ne hc, if_neg (by simpa using hc.symm), add_zero]
    · rw [if_neg hcS, zero_add]
      refine (value_addKink_of_notMem (B := B.addKinks L) circle param hv hp' hN
        (by rw [hlab p hp]; exact hcS) D).trans ?_
      refine (value_addKinks hB hL' hN' D).trans ?_
      refine congrArg (_ * ·) (value_congr s circle param fun c _ hc => ?_)
      rw [List.count_cons, if_neg fun h => hcS (by rw [beq_iff_eq.1 h]; exact hc), add_zero]

end Bundled

end LMOV.Configuration
