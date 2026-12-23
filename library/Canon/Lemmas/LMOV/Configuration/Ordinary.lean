/-
Configurations in which classes are drawn as single strands.
-/
import Canon.Lemmas.LMOV.Cable.Refinement
import Canon.Lemmas.LMOV.Congruence.BlockExpectation
import Canon.Lemmas.LMOV.Configuration.Error

/-!
# Configurations with classes made ordinary

In `Config.ordinary` the marked classes of a set `T` are split into single strands that form one
ordinary class `c`, and some letters between positions of these classes are replaced by a word
on the single strands.  A sublink without `c` is a sublink of the original configuration; a
sublink with `c` is the original one with the element of the word in the place of the letters and
without the decorations of `T`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.isValid_ordinary`, `classes_ordinary`,
  `strands_classes_ordinary`, `markedPositions_ordinary_lt`.
* `LMOV.Configuration.Config.value_ordinary_of_notMem`, `value_ordinary_of_mem`,
  `value_ordinary_shift`.
* `LMOV.Configuration.crossHom_wordBraid_shift`, `exists_wordsElt_eq`.
-/

noncomputable section

namespace LMOV.Cable

variable {α : Type*} {sz parts : ℕ → ℕ} {k p q : ℕ}

/-- A place below an offset lies in one group. -/
theorem exists_offset_le (h : q < offset parts k) :
    ∃ p < k, ∃ j < parts p, q = offset parts p + j := by
  induction k with
  | zero => simp [offset_zero] at h
  | succ k ih =>
    by_cases hq : q < offset parts k
    · obtain ⟨p, hp, h⟩ := ih hq
      exact ⟨p, by omega, h⟩
    · rw [offset_succ] at h
      exact ⟨k, by omega, q - offset parts k, by omega, by omega⟩

/-- A place of a group lies below the offsets of the later groups. -/
theorem lt_offset {j : ℕ} (hp : p < k) (hj : j < parts p) :
    offset parts p + j < offset parts k := by
  have := offset_mono parts (show p + 1 ≤ k by omega)
  rw [offset_succ] at this
  omega

/-- A place lies in no two groups. -/
theorem group_unique {p' j j' : ℕ} (hj : j < parts p) (hj' : j' < parts p')
    (h : offset parts p + j = offset parts p' + j') : p = p' ∧ j = j' := by
  rcases lt_trichotomy p p' with hlt | rfl | hlt
  · have := lt_offset hlt hj
    omega
  · exact ⟨rfl, by omega⟩
  · have := lt_offset hlt hj'
    omega

/-- A product over the places is the product over the groups. -/
theorem prod_map_range_offset {M : Type*} [Monoid M] (parts : ℕ → ℕ) (g : ℕ → M) : ∀ k,
    ((List.range (offset parts k)).map g).prod =
      ((List.range k).map fun p =>
        ((List.range (parts p)).map fun j => g (offset parts p + j)).prod).prod
  | 0 => rfl
  | k + 1 => by
    rw [offset_succ, List.range_add, List.map_append, List.prod_append,
      prod_map_range_offset parts g k, List.range_succ, List.map_append, List.prod_append,
      List.map_map]
    simp [Function.comp_def]

/-- A word whose letters join positions of equal values does not change the values. -/
theorem sizesAfter_eq_self (f : ℕ → α) : ∀ u : List (ℕ × Bool),
    (∀ l ∈ u, f l.1 = f (l.1 + 1)) → sizesAfter u f = f
  | [], _ => rfl
  | l :: u, h => by
    have e : f ∘ swapPos l.1 = f := by
      funext x
      simp only [Function.comp_apply, swapPos, Equiv.swap_apply_def]
      split_ifs with h₀ h₁
      · rw [h₀]; exact (h l (List.mem_cons_self ..)).symm
      · rw [h₁]; exact h l (List.mem_cons_self ..)
      · rfl
    rw [sizesAfter, e]
    exact sizesAfter_eq_self f u fun m hm => h m (List.mem_cons_of_mem _ hm)

/-- A word fixes the positions that none of its letters touches. -/
theorem wordPerm_apply_eq_self : ∀ u : List (ℕ × Bool),
    (∀ l ∈ u, p ≠ l.1 ∧ p ≠ l.1 + 1) → wordPerm u p = p
  | [], _ => rfl
  | l :: u, h => by
    rw [wordPerm_cons, Equiv.Perm.mul_apply,
      wordPerm_apply_eq_self u fun m hm => h m (List.mem_cons_of_mem _ hm), swapPos,
      Equiv.swap_apply_of_ne_of_ne (h l (List.mem_cons_self ..)).1
        (h l (List.mem_cons_self ..)).2]

/-- A letter between two single strands. -/
theorem letterBraid_ones (N i : ℕ) (b : Bool) (hz : sz i = 1) (hz' : sz (i + 1) = 1) :
    letterBraid N sz (i, b) =
      cond b (Braid.BraidGroup.σNat N (offset sz i))
        (Braid.BraidGroup.σNat N (offset sz i))⁻¹ := by
  simp only [letterBraid, hz, hz', ArtinFamily.blockProd, List.range_one, List.map_singleton,
    List.prod_singleton]
  cases b <;> simp [ArtinFamily.descProd_succ, ArtinFamily.shift_apply]

end LMOV.Cable

namespace LMOV.Configuration

open Congruence Cable HeckeAlgebraB Braid

variable {R : Type*} [CommRing R]

/-- A word on strands in a row of a larger word is its element on these strands. -/
theorem crossHom_wordBraid_shift (s : Rˣ) {N m o : ℕ} (sz : ℕ → ℕ)
    (hsz : ∀ q, o ≤ q → q < o + m → sz q = 1) (hN : offset sz o + m ≤ N) :
    ∀ x : List (ℕ × Bool), IsWordOn m x →
      (crossHom s N (wordBraid N (x.map fun l => (o + l.1, l.2)) sz) : Hk s N) =
        slot _ _ N (offset sz o) (wordElt s m x)
  | [], _ => by
    rw [slot_of_le _ _ hN]
    simp [wordBraid, wordElt]
  | (i, b) :: x, hx => by
    have hi : i + 1 < m := hx (i, b) (List.mem_cons_self ..)
    have hz : sz ∘ swapPos (o + i) = sz := by
      funext y
      simp only [Function.comp_apply, swapPos, Equiv.swap_apply_def]
      split_ifs with h₀ h₁
      · rw [h₀, hsz _ (by omega) (by omega), hsz _ (by omega) (by omega)]
      · rw [h₁, hsz _ (by omega) (by omega), hsz _ (by omega) (by omega)]
      · rfl
    have ho : ∀ j ≤ m, offset sz (o + j) = offset sz o + j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← Nat.add_assoc, offset_succ, ih (by omega), hsz _ (by omega) (by omega)]
        omega
    have h1 : ∀ j : ℕ, offset (fun _ => 1) j = j := fun j => by simp [offset]
    have h1' : (fun _ : ℕ => 1) ∘ swapPos i = fun _ => 1 := rfl
    let φ : Hk s m →ₐ[R] Hk s N := (incl _ _ hN).comp (shift _ _ (offset sz o))
    have ih := crossHom_wordBraid_shift s sz hsz hN x fun l hl => hx l (List.mem_cons_of_mem _ hl)
    rw [List.map_cons, wordBraid, hz, map_mul, Units.val_mul, ih, wordElt, wordElt, wordBraid,
      h1', map_mul, Units.val_mul, slot_of_le _ _ hN, slot_of_le _ _ hN,
      letterBraid_ones N (o + i) b (hsz _ (by omega) (by omega)) (hsz _ (by omega) (by omega)),
      letterBraid_ones m i b rfl rfl, ho i (by omega), h1]
    show _ * φ _ = φ (_ * _)
    rw [map_mul]
    congr 1
    have key : crossHom s N (BraidGroup.σNat N (offset sz o + i)) =
        Units.map (φ : Hk s m →* Hk s N) (crossHom s m (BraidGroup.σNat m i)) := by
      refine Units.ext ?_
      rw [Units.coe_map, crossHom_σNat s (show offset sz o + i < N - 1 by omega),
        crossHom_σNat s (show i < m - 1 by omega)]
      show _ = φ (_ • _)
      rw [map_smul]
      show _ = _ • incl _ _ hN (shift _ _ _ (T _ _ _))
      rw [shift_T, incl_T]
      rfl
    cases b
    · rw [cond_false, cond_false, map_inv, key, ← map_inv (Units.map (φ : Hk s m →* Hk s N)),
        Units.coe_map, ← map_inv (crossHom s m)]
      rfl
    · rw [cond_true, cond_true, key]
      rfl

/-- Every element is a combination of words on single strands. -/
theorem exists_wordsElt_eq (s : Rˣ) {N : ℕ} (y : Hk s N) :
    ∃ L : List (R × List (ℕ × Bool)), (∀ rx ∈ L, IsWordOn N rx.2) ∧ wordsElt s N L = y := by
  induction y using HeckeAlgebraB.induction_on with
  | scalar r =>
    refine ⟨[(r, [])], fun rx h => ?_, ?_⟩
    · obtain rfl := List.mem_singleton.1 h
      exact fun l hl => absurd hl (List.not_mem_nil)
    · simp [wordsElt, wordElt, wordBraid, Algebra.algebraMap_eq_smul_one]
  | gen i =>
    refine ⟨[((s : R), [(i.val, true)])], fun rx h l hl => ?_, ?_⟩
    · obtain rfl := List.mem_singleton.1 h
      obtain rfl := List.mem_singleton.1 hl
      have := i.isLt
      show i.val + 1 < N
      omega
    · have h1 : offset (fun _ => 1) i.val = i.val := by simp [offset]
      simp only [wordsElt, wordElt, List.map_singleton, List.sum_singleton, wordBraid, mul_one]
      rw [letterBraid_ones N i.val true rfl rfl, h1, cond_true, crossHom_σNat s i.isLt, smul_smul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  | add x y hx hy =>
    obtain ⟨L, hL, rfl⟩ := hx
    obtain ⟨L', hL', rfl⟩ := hy
    exact ⟨L ++ L', List.forall_mem_append.2 ⟨hL, hL'⟩, by simp [wordsElt]⟩
  | mul x y hx hy =>
    obtain ⟨L, hL, rfl⟩ := hx
    obtain ⟨L', hL', rfl⟩ := hy
    refine ⟨L.flatMap fun rx => L'.map fun ry => (rx.1 * ry.1, rx.2 ++ ry.2), fun rx h => ?_, ?_⟩
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      exact List.forall_mem_append.2 ⟨hL a ha, hL' b hb⟩
    · have e : ∀ u v : List (ℕ × Bool), wordElt s N (u ++ v) = wordElt s N u * wordElt s N v :=
        fun u v => by
          rw [wordElt, wordBraid_append, sizesAfter_eq, map_mul, Units.val_mul]
          rfl
      simp only [wordsElt]
      induction L with
      | nil => simp
      | cons a L ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append,
          ih fun rx h => hL rx (List.mem_cons_of_mem _ h), List.map_cons, List.sum_cons, add_mul]
        congr 1
        rw [List.map_map, ← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
        simp only [Function.comp_apply, e, smul_mul_smul_comm]

namespace Config

variable (C : Config) (P : Setting R) {n : ℕ} {T : Finset ℕ} {c : ℕ}
  {x sw w : List (ℕ × Bool)}

/-- The letters join positions of the classes of `T`. -/
def JoinsIn (T : Finset ℕ) (u : List (ℕ × Bool)) : Prop :=
  ∀ l ∈ u, l.1 + 1 < C.k ∧ C.lab l.1 ∈ T ∧ C.lab (l.1 + 1) ∈ T

/-- The class `c` is new or one of `T`. -/
def IsNewClass (T : Finset ℕ) (c : ℕ) : Prop := ∀ p < C.k, C.lab p = c → c ∈ T

variable {C}

/-- A position outside `T` is not split. -/
theorem parts_of_notMem {p : ℕ} (hp : p < C.k) (h : C.lab p ∉ T) : C.parts n T p = 1 := by
  simp [parts, hp, h]

/-- The class of a place of a group. -/
theorem group_eq {p j : ℕ} (hj : j < C.parts n T p) :
    C.group n T (offset (C.parts n T) p + j) = p := by
  classical
  have hex : ∃ p', offset (C.parts n T) p + j < offset (C.parts n T) (p' + 1) :=
    ⟨p, by rw [offset_succ]; omega⟩
  rw [group, dif_pos hex, Nat.find_eq_iff]
  refine ⟨by rw [offset_succ]; omega, fun m hm h => ?_⟩
  have := offset_mono (C.parts n T) (show m + 1 ≤ p by omega)
  omega

/-- The class of a place above the word. -/
theorem lab_ordinary {p j : ℕ} (hj : j < C.parts n T p) :
    (C.ordinary n T c x sw w).lab (offset (C.parts n T) p + j) =
      if C.lab p ∈ T then c else C.lab p := by
  show (if C.lab (C.group n T _) ∈ T then c else C.lab (C.group n T _)) = _
  rw [group_eq hj]

/-- The mark of the class of a place. -/
theorem marked_ordinary {p : ℕ} (hc : C.IsNewClass T c) (hp : p < C.k) :
    (C.ordinary n T c x sw w).marked (if C.lab p ∈ T then c else C.lab p) =
      if C.lab p ∈ T then false else C.marked (C.lab p) := by
  show (if (if C.lab p ∈ T then c else C.lab p) = c then false else C.marked _) = _
  by_cases h : C.lab p ∈ T
  · simp [h]
  · have hne : C.lab p ≠ c := fun e => h (e ▸ hc p hp e)
    simp [h, hne]

/-- The membership in `T` is unchanged by letters that join positions of `T`. -/
theorem lab_mem_wordPerm_iff (hsw : C.JoinsIn T sw) (p : ℕ) :
    C.lab (wordPerm sw p) ∈ T ↔ C.lab p ∈ T := by
  have := congrFun (sizesAfter_eq_self (fun q => C.lab q ∈ T) sw fun l hl =>
    propext ⟨fun _ => (hsw l hl).2.2, fun _ => (hsw l hl).2.1⟩) p
  rw [sizesAfter_eq] at this
  exact Iff.of_eq this

/-- The letters fix the positions outside `T`. -/
theorem wordPerm_of_notMem {p : ℕ} (hsw : C.JoinsIn T sw) (h : C.lab p ∉ T) :
    wordPerm sw p = p :=
  wordPerm_apply_eq_self sw fun l hl =>
    ⟨fun e => h (e ▸ (hsw l hl).2.1), fun e => h (e ▸ (hsw l hl).2.2)⟩

/-- Below the letters the same places make up the groups outside `T`. -/
theorem offset_parts_sw {p : ℕ} (hsw : C.JoinsIn T sw) (h : C.lab p ∉ T ∨ p = C.k) :
    offset (sizesAfter sw (C.parts n T)) p = offset (C.parts n T) p :=
  offset_sizesAfter_of_forall (fun l hl e => by
    rcases h with h | rfl
    · exact h (e ▸ (hsw l hl).2.2)
    · exact absurd e (Nat.ne_of_lt (hsw l hl).1)) _

/-- The class of a place below the letters. -/
theorem lab_ordinary_sw {p j : ℕ} (hsw : C.JoinsIn T sw) (hp : p < C.k)
    (hj : j < sizesAfter sw (C.parts n T) p) :
    (C.ordinary n T c x sw w).lab (offset (sizesAfter sw (C.parts n T)) p + j) =
      if C.lab p ∈ T then c else C.lab p := by
  have hq := lt_offset hp hj
  rw [offset_parts_sw hsw (Or.inr rfl)] at hq
  obtain ⟨p', hp', j', hj', e⟩ := exists_offset_le hq
  rw [e, lab_ordinary hj']
  by_cases h : C.lab p' ∈ T
  · by_cases h₁ : C.lab p ∈ T
    · simp [h, h₁]
    · have hone : sizesAfter sw (C.parts n T) p = 1 := by
        rw [sizesAfter_eq, Function.comp_apply, wordPerm_of_notMem hsw h₁, parts_of_notMem hp h₁]
      rw [offset_parts_sw hsw (Or.inl h₁)] at e
      obtain ⟨rfl, -⟩ := group_unique (by rw [parts_of_notMem hp h₁]; omega) hj' e
      exact absurd h h₁
  · have hone : C.parts n T p' = 1 := parts_of_notMem hp' h
    have hone' : sizesAfter sw (C.parts n T) p' = 1 := by
      rw [sizesAfter_eq, Function.comp_apply, wordPerm_of_notMem hsw h, hone]
    rw [← offset_parts_sw hsw (Or.inl h)] at e
    obtain ⟨rfl, -⟩ := group_unique hj (by omega) e
    simp [h]

/-- The classes of `C` in a sublink of the ordinary configuration. -/
theorem sum_sizes_ordinary (hsw : C.JoinsIn T sw) (hc : C.IsNewClass T c) {S S₀ : Finset ℕ}
    (hS₀ : ∀ p < C.k, C.lab p ∈ S₀ ↔ if C.lab p ∈ T then c ∈ S else C.lab p ∈ S) {p : ℕ}
    (hp : p < C.k) :
    ∑ j ∈ Finset.range (sizesAfter sw (C.parts n T) p),
        (C.ordinary n T c x sw w).sizes n S (offset (sizesAfter sw (C.parts n T)) p + j) =
      sizesAfter sw (C.sizes n S₀) p := by
  have hpart : sizesAfter sw (C.parts n T) p = C.parts n T (wordPerm sw p) :=
    congrFun (sizesAfter_eq sw _) p
  have hsz : sizesAfter sw (C.sizes n S₀) p = C.sizes n S₀ (wordPerm sw p) :=
    congrFun (sizesAfter_eq sw _) p
  have hp' : wordPerm sw p < C.k := wordPerm_lt (fun l hl => (hsw l hl).1) hp
  have hmem := lab_mem_wordPerm_iff hsw p
  have hsum : ∀ j ∈ Finset.range (sizesAfter sw (C.parts n T) p),
      (C.ordinary n T c x sw w).sizes n S (offset (sizesAfter sw (C.parts n T)) p + j) =
        if (if C.lab p ∈ T then c else C.lab p) ∈ S then
          (if (if C.lab p ∈ T then false else C.marked (C.lab p)) then n else 1) else 0 := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    have hq := lt_offset hp hj
    rw [offset_parts_sw hsw (Or.inr rfl)] at hq
    unfold sizes
    rw [lab_ordinary_sw hsw hp hj, marked_ordinary hc hp]
    exact if_congr (and_iff_right hq) rfl rfl
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, hpart, hsz]
  have h₀ := hS₀ _ hp'
  by_cases h : C.lab p ∈ T
  · rw [if_pos (hmem.2 h)] at h₀
    simp only [sizes, parts, hp', h, hmem.2 h, true_and, and_true, if_true, smul_eq_mul, h₀]
    split_ifs <;> simp_all
  · rw [wordPerm_of_notMem hsw h] at h₀ ⊢
    rw [if_neg h] at h₀
    rw [parts_of_notMem hp h, one_smul]
    simp [sizes, hp, h, h₀]

/-- The offsets of the groups in a sublink of the ordinary configuration. -/
theorem offset_sizes_ordinary (hsw : C.JoinsIn T sw) (hc : C.IsNewClass T c) {S S₀ : Finset ℕ}
    (hS₀ : ∀ p < C.k, C.lab p ∈ S₀ ↔ if C.lab p ∈ T then c ∈ S else C.lab p ∈ S) {p : ℕ}
    (hp : p ≤ C.k) :
    offset ((C.ordinary n T c x sw w).sizes n S) (offset (sizesAfter sw (C.parts n T)) p) =
      offset (sizesAfter sw (C.sizes n S₀)) p := by
  rw [← offset_sum_parts]
  exact offset_congr fun q hq => sum_sizes_ordinary hsw hc hS₀ (hq.trans_le hp)

/-- The offsets of the groups above the letters. -/
theorem offset_sizes_ordinary_top (hc : C.IsNewClass T c) {S S₀ : Finset ℕ}
    (hS₀ : ∀ p < C.k, C.lab p ∈ S₀ ↔ if C.lab p ∈ T then c ∈ S else C.lab p ∈ S) {p : ℕ}
    (hp : p ≤ C.k) :
    offset ((C.ordinary n T c x sw w).sizes n S) (offset (C.parts n T) p) =
      offset (C.sizes n S₀) p :=
  offset_sizes_ordinary (sw := []) (x := x) (w := w)
    (show C.JoinsIn T [] from fun _ hl => absurd hl List.not_mem_nil) hc hS₀ hp

/-- The strands of a sublink of the ordinary configuration. -/
theorem strands_ordinary (hc : C.IsNewClass T c) {S S₀ : Finset ℕ}
    (hS₀ : ∀ p < C.k, C.lab p ∈ S₀ ↔ if C.lab p ∈ T then c ∈ S else C.lab p ∈ S) :
    (C.ordinary n T c x sw w).strands n S = C.strands n S₀ :=
  offset_sizes_ordinary_top hc hS₀ le_rfl

/-- The places of the marked positions outside `T`. -/
theorem filter_marked_ordinary (hc : C.IsNewClass T c) (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.range (C.ordinary n T c x sw w).k).filter fun q =>
        (C.ordinary n T c x sw w).marked ((C.ordinary n T c x sw w).lab q) = true ∧
          Q ((C.ordinary n T c x sw w).lab q)) =
      (((Finset.range C.k).filter fun p => C.marked (C.lab p) = true ∧ C.lab p ∉ T ∧
        Q (C.lab p)).image (offset (C.parts n T))) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hq, hm, hQ⟩
    obtain ⟨p, hp, j, hj, rfl⟩ := exists_offset_le (show q < offset (C.parts n T) C.k from hq)
    rw [lab_ordinary hj] at hm hQ
    rw [marked_ordinary hc hp] at hm
    by_cases h : C.lab p ∈ T
    · simp [h] at hm
    · rw [if_neg h] at hm hQ
      have := parts_of_notMem (n := n) hp h
      exact ⟨p, ⟨hp, hm, h, hQ⟩, by omega⟩
  · rintro ⟨p, ⟨hp, hm, h, hQ⟩, rfl⟩
    have hj : 0 < C.parts n T p := by rw [parts_of_notMem hp h]; omega
    have e := lab_ordinary (c := c) (x := x) (sw := sw) (w := w) hj
    rw [Nat.add_zero, if_neg h] at e
    have e' := marked_ordinary (n := n) (x := x) (sw := sw) (w := w) hc hp
    rw [if_neg h, if_neg h] at e'
    exact ⟨show offset (C.parts n T) p < offset (C.parts n T) C.k from
      (Nat.add_zero _).symm.trans_lt (lt_offset hp hj), by rw [e, e', hm], by rw [e]; exact hQ⟩

/-- Distinct positions outside `T` have distinct places. -/
theorem injOn_offset_parts (s : Finset ℕ) (hs : ∀ p ∈ s, p < C.k ∧ C.lab p ∉ T) :
    Set.InjOn (offset (C.parts n T)) s := fun p hp q hq e => by
  have h₁ := parts_of_notMem (n := n) (hs p hp).1 (hs p hp).2
  have h₂ := parts_of_notMem (n := n) (hs q hq).1 (hs q hq).2
  exact (group_unique (parts := C.parts n T) (j := 0) (j' := 0) (by omega) (by omega)
    (by simpa using e)).1

/-- The marked classes are those outside `T`. -/
theorem markedClasses_ordinary (hc : C.IsNewClass T c) :
    (C.ordinary n T c x sw w).markedClasses = C.markedClasses \ T := by
  ext d
  have h := congrArg (fun s => (s : Finset ℕ).Nonempty)
    (filter_marked_ordinary (n := n) (x := x) (sw := sw) (w := w) hc fun e => e = d)
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at h
  simp only [markedClasses, classes, Finset.mem_filter, Finset.mem_image, Finset.mem_range,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hm⟩
    obtain ⟨-, p, ⟨hp, hm', hT, e⟩, -⟩ := h.mp ⟨q, hq, hm, rfl⟩
    exact ⟨⟨⟨p, hp, e⟩, e ▸ hm'⟩, e ▸ hT⟩
  · rintro ⟨⟨⟨p, hp, rfl⟩, hm⟩, hT⟩
    obtain ⟨q, hq, hm', e⟩ := h.mpr ⟨_, p, ⟨hp, hm, hT, rfl⟩, rfl⟩
    exact ⟨⟨q, hq, e⟩, e ▸ hm'⟩

/-- A marked class outside `T` keeps its number of positions. -/
theorem card_positions_ordinary (hc : C.IsNewClass T c) {d : ℕ}
    (hd : d ∈ C.markedClasses) (hT : d ∉ T) :
    ((C.ordinary n T c x sw w).positions d).card = (C.positions d).card := by
  obtain ⟨hd, hm⟩ := Finset.mem_filter.1 hd
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
  have hne : C.lab p ≠ c := fun e => hT (e ▸ hc p (Finset.mem_range.1 hp) e)
  have hm' : (C.ordinary n T c x sw w).marked (C.lab p) = true := by
    show (if C.lab p = c then false else C.marked (C.lab p)) = true
    rw [if_neg hne, hm]
  have h := filter_marked_ordinary (n := n) (x := x) (sw := sw) (w := w) hc fun e => e = C.lab p
  have e₁ : (C.ordinary n T c x sw w).positions (C.lab p) =
      (Finset.range (C.ordinary n T c x sw w).k).filter fun q =>
        (C.ordinary n T c x sw w).marked ((C.ordinary n T c x sw w).lab q) = true ∧
          (C.ordinary n T c x sw w).lab q = C.lab p :=
    Finset.filter_congr fun q _ => ⟨fun e => ⟨e.symm ▸ hm', e⟩, And.right⟩
  have e₂ : C.positions (C.lab p) = (Finset.range C.k).filter fun q =>
      C.marked (C.lab q) = true ∧ C.lab q ∉ T ∧ C.lab q = C.lab p :=
    Finset.filter_congr fun q _ => ⟨fun e => ⟨e.symm ▸ hm, e.symm ▸ hT, e⟩, fun h => h.2.2⟩
  rw [e₁, h, e₂, Finset.card_image_of_injOn]
  exact injOn_offset_parts _ fun q hq =>
    ⟨Finset.mem_range.1 (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.2.1⟩

/-- The weight of a sublink of the ordinary configuration. -/
theorem weightProd_ordinary (hc : C.IsNewClass T c) (S : Finset ℕ) :
    (C.ordinary P.n T c x sw w).weightProd P S = C.weightProd P (S \ T) := by
  have e : ((C.markedClasses \ T).filter fun d => d ∈ S) =
      C.markedClasses.filter fun d => d ∈ S \ T := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [weightProd, markedClasses_ordinary hc, e]
  refine Finset.prod_congr rfl fun d hd => ?_
  obtain ⟨hd, hdS⟩ := Finset.mem_filter.1 hd
  rw [card_positions_ordinary hc hd (Finset.mem_sdiff.1 hdS).2]

/-- The first position of a class outside `T`. -/
theorem mem_firstPositions_ordinary (hc : C.IsNewClass T c) {p j : ℕ} (hp : p < C.k)
    (hj : j < C.parts n T p) :
    offset (C.parts n T) p + j ∈ (C.ordinary n T c x sw w).firstPositions ↔
      p ∈ C.firstPositions ∧ C.lab p ∉ T := by
  simp only [firstPositions, Finset.mem_filter, Finset.mem_range, lab_ordinary hj,
    marked_ordinary hc hp]
  by_cases h : C.lab p ∈ T
  · simp [h]
  have hone := parts_of_notMem (n := n) hp h
  obtain rfl : j = 0 := by omega
  simp only [h, if_false, not_false_eq_true, and_true, Nat.add_zero]
  refine ⟨fun ⟨_, hm, hf⟩ => ⟨hp, hm, fun p' hp' e => ?_⟩,
    fun ⟨_, hm, hf⟩ => ⟨show offset (C.parts n T) p < offset (C.parts n T) C.k from
      (Nat.add_zero _).symm.trans_lt (lt_offset hp hj), hm, fun q hq e => ?_⟩⟩
  · have h' : C.lab p' ∉ T := e ▸ h
    have hj' : 0 < C.parts n T p' := by rw [parts_of_notMem (by omega) h']; omega
    have hlt := lt_offset hp' hj'
    rw [Nat.add_zero] at hlt
    have := lab_ordinary (c := c) (x := x) (sw := sw) (w := w) hj'
    rw [Nat.add_zero, if_neg h', e] at this
    exact hf _ hlt this
  · obtain ⟨p', hp', j', hj', rfl⟩ := exists_offset_le hq
    rw [lab_ordinary hj'] at e
    by_cases h' : C.lab p' ∈ T
    · rw [if_pos h'] at e
      exact h (e ▸ hc p hp e.symm)
    · rw [if_neg h'] at e
      exact hf p' hp' e

/-- The decorations of a sublink are those outside `T`. -/
theorem decoProd_ordinary {N : ℕ} (hc : C.IsNewClass T c) {S S₀ : Finset ℕ}
    (hS₀ : ∀ p < C.k, C.lab p ∈ S₀ ↔ if C.lab p ∈ T then c ∈ S else C.lab p ∈ S) :
    (C.ordinary P.n T c x sw w).decoProd P N S (C.ordinary P.n T c x sw w).firstPositions =
      C.decoProd P N S₀ (C.firstPositions.filter fun p => C.lab p ∉ T) := by
  refine (prod_map_range_offset (C.parts P.n T) _ C.k).trans ?_
  refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
  have hp := List.mem_range.1 hp
  by_cases h : C.lab p ∈ T
  · rw [if_neg (show ¬(p ∈ C.firstPositions.filter (fun p => C.lab p ∉ T) ∧ C.lab p ∈ S₀) from
      fun hh => (Finset.mem_filter.1 hh.1).2 h)]
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact if_neg fun hh =>
      ((mem_firstPositions_ordinary hc hp (List.mem_range.1 hj)).1 hh.1).2 h
  · have hj : 0 < C.parts P.n T p := by rw [parts_of_notMem hp h]; omega
    rw [parts_of_notMem hp h, List.range_one, List.map_singleton, List.prod_singleton,
      lab_ordinary hj, if_neg h]
    refine if_congr ?_ ?_ rfl
    · rw [mem_firstPositions_ordinary hc hp hj, Finset.mem_filter, hS₀ p hp, if_neg h]
    · rw [Nat.add_zero, offset_sizes_ordinary_top hc hS₀ hp.le]

/-- The letters of the word on single strands keep the sizes. -/
theorem sizesAfter_sizes_ordinary (hx : (C.ordinary n T c [] sw w).JoinsIn {c} x)
    (S : Finset ℕ) :
    sizesAfter x ((C.ordinary n T c x sw w).sizes n S) =
      (C.ordinary n T c x sw w).sizes n S :=
  sizesAfter_eq_self _ x fun l hl => by
    obtain ⟨h₁, h₂, h₃⟩ := hx l hl
    have h₂ := Finset.mem_singleton.1 h₂
    have h₃ := Finset.mem_singleton.1 h₃
    have e : (C.ordinary n T c x sw w).lab l.1 = (C.ordinary n T c x sw w).lab (l.1 + 1) :=
      h₂.trans h₃.symm
    unfold sizes
    rw [e]
    exact if_congr (and_congr_left fun _ => iff_of_true (Nat.lt_of_succ_lt h₁) h₁) rfl rfl

/-- The braid of the ordinary word: `x`, and below it `w` on the bundles below `sw`. -/
theorem crossHom_ordinary {N : ℕ} (hsw : C.JoinsIn T sw) (hc : C.IsNewClass T c)
    (hw : IsWordOn C.k w) (hx : (C.ordinary P.n T c [] sw w).JoinsIn {c} x) {S S₀ : Finset ℕ}
    (hS₀ : ∀ p < C.k, C.lab p ∈ S₀ ↔ if C.lab p ∈ T then c ∈ S else C.lab p ∈ S)
    (hN : C.strands P.n S₀ ≤ N) :
    (crossHom P.s N (wordBraid N (C.ordinary P.n T c x sw w).word
        ((C.ordinary P.n T c x sw w).sizes P.n S)) : Hk P.s N) =
      (crossHom P.s N (wordBraid N x ((C.ordinary P.n T c x sw w).sizes P.n S)) : Hk P.s N) *
        (crossHom P.s N (wordBraid N w (sizesAfter sw (C.sizes P.n S₀))) : Hk P.s N) := by
  show (crossHom P.s N (wordBraid N (x ++ expandWord w _) _) : Hk P.s N) = _
  rw [wordBraid_append, map_mul, Units.val_mul, sizesAfter_sizes_ordinary hx]
  have hswk : IsWordOn C.k sw := fun l hl => (hsw l hl).1
  congr 3
  rw [wordBraid_expandWord_sum hw]
  · exact wordBraid_congr N hw fun p hp => sum_sizes_ordinary hsw hc hS₀ hp
  · rw [offset_sizes_ordinary hsw hc hS₀ le_rfl, offset_sizesAfter hswk]
    exact hN

/-- A sublink without the ordinary class is the sublink of the original configuration. -/
theorem value_ordinary_of_notMem {N : ℕ} (hsw : C.JoinsIn T sw) (hc : C.IsNewClass T c)
    (hword : C.word = sw ++ w) (hw : IsWordOn C.k w)
    (hx : (C.ordinary P.n T c [] sw w).JoinsIn {c} x) {S : Finset ℕ} (hcS : c ∉ S)
    (hST : Disjoint S T) (hN : C.strands P.n S ≤ N) :
    (C.ordinary P.n T c x sw w).value P N S = C.value P N S := by
  have hS₀ : ∀ p < C.k, C.lab p ∈ S ↔ if C.lab p ∈ T then c ∈ S else C.lab p ∈ S := by
    intro p _
    by_cases h : C.lab p ∈ T
    · simp [h, hcS, Finset.disjoint_right.1 hST h]
    · simp [h]
  have hzero : ∀ (D : Config) (u : List (ℕ × Bool)), (∀ l ∈ u, D.sizes P.n S l.1 = 0 ∧
      D.sizes P.n S (l.1 + 1) = 0) → wordBraid N u (D.sizes P.n S) = 1 := by
    intro D u hu
    induction u with
    | nil => rfl
    | cons l u ih =>
      obtain ⟨h₀, h₁⟩ := hu l (List.mem_cons_self ..)
      have e := sizesAfter_eq_self (D.sizes P.n S) [l] fun m hm => by
        obtain rfl := List.mem_singleton.1 hm
        rw [h₀, h₁]
      rw [wordBraid, show D.sizes P.n S ∘ swapPos l.1 = D.sizes P.n S from e,
        ih fun m hm => hu m (List.mem_cons_of_mem _ hm), mul_one, letterBraid, h₀, h₁]
      cases l.2 <;> simp
  have hx0 : wordBraid N x ((C.ordinary P.n T c x sw w).sizes P.n S) = 1 := by
    refine hzero _ x fun l hl => ?_
    obtain ⟨-, h₂, h₃⟩ := hx l hl
    exact ⟨if_neg fun h => hcS (Finset.mem_singleton.1 h₂ ▸ h.2),
      if_neg fun h => hcS (Finset.mem_singleton.1 h₃ ▸ h.2)⟩
  have hsw0 : wordBraid N sw (C.sizes P.n S) = 1 := by
    refine hzero _ sw fun l hl => ?_
    obtain ⟨-, h₂, h₃⟩ := hsw l hl
    exact ⟨if_neg fun h => Finset.disjoint_right.1 hST h₂ h.2,
      if_neg fun h => Finset.disjoint_right.1 hST h₃ h.2⟩
  rw [value, valueAt, value, valueAt, weightProd_ordinary P hc, sdiff_eq_left.2 hST,
    strands_ordinary hc hS₀, decoProd_ordinary P hc hS₀, crossHom_ordinary P hsw hc hw hx hS₀ hN,
    hx0, hword, wordBraid_append, hsw0, one_mul, map_one, Units.val_one, one_mul]
  congr 3
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  by_cases hp : C.lab p ∈ S
  · simp [hp, Finset.disjoint_left.1 hST hp]
  · simp [hp]

/-- A sublink with the ordinary class. -/
theorem value_ordinary_of_mem {N : ℕ} (hsw : C.JoinsIn T sw) (hc : C.IsNewClass T c)
    (hw : IsWordOn C.k w) (hx : (C.ordinary P.n T c [] sw w).JoinsIn {c} x) {S : Finset ℕ}
    (hcS : c ∈ S) (hN : C.strands P.n (S ∪ T) ≤ N) :
    (C.ordinary P.n T c x sw w).value P N S =
      C.weightProd P (S \ T) * P.circle ^ C.strands P.n (S ∪ T) *
        Induced.family P.param N
          (C.decoProd P N (S ∪ T) (C.firstPositions.filter fun p => C.lab p ∉ T) *
            ((crossHom P.s N (wordBraid N x ((C.ordinary P.n T c x sw w).sizes P.n S)) :
                Hk P.s N) *
              (crossHom P.s N (wordBraid N w (sizesAfter sw (C.sizes P.n (S ∪ T)))) :
                Hk P.s N))) := by
  have hS₀ : ∀ p < C.k, C.lab p ∈ S ∪ T ↔ if C.lab p ∈ T then c ∈ S else C.lab p ∈ S := by
    intro p _
    by_cases h : C.lab p ∈ T <;> simp [h, hcS]
  rw [value, valueAt, weightProd_ordinary P hc, strands_ordinary hc hS₀,
    decoProd_ordinary P hc hS₀, crossHom_ordinary P hsw hc hw hx hS₀ hN]

/-- A word on the strands of the groups from `i` on is its element on these strands. -/
theorem crossHom_ordinary_shift {N : ℕ} (hc : C.IsNewClass T c) {S : Finset ℕ} (hcS : c ∈ S)
    {i l m : ℕ} (hil : i + l ≤ C.k) (hT : ∀ p, i ≤ p → p < i + l → C.lab p ∈ T)
    (hm : offset (C.parts P.n T) i + m = offset (C.parts P.n T) (i + l)) {y : List (ℕ × Bool)}
    (hy : IsWordOn m y) (hN : C.strands P.n (S ∪ T) ≤ N) :
    (crossHom P.s N (wordBraid N (y.map fun a => (offset (C.parts P.n T) i + a.1, a.2))
        ((C.ordinary P.n T c x sw w).sizes P.n S)) : Hk P.s N) =
      slot _ _ N (offset (C.sizes P.n (S ∪ T)) i) (wordElt P.s m y) := by
  have hS₀ : ∀ p < C.k, C.lab p ∈ S ∪ T ↔ if C.lab p ∈ T then c ∈ S else C.lab p ∈ S := by
    intro p _
    by_cases h : C.lab p ∈ T <;> simp [h, hcS]
  have e := offset_sizes_ordinary_top (n := P.n) (x := x) (sw := sw) (w := w) hc hS₀
    (show i ≤ C.k by omega)
  have hsz : ∀ q, offset (C.parts P.n T) i ≤ q → q < offset (C.parts P.n T) i + m →
      (C.ordinary P.n T c x sw w).sizes P.n S q = 1 := by
    intro q h₁ h₂
    have hq : q < offset (C.parts P.n T) C.k :=
      h₂.trans_le (hm ▸ offset_mono _ hil)
    obtain ⟨p, hp, j, hj, rfl⟩ := exists_offset_le hq
    have hi : i ≤ p := by
      by_contra h
      have := lt_offset (show p < i by omega) hj
      omega
    have hl : p < i + l := by
      by_contra h
      have := offset_mono (C.parts P.n T) (show i + l ≤ p by omega)
      omega
    unfold sizes
    rw [lab_ordinary hj, marked_ordinary hc hp]
    simp only [hT p hi hl, if_true]
    rw [if_pos ⟨hq, hcS⟩, if_neg Bool.false_ne_true]
  refine (crossHom_wordBraid_shift P.s _ hsz ?_ y hy).trans (by rw [e])
  have hlen : offset ((C.ordinary P.n T c x sw w).sizes P.n S) (offset (C.parts P.n T) i + m) =
      offset ((C.ordinary P.n T c x sw w).sizes P.n S) (offset (C.parts P.n T) i) + m := by
    show ∑ q ∈ Finset.range _, _ = _
    rw [Finset.sum_range_add]
    congr 1
    rw [Finset.sum_congr rfl fun j hj => hsz _ (Nat.le_add_right _ _)
      (Nat.add_lt_add_left (Finset.mem_range.1 hj) _)]
    simp
  rw [← hlen, hm, offset_sizes_ordinary_top hc hS₀ hil]
  exact (offset_mono _ hil).trans hN

/-- The classes of an ordinary configuration. -/
theorem classes_ordinary (hn : 0 < n) (hT : (T ∩ C.classes).Nonempty) :
    (C.ordinary n T c x sw w).classes = insert c (C.classes \ T) := by
  have hpos : ∀ p < C.k, 0 < C.parts n T p := fun p hp => by
    simp only [parts, hp, if_true]; split_ifs <;> omega
  ext d
  simp only [classes, Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_sdiff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, j, hj, rfl⟩ := exists_offset_le (show q < offset (C.parts n T) C.k from hq)
    rw [lab_ordinary hj]
    by_cases h : C.lab p ∈ T
    · exact Or.inl (if_pos h)
    · exact Or.inr ⟨⟨p, hp, (if_neg h).symm⟩, by rw [if_neg h]; exact h⟩
  · rintro (rfl | ⟨⟨p, hp, rfl⟩, h⟩)
    · obtain ⟨a, ha⟩ := hT
      obtain ⟨ha, hb⟩ := Finset.mem_inter.1 ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
      have hp := Finset.mem_range.1 hp
      exact ⟨_, lt_offset hp (hpos p hp), by rw [lab_ordinary (hpos p hp), if_pos ha]⟩
    · exact ⟨_, lt_offset hp (hpos p hp), by rw [lab_ordinary (hpos p hp), if_neg h]⟩

/-- An ordinary configuration has the strands of the original one. -/
theorem strands_classes_ordinary (hn : 0 < n) (hc : C.IsNewClass T c)
    (hT : (T ∩ C.classes).Nonempty) :
    (C.ordinary n T c x sw w).strands n (C.ordinary n T c x sw w).classes =
      C.strands n C.classes := by
  refine strands_ordinary hc fun p hp => ?_
  rw [classes_ordinary hn hT]
  have := Finset.mem_image_of_mem C.lab (Finset.mem_range.2 hp)
  by_cases h : C.lab p ∈ T
  · simp [classes, h, this]
  · simp [classes, h, this]

/-- A word on the strands of the groups from `i` on joins strands of the ordinary class. -/
theorem joinsIn_shift {i l m : ℕ} (hil : i + l ≤ C.k)
    (hT : ∀ p, i ≤ p → p < i + l → C.lab p ∈ T)
    (hm : offset (C.parts n T) i + m = offset (C.parts n T) (i + l)) {y : List (ℕ × Bool)}
    (hy : IsWordOn m y) :
    (C.ordinary n T c [] sw w).JoinsIn {c}
      (y.map fun a => (offset (C.parts n T) i + a.1, a.2)) := by
  have hlab : ∀ q, offset (C.parts n T) i ≤ q → q < offset (C.parts n T) i + m →
      (C.ordinary n T c [] sw w).lab q ∈ ({c} : Finset ℕ) := by
    intro q h₁ h₂
    obtain ⟨p, hp, j, hj, rfl⟩ :=
      exists_offset_le (show q < offset (C.parts n T) (i + l) by omega)
    have hi : i ≤ p := by
      by_contra h
      have := lt_offset (show p < i by omega) hj
      omega
    rw [lab_ordinary hj, if_pos (hT p hi hp)]
    exact Finset.mem_singleton_self c
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  have hb := hy b hb
  refine ⟨?_, hlab _ (by omega) (by omega), hlab _ (by omega) (by omega)⟩
  show offset (C.parts n T) i + b.1 + 1 < offset (C.parts n T) C.k
  have := offset_mono (C.parts n T) hil
  omega

/-- A sublink with the ordinary class, for a word on the strands of the groups from `i` on: the
element of the word stands in the place of the letters `sw` and of the decorations of `T`. -/
theorem value_ordinary_shift {N : ℕ} (hsw : C.JoinsIn T sw) (hc : C.IsNewClass T c)
    (hw : IsWordOn C.k w) {i l m : ℕ} (hil : i + l ≤ C.k)
    (hT : ∀ p, i ≤ p → p < i + l → C.lab p ∈ T)
    (hm : offset (C.parts P.n T) i + m = offset (C.parts P.n T) (i + l)) {y : List (ℕ × Bool)}
    (hy : IsWordOn m y) {S : Finset ℕ} (hcS : c ∈ S) (hN : C.strands P.n (S ∪ T) ≤ N) :
    (C.ordinary P.n T c (y.map fun a => (offset (C.parts P.n T) i + a.1, a.2)) sw w).value P N S =
      C.weightProd P (S \ T) * P.circle ^ C.strands P.n (S ∪ T) *
        Induced.family P.param N
          (C.decoProd P N (S ∪ T) (C.firstPositions.filter fun p => C.lab p ∉ T) *
            (slot _ _ N (offset (C.sizes P.n (S ∪ T)) i) (wordElt P.s m y) *
              (crossHom P.s N (wordBraid N w (sizesAfter sw (C.sizes P.n (S ∪ T)))) :
                Hk P.s N))) := by
  rw [value_ordinary_of_mem P hsw hc hw (joinsIn_shift hil hT hm hy) hcS hN,
    crossHom_ordinary_shift P hc hcS hil hT hm hy hN]

/-- An ordinary configuration is valid. -/
theorem isValid_ordinary (hv : (C.withWord (sw ++ w)).IsValid) (hsw : C.JoinsIn T sw)
    (hc : C.IsNewClass T c) (hx : (C.ordinary n T c [] sw w).JoinsIn {c} x) :
    (C.ordinary n T c x sw w).IsValid := by
  have hswk : IsWordOn C.k sw := fun l hl => (hsw l hl).1
  have hπk : IsWordOn C.k (sw ++ w) := hv.isWordOn
  have hw : IsWordOn C.k w := (isWordOn_append.1 hπk).2
  set π := wordPerm (sw ++ w) with hπ
  have hlabπ : ∀ p < C.k, C.lab (π p) = C.lab p := hv.lab_perm
  have hπlt : ∀ {p}, p < C.k → π p < C.k := fun hp => wordPerm_lt hπk hp
  have hbot : sizesAfter w (sizesAfter sw (C.parts n T)) = C.parts n T := by
    funext p
    rw [← sizesAfter_append]
    by_cases hp : p < C.k
    · rw [sizesAfter_eq, Function.comp_apply, ← hπ]
      simp only [parts, hp, hπlt hp, hlabπ p hp]
    · exact sizesAfter_apply_of_le hπk _ (Nat.le_of_not_lt hp)
  have hk : offset (sizesAfter sw (C.parts n T)) C.k = offset (C.parts n T) C.k :=
    offset_sizesAfter hswk _
  have hexp : ∀ {p j}, p < C.k → j < C.parts n T p →
      wordPerm (expandWord w (sizesAfter sw (C.parts n T))) (offset (C.parts n T) p + j) =
        offset (sizesAfter sw (C.parts n T)) (wordPerm w p) + j := fun {p j} hp hj => by
    have e := wordPerm_expandWord (parts := sizesAfter sw (C.parts n T)) hw hp
      (show j < _ by rwa [hbot])
    rwa [hbot] at e
  set σ := wordPerm (C.ordinary n T c x sw w).word with hσ
  have hσe : ∀ q, σ q = wordPerm x (wordPerm (expandWord w (sizesAfter sw (C.parts n T))) q) :=
    fun q => by rw [hσ, ← Equiv.Perm.mul_apply, ← wordPerm_append]; rfl
  have hxlab : ∀ q, (C.ordinary n T c x sw w).lab (wordPerm x q) =
      (C.ordinary n T c x sw w).lab q := fun q => by
    have := congrFun (sizesAfter_eq_self (C.ordinary n T c x sw w).lab x fun l hl =>
      (Finset.mem_singleton.1 (hx l hl).2.1).trans
        (Finset.mem_singleton.1 (hx l hl).2.2).symm) q
    rwa [sizesAfter_eq] at this
  have hout : ∀ {p}, p < C.k → C.lab p ∉ T → π p = wordPerm w p ∧ C.lab (π p) ∉ T := by
    intro p hp h
    have h' : C.lab (π p) ∉ T := by rwa [hlabπ p hp]
    have e : π p = wordPerm sw (wordPerm w p) := by rw [hπ, wordPerm_append]; rfl
    have h'' : C.lab (wordPerm w p) ∉ T := by rw [← lab_mem_wordPerm_iff hsw]; rwa [← e]
    exact ⟨e.trans (wordPerm_of_notMem hsw h''), h'⟩
  -- the position of a class outside `T` moves as in `C`
  have hstep : ∀ {p}, p < C.k → C.lab p ∉ T →
      σ (offset (C.parts n T) p) = offset (C.parts n T) (π p) := by
    intro p hp h
    obtain ⟨e, h'⟩ := hout hp h
    have hj : 0 < C.parts n T p := by rw [parts_of_notMem hp h]; omega
    have he := hexp hp hj
    rw [Nat.add_zero, Nat.add_zero, ← e, offset_parts_sw hsw (Or.inl h')] at he
    have hj' : 0 < C.parts n T (π p) := by rw [parts_of_notMem (hπlt hp) h']; omega
    have hl := lab_ordinary (c := c) (x := x) (sw := sw) (w := w) hj'
    rw [Nat.add_zero, if_neg h'] at hl
    rw [hσe, he, wordPerm_apply_eq_self x fun l hl' => ?_]
    have hne : C.lab (π p) ≠ c := fun ec => h' (ec ▸ hc _ (hπlt hp) ec)
    obtain ⟨-, h₁, h₂⟩ := hx l hl'
    exact ⟨fun eq => hne (hl.symm.trans (eq ▸ Finset.mem_singleton.1 h₁)),
      fun eq => hne (hl.symm.trans (eq ▸ Finset.mem_singleton.1 h₂))⟩
  refine ⟨List.forall_mem_append.2 ⟨fun l hl => (hx l hl).1, ?_⟩, ?_, ?_⟩
  · rw [show (C.ordinary n T c x sw w).k = _ from hk.symm]
    exact hw.expandWord _
  · intro q hq
    obtain ⟨p, hp, j, hj, rfl⟩ := exists_offset_le (show q < offset (C.parts n T) C.k from hq)
    have e : π p = wordPerm sw (wordPerm w p) := by rw [hπ, wordPerm_append]; rfl
    have hj' : j < sizesAfter sw (C.parts n T) (wordPerm w p) := by
      rwa [← congrFun hbot p, sizesAfter_eq w] at hj
    rw [← hσ, hσe, hexp hp hj, hxlab, lab_ordinary_sw hsw (wordPerm_lt hw hp) hj',
      lab_ordinary hj]
    by_cases h : C.lab p ∈ T
    · rw [if_pos h, if_pos]
      rw [← lab_mem_wordPerm_iff hsw, ← e, hlabπ p hp]
      exact h
    · obtain ⟨e', h'⟩ := hout hp h
      rw [← e', if_neg h', if_neg h, hlabπ p hp]
  · intro q hq q' hq' heq hm
    obtain ⟨p, hp, j, hj, rfl⟩ := exists_offset_le (show q < offset (C.parts n T) C.k from hq)
    obtain ⟨p', hp', j', hj', rfl⟩ :=
      exists_offset_le (show q' < offset (C.parts n T) C.k from hq')
    rw [lab_ordinary hj, marked_ordinary hc hp] at hm
    rw [lab_ordinary hj, lab_ordinary hj'] at heq
    by_cases h : C.lab p ∈ T
    · simp [h] at hm
    rw [if_neg h] at hm heq
    have h' : C.lab p' ∉ T := fun h' => by
      rw [if_pos h'] at heq
      exact h (heq ▸ hc p hp heq)
    rw [if_neg h'] at heq
    have hone := parts_of_notMem (n := n) hp h
    have hone' := parts_of_notMem (n := n) hp' h'
    obtain rfl : j = 0 := by omega
    obtain rfl : j' = 0 := by omega
    obtain ⟨i, hi⟩ := hv.sameCycle p hp p' hp' heq hm
    refine ⟨i, ?_⟩
    suffices ∀ i : ℤ, (π ^ i) p < C.k ∧ C.lab ((π ^ i) p) = C.lab p ∧
        (σ ^ i) (offset (C.parts n T) p) = offset (C.parts n T) ((π ^ i) p) by
      simpa [show (π ^ i) p = p' from hi] using (this i).2.2
    intro i
    induction i with
    | zero => simp [hp]
    | succ i ih =>
      obtain ⟨hik, hil, hie⟩ := ih
      have hstep' := hstep hik (hil ▸ h)
      rw [add_comm, zpow_one_add, zpow_one_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact ⟨hπlt hik, (hlabπ _ hik).trans hil, by rw [hie, hstep']⟩
    | pred i ih =>
      obtain ⟨hik, hil, hie⟩ := ih
      have er : π ((π ^ (-(i : ℤ) - 1)) p) = (π ^ (-(i : ℤ))) p := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add, show 1 + (-(i : ℤ) - 1) = -(i : ℤ) by ring]
      have hr : (π ^ (-(i : ℤ) - 1)) p < C.k := by
        by_contra hge
        have := sizesAfter_apply_of_le hπk id (Nat.le_of_not_lt hge)
        rw [sizesAfter_eq, Function.comp_apply, id, id, ← hπ, er] at this
        omega
      have hrl : C.lab ((π ^ (-(i : ℤ) - 1)) p) = C.lab p := by
        rw [← hlabπ _ hr, er, hil]
      refine ⟨hr, hrl, σ.injective ?_⟩
      rw [hstep hr (hrl ▸ h), er, ← hie, ← Equiv.Perm.mul_apply, ← zpow_one_add,
        show 1 + (-(i : ℤ) - 1) = -(i : ℤ) by ring]

/-- Making a marked class ordinary removes marked positions. -/
theorem markedPositions_ordinary_lt (hc : C.IsNewClass T c)
    (hT : (T ∩ C.markedClasses).Nonempty) :
    (C.ordinary n T c x sw w).markedPositions < C.markedPositions := by
  have h := filter_marked_ordinary (n := n) (x := x) (sw := sw) (w := w) hc fun _ => True
  simp only [and_true] at h
  rw [markedPositions, h]
  refine Finset.card_image_le.trans_lt (Finset.card_lt_card ?_)
  rw [Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ fun p _ hp => hp.1)]
  obtain ⟨a, ha⟩ := hT
  obtain ⟨ha, hb⟩ := Finset.mem_inter.1 ha
  obtain ⟨hb, hm⟩ := Finset.mem_filter.1 hb
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨p, Finset.mem_filter.2 ⟨hp, hm⟩, fun hh => (Finset.mem_filter.1 hh).2.2 ha⟩

end Config

end LMOV.Configuration
