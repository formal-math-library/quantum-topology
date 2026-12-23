/-
The class of the blown grid of an arc, built segment by segment.
-/
import Canon.Lemmas.Grid.Weight.Moves

/-!
# The class of a bundle of parallel arcs

An open bundle is the grid of an arc from one column `V` to one row `R` with every segment between
replaced by `n` parallel ones; the placement `k` has the `O`s of all strands except that the
strand `k` uses its `X`s and the two ends.  If parallel columns and parallel rows increase with
the strand, the grid of any arc is untied by rotations and slides and shortened by
destabilisations, so the placements have a class of level `1 - N - n` in the grid of size `N`.

## Main definitions

* `Grid.IsOpenBundle`, `Grid.HasIncreasingBlocks`.

## Main results

* `Grid.hasSumClass_openBundle`.

This file contains lemmas and auxiliary definitions for them only.
-/

open Finset

namespace Grid

variable {n N : ℕ}

/-- The placements of a bundle of arcs: the strand `k` has the columns `C k m` and the rows `H k m`
for `m < ℓ k`, with its `O` in `(C k m, H k m)`; its `X`s join `V` to `H k 0`, `C k m` to
`H k (m + 1)` and the last column to `R`. -/
structure IsOpenBundle (ℓ : Fin n → ℕ) (V R : Fin N) (C H : Fin n → ℕ → Fin N)
    (σ : Fin n → Equiv.Perm (Fin N)) : Prop where
  apply_V : ∀ k, σ k V = if 0 < ℓ k then H k 0 else R
  apply_C : ∀ k k' m, m < ℓ k' → σ k (C k' m) =
    if k = k' then (if m + 1 < ℓ k' then H k' (m + 1) else R) else H k' m
  C_ne : ∀ {k m}, m < ℓ k → C k m ≠ V
  C_inj : ∀ {k m k' m'}, m < ℓ k → m' < ℓ k' → C k m = C k' m' → k = k' ∧ m = m'
  H_ne : ∀ {k m}, m < ℓ k → H k m ≠ R
  H_inj : ∀ {k m k' m'}, m < ℓ k → m' < ℓ k' → H k m = H k' m' → k = k' ∧ m = m'
  cover_C : ∀ i, i = V ∨ ∃ k m, m < ℓ k ∧ C k m = i
  cover_H : ∀ i, i = R ∨ ∃ k m, m < ℓ k ∧ H k m = i

/-- The parallel lines of the segments before `M` are adjacent and increase with the strand. -/
def HasIncreasingBlocks (C : Fin n → ℕ → Fin N) (M : ℕ) : Prop :=
  ∀ m < M, ∀ k k' : Fin n, (C k m : ℕ) + k' = C k' m + k

/-- A symmetry of the rows and one of the columns carry a bundle to a bundle. -/
theorem IsOpenBundle.rename {ℓ : Fin n → ℕ} {V R : Fin N} {C H : Fin n → ℕ → Fin N}
    {σ : Fin n → Equiv.Perm (Fin N)} (h : IsOpenBundle ℓ V R C H σ) (α γ : Equiv.Perm (Fin N)) :
    IsOpenBundle ℓ (γ V) (α R) (fun k m => γ (C k m)) (fun k m => α (H k m))
      fun k => α * σ k * γ⁻¹ where
  apply_V k := by
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, h.apply_V,
      apply_ite α]
  apply_C k k' m hm := by
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
      h.apply_C k k' m hm, apply_ite α]
  C_ne hm e := h.C_ne hm (γ.injective e)
  C_inj hm hm' e := h.C_inj hm hm' (γ.injective e)
  H_ne hm e := h.H_ne hm (α.injective e)
  H_inj hm hm' e := h.H_inj hm hm' (α.injective e)
  cover_C i := by
    rcases h.cover_C (γ.symm i) with e | ⟨k, m, hm, e⟩
    · exact Or.inl (by rw [← e, Equiv.apply_symm_apply])
    · exact Or.inr ⟨k, m, hm, by rw [e, Equiv.apply_symm_apply]⟩
  cover_H i := by
    rcases h.cover_H (α.symm i) with e | ⟨k, m, hm, e⟩
    · exact Or.inl (by rw [← e, Equiv.apply_symm_apply])
    · exact Or.inr ⟨k, m, hm, by rw [e, Equiv.apply_symm_apply]⟩

/-- The value of a rotation back. -/
private theorem val_finCycle_symm (s i : Fin N) :
    (((finCycle s)⁻¹ : Equiv.Perm (Fin N)) i : ℕ) =
      if (s : ℕ) ≤ i then (i : ℕ) - s else i + N - s := by
  cases N with
  | zero => exact i.elim0
  | succ M =>
    rw [Equiv.Perm.inv_def, show (finCycle s).symm i = i - s from rfl, Fin.val_sub]
    have := s.isLt
    have := i.isLt
    split_ifs with hsi
    · rw [show M + 1 - (s : ℕ) + i = (i - s : ℕ) + (M + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega

/-- Rotating back twice the other way. -/
private theorem finCycle_inv (s : Fin N) :
    (finCycle s : Equiv.Perm (Fin N))⁻¹ = finCycle ⟨(N - s) % N, Nat.mod_lt _ s.pos⟩ := by
  ext i
  rw [val_finCycle_symm, finCycle_apply, Fin.val_add]
  have := s.isLt
  have := i.isLt
  show _ = ((i : ℕ) + (N - s) % N) % N
  rw [Nat.add_mod_mod]
  split_ifs with hsi
  · rw [show (i : ℕ) + (N - s) = (i - s : ℕ) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- A point outside a block of adjacent numbers lies on one side of it. -/
private theorem le_iff_le_of_block {f : Fin n → ℕ} (hf : ∀ k k', f k + k' = f k' + k) {s : ℕ}
    (hs : ∀ k, f k ≠ s) (k k' : Fin n) : s ≤ f k ↔ s ≤ f k' := by
  by_contra hne
  by_cases hk : s ≤ f k
  · have h1 : ¬ s ≤ f k' := fun e => hne (iff_of_true hk e)
    have h2 := hf k k'
    have := k.isLt
    refine hs ⟨k' + (s - f k'), by omega⟩ ?_
    have h3 := hf ⟨k' + (s - f k'), by omega⟩ k'
    simp only at h3
    omega
  · have h1 : s ≤ f k' := by_contra fun e => hne (iff_of_false hk e)
    have h2 := hf k k'
    have := k'.isLt
    refine hs ⟨k + (s - f k), by omega⟩ ?_
    have h3 := hf ⟨k + (s - f k), by omega⟩ k
    simp only at h3
    omega

/-- Rotating to the start of a block keeps increasing blocks. -/
private theorem HasIncreasingBlocks.rotate {C : Fin n → ℕ → Fin N} {M : ℕ}
    (h : HasIncreasingBlocks C M) (s : Fin N)
    (hs : ∀ m < M, ∀ k, C k m = s → (k : ℕ) = 0) :
    HasIncreasingBlocks (fun k m => ((finCycle s)⁻¹ : Equiv.Perm (Fin N)) (C k m)) M := by
  intro m hm k k'
  have h1 := h m hm k k'
  have hlt := (C k m).isLt
  have hlt' := (C k' m).isLt
  have := s.isLt
  beta_reduce
  rw [val_finCycle_symm, val_finCycle_symm]
  by_cases hb : ∃ j, C j m = s
  · obtain ⟨j, hj⟩ := hb
    have hj0 := hs m hm j hj
    have h2 := h m hm k j
    have h3 := h m hm k' j
    rw [hj] at h2 h3
    split_ifs <;> omega
  · push Not at hb
    have h2 := le_iff_le_of_block (f := fun j => (C j m : ℕ)) (h m hm) (s := s)
      (fun j e => hb j (Fin.ext e)) k k'
    split_ifs with h4 h5 h5 <;> omega

/-- The column before the last segment. -/
private def prevCol (L : ℕ) (V : Fin N) (C : Fin n → ℕ → Fin N) (k : Fin n) : Fin N :=
  if L = 0 then V else C k (L - 1)

/-- A bundle whose first `s` strands have lost their last segment, in normal position. -/
private structure IsStage (L s : ℕ) (V R : Fin N) (C H : Fin n → ℕ → Fin N)
    (σ : Fin n → Equiv.Perm (Fin N)) : Prop where
  bundle : IsOpenBundle (fun k : Fin n => if (k : ℕ) < s then L else L + 1) V R C H σ
  incC : HasIncreasingBlocks C L
  incH : HasIncreasingBlocks H L
  mono : ∀ k k' : Fin n, s ≤ (k : ℕ) → (k : ℕ) < k' → (C k L : ℕ) < C k' L
  above : ∀ k : Fin n, s ≤ (k : ℕ) → (H k L : ℕ) = R + (k - s) + 1
  prev_lt : ∀ k k' : Fin n, s ≤ (k' : ℕ) → (prevCol L V C k : ℕ) < C k' L

/-- **One strand loses its last segment.** -/
private theorem IsStage.peel {L s M : ℕ} {V R : Fin (M + 1)} {C H : Fin n → ℕ → Fin (M + 1)}
    {σ : Fin n → Equiv.Perm (Fin (M + 1))} (hst : IsStage L s V R C H σ) (hs : s < n) (hM : 2 ≤ M)
    (ih : ∀ (V' R' : Fin M) (C' H' : Fin n → ℕ → Fin M) (τ : Fin n → Equiv.Perm (Fin M)),
      IsStage L (s + 1) V' R' C' H' τ → HasSumClass τ (1 - (M : ℤ) - n)) :
    HasSumClass σ (1 - ((M + 1 : ℕ) : ℤ) - n) := by
  classical
  obtain ⟨hb, hincC, hincH, hmono, habove, hprev⟩ := hst
  set a : Fin n := ⟨s, hs⟩ with ha
  have hav : (a : ℕ) = s := rfl
  have hRv := habove a le_rfl
  rw [hav, Nat.sub_self, add_zero] at hRv
  have hRlt := (H a L).isLt
  have hyp := hprev a a le_rfl
  have hylt := (C a L).isLt
  set y := C a L
  set j : Fin M := ⟨R, by omega⟩ with hj
  set c : Fin M := ⟨prevCol L V C a, by omega⟩ with hc
  have hjs : j.succ = H a L := Fin.ext (by simp [hj, hRv])
  have hjc : j.castSucc = R := Fin.ext rfl
  have hcc : c.castSucc = prevCol L V C a := Fin.ext rfl
  have hℓa : (if (a : ℕ) < s then L else L + 1) = L + 1 := if_neg (by omega)
  -- the marks in the new column
  set v : Fin n → Fin (M + 1) := fun k => if k = a then j.castSucc else j.succ with hv
  have hσy : ∀ k, σ k y = v k := by
    intro k
    have h1 : σ k y = _ := hb.apply_C k a L (by rw [hℓa]; omega)
    rw [h1, hv]
    beta_reduce
    rw [hℓa, if_neg (lt_irrefl _), hjs, hjc]
  set τ : Fin n → Equiv.Perm (Fin M) := fun k => removePoint y (v k) (σ k)
  have hστ : σ = fun k => insertPoint y (v k) (τ k) :=
    funext fun k => (insertPoint_removePoint _ _ _ (hσy k)).symm
  have happ : ∀ k i, σ k (y.succAbove i) = (v k).succAbove (τ k i) := fun k i => by
    nth_rw 1 [hστ]
    exact insertPoint_apply_succAbove _ _ _ _
  have hcy : y.succAbove c = prevCol L V C a := by
    rw [← hcc, Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; exact hyp)]
  -- the end of the shorter strand
  have hprevval : σ a (prevCol L V C a) = H a L := by
    unfold prevCol
    by_cases hL : L = 0
    · rw [if_pos hL, hb.apply_V]
      rw [hℓa, if_pos (by omega), hL]
    · rw [if_neg hL, hb.apply_C a a (L - 1) (by rw [hℓa]; omega), if_pos rfl]
      rw [hℓa, if_pos (by omega), Nat.sub_add_cancel (by omega)]
  have hτa : τ a c = j := by
    refine (Fin.succAbove_right_injective (p := v a)) ?_
    rw [← happ, hcy, hprevval, hv]
    beta_reduce
    rw [if_pos rfl, Fin.succAbove_castSucc_self, hjs]
  -- no mark between in the two rows
  have hclean : ∀ k (i : Fin (M + 1)), (prevCol L V C a : ℕ) < i → (i : ℕ) < y →
      σ k i ≠ H a L ∧ σ k i ≠ R := by
    intro k i hi1 hi2
    rcases hb.cover_C i with rfl | ⟨k', m, hm, rfl⟩
    · have hL : L ≠ 0 := fun hL => by
        unfold prevCol at hi1
        rw [if_pos hL] at hi1
        omega
      have hk : 0 < (if (k : ℕ) < s then L else L + 1) := by split_ifs <;> omega
      rw [hb.apply_V, if_pos hk]
      exact ⟨fun e => hL (hb.H_inj hk (by rw [hℓa]; omega) e).2.symm, hb.H_ne hk⟩
    · have hmL : m < L := by
        rcases Nat.lt_or_ge m L with h | h
        · exact h
        · by_cases hks : (k' : ℕ) < s
          · rw [if_pos hks] at hm
            omega
          · rw [if_neg hks] at hm
            obtain rfl : m = L := by omega
            rcases Nat.lt_or_ge s k' with h' | h'
            · have := hmono a k' le_rfl h'
              omega
            · obtain rfl : k' = a := Fin.ext (by omega)
              omega
      have hne : ∀ z m', m' < (if (z : Fin n).val < s then L else L + 1) →
          (z ≠ a ∨ m' ≠ L) → H z m' ≠ H a L ∧ H z m' ≠ R := fun z m' hz hza =>
        ⟨fun e => by
          obtain ⟨e1, e2⟩ := hb.H_inj hz (by rw [hℓa]; omega) e
          exact hza.elim (fun h => h e1) fun h => h e2, hb.H_ne hz⟩
      rw [hb.apply_C k k' m hm]
      by_cases hk : k = k'
      · rw [if_pos hk]
        by_cases hm1 : m + 1 < (if (k' : ℕ) < s then L else L + 1)
        · rw [if_pos hm1]
          refine hne k' _ hm1 ?_
          by_contra h
          push Not at h
          obtain ⟨rfl, h2⟩ := h
          unfold prevCol at hi1
          rw [if_neg (by omega), show L - 1 = m by omega] at hi1
          omega
        · exfalso
          by_cases hks : (k' : ℕ) < s
          · rw [if_pos hks] at hm1
            have h1 := hincC m hmL k' a
            unfold prevCol at hi1
            rw [if_neg (by omega), show L - 1 = m by omega] at hi1
            omega
          · rw [if_neg hks] at hm1
            omega
      · rw [if_neg hk]
        exact hne k' m hm (Or.inr (by omega))
  have hbetween : ∀ k (i : Fin M), (c : ℕ) < i → (i : ℕ) < y → τ k i ≠ j := by
    intro k i hi1 hi2 e
    have h1 : y.succAbove i = i.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; exact hi2)
    have h2 := happ k i
    rw [e, h1, hv] at h2
    beta_reduce at h2
    have h3 := hclean k i.castSucc hi1 hi2
    by_cases hk : k = a
    · rw [if_pos hk, Fin.succAbove_castSucc_self, hjs] at h2
      exact h3.1 h2
    · rw [if_neg hk, Fin.succAbove_succ_self, hjc] at h2
      exact h3.2 h2
  -- the lines without the new ones
  set dy : Fin (M + 1) → Fin M := fun x =>
    ⟨if (x : ℕ) < y then x else x - 1, by split_ifs <;> omega⟩ with hdy
  set dh : Fin (M + 1) → Fin M := fun x =>
    ⟨if (x : ℕ) < H a L then x else x - 1, by split_ifs <;> omega⟩ with hdh
  have hdyval : ∀ x, (dy x : ℕ) = if (x : ℕ) < y then (x : ℕ) else x - 1 := fun _ => rfl
  have hdhval : ∀ x, (dh x : ℕ) = if (x : ℕ) < H a L then (x : ℕ) else x - 1 := fun _ => rfl
  have hdy' : ∀ x, x ≠ y → y.succAbove (dy x) = x := fun x hx => by
    have := Fin.val_ne_iff.2 hx
    ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hdyval]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, hdyval] at * <;>
      split_ifs at * <;> omega
  have hτ : ∀ k x z, x ≠ y → σ k x = z → z ≠ H a L → (k = a → z ≠ R) →
      τ k (dy x) = dh z := by
    intro k x z hx hxz hz hzR
    refine (Fin.succAbove_right_injective (p := v k)) ?_
    rw [← happ, hdy' x hx, hxz, hv]
    beta_reduce
    have := Fin.val_ne_iff.2 hz
    ext
    by_cases hk : k = a
    · have := Fin.val_ne_iff.2 (hzR hk)
      rw [if_pos hk]
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hdhval, hj]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, hdhval] at * <;>
        split_ifs at * <;> omega
    · rw [if_neg hk]
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hdhval, hj]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, hdhval] at * <;>
        split_ifs at * <;> omega
  have hdyp : dy (prevCol L V C a) = c := Fin.ext (by rw [hdyval, if_pos hyp])
  have hdhR : dh R = j := Fin.ext (by rw [hdhval, if_pos (by omega)])
  have hℓ : ∀ k : Fin n, (if (k : ℕ) < s + 1 then L else L + 1) =
      if k = a then L else (if (k : ℕ) < s then L else L + 1) := fun k => by
    by_cases hk : k = a
    · subst hk; simp [hav]
    · have : (k : ℕ) ≠ s := fun e => hk (Fin.ext e)
      rw [if_neg hk]
      split_ifs <;> omega
  have hle : ∀ k : Fin n, (if (k : ℕ) < s + 1 then L else L + 1) ≤
      (if (k : ℕ) < s then L else L + 1) := fun k => by split_ifs <;> omega
  have hCy : ∀ {k m}, m < (if (k : Fin n).val < s + 1 then L else L + 1) → C k m ≠ y :=
    fun {k m} hm e => by
      obtain ⟨rfl, rfl⟩ := hb.C_inj (hm.trans_le (hle k)) (by rw [hℓa]; omega) e
      simp [hav] at hm
  have hHh : ∀ {k m}, m < (if (k : Fin n).val < s + 1 then L else L + 1) → H k m ≠ H a L :=
    fun {k m} hm e => by
      obtain ⟨rfl, rfl⟩ := hb.H_inj (hm.trans_le (hle k)) (by rw [hℓa]; omega) e
      simp [hav] at hm
  have hVy : V ≠ y := (hb.C_ne (by rw [hℓa]; omega)).symm
  have hRh : R ≠ H a L := (hb.H_ne (by rw [hℓa]; omega)).symm
  have dy_inj : ∀ x x', x ≠ y → x' ≠ y → dy x = dy x' → x = x' := fun x x' hx hx' e => by
    rw [← hdy' x hx, e, hdy' x' hx']
  have dh_inj : ∀ x x', x ≠ H a L → x' ≠ H a L → dh x = dh x' → x = x' := fun x x' hx hx' e => by
    have h1 := congrArg Fin.val e
    rw [hdhval, hdhval] at h1
    have := Fin.val_ne_iff.2 hx
    have := Fin.val_ne_iff.2 hx'
    exact Fin.ext (by split_ifs at h1 <;> omega)
  have hstage : IsStage L (s + 1) (dy V) (dh R) (fun k m => dy (C k m)) (fun k m => dh (H k m))
      τ := by
    refine ⟨⟨fun k => ?_, fun k k' m hm => ?_, fun hm e => hb.C_ne (hm.trans_le (hle _))
      (dy_inj _ _ (hCy hm) hVy e), fun hm hm' e => hb.C_inj (hm.trans_le (hle _))
      (hm'.trans_le (hle _)) (dy_inj _ _ (hCy hm) (hCy hm') e), fun hm e =>
      hb.H_ne (hm.trans_le (hle _)) (dh_inj _ _ (hHh hm) hRh e), fun hm hm' e =>
      hb.H_inj (hm.trans_le (hle _)) (hm'.trans_le (hle _)) (dh_inj _ _ (hHh hm) (hHh hm') e),
      fun i => ?_, fun i => ?_⟩, fun m hm k k' => ?_, fun m hm k k' => ?_, fun k k' hk hkk => ?_,
      fun k hk => ?_, fun k k' hk => ?_⟩
    · by_cases hk : k = a ∧ L = 0
      · obtain ⟨rfl, hL⟩ := hk
        have hpV : prevCol L V C a = V := by unfold prevCol; rw [if_pos hL]
        rw [hℓ, if_pos rfl, if_neg (by omega), ← hpV, hdyp, hτa, hdhR]
      · have hval := hb.apply_V k
        beta_reduce at hval
        have hiff : 0 < (if (k : ℕ) < s + 1 then L else L + 1) ↔
            0 < (if (k : ℕ) < s then L else L + 1) := by
          rw [hℓ]
          by_cases hka : k = a
          · rw [if_pos hka, hka, hℓa]
            exact iff_of_true (Nat.pos_of_ne_zero fun e => hk ⟨hka, e⟩) (by omega)
          · rw [if_neg hka]
        by_cases h0 : 0 < (if (k : ℕ) < s + 1 then L else L + 1)
        · rw [if_pos h0]
          rw [if_pos (hiff.1 h0)] at hval
          exact hτ k V _ hVy hval (hHh h0) fun _ => hb.H_ne (hiff.1 h0)
        · rw [if_neg h0]
          rw [if_neg (fun e => h0 (hiff.2 e))] at hval
          refine hτ k V _ hVy hval hRh fun hka => ?_
          rw [hℓ, if_pos hka] at h0
          exact absurd ⟨hka, by omega⟩ hk
    · beta_reduce at hm ⊢
      have hval := hb.apply_C k k' m (hm.trans_le (hle _))
      beta_reduce at hval
      by_cases hk : k = k'
      · subst hk
        rw [if_pos rfl] at hval ⊢
        by_cases hm1 : m + 1 < (if (k : ℕ) < s + 1 then L else L + 1)
        · rw [if_pos hm1]
          rw [if_pos (hm1.trans_le (hle k))] at hval
          exact hτ k _ _ (hCy hm) hval (hHh hm1) fun _ => hb.H_ne (hm1.trans_le (hle k))
        · rw [if_neg hm1]
          by_cases hka : k = a
          · subst hka
            rw [hℓ, if_pos rfl] at hm hm1
            have hpC : prevCol L V C a = C a m := by
              unfold prevCol
              rw [if_neg (by omega), show L - 1 = m by omega]
            rw [← hpC, hdyp, hτa, hdhR]
          · rw [hℓ, if_neg hka] at hm1
            rw [if_neg hm1] at hval
            exact hτ k _ _ (hCy hm) hval hRh fun e => absurd e hka
      · rw [if_neg hk] at hval ⊢
        exact hτ k _ _ (hCy hm) hval (hHh hm) fun _ => hb.H_ne (hm.trans_le (hle k'))
    · rcases hb.cover_C (y.succAbove i) with e | ⟨k, m, hm, e⟩
      · left
        refine Fin.succAbove_right_injective (p := y) ?_
        rw [hdy' _ hVy, e]
      · right
        refine ⟨k, m, ?_, Fin.succAbove_right_injective (p := y) ?_⟩
        · rw [hℓ]
          by_cases hka : k = a
          · rw [if_pos hka]
            rw [hka, hℓa] at hm
            refine lt_of_le_of_ne (by omega) fun hmL => Fin.succAbove_ne y i ?_
            rw [← e, hka, hmL]
          · rwa [if_neg hka]
        · rw [hdy' _ (by rw [e]; exact Fin.succAbove_ne _ _), e]
    · have hval : ∀ x, x ≠ H a L → (H a L).succAbove (dh x) = x := fun x hx => by
        have := Fin.val_ne_iff.2 hx
        ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hdhval]
        split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, hdhval] at * <;>
          split_ifs at * <;> omega
      rcases hb.cover_H ((H a L).succAbove i) with e | ⟨k, m, hm, e⟩
      · left
        refine Fin.succAbove_right_injective (p := H a L) ?_
        rw [hval _ hRh, e]
      · right
        refine ⟨k, m, ?_, Fin.succAbove_right_injective (p := H a L) ?_⟩
        · rw [hℓ]
          by_cases hka : k = a
          · rw [if_pos hka]
            rw [hka, hℓa] at hm
            refine lt_of_le_of_ne (by omega) fun hmL => Fin.succAbove_ne (H a L) i ?_
            rw [← e, hka, hmL]
          · rwa [if_neg hka]
        · rw [hval _ (by rw [e]; exact Fin.succAbove_ne _ _), e]
    · have h1 := hincC m hm k k'
      have h2 := fun z : Fin n => (hb.C_inj (k := z) (m := m) (k' := a) (m' := L)
        (by split_ifs <;> omega) (by rw [hℓa]; omega))
      have h3 := le_iff_le_of_block (f := fun z => (C z m : ℕ)) (hincC m hm) (s := y)
        (fun z e => by have := (h2 z (Fin.ext e)).2; omega) k k'
      have h4 := Fin.val_ne_iff.2 (fun e => by have := (h2 k e).2; omega : C k m ≠ y)
      have h5 := Fin.val_ne_iff.2 (fun e => by have := (h2 k' e).2; omega : C k' m ≠ y)
      rw [hdyval, hdyval]
      split_ifs <;> omega
    · have h1 := hincH m hm k k'
      have h2 := fun z : Fin n => (hb.H_inj (k := z) (m := m) (k' := a) (m' := L)
        (by split_ifs <;> omega) (by rw [hℓa]; omega))
      have h3 := le_iff_le_of_block (f := fun z => (H z m : ℕ)) (hincH m hm) (s := H a L)
        (fun z e => by have := (h2 _ (Fin.ext e)).2; omega) k k'
      have h4 := Fin.val_ne_iff.2 (fun e => by have := (h2 k e).2; omega : H k m ≠ H a L)
      have h5 := Fin.val_ne_iff.2 (fun e => by have := (h2 k' e).2; omega : H k' m ≠ H a L)
      rw [hdhval, hdhval]
      split_ifs <;> omega
    · have h1 := hmono k k' (by omega) hkk
      have h2 := hmono a k le_rfl (by omega)
      rw [hdyval, hdyval]
      split_ifs <;> omega
    · have h1 := habove k (by omega)
      rw [hdhval, hdhval]
      split_ifs <;> omega
    · have h1 := hprev k k' (by omega)
      have h2 := hmono a k' le_rfl (by omega)
      have h3 := hprev k a le_rfl
      have hpd : prevCol L (dy V) (fun z m => dy (C z m)) k = dy (prevCol L V C k) := by
        unfold prevCol
        rw [apply_ite dy]
      rw [hpd, hdyval, hdyval]
      split_ifs <;> omega
  have hfin := (ih _ _ _ _ τ hstage).extend hM a hτa (y := y) hyp hbetween
  rw [hστ, show 1 - ((M + 1 : ℕ) : ℤ) - n = 1 - (M : ℤ) - n - 1 by push_cast; ring]
  exact hfin

/-- **A bundle of two lines.** -/
private theorem IsStage.two {L s M : ℕ} {V R : Fin (M + 1)} {C H : Fin n → ℕ → Fin (M + 1)}
    {σ : Fin n → Equiv.Perm (Fin (M + 1))} (hst : IsStage L s V R C H σ) (hs : s < n)
    (hM : M ≤ 1) : HasSumClass σ (1 - ((M + 1 : ℕ) : ℤ) - n) := by
  obtain ⟨hb, -, -, -, habove, hprev⟩ := hst
  set a : Fin n := ⟨s, hs⟩
  have hℓ : L < (if (a : ℕ) < s then L else L + 1) := by rw [if_neg (lt_irrefl s)]; omega
  have hp := hprev a a le_rfl
  have hy := (C a L).isLt
  obtain rfl : M = 1 := by omega
  have hL : L = 0 := by
    by_contra hL
    have h1 := hb.C_ne hℓ
    have h2 : C a (L - 1) ≠ V := hb.C_ne (by omega)
    unfold prevCol at hp
    rw [if_neg hL] at hp
    rw [ne_eq, Fin.ext_iff] at h1 h2
    have := V.isLt
    omega
  subst hL
  have hV : (V : ℕ) = 0 := by
    have : (prevCol 0 V C a : ℕ) = V := by rw [prevCol, if_pos rfl]
    omega
  have hRa : (H a 0 : ℕ) = R + ((a : ℕ) - s) + 1 := habove a le_rfl
  have hR : (R : ℕ) = 0 := by have := (H a 0).isLt; omega
  have hone : ∀ k, k ≠ a → σ k = 1 := by
    intro k hk
    have hv := hb.apply_V k
    beta_reduce at hv
    have hks : ¬ (0 < (if (k : ℕ) < s then 0 else 0 + 1)) := fun h => by
      by_cases hks : (k : ℕ) < s
      · rw [if_pos hks] at h
        omega
      · have h1 := hb.C_ne (k := k) (m := 0) h
        have h2 := hb.C_ne (k := a) (m := 0) hℓ
        have h3 : C k 0 ≠ C a 0 := fun e =>
          hk (hb.C_inj (k := k) (m := 0) (k' := a) (m' := 0) h hℓ e).1
        rw [ne_eq, Fin.ext_iff] at h1 h2 h3
        have := (C k 0).isLt
        omega
    rw [if_neg hks, show V = 0 from Fin.ext hV, show R = 0 from Fin.ext hR] at hv
    generalize σ k = e at hv ⊢
    revert e
    decide
  have hzero : rectSum 2 = 0 := by
    refine Finsupp.lhom_ext fun x b => ?_
    rw [← mul_one b, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    rw [LinearMap.zero_apply]
    suffices h : rectSum 2 (Finsupp.single x 1) = 0 by rw [h, smul_zero]
    have hsum := EmptyRectB.sum_filter_src x (fun _ => True)
      (fun r => Finsupp.single r.tgt (1 : ZMod 2)) (fun _ _ => True)
      (fun i j => Finsupp.single (x * Equiv.swap i j) (1 : ZMod 2)) (fun _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ => rfl)
    simp only [and_true] at hsum
    have hempty : ∀ (x : Equiv.Perm (Fin 2)) (i j : Fin 2), i ≠ j →
        ∀ q, InOpenArc i j q → ¬ InOpenArc (x i) (x j) (x q) := by decide
    rw [rectSum_single, hsum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [eq_true (hempty x 0 1 (by decide)), eq_true (hempty x 1 0 (by decide))]
    simp [Equiv.swap_comm (1 : Fin 2) 0, ZModModule.add_self]
  refine ⟨Finsupp.single (Equiv.swap 0 1) 1, by rw [hzero, LinearMap.zero_apply],
    fun ⟨w, hw⟩ => ?_, fun y hy => ?_⟩
  · rw [hzero, LinearMap.zero_apply] at hw
    simpa using DFunLike.congr_fun hw (Equiv.swap 0 1)
  · obtain rfl : y = Equiv.swap 0 1 := by
      by_contra h
      exact hy (Finsupp.single_eq_of_ne h)
    have hbound : ∀ e : Equiv.Perm (Fin 2),
        -2 ≤ maslovSum e (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) := by decide
    have hswap : maslovSum (1 : Equiv.Perm (Fin 2)) (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = -1 := by
      decide
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ a), Finset.sum_congr rfl fun k hk => by
      rw [hone k (Finset.mem_erase.1 hk).1, hswap], Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have := hbound (σ a)
    rw [nsmul_eq_mul, Nat.cast_sub (show 1 ≤ n by omega)]
    push_cast at this ⊢
    linarith

/-- **The class of an open bundle.** -/
theorem hasSumClass_openBundle (hn : 1 ≤ n) {L : ℕ} {V R : Fin N} {C H : Fin n → ℕ → Fin N}
    {σ : Fin n → Equiv.Perm (Fin N)} (hb : IsOpenBundle (fun _ => L) V R C H σ)
    (hC : HasIncreasingBlocks C L) (hH : HasIncreasingBlocks H L) :
    HasSumClass σ (1 - (N : ℤ) - n) := by
  classical
  induction L generalizing N with
  | zero =>
    have hV : ∀ i, i = V := fun i =>
      (hb.cover_C i).resolve_right fun ⟨k, m, hm, _⟩ => Nat.not_lt_zero m hm
    obtain rfl : N = 1 := by
      by_contra hne
      have hlt := V.isLt
      have h0 := congrArg Fin.val (hV ⟨0, by omega⟩)
      have h1 := congrArg Fin.val (hV ⟨1, by omega⟩)
      simp only at h0 h1
      omega
    refine ⟨Finsupp.single 1 1, ?_, ?_, fun y _ => ?_⟩
    · rw [rectSum_single]
      exact Finset.sum_eq_zero fun r _ => absurd (Subsingleton.elim _ _) r.rect.left_ne_right
    · rintro ⟨w, hw⟩
      have h0 : rectSum 1 = 0 := by
        refine Finsupp.lhom_ext fun x a => ?_
        rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, rectSum_single]
        rw [Finset.sum_eq_zero fun r _ => absurd (Subsingleton.elim _ _) r.rect.left_ne_right,
          smul_zero, LinearMap.zero_apply]
      rw [h0, LinearMap.zero_apply] at hw
      simpa using DFunLike.congr_fun hw 1
    · have hy : ∀ k, maslovSum (σ k) y = -1 := fun k => by
        simp [maslovSum]
      simp [hy]
  | succ L ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := V.isLt; omega⟩
    have hM : n ≤ M := by
      have h := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin n)))
        (t := (univ : Finset (Fin (M + 1))).erase V) (fun k => C k L)
        (fun k _ =>
          Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hb.C_ne (Nat.lt_succ_self L), mem_univ _⟩))
        fun k _ k' _ e => (hb.C_inj (Nat.lt_succ_self L) (Nat.lt_succ_self L) e).1
      simpa using h
    have hM2 : 2 ≤ M + 1 := by omega
    -- stages
    have hstage : ∀ (d s : ℕ), n = s + d → ∀ (K : ℕ) (V R : Fin K)
        (C H : Fin n → ℕ → Fin K) (σ : Fin n → Equiv.Perm (Fin K)),
        IsStage L s V R C H σ → HasSumClass σ (1 - (K : ℤ) - n) := by
      intro d
      induction d with
      | zero =>
        intro s hs K V R C H σ hst
        have hfun : (fun k : Fin n => if (k : ℕ) < s then L else L + 1) = fun _ => L :=
          funext fun k => if_pos (by have := k.isLt; omega)
        exact ih (hfun ▸ hst.bundle) hst.incC hst.incH
      | succ d ihd =>
        intro s hs K V R C H σ hst
        obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by have := V.isLt; omega⟩
        have hsn : s < n := by omega
        by_cases hK : 2 ≤ K
        · exact hst.peel hsn hK fun V' R' C' H' τ h => ihd (s + 1) (by omega) K V' R' C' H' τ h
        exact hst.two hsn (by omega)
    -- the columns: the block before the last one starts at zero
    set k₀ : Fin n := ⟨0, hn⟩ with hk₀
    set k₁ : Fin n := ⟨n - 1, by omega⟩ with hk₁
    have hL1 : ∀ k : Fin n, L < L + 1 := fun _ => Nat.lt_succ_self L
    set a := prevCol L V C k₀ with hadef
    set γ : Equiv.Perm (Fin (M + 1)) := (finCycle a)⁻¹ with hγ
    set e₁ : Fin (M + 1) := finRotate (M + 1) (H k₁ L) with he₁
    set α₁ : Equiv.Perm (Fin (M + 1)) := (finCycle e₁)⁻¹ with hα₁
    have hC₁ : HasIncreasingBlocks (fun k m => γ (C k m)) (L + 1) := hC.rotate a fun m hm k e => by
      by_cases hL : L = 0
      · rw [hadef, prevCol, if_pos hL] at e
        exact absurd e (hb.C_ne hm)
      · rw [hadef, prevCol, if_neg hL] at e
        rw [(hb.C_inj hm (by omega) e).1]
    have hk1v : (k₁ : ℕ) = n - 1 := rfl
    have hk0v : (k₀ : ℕ) = 0 := rfl
    have he₁v := coe_finRotate_eq (H k₁ L)
    rw [← he₁] at he₁v
    have hH₁ : HasIncreasingBlocks (fun k m => α₁ (H k m)) (L + 1) :=
      hH.rotate e₁ fun m hm k e => by
        by_contra hk
        have h1 := hH m hm k ⟨(k : ℕ) - 1, by omega⟩
        have h2 := hH m hm k k₀
        simp only at h1
        rw [e] at h1 h2
        split_ifs at he₁v with hlast
        · omega
        · have h3 : H ⟨(k : ℕ) - 1, by omega⟩ m = H k₁ L := Fin.ext (by omega)
          have h4 := congrArg Fin.val (hb.H_inj hm (hL1 k₁) h3).1
          simp only at h4
          omega
    have hb₁ := hb.rename α₁ γ
    have hHtop : ∀ k, (α₁ (H k L) : ℕ) + n = M + 1 + k := fun k => by
      have h1 : (α₁ (H k L) : ℕ) + k₁ = α₁ (H k₁ L) + k := hH₁ L (hL1 k) k k₁
      have h0 : (α₁ (H k₁ L) : ℕ) = M := by
        rw [hα₁, val_finCycle_symm]
        have := (H k₁ L).isLt
        split_ifs at he₁v ⊢ <;> omega
      omega
    have hRn : (α₁ R : ℕ) + n ≤ M := by
      by_contra hlt
      have := (α₁ R).isLt
      refine hb.H_ne (k := ⟨(α₁ R : ℕ) + n - (M + 1), by omega⟩) (hL1 k₁)
        (α₁.injective (Fin.ext ?_))
      have := hHtop ⟨(α₁ R : ℕ) + n - (M + 1), by omega⟩
      simp only at this
      omega
    have hCL : ∀ k, (γ (C k L) : ℕ) + k₀ = γ (C k₀ L) + k := fun k => hC₁ L (hL1 k) k k₀
    -- the row of the end moves up to the last block
    set p : Fin (M + 1) := ⟨M - n, by omega⟩ with hp
    set π : Equiv.Perm (Fin (M + 1)) := insertPoint (α₁ R) p 1 with hπ
    have hπval : ∀ i, (π i : ℕ) = if (i : ℕ) = α₁ R then M - n else
        if (i : ℕ) < α₁ R then (i : ℕ) else if (i : ℕ) ≤ M - n then (i : ℕ) - 1 else i := by
      intro i
      induction i using Fin.succAboveCases (α₁ R) with
      | x => rw [hπ, insertPoint_apply_self, if_pos rfl]
      | p i =>
        rw [hπ, insertPoint_apply_succAbove, Equiv.Perm.one_apply]
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hp]
        split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
    set α := π * α₁ with hα
    have hstage0 : IsStage L 0 (γ V) (α R) (fun k m => γ (C k m)) (fun k m => α (H k m))
        fun k => α * σ k * γ⁻¹ := by
      refine ⟨by simpa using hb.rename α γ, fun m hm => hC₁ m (by omega), fun m hm k k' => ?_,
        fun k k' _ hkk => ?_, fun k _ => ?_, fun k k' _ => ?_⟩
      · have h1 : (α₁ (H k m) : ℕ) + k' = α₁ (H k' m) + k := hH₁ m (by omega) k k'
        have hne : ∀ z : Fin n, (α₁ (H z m) : ℕ) ≠ α₁ R := fun z e =>
          hb.H_ne (k := z) (m := m) (by omega) (α₁.injective (Fin.ext e))
        have hle : ∀ z : Fin n, (α₁ (H z m) : ℕ) + n ≤ M := fun z => by
          by_contra hlt
          have := (α₁ (H z m)).isLt
          have h2 := hHtop ⟨(α₁ (H z m) : ℕ) + n - (M + 1), by omega⟩
          simp only at h2
          have e : α₁ (H z m) = α₁ (H ⟨(α₁ (H z m) : ℕ) + n - (M + 1), by omega⟩ L) :=
            Fin.ext (by omega)
          have := (hb.H_inj (k := z) (m := m) (by omega) (hL1 k₁) (α₁.injective e)).2
          omega
        have h3 := le_iff_le_of_block (f := fun z => (α₁ (H z m) : ℕ)) (hH₁ m (by omega))
          (s := (α₁ R : ℕ)) (fun z => hne _) k k'
        have := hle k
        have := hle k'
        have := hne k
        have := hne k'
        simp only [hα, Equiv.Perm.mul_apply, hπval]
        split_ifs <;> omega
      · have := hCL k
        have := hCL k'
        omega
      · have h1 := hHtop k
        simp only [hα, Equiv.Perm.mul_apply, hπval]
        simp only [if_true]
        split_ifs <;> omega
      · have hzero : (γ a : ℕ) = 0 := by
          rw [hγ, val_finCycle_symm, if_pos le_rfl, Nat.sub_self]
        have hne : ∀ z, (γ (C k' L) : ℕ) ≠ γ (prevCol L V C z) := fun z e => by
          have e' := γ.injective (Fin.ext e)
          unfold prevCol at e'
          by_cases hL : L = 0
          · rw [if_pos hL] at e'
            exact hb.C_ne (hL1 k') e'
          · rw [if_neg hL] at e'
            have := (hb.C_inj (hL1 k') (by omega) e').2
            omega
        by_cases hL : L = 0
        · have hpv : ∀ z : Fin n, prevCol L V C z = V := fun z => by rw [prevCol, if_pos hL]
          have hne' := hne k₀
          rw [hadef] at hzero
          rw [hpv] at hne' hzero
          show (prevCol L (γ V) _ k : ℕ) < _
          rw [prevCol, if_pos hL]
          omega
        · have hpv : ∀ z : Fin n, prevCol L V C z = C z (L - 1) := fun z => by
            rw [prevCol, if_neg hL]
          rw [hadef, hpv] at hzero
          have hge : n ≤ (γ (C k' L) : ℕ) := by
            by_contra hlt
            have h1 : (γ (C ⟨γ (C k' L), by omega⟩ (L - 1)) : ℕ) + k₀ =
                γ (C k₀ (L - 1)) + (γ (C k' L) : ℕ) := hC₁ (L - 1) (by omega) _ k₀
            have h2 := hne ⟨γ (C k' L), by omega⟩
            rw [hpv] at h2
            omega
          have h1 : (γ (C k (L - 1)) : ℕ) + k₀ = γ (C k₀ (L - 1)) + k :=
            hC₁ (L - 1) (by omega) k k₀
          have := k.isLt
          show (prevCol L (γ V) _ k : ℕ) < _
          rw [prevCol, if_neg hL]
          omega
    have h0 : HasSumClass (fun k => α * σ k * γ⁻¹) (1 - ((M + 1 : ℕ) : ℤ) - n) :=
      hstage n 0 (by omega) _ _ _ _ _ _ hstage0
    -- back along the move of the row
    set ρ : Fin n → Equiv.Perm (Fin (M + 1)) := fun k => α₁ * σ k * γ⁻¹ with hρ
    set w : Fin n → Fin (M + 1) := fun k => γ (C k L) with hw
    have hρR : ∀ k, (ρ k)⁻¹ (α₁ R) = w k := fun k => by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      have := hb₁.apply_C k k L (hL1 k)
      simp only [lt_irrefl, if_true, if_false] at this
      exact this.symm
    set τ : Fin n → Equiv.Perm (Fin M) := fun k => removePoint (α₁ R) (w k) (ρ k)⁻¹
    have hρτ : ∀ k, (ρ k)⁻¹ = insertPoint (α₁ R) (w k) (τ k) := fun k =>
      (insertPoint_removePoint _ _ _ (hρR k)).symm
    have h1 : HasSumClass (fun k => insertPoint p (w k) (τ k)) (1 - ((M + 1 : ℕ) : ℤ) - n) := by
      convert h0.inv hM2 using 1
      funext k
      have e : (α * σ k * γ⁻¹)⁻¹ = insertPoint (α₁ R) (w k) (τ k) * π⁻¹ := by
        rw [← hρτ, hρ, hα]
        group
      rw [e, eq_mul_inv_iff_mul_eq]
      refine Equiv.ext fun i => ?_
      induction i using Fin.succAboveCases (α₁ R) with
      | x => rw [Equiv.Perm.mul_apply, hπ, insertPoint_apply_self, insertPoint_apply_self,
          insertPoint_apply_self]
      | p i => rw [Equiv.Perm.mul_apply, hπ, insertPoint_apply_succAbove, Equiv.Perm.one_apply,
          insertPoint_apply_succAbove, insertPoint_apply_succAbove]
    have hblock : ∀ k, (γ (C k₀ L) : ℕ) ≤ γ (C k L) ∧ (γ (C k L) : ℕ) < γ (C k₀ L) + n :=
      fun k => by
        have := hCL k
        have := k.isLt
        omega
    have hcl : (γ (C k₁ L) : ℕ) = γ (C k₀ L) + (n - 1) := by
      have := hCL k₁
      omega
    have hfr := coe_finRotate_eq (γ (C k₁ L))
    have hCV : γ (C k₀ L) ≠ γ V := fun e => hb.C_ne (hL1 k₀) (γ.injective e)
    have h2 := (HasSumClass.slide (b := 1 - ((M + 1 : ℕ) : ℤ) - n) (τ := τ) (v := w)
      (x := α₁ R) (y := p) (ra := finRotate (M + 1) (γ (C k₁ L))) (rb := γ (C k₀ L))
      (fun e => by
        have hv := congrArg Fin.val e
        have := Fin.val_ne_iff.2 hCV
        have := (γ (C k₁ L)).isLt
        rw [hfr] at hv
        split_ifs at hv with hlast <;> omega)
      (fun k => by
        have := hblock k
        have hwk : (w k : ℕ) = γ (C k L) := rfl
        unfold InArc
        simp only [Fin.lt_def, Fin.le_def]
        split_ifs at hfr <;> omega)
      (by rw [Fin.le_def]; show _ ≤ M - n; omega)
      fun k i hiR hi => by
        have hcol : (w k).succAbove (τ k i) = (ρ k)⁻¹ i.succ := by
          rw [hρτ, ← Fin.succAbove_of_le_castSucc (α₁ R) i (by rw [Fin.le_def]; exact hiR),
            insertPoint_apply_succAbove]
        have hrow : ∃ k' m, m < L ∧ α₁ (H k' m) = i.succ := by
          rcases hb₁.cover_H i.succ with e | ⟨k', m, hm, e⟩
          · rw [← e, Fin.val_succ] at hiR
            omega
          · refine ⟨k', m, lt_of_le_of_ne (by omega) fun hmL => ?_, e⟩
            have := hHtop k'
            have e' : (α₁ (H k' m) : ℕ) = i + 1 := by rw [← Fin.val_succ]; exact congrArg Fin.val e
            rw [hmL] at e'
            simp only [hp] at hi
            omega
        obtain ⟨k', m, hm, e⟩ := hrow
        have hout : ∀ z : Fin n, ∀ m' < L, γ (C z m') = (ρ k)⁻¹ i.succ ∨
            γ V = (ρ k)⁻¹ i.succ → ∀ q : Fin n, γ (C q L) ≠ (ρ k)⁻¹ i.succ := by
          intro z m' hm' h q e'
          rcases h with h | h
          · have := (hb₁.C_inj (k := q) (m := L) (k' := z) (m' := m') (hL1 q)
              (by omega) (e'.trans h.symm)).2
            omega
          · exact hb₁.C_ne (k := q) (m := L) (hL1 q) (e'.trans h.symm)
        have hq : ∀ q : Fin n, γ (C q L) ≠ (ρ k)⁻¹ i.succ := by
          by_cases hk : k = k'
          · subst hk
            rcases Nat.eq_zero_or_pos m with hm0 | hm0
            · refine hout k m hm (Or.inr ?_)
              rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, ← e, hm0]
              exact (hb₁.apply_V k).trans (if_pos (Nat.succ_pos L))
            · refine hout k (m - 1) (by omega) (Or.inl ?_)
              rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, ← e]
              refine (hb₁.apply_C k k (m - 1) (by omega)).trans ?_
              rw [if_pos rfl, if_pos (by omega), Nat.sub_add_cancel hm0]
          · refine hout k' m hm (Or.inl ?_)
            rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, ← e]
            exact (hb₁.apply_C k k' m (by omega)).trans (if_neg hk)
        rw [hcol]
        set z := (ρ k)⁻¹ i.succ
        have hz : ¬((γ (C k₀ L) : ℕ) ≤ z ∧ (z : ℕ) < γ (C k₀ L) + n) := fun hz => by
          refine hq ⟨(z : ℕ) - γ (C k₀ L), by omega⟩ (Fin.ext ?_)
          have := hCL ⟨(z : ℕ) - γ (C k₀ L), by omega⟩
          simp only at this
          omega
        have := z.isLt
        unfold InArc
        simp only [Fin.lt_def, Fin.le_def]
        split_ifs at hfr <;> omega).2 h1
    have h3 : HasSumClass ρ (1 - ((M + 1 : ℕ) : ℤ) - n) := by
      convert h2.inv hM2 using 1
      funext k
      rw [← hρτ, inv_inv]
    -- back along the rotations
    set a' : Fin (M + 1) := ⟨(M + 1 - a) % (M + 1), Nat.mod_lt _ a.pos⟩ with ha'
    set b' : Fin (M + 1) := ⟨(M + 1 - e₁) % (M + 1), Nat.mod_lt _ e₁.pos⟩ with hb'
    have hγ' : γ = finCycle a' := finCycle_inv a
    have hα' : α₁ = finCycle b' := finCycle_inv e₁
    have h4 := (h3.mul_finCycle hM2 a').finCycle_mul hM2 b'
    convert h4 using 1
    funext k
    rw [← hγ', ← hα', hρ]
    group

end Grid
