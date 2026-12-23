/-
The differences of cumulants at a crossing at the first letter.
-/
import Canon.Lemmas.LMOV.Configuration.Flip.Expansion
import Canon.Lemmas.LMOV.Cumulant.Difference

/-!
# Cumulants at a crossing at the first letter

The differences of the cumulants of the two signs of the first letter: `z` times the smoothing for
two single strands, and with a marked bundle the smoothing with the factor of the local identity
and an error term.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.khat_first_ordinary`, `khat_first_arc`, `khat_first_mixed`,
  `khat_first_self`.
-/

noncomputable section

namespace LMOV.Configuration.Config

open Congruence Cable

variable {C C' : Config} {i : ℕ} {v : List (ℕ × Bool)} {R : Type*} [CommRing R] {P : Setting R}
  {N : ℕ} {A : Finset ℕ} {a b : ℕ}

/-- A sublink of classes other than two misses both. -/
theorem notMem_of_subset_erase {T : Finset ℕ} (hT : T ⊆ (A.erase a).erase b) : a ∉ T ∧ b ∉ T :=
  ⟨fun h => by simpa using hT h, fun h => by simpa using hT h⟩

/-- The positions of the classes `a` and `b` have these as their only classes. -/
theorem lab_eq_or_of_mem_pair {p : ℕ} (h : C.lab p ∈ ({a, b} : Finset ℕ)) :
    C.lab p = a ∨ C.lab p = b := by
  simpa using h

/-- The classes of a position away from `a` and `b`. -/
theorem lab_ne_of_notMem_pair {p : ℕ} (h : C.lab p ∉ ({a, b} : Finset ℕ)) :
    C.lab p ≠ a ∧ C.lab p ≠ b := by
  simpa using h

/-- The weight of a sublink with both classes. -/
theorem weightProd_insert_pair {T : Finset ℕ} (hab : a ≠ b) (h₁ : a ∉ T) (h₂ : b ∉ T) :
    C.weightProd P (insert a (insert b T)) = C.weightProd P T *
      ((if b ∈ C.markedClasses then P.weight ^ ((C.positions b).card - 1) else 1) *
        if a ∈ C.markedClasses then P.weight ^ ((C.positions a).card - 1) else 1) := by
  rw [weightProd_insert (by simp [hab, h₁]), weightProd_insert h₂, mul_assoc]

variable (hC : C.IsValid) (hw : C.word = (i, true) :: v) (hN : C.strands P.n C.classes ≤ N)
include hC hw hN

/-- **Two ordinary classes.** -/
theorem khat_first_ordinary (ha : C.lab i = a) (hb : C.lab (i + 1) = b) (haA : a ∈ A)
    (hbA : b ∈ A) (hma : C.marked a = false) (hmb : C.marked b = false)
    (hC' : (C.merge [] v a b false).IsValid) :
    C.khat P N A - (C.withWord ((i, false) :: v)).khat P N A =
      skeinZ P.s * (C.merge [] v a b false).khat P N (if a = b then A else A.erase b) := by
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).1
  set A₀ := (A.erase a).erase b with hA₀
  have hstr : ∀ {S}, C.strands P.n S ≤ N := C.strands_le_strands_classes.trans hN
  have hout : ∀ p < C.k, C.lab p ∉ ({a, b} : Finset ℕ) → (C.merge [] v a b false).lab p = C.lab p ∧
      (C.merge [] v a b false).marked (C.lab p) = C.marked (C.lab p) := fun p _ h =>
    ⟨if_neg (lab_ne_of_notMem_pair h).2, if_neg (lab_ne_of_notMem_pair h).1⟩
  have hdisj : ∀ p < C.k, ∀ q < C.k, C.lab p ∈ ({a, b} : Finset ℕ) →
      C.lab q ∉ ({a, b} : Finset ℕ) →
        (C.merge [] v a b false).lab p ≠ (C.merge [] v a b false).lab q := fun p _ q hq hp hq' => by
    obtain ⟨h₁, h₂⟩ := lab_ne_of_notMem_pair hq'
    rw [(hout q hq hq').1, lab_merge]
    rcases lab_eq_or_of_mem_pair hp with e | e <;> split_ifs <;>
      first | exact fun h => h₁ h.symm | (rw [e]; exact fun h => h₁ h.symm)
  have hrest : ∀ T ⊆ A₀, (C.merge [] v a b false).value P N T =
      (C.withWord ((i, false) :: v)).value P N T := fun T hT => by
    obtain ⟨h₁, h₂⟩ := notMem_of_subset_erase hT
    exact value_smoothed_of_notMem hC hC' hw hN rfl rfl (T := {a, b}) (by simp [ha])
      (by simp [hb]) (by simp [h₁, h₂]) (fun p _ => lab_merge_mem_of_notMem h₁ h₂ p) hout hdisj
  have hboth : ∀ T ⊆ A₀, C.value P N (insert a (insert b T)) -
      (C.withWord ((i, false) :: v)).value P N (insert a (insert b T)) =
        skeinZ P.s * (C.merge [] v a b false).value P N (insert a T) := fun T hT => by
    obtain ⟨h₁, h₂⟩ := notMem_of_subset_erase hT
    set S := insert a (insert b T) with hS
    have hlab : ∀ p < C.k, (C.merge [] v a b false).lab p ∈ insert a T ↔ C.lab p ∈ S :=
      fun p _ => lab_merge_mem p
    have hmk : ∀ p < C.k, C.lab p ∈ S →
        (C.merge [] v a b false).marked ((C.merge [] v a b false).lab p) = C.marked (C.lab p) :=
      fun p _ _ => marked_merge hma hmb p
    have hsz := sizes_eq_of (n := P.n) (C := C) (C' := C.merge [] v a b false) rfl hlab hmk
    have hsame : ∀ p < C.k, C.lab p ∈ T → (C.merge [] v a b false).lab p = C.lab p ∧
        (C.merge [] v a b false).marked (C.lab p) = C.marked (C.lab p) := fun p hp h =>
      hout p hp (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun e => h₁ (e ▸ h), fun e => h₂ (e ▸ h)⟩)
    have hW : (C.merge [] v a b false).weightProd P (insert a T) = C.weightProd P S := by
      rw [weightProd_insert_ordinary h₁ (if_pos rfl), hS,
        weightProd_eq_of_lab_eq (C := C) (C' := C.merge [] v a b false) (S := T) rfl
          (fun p _ => lab_merge_mem_of_notMem h₁ h₂ p) hsame]
      by_cases hab : a = b
      · rw [← hab, Finset.insert_idem, weightProd_insert_ordinary h₁ hma]
      · rw [weightProd_insert_ordinary (by simp [hab, h₁]) hma, weightProd_insert_ordinary h₂ hmb]
    have hF' : (C.merge [] v a b false).IsChoice (insert a T) (∅ ∪ C.restPositions {a, b}) :=
      isChoice_union rfl hout hdisj hlab (fun q hq => absurd hq (Finset.notMem_empty q))
        (fun q hq => absurd hq (Finset.notMem_empty q)) fun p _ _ hp hm => by
          rw [marked_merge hma hmb] at hm
          rcases lab_eq_or_of_mem_pair hp with e | e <;> simp [e, hma, hmb] at hm
    have hF : C.IsChoice S (∅ ∪ C.restPositions {a, b}) :=
      isChoice_union rfl (fun p _ _ => ⟨rfl, rfl⟩) (fun p _ q _ hp hq e => hq (e ▸ hp))
        (fun p _ => Iff.rfl) (fun q hq => absurd hq (Finset.notMem_empty q))
        (fun q hq => absurd hq (Finset.notMem_empty q)) fun p _ _ hp hm => by
          rcases lab_eq_or_of_mem_pair hp with e | e <;> simp [e, hma, hmb] at hm
    have key := valueAt_flip_one (P := P) (N := N) (C' := C.merge [] v a b false) (S := S)
      (S' := insert a T) (F := ∅ ∪ C.restPositions {a, b}) (F' := ∅ ∪ C.restPositions {a, b})
      hC hw hN (by simp [hS, ha]) (by simp [hS, hb]) (ha.symm ▸ hma) (hb.symm ▸ hmb) rfl rfl hsz
      hW fun p hp => and_congr_right fun _ => hlab p hp
    rw [withWord_self hw, valueAt_eq_value P hC hstr hF,
      valueAt_eq_value P (hC.withWord_neg hw) (C := C.withWord ((i, false) :: v)) hstr hF,
      valueAt_eq_value P hC' (by rw [strands, hsz]; exact hstr) hF'] at key
    exact key
  have hne : ∀ T, ¬(a ∈ T ∧ b ∈ T) →
      C.value P N T = (C.withWord ((i, false) :: v)).value P N T := fun T h =>
    value_flip_of_notMem hw fun hh => h ⟨ha ▸ hh.1, hb ▸ hh.2⟩
  have hV0 : ∀ D : Config, D.value P N ∅ = 1 := fun D => D.value_empty P N
  rw [khat, khat, khat]
  by_cases hab : a = b
  · subst hab
    have hA : A = insert a A₀ := by simp [hA₀, Finset.insert_erase haA]
    rw [if_pos rfl]
    conv_lhs => rw [hA]
    rw [Cumulant.cumulant_sub_eq_sum (κ := Unit) (hV0 _) (by simp [hA₀]) (fun _ => skeinZ P.s)
      (fun _ => (C.merge [] v a a false).value P N) (fun T hT => hne T fun h => by
        simpa [hA₀] using hT h.1)
      (fun _ => hrest) fun T hT => ?_]
    · simp [← hA]
    · have := hboth T hT
      simp only [Finset.insert_idem] at this
      simpa using this
  · have hA : A = insert a (insert b A₀) := by
      rw [hA₀, Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hab, hbA⟩),
        Finset.insert_erase haA]
    have hb₀ : b ∉ A₀ := by simp [hA₀]
    have ha₀ : a ∉ A₀ := by simp [hA₀]
    rw [if_neg hab, show A.erase b = insert a A₀ by
      rw [hA₀, ← Finset.erase_insert_of_ne hab, Finset.insert_erase haA]]
    conv_lhs => rw [hA]
    rw [Cumulant.cumulant_sub_pair_eq_sum (κ := Unit) (hV0 _) ha₀ hb₀ ha₀ hab
      (fun _ => skeinZ P.s) (fun _ => (C.merge [] v a b false).value P N)
      (fun T hT => hne T fun h => (notMem_of_subset_erase hT).1 h.1)
      (fun T hT => hne _ fun h => (Finset.mem_insert.1 h.2).elim (Ne.symm hab)
        (notMem_of_subset_erase hT).2)
      (fun T hT => hne _ fun h => (Finset.mem_insert.1 h.1).elim hab
        (notMem_of_subset_erase hT).1)
      (fun _ => hrest) fun T hT => ?_]
    · simp
    · simpa using hboth T hT

variable {ys ym : Hk P.s (P.n + P.n)} {ya ya' : Hk P.s (P.n + 1)} {yf yf' : Hk P.s P.n}
  (hL : P.HasLocal ys ym ya ya' yf yf') (hA : A ⊆ C.classes)
  (ha : C.lab i = a) (hb : C.lab (i + 1) = b)
include hL hA ha hb

/-- **A marked class and an ordinary one.** -/
theorem khat_first_arc (haA : a ∈ A) (hbA : b ∈ A) (hm : C.marked a ≠ C.marked b) :
    ∃ E, C.IsErrorTerm P N (C.markedCount A - 1) E ∧ (ya = 0 → ya' = 0 → E = 0) ∧
      C.khat P N A - (C.withWord ((i, false) :: v)).khat P N A = skeinE P.s P.n ^ 2 * E := by
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).1
  have hab : a ≠ b := fun e => hm (e ▸ rfl)
  set A₀ := (A.erase a).erase b with hA₀
  have ha₀ : a ∉ A₀ := by simp [hA₀]
  have hb₀ : b ∉ A₀ := by simp [hA₀]
  have hA₀' : A₀ ⊆ C.classes := fun d hd =>
    hA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
  have hA' : A = insert a (insert b A₀) := by
    rw [hA₀, Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hab, hbA⟩),
      Finset.insert_erase haA]
  have hmor : C.marked a = true ∨ C.marked b = true := by
    rcases Bool.eq_false_or_eq_true (C.marked a) with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h] at hm; simpa using hm.symm)
  have hcount : C.markedCount A - 1 = C.markedCount A₀ := by
    rw [markedCount, markedCount, hA', Finset.filter_insert, Finset.filter_insert]
    rcases hmor with h | h
    · have h' : C.marked b = false := by simpa [h] using hm.symm
      simp [h, h', Finset.card_insert_of_notMem, ha₀]
    · have h' : C.marked a = false := by simpa [h] using hm
      simp [h, h', Finset.card_insert_of_notMem, hb₀]
  obtain ⟨l, r, V, hV, hval, herr, hzero⟩ : ∃ (l : ℕ) (r : Fin l → R) (V : Fin l → Finset ℕ → R),
      (∀ j, ∀ T ⊆ A₀, V j T = (C.withWord ((i, false) :: v)).value P N T) ∧
      (∀ T ⊆ A₀, C.value P N (insert a (insert b T)) -
          (C.withWord ((i, false) :: v)).value P N (insert a (insert b T)) =
        skeinE P.s P.n ^ 2 * ∑ j, r j * V j (insert a T)) ∧
      (∀ j, C.IsErrorTerm P N (C.markedCount A₀) (Cumulant.cumulant (V j) (insert a A₀))) ∧
      (ya = 0 → ya' = 0 → l = 0) := by
    set k : R := (if b ∈ C.markedClasses then P.weight ^ ((C.positions b).card - 1) else 1) *
      if a ∈ C.markedClasses then P.weight ^ ((C.positions a).card - 1) else 1 with hk
    have step : ∀ (T : Finset ℕ), T ⊆ A₀ → ∀ (q : ℕ), (q = i ∨ q = i + 1) →
        C.marked (C.lab q) = true →
        C.value P N (insert a (insert b T)) -
          (C.withWord ((i, false) :: v)).value P N (insert a (insert b T)) =
        (C.withWord ((i, true) :: v)).valueAt P N (insert a (insert b T))
            (insert q (C.restPositions {a, b})) -
          (C.withWord ((i, false) :: v)).valueAt P N (insert a (insert b T))
            (insert q (C.restPositions {a, b})) := fun T hT q hq hqm => by
      have hqk : q < C.k := by omega
      have hqT : C.lab q ∈ ({a, b} : Finset ℕ) := by rcases hq with rfl | rfl <;> simp [ha, hb]
      have hF : C.IsChoice (insert a (insert b T)) ({q} ∪ C.restPositions {a, b}) :=
        isChoice_union rfl (fun p _ _ => ⟨rfl, rfl⟩) (fun p _ q _ hp hq e => hq (e ▸ hp))
          (fun p _ => Iff.rfl)
          (fun x hx => by obtain rfl := Finset.mem_singleton.1 hx; exact ⟨hqk, hqT, hqm⟩)
          (fun x hx y hy _ => (Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm)
          fun p _ _ hp hpm => ⟨q, Finset.mem_singleton_self q, by
            rcases lab_eq_or_of_mem_pair hp with e | e <;>
              rcases lab_eq_or_of_mem_pair hqT with e' | e' <;> rw [e, e'] <;>
              rw [e] at hpm <;> rw [e'] at hqm <;>
              exact absurd (hpm.trans hqm.symm) (by first | exact hm | exact Ne.symm hm)⟩
      rw [show insert q (C.restPositions {a, b}) = {q} ∪ C.restPositions {a, b} from
          Finset.insert_eq _ _, withWord_self hw,
        valueAt_eq_value P hC (C.strands_le_strands_classes.trans hN) hF,
        valueAt_eq_value P (hC.withWord_neg hw) (C := C.withWord ((i, false) :: v))
          (C.strands_le_strands_classes.trans hN) hF]
    rcases Bool.eq_false_or_eq_true (C.marked a) with hma | hma
    · have hmb : C.marked b = false := by simpa [hma] using hm.symm
      obtain ⟨l, r, V, hV, hval, herr, hzero⟩ := exists_errorExpansion (P := P) hC hw hN ha hb
        hmor hA₀' ha₀ hb₀ (m := P.n + 1)
        (by simp [parts, show i < C.k by omega, hi, ha, hb, hma, hmb]) ya
      refine ⟨l, fun j => k * r j, V, hV, fun T hT => ?_, herr, fun h _ => hzero h⟩
      obtain ⟨h₁, h₂⟩ := notMem_of_subset_erase hT
      have h : offset (C.sizes P.n (insert a (insert b T))) i + (P.n + 1) ≤ N :=
        offset_crossing_le hC hw hN _ (by
          rw [C.sizes_marked (show i < C.k by omega) (by simp [ha]) (ha.symm ▸ hma),
            sizes_of_ordinary hi (by simp [hb]) (hb.symm ▸ hmb)])
      rw [step T hT i (Or.inl rfl) (ha.symm ▸ hma),
        valueAt_flip_arcRight hC hw hN hL (fun p hp => (mem_restPositions hp).2.1)
          (by simp [ha]) (by simp [hb]) h (ha.symm ▸ hma) (hb.symm ▸ hmb)
          (fun p hp => ha.symm ▸ (lab_ne_of_notMem_pair (mem_restPositions hp).2.2).1),
        weightProd_insert_pair hab h₁ h₂, ← hk, mul_comm _ k, crossError_mul, mul_left_comm,
        hval T hT h]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · have hmb : C.marked b = true := by simpa [hma] using hm.symm
      obtain ⟨l, r, V, hV, hval, herr, hzero⟩ := exists_errorExpansion (P := P) hC hw hN ha hb
        hmor hA₀' ha₀ hb₀ (m := P.n + 1)
        (by simp [parts, show i < C.k by omega, hi, ha, hb, hma, hmb, Nat.add_comm]) ya'
      refine ⟨l, fun j => k * r j, V, hV, fun T hT => ?_, herr, fun _ h => hzero h⟩
      obtain ⟨h₁, h₂⟩ := notMem_of_subset_erase hT
      have h : offset (C.sizes P.n (insert a (insert b T))) i + (P.n + 1) ≤ N :=
        offset_crossing_le hC hw hN _ (by
          rw [C.sizes_marked hi (by simp [hb]) (hb.symm ▸ hmb),
            sizes_of_ordinary (show i < C.k by omega) (by simp [ha]) (ha.symm ▸ hma), Nat.add_comm])
      rw [step T hT (i + 1) (Or.inr rfl) (hb.symm ▸ hmb),
        valueAt_flip_arcLeft hC hw hN hL (fun p hp => (mem_restPositions hp).2.1)
          (by simp [ha]) (by simp [hb]) h (ha.symm ▸ hma) (hb.symm ▸ hmb)
          (fun p hp => hb.symm ▸ (lab_ne_of_notMem_pair (mem_restPositions hp).2.2).2),
        weightProd_insert_pair hab h₁ h₂, ← hk, mul_comm _ k, crossError_mul, mul_left_comm,
        hval T hT h]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨∑ j, r j * Cumulant.cumulant (V j) (insert a A₀), ?_, fun h h' => ?_, ?_⟩
  · rw [hcount]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (herr j)
  · obtain rfl := hzero h h'
    simp
  have hne : ∀ T, ¬(a ∈ T ∧ b ∈ T) →
      C.value P N T = (C.withWord ((i, false) :: v)).value P N T := fun T h =>
    value_flip_of_notMem hw fun hh => h ⟨ha ▸ hh.1, hb ▸ hh.2⟩
  rw [khat, khat, hA', Finset.mul_sum,
    Cumulant.cumulant_sub_pair_eq_sum (Config.value_empty _ P N) ha₀ hb₀ ha₀ hab
      (fun j => skeinE P.s P.n ^ 2 * r j) V
      (fun T hT => hne T fun h => (notMem_of_subset_erase hT).1 h.1)
      (fun T hT => hne _ fun h => (Finset.mem_insert.1 h.2).elim (Ne.symm hab)
        (notMem_of_subset_erase hT).2)
      (fun T hT => hne _ fun h => (Finset.mem_insert.1 h.1).elim hab
        (notMem_of_subset_erase hT).1) hV fun T hT => ?_]
  · simp [mul_assoc]
  · rw [hval T hT, Finset.mul_sum]
    simp [mul_assoc]

/-- **Two marked classes.** -/
theorem khat_first_mixed (haA : a ∈ A) (hbA : b ∈ A) (hma : C.marked a = true)
    (hmb : C.marked b = true) (hab : a ≠ b) (hC' : (C.merge [] v a b true).IsValid) :
    ∃ E, C.IsErrorTerm P N (C.markedCount A - 2) E ∧ (ym = 0 → E = 0) ∧
      C.khat P N A - (C.withWord ((i, false) :: v)).khat P N A =
        (P.n : R) * skeinE P.s P.n ^ 2 * (C.merge [] v a b true).khat P N (A.erase b) +
          skeinE P.s P.n ^ 4 * E := by
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).1
  set A₀ := (A.erase a).erase b with hA₀
  have ha₀ : a ∉ A₀ := by simp [hA₀]
  have hb₀ : b ∉ A₀ := by simp [hA₀]
  have hA₀' : A₀ ⊆ C.classes := fun d hd =>
    hA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
  have hA' : A = insert a (insert b A₀) := by
    rw [hA₀, Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hab, hbA⟩),
      Finset.insert_erase haA]
  have hcount : C.markedCount A - 2 = C.markedCount A₀ := by
    rw [markedCount, markedCount, hA', Finset.filter_insert, Finset.filter_insert]
    simp [hma, hmb, Finset.card_insert_of_notMem, ha₀, hb₀, hab]
  have hia : i < C.k := by omega
  have hacls : a ∈ C.markedClasses := Finset.mem_filter.2 ⟨ha ▸ C.lab_mem_classes hia, hma⟩
  have hbcls : b ∈ C.markedClasses := Finset.mem_filter.2 ⟨hb ▸ C.lab_mem_classes hi, hmb⟩
  set k : R := P.weight * ((if b ∈ C.markedClasses then
    P.weight ^ ((C.positions b).card - 1) else 1) *
      if a ∈ C.markedClasses then P.weight ^ ((C.positions a).card - 1) else 1) with hk
  obtain ⟨l, r, V, hV, hval, herr, hzero⟩ := exists_errorExpansion (P := P) hC hw hN ha hb
    (Or.inl hma) hA₀' ha₀ hb₀ (m := P.n + P.n)
    (by simp [parts, hia, hi, ha, hb, hma, hmb]) ym
  have hout : ∀ p < C.k, C.lab p ∉ ({a, b} : Finset ℕ) → (C.merge [] v a b true).lab p = C.lab p ∧
      (C.merge [] v a b true).marked (C.lab p) = C.marked (C.lab p) := fun p _ h =>
    ⟨if_neg (lab_ne_of_notMem_pair h).2, if_neg (lab_ne_of_notMem_pair h).1⟩
  have hdisj : ∀ p < C.k, ∀ q < C.k, C.lab p ∈ ({a, b} : Finset ℕ) →
      C.lab q ∉ ({a, b} : Finset ℕ) →
        (C.merge [] v a b true).lab p ≠ (C.merge [] v a b true).lab q := fun p _ q hq hp hq' => by
    obtain ⟨h₁, h₂⟩ := lab_ne_of_notMem_pair hq'
    rw [(hout q hq hq').1, lab_merge]
    rcases lab_eq_or_of_mem_pair hp with e | e <;> split_ifs <;>
      first | exact fun h => h₁ h.symm | (rw [e]; exact fun h => h₁ h.symm)
  have hrest : ∀ T ⊆ A₀, (C.merge [] v a b true).value P N T =
      (C.withWord ((i, false) :: v)).value P N T := fun T hT => by
    obtain ⟨h₁, h₂⟩ := notMem_of_subset_erase hT
    exact value_smoothed_of_notMem hC hC' hw hN rfl rfl (T := {a, b}) (by simp [ha])
      (by simp [hb]) (by simp [h₁, h₂]) (fun p _ => lab_merge_mem_of_notMem h₁ h₂ p) hout hdisj
  have hboth : ∀ T ⊆ A₀, C.value P N (insert a (insert b T)) -
      (C.withWord ((i, false) :: v)).value P N (insert a (insert b T)) =
        (P.n : R) * skeinE P.s P.n ^ 2 * (C.merge [] v a b true).value P N (insert a T) +
          skeinE P.s P.n ^ 4 * (k * ∑ j, r j * V j (insert a T)) := fun T hT => by
    obtain ⟨h₁, h₂⟩ := notMem_of_subset_erase hT
    set S := insert a (insert b T) with hS
    have hlab : ∀ p < C.k, (C.merge [] v a b true).lab p ∈ insert a T ↔ C.lab p ∈ S :=
      fun p _ => lab_merge_mem p
    have hmk : ∀ p < C.k, C.lab p ∈ S →
        (C.merge [] v a b true).marked ((C.merge [] v a b true).lab p) = C.marked (C.lab p) :=
      fun p _ _ => marked_merge hma hmb p
    have hsz := sizes_eq_of (n := P.n) (C := C) (C' := C.merge [] v a b true) rfl hlab hmk
    have hW : C.weightProd P S = P.weight * (C.merge [] v a b true).weightProd P (insert a T) :=
      weightProd_merge hL.weight_mul hab hacls hbcls
    have hW' : (C.merge [] v a b true).weightProd P (insert a T) = k * C.weightProd P T := by
      calc (C.merge [] v a b true).weightProd P (insert a T) =
            P.weight * C.weightProd P S := by rw [hW, ← mul_assoc, hL.weight_mul, one_mul]
        _ = _ := by rw [hS, weightProd_insert_pair hab h₁ h₂, hk]; ring
    have hF' : (C.merge [] v a b true).IsChoice (insert a T) ({i} ∪ C.restPositions {a, b}) :=
      isChoice_union rfl hout hdisj hlab
        (fun q hq => by
          obtain rfl := Finset.mem_singleton.1 hq
          exact ⟨hia, by simp [ha], by rw [marked_merge hma hmb, ha, hma]⟩)
        (fun x hx y hy _ => (Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm)
        fun p _ _ hp _ => ⟨i, Finset.mem_singleton_self i, by
          rw [lab_merge, lab_merge, ha, if_neg hab]
          rcases lab_eq_or_of_mem_pair hp with e | e
          · rw [e, if_neg hab]
          · rw [if_pos e]⟩
    have hF : C.IsChoice S ({i + 1, i} ∪ C.restPositions {a, b}) :=
      isChoice_union rfl (fun p _ _ => ⟨rfl, rfl⟩) (fun p _ q _ hp hq e => hq (e ▸ hp))
        (fun p _ => Iff.rfl)
        (fun q hq => by
          rcases Finset.mem_insert.1 hq with rfl | hq
          · exact ⟨hi, by simp [hb], hb.symm ▸ hmb⟩
          · obtain rfl := Finset.mem_singleton.1 hq
            exact ⟨hia, by simp [ha], ha.symm ▸ hma⟩)
        (fun x hx y hy e => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · rfl
          · exact absurd (ha.symm.trans (e.symm.trans hb)) hab
          · exact absurd (ha.symm.trans (e.trans hb)) hab
          · rfl)
        fun p _ _ hp _ => by
          rcases lab_eq_or_of_mem_pair hp with e | e
          · exact ⟨i, by simp, by rw [ha, e]⟩
          · exact ⟨i + 1, by simp, by rw [hb, e]⟩
    have h : offset (C.sizes P.n S) i + (P.n + P.n) ≤ N :=
      offset_crossing_le hC hw hN _ (by
        rw [C.sizes_marked hia (by simp [hS, ha]) (ha.symm ▸ hma),
          C.sizes_marked hi (by simp [hS, hb]) (hb.symm ▸ hmb)])
    have key := valueAt_flip_mixed (P := P) (N := N) (C' := C.merge [] v a b true) (S := S)
      (S' := insert a T) (G := C.restPositions {a, b}) (F' := {i} ∪ C.restPositions {a, b})
      hC hw hN hL (fun p hp => (mem_restPositions hp).2.1)
      (fun p hp => ha.symm ▸ (lab_ne_of_notMem_pair (mem_restPositions hp).2.2).1)
      (fun p hp => hb.symm ▸ (lab_ne_of_notMem_pair (mem_restPositions hp).2.2).2)
      (by simp [hS, ha]) (by simp [hS, hb]) (ha.symm ▸ hma) (hb.symm ▸ hmb) h
      (by rw [ha, hb]; exact hab) rfl rfl hsz hW
      (fun p hp => and_congr (by simp) (hlab p hp))
    have e : insert (i + 1) (insert i (C.restPositions {a, b})) =
        {i + 1, i} ∪ C.restPositions {a, b} := by ext; simp
    rw [e, withWord_self hw, valueAt_eq_value P hC (C.strands_le_strands_classes.trans hN) hF,
      valueAt_eq_value P (hC.withWord_neg hw) (C := C.withWord ((i, false) :: v))
        (C.strands_le_strands_classes.trans hN) hF,
      valueAt_eq_value P hC' (by rw [strands, hsz]; exact C.strands_le_strands_classes.trans hN)
        hF', hW', crossError_mul] at key
    rw [key]
    have := hval T hT h
    linear_combination (skeinE P.s P.n ^ 2 * k) * this
  refine ⟨∑ j, k * r j * Cumulant.cumulant (V j) (insert a A₀), ?_, fun h => ?_, ?_⟩
  · rw [hcount]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (herr j)
  · obtain rfl := hzero h
    simp
  have hne : ∀ T, ¬(a ∈ T ∧ b ∈ T) →
      C.value P N T = (C.withWord ((i, false) :: v)).value P N T := fun T h =>
    value_flip_of_notMem hw fun hh => h ⟨ha ▸ hh.1, hb ▸ hh.2⟩
  rw [khat, khat, khat, show A.erase b = insert a A₀ by
      rw [hA₀, ← Finset.erase_insert_of_ne hab, Finset.insert_erase haA], hA',
    Cumulant.cumulant_sub_pair_eq_sum (κ := Option (Fin l)) (Config.value_empty _ P N) ha₀ hb₀ ha₀
      hab (fun j => j.elim ((P.n : R) * skeinE P.s P.n ^ 2)
        fun j => skeinE P.s P.n ^ 4 * (k * r j))
      (fun j => j.elim ((C.merge [] v a b true).value P N) V)
      (fun T hT => hne T fun h => (notMem_of_subset_erase hT).1 h.1)
      (fun T hT => hne _ fun h => (Finset.mem_insert.1 h.2).elim (Ne.symm hab)
        (notMem_of_subset_erase hT).2)
      (fun T hT => hne _ fun h => (Finset.mem_insert.1 h.1).elim hab
        (notMem_of_subset_erase hT).1)
      (fun j T hT => by cases j; exacts [hrest T hT, hV _ T hT]) fun T hT => ?_]
  · simp [Finset.mul_sum, mul_assoc]
  · rw [hboth T hT]
    simp [Finset.mul_sum, mul_assoc]

omit hb in
/-- **A marked class with itself.** -/
theorem khat_first_self (hb : C.lab (i + 1) = a) (haA : a ∈ A) (hma : C.marked a = true) {c : ℕ}
    (hc : c ∉ C.classes) (hC' : (C.split [] v (i + 1) c).IsValid)
    (hclasses : (C.split [] v (i + 1) c).classes = insert c C.classes) :
    ∃ E, C.IsErrorTerm P N (C.markedCount A - 1) E ∧ (ys = 0 → E = 0) ∧
      C.khat P N A - (C.withWord ((i, false) :: v)).khat P N A =
        (C.split [] v (i + 1) c).khat P N (insert c A) +
          ∑ T ∈ (A.erase a).powerset, (C.split [] v (i + 1) c).khat P N (insert a T) *
            (C.split [] v (i + 1) c).khat P N (insert c (A.erase a \ T)) +
          skeinE P.s P.n ^ 2 * E := by
  classical
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).1
  have hia : i < C.k := by omega
  have hlabi : C.lab i = C.lab (i + 1) := ha.trans hb.symm
  have hac : a ≠ c := fun e => hc (e ▸ ha ▸ C.lab_mem_classes hia)
  have hsep : ¬(wordPerm v).SameCycle i (i + 1) := by
    have : a ∈ (C.split [] v (i + 1) c).classes := by
      rw [hclasses]; exact Finset.mem_insert_of_mem (ha ▸ C.lab_mem_classes hia)
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.1 this
    rw [lab_split] at hpa
    split_ifs at hpa with h
    · exact absurd hpa.symm hac
    · exact not_sameCycle_tail hC hw (ha.symm ▸ hma) (Finset.mem_range.1 hp) (hpa.trans ha.symm) h
  set A₀ := A.erase a with hA₀
  have ha₀ : a ∉ A₀ := by simp [hA₀]
  have hA₀' : A₀ ⊆ C.classes := fun d hd => hA (Finset.mem_of_mem_erase hd)
  have hc₀ : c ∉ A₀ := fun h => hc (hA₀' h)
  have hA' : A = insert a A₀ := (Finset.insert_erase haA).symm
  have hacls : a ∈ C.markedClasses := Finset.mem_filter.2 ⟨ha ▸ C.lab_mem_classes hia, hma⟩
  have hcount : C.markedCount A - 1 = C.markedCount A₀ := by
    rw [markedCount, markedCount, hA', Finset.filter_insert]
    simp [hma, Finset.card_insert_of_notMem, ha₀]
  set k : R := P.weight * P.weight ^ ((C.positions a).card - 1) with hk
  obtain ⟨l, r, V, hV, hval, herr, hzero⟩ := exists_errorExpansion (P := P) hC hw hN ha hb
    (Or.inl hma) hA₀' ha₀ ha₀ (m := P.n + P.n)
    (by simp [parts, hia, hi, ha, hb, hma]) ys
  have hout : ∀ p < C.k, C.lab p ∉ ({a, a} : Finset ℕ) →
      (C.split [] v (i + 1) c).lab p = C.lab p ∧
      (C.split [] v (i + 1) c).marked (C.lab p) = C.marked (C.lab p) := fun p hp h => by
    have h' : C.lab p ≠ a := (lab_ne_of_notMem_pair h).1
    refine ⟨if_neg fun e => h' ?_, if_neg fun e : C.lab p = c => hc (e ▸ C.lab_mem_classes hp)⟩
    rw [← (lab_eq_tail hC hw hlabi hp e).2, hb]
  have hdisj : ∀ p < C.k, ∀ q < C.k, C.lab p ∈ ({a, a} : Finset ℕ) →
      C.lab q ∉ ({a, a} : Finset ℕ) →
        (C.split [] v (i + 1) c).lab p ≠ (C.split [] v (i + 1) c).lab q := fun p _ q hq hp hq' => by
    have h₁ := (lab_ne_of_notMem_pair hq').1
    rw [(hout q hq hq').1, lab_split]
    split_ifs
    · exact fun e => hc (e ▸ C.lab_mem_classes hq)
    · rw [(lab_eq_or_of_mem_pair hp).elim id id]
      exact fun e => h₁ e.symm
  have hrest : ∀ T ⊆ A₀, (C.split [] v (i + 1) c).value P N T =
      (C.withWord ((i, false) :: v)).value P N T := fun T hT => by
    have h₁ : a ∉ T := fun h => ha₀ (hT h)
    exact value_smoothed_of_notMem hC hC' hw hN rfl rfl (T := {a, a}) (by simp [ha])
      (by simp [hb]) (by simp [h₁])
      (fun p hp => lab_split_mem_of_notMem hC hw hlabi (ha.symm ▸ h₁) (fun h => hc₀ (hT h)) hp)
      hout hdisj
  have hboth : ∀ T ⊆ A₀, C.value P N (insert a T) -
      (C.withWord ((i, false) :: v)).value P N (insert a T) =
        (C.split [] v (i + 1) c).value P N (insert a (insert c T)) +
          skeinE P.s P.n ^ 2 * (k * ∑ j, r j * V j (insert a T)) := fun T hT => by
    have h₁ : a ∉ T := fun h => ha₀ (hT h)
    have hcT : c ∉ T := fun h => hc₀ (hT h)
    set S := insert a T with hS
    have hlab : ∀ p < C.k,
        (C.split [] v (i + 1) c).lab p ∈ insert a (insert c T) ↔ C.lab p ∈ S := fun p hp => by
      subst ha
      exact lab_split_mem hC hw hlabi hc hp
    have hmk : ∀ p < C.k, C.lab p ∈ S → (C.split [] v (i + 1) c).marked
        ((C.split [] v (i + 1) c).lab p) = C.marked (C.lab p) :=
      fun p hp _ => marked_split hC hw hlabi hc hp
    have hsz := sizes_eq_of (n := P.n) (C := C) (C' := C.split [] v (i + 1) c) rfl hlab hmk
    have hW : C.weightProd P S =
        P.weight * (C.split [] v (i + 1) c).weightProd P (insert a (insert c T)) := by
      subst ha
      exact weightProd_split hC hw hlabi hma hc hsep hcT hL.weight_mul
    have hW' : (C.split [] v (i + 1) c).weightProd P (insert a (insert c T)) =
        k * C.weightProd P T := by
      calc (C.split [] v (i + 1) c).weightProd P (insert a (insert c T)) =
            P.weight * C.weightProd P S := by rw [hW, ← mul_assoc, hL.weight_mul, one_mul]
        _ = _ := by rw [hS, weightProd_insert h₁, if_pos hacls, hk]; ring
    have hlabq : (C.split [] v (i + 1) c).lab i = a ∧ (C.split [] v (i + 1) c).lab (i + 1) = c :=
      ⟨(if_neg hsep).trans ha, if_pos (Equiv.Perm.SameCycle.refl _ _)⟩
    have hF' : (C.split [] v (i + 1) c).IsChoice (insert a (insert c T))
        ({i + 1, i} ∪ C.restPositions {a, a}) :=
      isChoice_union rfl hout hdisj hlab
        (fun q hq => by
          rcases Finset.mem_insert.1 hq with rfl | hq
          · exact ⟨hi, by simp [hb], by rw [marked_split hC hw hlabi hc hi, hb, hma]⟩
          · obtain rfl := Finset.mem_singleton.1 hq
            exact ⟨hia, by simp [ha], by rw [marked_split hC hw hlabi hc hia, ha, hma]⟩)
        (fun x hx y hy e => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · rfl
          · exact absurd (hlabq.1.symm.trans (e.symm.trans hlabq.2)) hac
          · exact absurd (hlabq.1.symm.trans (e.trans hlabq.2)) hac
          · rfl)
        fun p _ _ hp _ => by
          by_cases h : (wordPerm v).SameCycle p (i + 1)
          · exact ⟨i + 1, by simp, by rw [hlabq.2, lab_split, if_pos h]⟩
          · exact ⟨i, by simp, by
              rw [hlabq.1, lab_split, if_neg h, (lab_eq_or_of_mem_pair hp).elim id id]⟩
    have hF : C.IsChoice S ({i} ∪ C.restPositions {a, a}) :=
      isChoice_union rfl (fun p _ _ => ⟨rfl, rfl⟩) (fun p _ q _ hp hq e => hq (e ▸ hp))
        (fun p _ => Iff.rfl)
        (fun q hq => by
          obtain rfl := Finset.mem_singleton.1 hq
          exact ⟨hia, by simp [ha], ha.symm ▸ hma⟩)
        (fun x hx y hy _ => (Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm)
        fun p _ _ hp _ => ⟨i, by simp, by rw [ha, (lab_eq_or_of_mem_pair hp).elim id id]⟩
    have h : offset (C.sizes P.n S) i + (P.n + P.n) ≤ N :=
      offset_crossing_le hC hw hN _ (by
        rw [C.sizes_marked hia (by simp [hS, ha]) (ha.symm ▸ hma),
          C.sizes_marked hi (by simp [hS, hb]) (hb.symm ▸ hma)])
    have e : insert (i + 1) (insert i (C.restPositions {a, a})) =
        {i + 1, i} ∪ C.restPositions {a, a} := by ext; simp
    have key := valueAt_flip_self (P := P) (N := N) (C' := C.split [] v (i + 1) c) (S := S)
      (S' := insert a (insert c T)) (G := C.restPositions {a, a})
      (F' := {i + 1, i} ∪ C.restPositions {a, a})
      hC hw hN hL (fun p hp => (mem_restPositions hp).2.1)
      (fun p hp => ha.symm ▸ (lab_ne_of_notMem_pair (mem_restPositions hp).2.2).1)
      (fun p hp => hb.symm ▸ (lab_ne_of_notMem_pair (mem_restPositions hp).2.2).1)
      (by simp [hS, ha]) (by simp [hS, hb]) (ha.symm ▸ hma) (hb.symm ▸ hma) h
      hlabi rfl rfl hsz hW (fun p hp => and_congr (by rw [e]) (hlab p hp))
    rw [show insert i (C.restPositions {a, a}) = {i} ∪ C.restPositions {a, a} from
        Finset.insert_eq _ _, withWord_self hw,
      valueAt_eq_value P hC (C.strands_le_strands_classes.trans hN) hF,
      valueAt_eq_value P (hC.withWord_neg hw) (C := C.withWord ((i, false) :: v))
        (C.strands_le_strands_classes.trans hN) hF,
      valueAt_eq_value P hC' (by rw [strands, hsz]; exact C.strands_le_strands_classes.trans hN)
        hF', hW', crossError_mul] at key
    rw [key]
    have := hval T hT (by rw [Finset.insert_idem]; exact h)
    simp only [Finset.insert_idem] at this
    linear_combination k * this
  refine ⟨∑ j, k * r j * Cumulant.cumulant (V j) (insert a A₀), ?_, fun h => ?_, ?_⟩
  · rw [hcount]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (herr j)
  · obtain rfl := hzero h
    simp
  simp only [khat]
  conv_lhs => rw [hA']
  rw [Cumulant.cumulant_sub_eq_split_add_sum (Config.value_empty _ P N) ha₀ hc₀ hac
    (fun j => skeinE P.s P.n ^ 2 * (k * r j)) V
    (fun T hT => value_flip_of_notMem hw fun h => ha₀ (hT (ha ▸ h.1))) hrest hV fun T hT => ?_]
  · rw [Finset.insert_comm a c, ← hA', Finset.mul_sum]
    simp [mul_assoc]
  · rw [hboth T hT]
    simp [Finset.mul_sum, mul_assoc]

end LMOV.Configuration.Config
