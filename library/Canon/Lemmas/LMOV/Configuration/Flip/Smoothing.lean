/-
The smoothings of a crossing at the first letter on the sublinks.
-/
import Canon.Lemmas.LMOV.Configuration.Flip.Values

/-!
# Smoothings of the first crossing

Smoothing the first letter keeps the bundles of every sublink; it multiplies the weight by the sign
`weight` when it joins or cuts a marked class.  Cutting a marked class puts the two positions of
the crossing in different classes.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.weightProd_insert`: the weight of one class more.
* `LMOV.Configuration.Config.weightProd_merge`, `LMOV.Configuration.Config.weightProd_split`.
* `LMOV.Configuration.Config.not_sameCycle_tail`, `LMOV.Configuration.Config.lab_eq_tail`.
-/

noncomputable section

namespace LMOV.Configuration.Config

open Congruence Cable

variable {C C' : Config} {i : ℕ} {v : List (ℕ × Bool)} {R : Type*} [CommRing R] {P : Setting R}

/-- Configurations with the same marks on a sublink have the same sizes. -/
theorem sizes_eq_of {S S' : Finset ℕ} {n : ℕ} (hk : C'.k = C.k)
    (hlab : ∀ p < C.k, C'.lab p ∈ S' ↔ C.lab p ∈ S)
    (hmk : ∀ p < C.k, C.lab p ∈ S → C'.marked (C'.lab p) = C.marked (C.lab p)) :
    C'.sizes n S' = C.sizes n S := by
  funext p
  rw [sizes, sizes, hk]
  by_cases hp : p < C.k
  · by_cases hS : C.lab p ∈ S
    · simp [hp, hS, (hlab p hp).2 hS, hmk p hp hS]
    · simp [hp, hS, mt (hlab p hp).1 hS]
  · simp [hp]

/-- The marked classes of a sublink are the classes of its marked positions. -/
theorem markedClasses_filter_eq (S : Finset ℕ) :
    (C.markedClasses.filter fun c => c ∈ S) =
      ((Finset.range C.k).filter fun p => C.marked (C.lab p) = true ∧ C.lab p ∈ S).image C.lab := by
  ext d
  simp only [markedClasses, classes, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨p, hp, rfl⟩, hm⟩, hS⟩
    exact ⟨p, ⟨hp, hm, hS⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hm, hS⟩, rfl⟩
    exact ⟨⟨⟨p, hp, rfl⟩, hm⟩, hS⟩

/-- The weight of one class more. -/
theorem weightProd_insert {S : Finset ℕ} {c : ℕ} (hc : c ∉ S) :
    C.weightProd P (insert c S) = C.weightProd P S *
      if c ∈ C.markedClasses then P.weight ^ ((C.positions c).card - 1) else 1 := by
  rw [weightProd, weightProd]
  by_cases h : c ∈ C.markedClasses
  · rw [if_pos h, mul_comm,
      show (C.markedClasses.filter fun d => d ∈ insert c S) =
        insert c (C.markedClasses.filter fun d => d ∈ S) by ext d; aesop,
      Finset.prod_insert fun h' => hc (Finset.mem_filter.1 h').2]
  · rw [if_neg h, mul_one]
    refine Finset.prod_congr (Finset.filter_congr fun d hd => ?_) fun _ _ => rfl
    rw [Finset.mem_insert, or_iff_right fun e => h (by rw [← e]; exact hd)]

/-- The weight of one ordinary class more. -/
theorem weightProd_insert_ordinary {S : Finset ℕ} {c : ℕ} (hc : c ∉ S)
    (hm : C.marked c = false) : C.weightProd P (insert c S) = C.weightProd P S := by
  rw [weightProd_insert hc, if_neg fun h => by simp [markedClasses, hm] at h, mul_one]

/-- A configuration with the same marked positions whose marked classes differ by one has the
weight times `weight`. -/
theorem weightProd_eq_weight_mul {S S' : Finset ℕ} (hw : P.weight * P.weight = 1) (hk : C'.k = C.k)
    (hlab : ∀ p < C.k, C'.lab p ∈ S' ↔ C.lab p ∈ S)
    (hmk : ∀ p < C.k, C.lab p ∈ S → C'.marked (C'.lab p) = C.marked (C.lab p))
    (hcard : (C'.markedClasses.filter fun c => c ∈ S').card + 1 =
        (C.markedClasses.filter fun c => c ∈ S).card ∨
      (C.markedClasses.filter fun c => c ∈ S).card + 1 =
        (C'.markedClasses.filter fun c => c ∈ S').card) :
    C.weightProd P S = P.weight * C'.weightProd P S' := by
  rw [weightProd_eq_pow_mul (C := C) (S := S) hw hk fun p hp =>
    ⟨fun h => ⟨hmk p hp ((hlab p hp).1 h.2) ▸ h.1, (hlab p hp).1 h.2⟩,
      fun h => ⟨(hmk p hp h.2).trans h.1, (hlab p hp).2 h.2⟩⟩, ← mul_assoc, ← pow_succ']
  obtain ⟨d, hd⟩ : ∃ d, (C.markedClasses.filter fun c => c ∈ S).card +
      (C'.markedClasses.filter fun c => c ∈ S').card + 1 = 2 * d := by
    rcases hcard with h | h
    · exact ⟨(C.markedClasses.filter fun c => c ∈ S).card, by omega⟩
    · exact ⟨(C'.markedClasses.filter fun c => c ∈ S').card, by omega⟩
  rw [hd, pow_mul, pow_two, hw, one_pow, one_mul]

/-! ### Two classes joined -/

/-- The classes of a joined configuration. -/
theorem lab_merge {a b : ℕ} {m : Bool} (p : ℕ) :
    (C.merge [] v a b m).lab p = if C.lab p = b then a else C.lab p := rfl

/-- The marks of a joined configuration. -/
theorem marked_merge {a b : ℕ} {m : Bool} (hma : C.marked a = m) (hmb : C.marked b = m) (p : ℕ) :
    (C.merge [] v a b m).marked ((C.merge [] v a b m).lab p) = C.marked (C.lab p) := by
  show (if (if C.lab p = b then a else C.lab p) = a then m
    else C.marked (if C.lab p = b then a else C.lab p)) = _
  split_ifs with h₁ h₂
  · rw [h₁, hmb]
  · exact absurd rfl h₂
  · rename_i h₃; rw [h₃, hma]
  · rfl

/-- A sublink with the joined class. -/
theorem lab_merge_mem {a b : ℕ} {m : Bool} {T : Finset ℕ} (p : ℕ) :
    (C.merge [] v a b m).lab p ∈ insert a T ↔ C.lab p ∈ insert a (insert b T) := by
  rw [lab_merge]
  split_ifs with h <;> simp [h]

/-- A sublink without the joined class. -/
theorem lab_merge_mem_of_notMem {a b : ℕ} {m : Bool} {T : Finset ℕ} (ha : a ∉ T) (hb : b ∉ T)
    (p : ℕ) : (C.merge [] v a b m).lab p ∈ T ↔ C.lab p ∈ T := by
  rw [lab_merge]
  split_ifs with h <;> simp [h, ha, hb]

/-- The weight of two joined marked classes. -/
theorem weightProd_merge {a b : ℕ} {T : Finset ℕ} (hw : P.weight * P.weight = 1) (hab : a ≠ b)
    (ha : a ∈ C.markedClasses) (hb' : b ∈ C.markedClasses) :
    C.weightProd P (insert a (insert b T)) =
      P.weight * (C.merge [] v a b true).weightProd P (insert a T) := by
  have hma := (Finset.mem_filter.1 ha).2
  have hmb := (Finset.mem_filter.1 hb').2
  refine weightProd_eq_weight_mul hw rfl (fun p _ => lab_merge_mem p)
    (fun p _ _ => marked_merge hma hmb p) (Or.inl ?_)
  have hX : ((C.merge [] v a b true).markedClasses.filter fun c => c ∈ insert a T) =
      (C.markedClasses.filter fun c => c ∈ insert a (insert b T)).erase b := by
    rw [markedClasses_filter_eq, markedClasses_filter_eq]
    ext d
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨p, ⟨hp, hm, hS⟩, rfl⟩
      have hS' : C.lab p ∈ insert a (insert b T) := (lab_merge_mem p).1 hS
      rw [lab_merge]
      split_ifs with h
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ha).1
        exact ⟨hab, q, ⟨Finset.mem_range.1 hq, hma, by simp⟩, rfl⟩
      · exact ⟨h, p, ⟨hp, (marked_merge hma hmb p).symm.trans hm, hS'⟩, rfl⟩
    · rintro ⟨hd, p, ⟨hp, hm, hS⟩, rfl⟩
      exact ⟨p, ⟨hp, (marked_merge hma hmb p).trans hm, (lab_merge_mem p).2 hS⟩, if_neg hd⟩
  have hb'' : b ∈ C.markedClasses.filter fun c => c ∈ insert a (insert b T) :=
    Finset.mem_filter.2 ⟨hb', by simp⟩
  rw [hX, Finset.card_erase_of_mem hb'']
  have := Finset.card_pos.2 ⟨b, hb''⟩
  omega

/-! ### One class cut -/

/-- Along the rest of the word a class between whose bundles the first crossing lies is kept. -/
theorem lab_eq_tail (hC : C.IsValid) (hw : C.word = (i, true) :: v)
    (hab : C.lab i = C.lab (i + 1)) {p q : ℕ} (hp : p < C.k)
    (h : (wordPerm v).SameCycle p q) : q < C.k ∧ C.lab q = C.lab p := by
  classical
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).1
  have hv := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).2
  let f : ℕ → Option ℕ := fun x => if x < C.k then some (C.lab x) else none
  have hf : ∀ x, f (wordPerm v x) = f x := fun x => by
    by_cases hx : x < C.k
    · simp only [f, hx, wordPerm_lt hv hx, if_true, Option.some.injEq]
      have e := hC.lab_perm x hx
      rw [hw, wordPerm_cons, Equiv.Perm.mul_apply, swapPos_apply] at e
      split_ifs at e with h₁ h₂
      · rw [h₁, hab, e]
      · rw [h₂, ← hab, e]
      · exact e
    · simp only [f, hx, mt (wordPerm_lt_iff hv x).1 hx, if_false]
  obtain ⟨z, rfl⟩ := h
  have key : ∀ z : ℤ, f ((wordPerm v ^ z) p) = f p := fun z => by
    induction z using Int.induction_on with
    | zero => rfl
    | succ z ih => rw [Int.add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hf, ih]
    | pred z ih =>
      rw [← hf, ← Equiv.Perm.mul_apply, ← zpow_one_add,
        show 1 + (-(z : ℤ) - 1) = -(z : ℤ) by ring, ih]
  have e := key z
  simp only [f, hp, if_true] at e
  split_ifs at e with h₁
  exact ⟨h₁, Option.some.inj e⟩

/-- **A cut class**: the two bundles of a crossing of a class with itself lie in different cycles of
the rest, once some position of the class lies outside the cycle of the second. -/
theorem not_sameCycle_tail (hC : C.IsValid) (hw : C.word = (i, true) :: v)
    (hm : C.marked (C.lab i) = true)
    {p : ℕ} (hp : p < C.k) (hpi : C.lab p = C.lab i)
    (hne : ¬(wordPerm v).SameCycle p (i + 1)) : ¬(wordPerm v).SameCycle i (i + 1) := by
  intro h
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).1
  have hσ : ∀ x, (wordPerm v).SameCycle (wordPerm C.word x) (i + 1) ↔
      (wordPerm v).SameCycle x (i + 1) := fun x => by
    rw [hw, wordPerm_cons, Equiv.Perm.mul_apply, swapPos_apply]
    conv_rhs => rw [← Equiv.Perm.sameCycle_apply_left]
    split_ifs with h₁ h₂
    · rw [h₁]; exact iff_of_true (Equiv.Perm.SameCycle.refl _ _) h
    · rw [h₂]; exact iff_of_true h (Equiv.Perm.SameCycle.refl _ _)
    · rfl
  obtain ⟨z, hz⟩ := hC.sameCycle i (show i < C.k by omega) p hp hpi.symm hm
  refine hne (hz ▸ ?_)
  clear hz
  induction z using Int.induction_on with
  | zero => exact h
  | succ z ih =>
    rw [Int.add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact (hσ _).2 ih
  | pred z ih =>
    refine (hσ _).1 ?_
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, show 1 + (-(z : ℤ) - 1) = -(z : ℤ) by ring]
    exact ih

open Classical in
/-- The classes of a cut configuration. -/
theorem lab_split {j c : ℕ} (p : ℕ) :
    (C.split [] v j c).lab p = if (wordPerm v).SameCycle p j then c else C.lab p := rfl

/-- The marks of a cut configuration. -/
theorem marked_split (hC : C.IsValid) (hw : C.word = (i, true) :: v)
    (hab : C.lab i = C.lab (i + 1)) {c : ℕ} (hc : c ∉ C.classes) {p : ℕ} (hp : p < C.k) :
    (C.split [] v (i + 1) c).marked ((C.split [] v (i + 1) c).lab p) = C.marked (C.lab p) := by
  classical
  show (if (C.split [] v (i + 1) c).lab p = c then C.marked (C.lab (i + 1))
    else C.marked ((C.split [] v (i + 1) c).lab p)) = _
  rw [lab_split]
  by_cases h : (wordPerm v).SameCycle p (i + 1)
  · rw [if_pos h, if_pos rfl, (lab_eq_tail hC hw hab hp h).2]
  · rw [if_neg h, if_neg fun e => hc (by
      rw [← e]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hp))]

/-- A sublink with both parts of the cut class. -/
theorem lab_split_mem (hC : C.IsValid) (hw : C.word = (i, true) :: v)
    (hab : C.lab i = C.lab (i + 1)) {c : ℕ} (hc : c ∉ C.classes) {T : Finset ℕ} {p : ℕ}
    (hp : p < C.k) : (C.split [] v (i + 1) c).lab p ∈ insert (C.lab i) (insert c T) ↔
      C.lab p ∈ insert (C.lab i) T := by
  classical
  have hpc : C.lab p ≠ c := fun e => hc (e ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 hp))
  rw [lab_split]
  split_ifs with h
  · simp [← (lab_eq_tail hC hw hab hp h).2, hab]
  · simp [hpc]

/-- A sublink without the cut class. -/
theorem lab_split_mem_of_notMem (hC : C.IsValid) (hw : C.word = (i, true) :: v)
    (hab : C.lab i = C.lab (i + 1)) {c : ℕ} {T : Finset ℕ} (ha : C.lab i ∉ T) (hc : c ∉ T) {p : ℕ}
    (hp : p < C.k) : (C.split [] v (i + 1) c).lab p ∈ T ↔ C.lab p ∈ T := by
  classical
  rw [lab_split]
  split_ifs with h
  · simp [hc, ← (lab_eq_tail hC hw hab hp h).2, ← hab, ha]
  · rfl

/-- The weight of a cut marked class. -/
theorem weightProd_split (hC : C.IsValid) (hw : C.word = (i, true) :: v)
    (hab : C.lab i = C.lab (i + 1)) (hm : C.marked (C.lab i) = true) {c : ℕ}
    (hc : c ∉ C.classes) (hsep : ¬(wordPerm v).SameCycle i (i + 1)) {T : Finset ℕ}
    (hcT : c ∉ T) (hP : P.weight * P.weight = 1) :
    C.weightProd P (insert (C.lab i) T) =
      P.weight * (C.split [] v (i + 1) c).weightProd P (insert (C.lab i) (insert c T)) := by
  classical
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).1
  have hmk := fun p hp => marked_split hC hw hab (c := c) hc (p := p) hp
  have hlab := fun p hp => lab_split_mem hC hw hab (c := c) hc (T := T) (p := p) hp
  refine weightProd_eq_weight_mul hP rfl hlab (fun p hp _ => hmk p hp) (Or.inr ?_)
  have hX : ((C.split [] v (i + 1) c).markedClasses.filter fun d =>
      d ∈ insert (C.lab i) (insert c T)) =
      insert c (C.markedClasses.filter fun d => d ∈ insert (C.lab i) T) := by
    rw [markedClasses_filter_eq, markedClasses_filter_eq]
    ext d
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨p, ⟨hp, hm', hS⟩, rfl⟩
      by_cases h : (wordPerm v).SameCycle p (i + 1)
      · exact Or.inl (if_pos h)
      · exact Or.inr ⟨p, ⟨hp, (hmk p hp).symm.trans hm', Finset.mem_insert.1
          ((hlab p hp).1 (Finset.mem_insert.2 (hS.imp_right Finset.mem_insert.2)))⟩,
            (if_neg h).symm⟩
    · rintro (rfl | ⟨p, ⟨hp, hm', hS⟩, rfl⟩)
      · exact ⟨i + 1, ⟨hi, (hmk _ hi).trans (hab ▸ hm),
          Or.inr (Or.inl (if_pos (Equiv.Perm.SameCycle.refl _ _)))⟩,
          if_pos (Equiv.Perm.SameCycle.refl _ _)⟩
      · by_cases h : (wordPerm v).SameCycle p (i + 1)
        · refine ⟨i, ⟨Nat.lt_of_succ_lt hi, (hmk _ (Nat.lt_of_succ_lt hi)).trans hm, ?_⟩, ?_⟩
          · exact Or.inl (if_neg hsep)
          · exact (if_neg hsep).trans (hab.trans (lab_eq_tail hC hw hab hp h).2)
        · exact ⟨p, ⟨hp, (hmk p hp).trans hm', by
            rw [lab_split]
            rw [if_neg h]
            exact hS.imp_right Or.inr⟩, if_neg h⟩
  rw [hX, Finset.card_insert_of_notMem]
  intro h
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 h
  exact hc (Finset.mem_filter.1 h₁).1

end LMOV.Configuration.Config
