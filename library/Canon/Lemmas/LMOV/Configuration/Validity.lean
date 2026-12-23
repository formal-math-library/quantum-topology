/-
Validity of the configurations that arise from sign changes and smoothings.
-/
import Canon.Lemmas.LMOV.Configuration.Error
import Canon.Lemmas.LMOV.Configuration.Moves

/-!
# Validity of smoothed configurations

Changing the sign of a letter keeps the permutation; deleting it composes the permutation with the
exchange of the two strands above it, which joins two cycles or cuts one.  So the configurations
merged, cut or without their last position are valid, with the classes, strands and marked
positions expected.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.IsValid.merge`, `LMOV.Configuration.Config.IsValid.split`;
* `LMOV.Configuration.Config.IsValid.withWord_flip`,
  `LMOV.Configuration.Config.IsValid.dropTop_once`, `LMOV.Configuration.Config.IsValid.dropTop`.
-/

noncomputable section

namespace LMOV.Configuration

open Cable Equiv

section Perm

variable {α β : Type*} {σ : Perm α}

/-- A function kept by a permutation is constant on its cycles. -/
theorem eq_of_sameCycle {f : α → β} (hf : ∀ p, f (σ p) = f p) {p q : α} (h : σ.SameCycle p q) :
    f q = f p := by
  obtain ⟨z, rfl⟩ := h
  induction z using Int.induction_on with
  | zero => rfl
  | succ z ih => rw [Int.add_comm, zpow_add, zpow_one, Perm.mul_apply, hf, ih]
  | pred z ih =>
    rw [← hf, ← Perm.mul_apply, ← zpow_one_add, show 1 + (-(z : ℤ) - 1) = -(z : ℤ) by ring, ih]

variable [DecidableEq α] {x y : α}

/-- Composed with an exchange, a cycle stays in one cycle or in those of the two points. -/
theorem sameCycle_or_of_sameCycle_swap_mul {p q : α} (h : (swap x y * σ).SameCycle p q) :
    σ.SameCycle p q ∨
      ((σ.SameCycle p x ∨ σ.SameCycle p y) ∧ (σ.SameCycle q x ∨ σ.SameCycle q y)) := by
  let E : α → α → Prop := fun a b => σ.SameCycle a b ∨
    ((σ.SameCycle a x ∨ σ.SameCycle a y) ∧ (σ.SameCycle b x ∨ σ.SameCycle b y))
  have hstep : ∀ b, E p ((swap x y * σ) b) = E p b := fun b => by
    rw [Perm.mul_apply, eq_iff_iff]
    have hb : σ.SameCycle b (σ b) := Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
    have hxr := Perm.SameCycle.refl σ x
    have hyr := Perm.SameCycle.refl σ y
    rcases eq_or_ne (σ b) x with e | e₁
    · rw [e, swap_apply_left]
      rw [e] at hb
      exact ⟨fun h => h.elim (fun h => .inr ⟨.inr h, .inl hb⟩) fun h => .inr ⟨h.1, .inl hb⟩,
        fun h => .inr ⟨h.elim (fun h => .inl (h.trans hb)) And.left, .inr hyr⟩⟩
    rcases eq_or_ne (σ b) y with e | e₂
    · rw [e, swap_apply_right]
      rw [e] at hb
      exact ⟨fun h => h.elim (fun h => .inr ⟨.inl h, .inr hb⟩) fun h => .inr ⟨h.1, .inr hb⟩,
        fun h => .inr ⟨h.elim (fun h => .inr (h.trans hb)) And.left, .inl hxr⟩⟩
    rw [swap_apply_of_ne_of_ne e₁ e₂]
    exact ⟨Or.imp (·.trans hb.symm) (And.imp_right (Or.imp hb.trans hb.trans)),
      Or.imp (·.trans hb) (And.imp_right (Or.imp hb.symm.trans hb.symm.trans))⟩
  have := eq_of_sameCycle (f := E p) hstep h
  exact this.mpr (Or.inl (Perm.SameCycle.refl _ _))

/-- The powers agree until the exchanged points are met. -/
theorem swap_mul_pow_apply {j : ℕ} (h : ∀ l, 0 < l → l ≤ j → (σ ^ l) x ≠ x ∧ (σ ^ l) x ≠ y) :
    ((swap x y * σ) ^ j) x = (σ ^ j) x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨h₁, h₂⟩ := h (j + 1) (Nat.succ_pos j) le_rfl
    rw [pow_succ', Perm.mul_apply, ih fun l h0 hl => h l h0 (hl.trans (Nat.le_succ j)),
      Perm.mul_apply, pow_succ', Perm.mul_apply, swap_apply_of_ne_of_ne] <;>
      rw [← Perm.mul_apply, ← pow_succ'] <;> assumption

/-- Two cycles become one. -/
theorem sameCycle_swap_mul_of_not_sameCycle (hne : ¬σ.SameCycle x y)
    (hper : ∃ j : ℕ, 0 < j ∧ (σ ^ j) x = x) : (swap x y * σ).SameCycle x y := by
  obtain ⟨h0, heq⟩ := Nat.find_spec hper
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hper = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  refine ⟨(j + 1 : ℕ), ?_⟩
  rw [zpow_natCast, pow_succ', Perm.mul_apply, swap_mul_pow_apply fun l hl hlj => ⟨fun h => ?_,
      fun h => hne ⟨(l : ℤ), by rwa [zpow_natCast]⟩⟩,
    Perm.mul_apply, show σ ((σ ^ j) x) = x by rw [← Perm.mul_apply, ← pow_succ', ← hj, heq],
    swap_apply_left]
  exact Nat.find_min hper (by omega) ⟨hl, h⟩

/-- One cycle becomes two. -/
theorem not_sameCycle_swap_mul (hxy : x ≠ y) (hj : ∃ j : ℕ, (σ ^ j) x = y) :
    ¬(swap x y * σ).SameCycle x y := by
  have heq := Nat.find_spec hj
  obtain ⟨j, hj'⟩ : ∃ j, Nat.find hj = j + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.find hj) with h | h
    · rw [h] at heq
      exact absurd heq hxy
    · exact ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  have hmin : ∀ l, 0 < l → l ≤ j → (σ ^ l) x ≠ x ∧ (σ ^ l) x ≠ y := fun l hl hlj =>
    ⟨fun h => Nat.find_min hj (show j + 1 - l < Nat.find hj by omega) (by
      conv_rhs => rw [← heq, hj', show j + 1 = j + 1 - l + l by omega, pow_add, Perm.mul_apply, h]),
      Nat.find_min hj (by omega)⟩
  have hfix : ((swap x y * σ) ^ (j + 1)) x = x := by
    rw [pow_succ', Perm.mul_apply, swap_mul_pow_apply hmin, Perm.mul_apply,
      show σ ((σ ^ j) x) = y by rw [← Perm.mul_apply, ← pow_succ', ← hj', heq], swap_apply_right]
  rintro ⟨z, hz⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (J : ℤ) = z % ((j + 1 : ℕ) : ℤ) :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))⟩
  have hlt : J < j + 1 := by
    have := Int.emod_lt_of_pos z (show (0 : ℤ) < ((j + 1 : ℕ) : ℤ) by omega)
    omega
  rw [← Int.emod_add_mul_ediv z ((j + 1 : ℕ) : ℤ), zpow_add, zpow_mul, Perm.mul_apply,
    zpow_natCast, Perm.zpow_apply_eq_self_of_apply_eq_self hfix, ← hJ, zpow_natCast,
    swap_mul_pow_apply fun l hl hlJ => hmin l hl (by omega)] at hz
  rcases Nat.eq_zero_or_pos J with rfl | hJ0
  · exact hxy hz
  · exact (hmin J hJ0 (by omega)).2 hz

end Perm

namespace Config

variable {C : Config} {u v w : List (ℕ × Bool)} {i m : ℕ} {s : Bool}

/-- A word maps exactly the positions below `k` below `k`. -/
theorem wordPerm_lt_iff' {k : ℕ} (hw : IsWordOn k w) {p : ℕ} : wordPerm w p < k ↔ p < k := by
  refine ⟨fun h => ?_, wordPerm_lt hw⟩
  by_contra hp
  rw [wordPerm_eq_self hw (not_lt.1 hp)] at h
  exact hp h

/-- The class of a position, none above the configuration. -/
def labBelow (C : Config) (p : ℕ) : Option ℕ := if p < C.k then some (C.lab p) else none

/-- The cycles of a word on the positions stay on them and keep invariant labels. -/
theorem lt_and_lab_eq_of_sameCycle (hw : IsWordOn C.k w)
    (hf : ∀ p < C.k, C.lab (wordPerm w p) = C.lab p) {p q : ℕ} (hp : p < C.k)
    (h : (wordPerm w).SameCycle p q) : q < C.k ∧ C.lab q = C.lab p := by
  have hinv : ∀ r, C.labBelow (wordPerm w r) = C.labBelow r := fun r => by
    by_cases hr : r < C.k
    · simp [labBelow, hr, wordPerm_lt hw hr, hf r hr]
    · simp [labBelow, hr, mt (wordPerm_lt_iff' hw).1 hr]
  have := eq_of_sameCycle hinv h
  simp only [labBelow, hp, if_true] at this
  split_ifs at this with hq
  exact ⟨hq, Option.some.inj this⟩

/-- Deleting a letter exchanges the two strands above it. -/
theorem wordPerm_delete (u v : List (ℕ × Bool)) (i : ℕ) (s : Bool) :
    wordPerm (u ++ (i, s) :: v) =
      swap (wordPerm u i) (wordPerm u (i + 1)) * wordPerm (u ++ v) := by
  rw [wordPerm_append, wordPerm_append, wordPerm_cons, ← mul_assoc, ← mul_assoc,
    show swapPos (i, s).1 = swap i (i + 1) from rfl, mul_swap_eq_swap_mul]

/-- What deleting a letter of a valid configuration means for its positions. -/
theorem IsValid.delete (hC : C.IsValid) (hw : C.word = u ++ (i, s) :: v) :
    IsWordOn C.k (u ++ v) ∧ wordPerm u i < C.k ∧ wordPerm u (i + 1) < C.k ∧
      wordPerm u i ≠ wordPerm u (i + 1) ∧
      wordPerm (u ++ v) = swap (wordPerm u i) (wordPerm u (i + 1)) * wordPerm C.word := by
  have h := hC.isWordOn
  rw [hw, isWordOn_append, isWordOn_cons] at h
  obtain ⟨hu, hi, hv⟩ := h
  refine ⟨isWordOn_append.2 ⟨hu, hv⟩, wordPerm_lt hu (Nat.lt_of_succ_lt hi), wordPerm_lt hu hi,
    fun e => absurd ((wordPerm u).injective e) (by omega), ?_⟩
  rw [hw, wordPerm_delete, ← mul_assoc, swap_mul_self, one_mul]

/-- Changing the sign of a letter keeps validity. -/
theorem IsValid.withWord_flip (hC : C.IsValid) (h : SignFlip C.word w) :
    (C.withWord w).IsValid := by
  generalize hw : C.word = w₀ at h
  cases h with
  | flip u v i b =>
    have hon : IsWordOn C.k (u ++ (i, !b) :: v) := by
      have h := hC.isWordOn
      rw [hw, isWordOn_append, isWordOn_cons] at h
      exact isWordOn_append.2 ⟨h.1, isWordOn_cons.2 h.2⟩
    have hp : wordPerm (u ++ (i, !b) :: v) = wordPerm C.word := by
      rw [hw, wordPerm_delete, wordPerm_delete]
    refine ⟨hon, fun p hp' => ?_, fun p hp' q hq e hm => ?_⟩
    · show C.lab (wordPerm (u ++ (i, !b) :: v) p) = C.lab p
      rw [hp]
      exact hC.lab_perm p hp'
    · show (wordPerm (u ++ (i, !b) :: v)).SameCycle p q
      rw [hp]
      exact hC.sameCycle p hp' q hq e hm

/-- Deleting a letter between bundles of one class keeps the classes on the cycles. -/
theorem IsValid.lab_perm_delete (hC : C.IsValid) (hw : C.word = u ++ (i, s) :: v)
    (hab : C.lab (wordPerm u i) = C.lab (wordPerm u (i + 1))) :
    ∀ p < C.k, C.lab (wordPerm (u ++ v) p) = C.lab p := by
  obtain ⟨-, -, -, -, hperm⟩ := hC.delete hw
  intro p hp
  rw [hperm, Perm.mul_apply, ← hC.lab_perm p hp, swap_apply_def]
  split_ifs with h₁ h₂
  · rw [← hab, h₁]
  · rw [hab, h₂]
  · rfl

/-- **Merging two classes at a crossing.** -/
theorem IsValid.merge (hC : C.IsValid) (hw : C.word = u ++ (i, s) :: v) {a b : ℕ} {μ : Bool}
    (ha : sizesAfter u C.lab i = a) (hb : sizesAfter u C.lab (i + 1) = b)
    (hab : a ≠ b ∨ μ = false) (hm : C.marked a = μ ∧ C.marked b = μ) :
    (C.merge u v a b μ).IsValid ∧
    (C.merge u v a b μ).classes = (if a = b then C.classes else C.classes.erase b) ∧
    (∀ n, (C.merge u v a b μ).strands n (C.merge u v a b μ).classes = C.strands n C.classes) ∧
    (C.merge u v a b μ).markedPositions = C.markedPositions := by
  obtain ⟨hon, hx, hy, -, hperm⟩ := hC.delete hw
  have hπ : wordPerm C.word = swap (wordPerm u i) (wordPerm u (i + 1)) * wordPerm (u ++ v) := by
    rw [hw, wordPerm_delete]
  rw [sizesAfter_eq, Function.comp_apply] at ha hb
  generalize hX : wordPerm u i = x at ha hx hperm hπ
  generalize hY : wordPerm u (i + 1) = y at hb hy hperm hπ
  have hlab : ∀ p, (C.merge u v a b μ).lab p = if C.lab p = b then a else C.lab p := fun _ => rfl
  have hmark : ∀ p, (C.merge u v a b μ).marked ((C.merge u v a b μ).lab p) =
      C.marked (C.lab p) := fun p => by
    show (if (C.merge u v a b μ).lab p = a then μ else C.marked ((C.merge u v a b μ).lab p)) = _
    rw [hlab]
    by_cases h : C.lab p = b
    · rw [if_pos h, if_pos rfl, h, hm.2]
    · rw [if_neg h]
      split_ifs with h'
      · rw [h', hm.1]
      · rfl
  have hperm_lab : ∀ p < C.k,
      (C.merge u v a b μ).lab (wordPerm (u ++ v) p) = (C.merge u v a b μ).lab p := fun p hp => by
    rw [hlab, hlab, hperm, Perm.mul_apply, swap_apply_def, ← hC.lab_perm p hp]
    split_ifs with h₁ h₂ <;> simp_all
  refine ⟨⟨hon, hperm_lab, fun p hp q hq e hmk => ?_⟩, ?_, fun n => ?_, ?_⟩
  · change p < C.k at hp
    change q < C.k at hq
    rw [hmark] at hmk
    rw [hlab, hlab] at e
    show (wordPerm (u ++ v)).SameCycle p q
    by_cases hne : a = b
    · obtain rfl : μ = false := hab.resolve_left (not_not.2 hne)
      subst hne
      have hpa : C.lab p ≠ a := fun h => by
        rw [h, hm.1] at hmk
        exact Bool.noConfusion hmk
      have hqp : C.lab p = C.lab q := by
        rw [if_neg hpa] at e
        split_ifs at e with h
        · exact absurd e hpa
        · exact e
      have hf : ∀ r < C.k, C.lab (wordPerm (u ++ v) r) = C.lab r := fun r hr => by
        refine hC.lab_perm_delete hw ?_ r hr
        rw [hX, hY, ha, hb]
      have hcyc := hC.sameCycle p hp q hq hqp hmk
      rw [hπ] at hcyc
      refine (sameCycle_or_of_sameCycle_swap_mul hcyc).resolve_right fun h => ?_
      rcases h.1 with h | h
      · exact hpa ((lt_and_lab_eq_of_sameCycle hon hf hp h).2.symm.trans ha)
      · exact hpa ((lt_and_lab_eq_of_sameCycle hon hf hp h).2.symm.trans hb)
    · have hxy' : ¬(wordPerm C.word).SameCycle x y := fun h => hne (by
        rw [← ha, ← hb, (lt_and_lab_eq_of_sameCycle hC.isWordOn hC.lab_perm hx h).2])
      obtain ⟨j, hj⟩ := exists_pow_wordPerm_eq hC.isWordOn (wordPerm_lt hC.isWordOn hx) hx
        (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _))
      have hσ : (wordPerm (u ++ v)).SameCycle x y := hperm ▸
        sameCycle_swap_mul_of_not_sameCycle hxy'
          ⟨j + 1, Nat.succ_pos j, by rwa [pow_succ, Perm.mul_apply]⟩
      have hlift : ∀ {p' q' : ℕ}, (wordPerm C.word).SameCycle p' q' →
          (wordPerm (u ++ v)).SameCycle p' q' := fun h => by
        rw [hπ] at h
        rcases sameCycle_or_of_sameCycle_swap_mul h with h | ⟨h₁, h₂⟩
        · exact h
        exact (h₁.elim id (·.trans hσ.symm)).trans (h₂.elim id (·.trans hσ.symm)).symm
      by_cases h : C.lab p = C.lab q
      · exact hlift (hC.sameCycle p hp q hq h hmk)
      obtain ⟨hpm, hqm⟩ : (C.lab p = a ∨ C.lab p = b) ∧ (C.lab q = a ∨ C.lab q = b) := by
        split_ifs at e with h₁ h₂ h₂
        · exact ⟨.inr h₁, .inr h₂⟩
        · exact ⟨.inr h₁, .inl e.symm⟩
        · exact ⟨.inl e, .inr h₂⟩
        · exact absurd e h
      obtain rfl : μ = true := by rcases hpm with h | h <;> rw [h] at hmk <;> simp_all
      have hto : ∀ r < C.k, C.lab r = a ∨ C.lab r = b → (wordPerm (u ++ v)).SameCycle r x := by
        rintro r hr (h | h)
        · exact hlift (hC.sameCycle r hr x hx (h.trans ha.symm) (by rw [h, hm.1]))
        · exact (hlift (hC.sameCycle r hr y hy (h.trans hb.symm) (by rw [h, hm.2]))).trans hσ.symm
      exact (hto p hp hpm).trans (hto q hq hqm).symm
  · ext d
    simp only [classes, Finset.mem_image, Finset.mem_range, hlab]
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases hab' : a = b <;> by_cases h : C.lab p = b <;>
        simp only [hab', h, if_true, if_false, Finset.mem_erase, Finset.mem_image,
          Finset.mem_range]
      · exact ⟨y, hy, hb⟩
      · exact ⟨p, hp, rfl⟩
      · exact ⟨hab', x, hx, ha⟩
      · exact ⟨h, p, hp, rfl⟩
    · intro hd
      obtain ⟨hdb, p, hp, rfl⟩ : (a = b ∨ d ≠ b) ∧ ∃ p < C.k, C.lab p = d := by
        split_ifs at hd with h <;>
          simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range] at hd
        · exact ⟨.inl h, hd⟩
        · exact ⟨.inr hd.1, hd.2⟩
      refine ⟨p, hp, ?_⟩
      split_ifs with h
      · exact (hdb.resolve_right (not_not.2 h)).trans h.symm
      · rfl
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p < C.k := Finset.mem_range.1 hp
    have h₁ : p < (C.merge u v a b μ).k ∧ (C.merge u v a b μ).lab p ∈ (C.merge u v a b μ).classes :=
      ⟨hp', (C.merge u v a b μ).lab_mem_classes hp'⟩
    have h₂ : p < C.k ∧ C.lab p ∈ C.classes := ⟨hp', C.lab_mem_classes hp'⟩
    simp only [sizes, h₁, h₂, and_self, if_true, hmark]
  · exact congrArg Finset.card (Finset.filter_congr fun p _ => by rw [hmark])

open Classical in
/-- **Cutting a marked class at a crossing with itself.** -/
theorem IsValid.split (hC : C.IsValid) (hw : C.word = u ++ (i, s) :: v) {a c : ℕ}
    (ha : sizesAfter u C.lab i = a) (hb : sizesAfter u C.lab (i + 1) = a)
    (hm : C.marked a = true) (hc : c ∉ C.classes) :
    (C.split u v (wordPerm u (i + 1)) c).IsValid ∧
    (C.split u v (wordPerm u (i + 1)) c).classes = insert c C.classes ∧
    (∀ n, (C.split u v (wordPerm u (i + 1)) c).strands n
      (C.split u v (wordPerm u (i + 1)) c).classes = C.strands n C.classes) ∧
    (C.split u v (wordPerm u (i + 1)) c).markedPositions = C.markedPositions := by
  obtain ⟨hon, hx, hy, hxy, hperm⟩ := hC.delete hw
  have hπ : wordPerm C.word = swap (wordPerm u i) (wordPerm u (i + 1)) * wordPerm (u ++ v) := by
    rw [hw, wordPerm_delete]
  rw [sizesAfter_eq, Function.comp_apply] at ha hb
  generalize hX : wordPerm u i = x at ha hx hxy hperm hπ
  generalize hY : wordPerm u (i + 1) = y at hb hy hxy hperm hπ
  have hf := hC.lab_perm_delete hw (by rw [hX, hY, ha, hb])
  have hlab : ∀ p, (C.split u v y c).lab p =
      if (wordPerm (u ++ v)).SameCycle p y then c else C.lab p := fun _ => rfl
  have hpc : ∀ p < C.k, C.lab p ≠ c := fun p hp h => hc (h ▸ C.lab_mem_classes hp)
  have hyl : ∀ p < C.k, (wordPerm (u ++ v)).SameCycle p y → C.lab p = a := fun p hp h =>
    ((lt_and_lab_eq_of_sameCycle hon hf hp h).2.symm.trans hb)
  have hmark : ∀ p < C.k, (C.split u v y c).marked ((C.split u v y c).lab p) =
      C.marked (C.lab p) := fun p hp => by
    show (if (C.split u v y c).lab p = c then C.marked (C.lab y) else
      C.marked ((C.split u v y c).lab p)) = _
    rw [hlab]
    by_cases h : (wordPerm (u ++ v)).SameCycle p y
    · rw [if_pos h, if_pos rfl, hb, hyl p hp h]
    · rw [if_neg h, if_neg (hpc p hp)]
  have hsep : ¬(wordPerm (u ++ v)).SameCycle x y := hperm ▸
    not_sameCycle_swap_mul hxy (exists_pow_wordPerm_eq hC.isWordOn hx hy
      (hC.sameCycle x hx y hy (ha.trans hb.symm) (by rw [ha, hm])))
  refine ⟨⟨hon, fun p hp => ?_, fun p hp q hq e hmk => ?_⟩, ?_, fun n => ?_, ?_⟩
  · change p < C.k at hp
    show (C.split u v y c).lab (wordPerm (u ++ v) p) = _
    rw [hlab, hlab, hf p hp]
    exact if_congr Perm.sameCycle_apply_left rfl rfl
  · change p < C.k at hp
    change q < C.k at hq
    rw [hmark p hp] at hmk
    rw [hlab, hlab] at e
    show (wordPerm (u ++ v)).SameCycle p q
    split_ifs at e with hpy hqy hqy
    · exact hpy.trans hqy.symm
    · exact absurd e.symm (hpc q hq)
    · exact absurd e (hpc p hp)
    have hcyc := hC.sameCycle p hp q hq e hmk
    rw [hπ] at hcyc
    rcases sameCycle_or_of_sameCycle_swap_mul hcyc with h | ⟨h₁, h₂⟩
    · exact h
    exact (h₁.resolve_right hpy).trans (h₂.resolve_right hqy).symm
  · ext d
    simp only [classes, Finset.mem_insert, Finset.mem_image, Finset.mem_range, hlab]
    constructor
    · rintro ⟨p, hp, rfl⟩
      split_ifs
      · exact .inl rfl
      · exact .inr ⟨p, hp, rfl⟩
    · rintro (rfl | ⟨p, hp, rfl⟩)
      · exact ⟨y, hy, if_pos (Perm.SameCycle.refl _ _)⟩
      by_cases h : (wordPerm (u ++ v)).SameCycle p y
      · exact ⟨x, hx, by rw [if_neg hsep, ha, hyl p hp h]⟩
      · exact ⟨p, hp, if_neg h⟩
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p < C.k := Finset.mem_range.1 hp
    have h₁ : p < (C.split u v y c).k ∧ (C.split u v y c).lab p ∈ (C.split u v y c).classes :=
      ⟨hp', (C.split u v y c).lab_mem_classes hp'⟩
    have h₂ : p < C.k ∧ C.lab p ∈ C.classes := ⟨hp', C.lab_mem_classes hp'⟩
    simp only [sizes, h₁, h₂, and_self, if_true, hmark p hp']
  · exact congrArg Finset.card (Finset.filter_congr fun p hp => by
      rw [hmark p (Finset.mem_range.1 hp)])

/-- Without the last position, a word that avoids it is valid. -/
theorem IsValid.dropTop (hC : C.IsValid) (hk : C.k = m + 1) (hw : IsWordOn m C.word) :
    (C.dropTop C.word).IsValid := by
  have hk' : (C.dropTop C.word).k = m := by simp [Config.dropTop, hk]
  refine ⟨by rw [hk']; exact hw, fun p hp => ?_, fun p hp q hq e hm => ?_⟩ <;>
    rw [hk'] at hp
  · exact hC.lab_perm p (by omega)
  · rw [hk'] at hq
    exact hC.sameCycle p (by omega) q (by omega) e hm

/-- **Without the last position, a word that uses it once is valid after smoothing.** -/
theorem IsValid.dropTop_once (hC : C.IsValid) (hk : C.k = m + 1)
    (hw : C.word = u ++ (m - 1, s) :: v) (hu : IsWordOn m u) (hv : IsWordOn m v) :
    (C.dropTop (u ++ v)).IsValid ∧ (C.dropTop (u ++ v)).classes = C.classes := by
  obtain ⟨-, hx, -, -, hperm⟩ := hC.delete hw
  have hπ : wordPerm C.word =
      swap (wordPerm u (m - 1)) (wordPerm u (m - 1 + 1)) * wordPerm (u ++ v) := by
    rw [hw, wordPerm_delete]
  have hm1 : 1 ≤ m := by
    have := hC.isWordOn (m - 1, s) (by simp [hw])
    simp only [hk] at this
    omega
  have hy : wordPerm u (m - 1 + 1) = m := by
    rw [Nat.sub_add_cancel hm1]
    exact wordPerm_eq_self hu le_rfl
  rw [hy] at hperm hπ
  have hx' : wordPerm u (m - 1) < m := wordPerm_lt hu (by omega)
  generalize hX : wordPerm u (m - 1) = x at hx' hx hperm hπ
  have huv : IsWordOn m (u ++ v) := isWordOn_append.2 ⟨hu, hv⟩
  have hfix : wordPerm (u ++ v) m = m := wordPerm_eq_self huv le_rfl
  have hab : C.lab x = C.lab m := by
    have h := hC.lab_perm m (by omega)
    rwa [hπ, Perm.mul_apply, hfix, swap_apply_right] at h
  have hf := hC.lab_perm_delete hw (by rw [hX, hy, hab])
  have hk' : (C.dropTop (u ++ v)).k = m := by simp [Config.dropTop, hk]
  refine ⟨⟨by rw [hk']; exact huv, fun p hp => ?_, fun p hp q hq e hmk => ?_⟩, ?_⟩
  · rw [hk'] at hp
    exact hf p (by omega)
  · rw [hk'] at hp hq
    show (wordPerm (u ++ v)).SameCycle p q
    have hcyc := hC.sameCycle p (by omega) q (by omega) e hmk
    rw [hπ] at hcyc
    have hno : ∀ r < m, ¬(wordPerm (u ++ v)).SameCycle r m := fun r hr h => by
      obtain ⟨z, hz⟩ := h.symm
      rw [Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hz
      omega
    rcases sameCycle_or_of_sameCycle_swap_mul hcyc with h | ⟨h₁, h₂⟩
    · exact h
    exact (h₁.resolve_right (hno p hp)).trans (h₂.resolve_right (hno q hq)).symm
  · ext d
    simp only [classes, Finset.mem_image, Finset.mem_range, hk', hk]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, by omega, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | rfl
      · exact ⟨p, h, rfl⟩
      · exact ⟨x, hx', hab⟩

end Config

end LMOV.Configuration
