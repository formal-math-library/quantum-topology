/-
The congruence of the cumulants of marked classes with those at level one.
-/
import Canon.Lemmas.LMOV.Configuration.Induction.Bound
import Canon.Lemmas.LMOV.Configuration.LevelOne

/-!
# The congruence with level one

For classes all marked, `m` of them, the cumulant is `n ^ (m - 1)` times the cumulant of single
strands at the powers `s ^ n`, `v ^ n`, up to a multiple of `e ^ (2 m)`; here the latter is
`e ^ (2 (m - 1))` times an element of the ring.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.exists_khat_eq_levelOne`.
-/

noncomputable section

namespace LMOV.Configuration

open Congruence Cable HeckeAlgebraB

variable {R K : Type*} [CommRing R] [Field K] (f : R →+* K) (n e : R)

/-- The element `x` of order `m` and `x₁` agree as the congruence with level one says. -/
def IsMatched (m : ℕ) (x : R) (x₁ : K) : Prop :=
  ∃ y r, x₁ = f (e ^ (2 * (m - 1)) * y) ∧
    x = e ^ (2 * (m - 1)) * (n ^ (m - 1) * y + e ^ 2 * r)

namespace IsMatched

variable {f n e} {m : ℕ} {x x' : R} {x₁ x₁' : K}

theorem zero : IsMatched f n e m 0 0 :=
  ⟨0, 0, by simp, by simp⟩

theorem congr (h : IsMatched f n e m x x₁) (h₁ : x₁ = x₁') : IsMatched f n e m x x₁' :=
  h₁ ▸ h

theorem add (h : IsMatched f n e m x x₁) (h' : IsMatched f n e m x' x₁') :
    IsMatched f n e m (x + x') (x₁ + x₁') := by
  obtain ⟨y, r, rfl, rfl⟩ := h
  obtain ⟨y', r', rfl, rfl⟩ := h'
  exact ⟨y + y', r + r', by rw [← map_add]; ring_nf, by ring⟩

theorem const_mul (c : R) (h : IsMatched f n e m x x₁) :
    IsMatched f n e m (c * x) (f c * x₁) := by
  obtain ⟨y, r, rfl, rfl⟩ := h
  exact ⟨c * y, c * r, by rw [← map_mul]; ring_nf, by ring⟩

theorem sub (h : IsMatched f n e m x x₁) (h' : IsMatched f n e m x' x₁') :
    IsMatched f n e m (x - x') (x₁ - x₁') := by
  simpa [sub_eq_add_neg] using h.add (h'.const_mul (-1))

theorem sum {ι : Type*} {s : Finset ι} {x : ι → R} {x₁ : ι → K}
    (h : ∀ i ∈ s, IsMatched f n e m (x i) (x₁ i)) :
    IsMatched f n e m (∑ i ∈ s, x i) (∑ i ∈ s, x₁ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h i (Finset.mem_cons_self _ _)).add (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

/-- A multiple of `e ^ (2 m)` is matched with zero. -/
theorem of_dvd (hm : 0 < m) (h : e ^ (2 * m) ∣ x) : IsMatched f n e m x 0 := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  refine ⟨0, r, by simp, ?_⟩
  rw [show j + 1 - 1 = j from rfl, Nat.mul_succ, pow_add]
  ring

/-- Products. -/
theorem mul {j j' : ℕ} (hm : j + j' + 1 = m) (h : IsMatched f n e (j + 1) x x₁)
    (h' : IsMatched f n e (j' + 1) x' x₁') : IsMatched f n e m (x * x') (x₁ * x₁') := by
  obtain ⟨y, r, rfl, rfl⟩ := h
  obtain ⟨y', r', rfl, rfl⟩ := h'
  subst hm
  refine ⟨y * y', n ^ j * y * r' + n ^ j' * y' * r + e ^ 2 * r * r', ?_, ?_⟩
  · simp only [Nat.add_sub_cancel, map_mul, map_pow, Nat.mul_add, pow_add]
    ring
  · simp only [Nat.add_sub_cancel, Nat.mul_add, pow_add]
    ring

/-- A crossing of two marked classes. -/
theorem step {j : ℕ} (hm : j + 2 = m) (h : IsMatched f n e (j + 1) x x₁) :
    IsMatched f n e m (n * e ^ 2 * x) (f (e ^ 2) * x₁) := by
  obtain ⟨y, r, rfl, rfl⟩ := h
  subst hm
  refine ⟨y, n * r, ?_, ?_⟩
  · rw [show j + 2 - 1 = j + 1 from rfl, Nat.add_sub_cancel, Nat.mul_succ, pow_add, map_mul,
      map_mul, map_mul]
    ring
  · rw [show j + 2 - 1 = j + 1 from rfl, Nat.add_sub_cancel, Nat.mul_succ, pow_add, pow_succ n]
    ring

/-- One order lower. -/
theorem pred {j : ℕ} (hm : j + 1 = m) (h : IsMatched f n e (j + 2) x x₁) :
    IsMatched f n e m x x₁ := by
  obtain ⟨y, r, rfl, rfl⟩ := h
  subst hm
  refine ⟨e ^ 2 * y, n ^ (j + 1) * y - n ^ j * y + e ^ 2 * r, ?_, ?_⟩
  · rw [show j + 2 - 1 = j + 1 from rfl, Nat.add_sub_cancel, Nat.mul_succ, pow_add]
    ring_nf
  · rw [show j + 2 - 1 = j + 1 from rfl, Nat.add_sub_cancel, Nat.mul_succ, pow_add]
    ring

end IsMatched

namespace Config

variable {f} {P : Setting R} {ys ym : Hk P.s (P.n + P.n)}
  {ya ya' : Hk P.s (P.n + 1)} {yf yf' : Hk P.s P.n} {N : ℕ} {C : Config} {A : Finset ℕ}

/-- The difference `e` at level one. -/
theorem skeinE_levelOne (P : Setting R) :
    skeinE (P.levelOne f).s (P.levelOne f).n = f (skeinE P.s P.n) := by
  simp only [skeinE, Setting.levelOne, pow_one, map_sub]
  rw [← map_pow, ← map_inv]
  rfl

/-- The signs of the kink at level one. -/
theorem cond_v_levelOne (P : Setting R) (σ : Bool) :
    ((cond σ (P.levelOne f).v⁻¹ (P.levelOne f).v ^ (P.levelOne f).n : Kˣ) : K) =
      f ((cond σ P.v⁻¹ P.v ^ P.n : Rˣ) : R) := by
  cases σ <;> simp [Setting.levelOne]

/-- Bundles of single strands have no more strands. -/
theorem strands_one_le (C : Config) {n : ℕ} (hn : 0 < n) (S : Finset ℕ) :
    C.strands 1 S ≤ C.strands n S :=
  Finset.sum_le_sum fun p _ => by unfold sizes; split_ifs <;> omega

/-- The matching for a configuration. -/
def IsLevelOne (f : R →+* K) (P : Setting R) (N : ℕ) (C : Config) : Prop :=
  ∀ A ⊆ C.classes, (∀ c ∈ A, C.marked c = true) → A.Nonempty →
    IsMatched f (P.n : R) (skeinE P.s P.n) A.card (C.khat P N A) (C.khat (P.levelOne f) N A)

/-- A change of a positive sign keeps the congruence. -/
theorem flip_isMatched (hn : 0 < P.n) (hP : P.IsStandard)
    (hL : P.HasLocal ys ym ya ya' yf yf')
    {ya₁ ya₁' : Hk (P.levelOne f).s ((P.levelOne f).n + 1)}
    (hQL : (P.levelOne f).HasLocal 0 0 ya₁ ya₁' 0 0) (hC : C.IsValid)
    (hN : C.strands P.n C.classes ≤ N) {u v : List (ℕ × Bool)} {i : ℕ}
    (hw : C.word = u ++ (i, true) :: v)
    (IH : ∀ C' : Config, C'.IsValid → C'.strands P.n C'.classes ≤ N → C'.Smaller C →
      IsLevelOne f P N C')
    (hA : A ⊆ C.classes) (hpure : ∀ c ∈ A, C.marked c = true) :
    IsMatched f (P.n : R) (skeinE P.s P.n) A.card
      (C.khat P N A - (C.withWord (u ++ (i, false) :: v)).khat P N A)
      (C.khat (P.levelOne f) N A -
        (C.withWord (u ++ (i, false) :: v)).khat (P.levelOne f) N A) := by
  have hN₁ : C.strands (P.levelOne f).n C.classes ≤ N := (C.strands_one_le hn _).trans hN
  obtain ⟨a, ha⟩ : ∃ a, sizesAfter u C.lab i = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, sizesAfter u C.lab (i + 1) = b := ⟨_, rfl⟩
  by_cases hab : a ∈ A ∧ b ∈ A
  swap
  · rw [khat_flip_of_notMem hC hN hw (by rw [ha, hb]; exact hab),
      khat_flip_of_notMem hC hN₁ hw (by rw [ha, hb]; exact hab), sub_self, sub_self]
    exact IsMatched.zero
  obtain ⟨haA, hbA⟩ := hab
  have hlen : (u ++ v).length < C.word.length := by simp [hw]
  have hma := hpure a haA
  have hmb := hpure b hbA
  have hcard := markedCount_eq_card hpure
  have hbd : ∀ C' : Config, C'.IsValid → C'.strands P.n C'.classes ≤ N → C'.Smaller C →
      IsBounded P N C' := fun C' h h' _ => isBounded hP hL C' h h'
  rcases eq_or_ne a b with rfl | hne
  · obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset C.classes
    obtain ⟨E, hE, -, hΔ⟩ := khat_flip_self hL hC hN hA hw ha hb haA hma hc
    obtain ⟨E₁, -, hE₁, hΔ₁⟩ := khat_flip_self hQL hC hN₁ hA hw ha hb haA hma hc
    rw [hE₁ rfl, mul_zero, add_zero] at hΔ₁
    obtain ⟨hv, hcl, hst, hmp⟩ := hC.split hw ha hb hma hc
    have hIH := IH _ hv (by rw [hst]; exact hN) (Or.inr ⟨hmp.le, Or.inr ⟨le_rfl, hlen⟩⟩)
    generalize hC₀ : C.split u v (wordPerm u (i + 1)) c = C₀ at hΔ hΔ₁ hcl hIH
    have hmc : ∀ d ∈ A, C₀.marked d = true := fun d hd => by
      rw [← hC₀]
      exact (split_marked (c := d) (d := c) fun h => hc (h ▸ hA hd)).trans (hpure d hd)
    have hcc : C₀.marked c = true := by
      rw [← hC₀, split_marked_self, show C.lab (wordPerm u (i + 1)) = a by
        rw [← hb, sizesAfter_eq]; rfl, hma]
    have hcA : c ∉ A := fun h => hc (hA h)
    obtain ⟨j, hj⟩ : ∃ j, A.card = j + 1 :=
      ⟨A.card - 1, by have := Finset.card_pos.2 ⟨a, haA⟩; omega⟩
    have hfirst : IsMatched f (P.n : R) (skeinE P.s P.n) A.card (C₀.khat P N (insert c A))
        (C₀.khat (P.levelOne f) N (insert c A)) := by
      have := hIH (insert c A) (by rw [hcl]; exact Finset.insert_subset_insert _ hA)
        (Finset.forall_mem_insert _ _ _ |>.2 ⟨hcc, hmc⟩) (Finset.insert_nonempty _ _)
      rw [Finset.card_insert_of_notMem hcA, hj] at this
      exact this.pred hj.symm
    have hprod : ∀ T ∈ (A.erase a).powerset, IsMatched f (P.n : R) (skeinE P.s P.n) A.card
        (C₀.khat P N (insert a T) * C₀.khat P N (insert c (A.erase a \ T)))
        (C₀.khat (P.levelOne f) N (insert a T) *
          C₀.khat (P.levelOne f) N (insert c (A.erase a \ T))) := by
      intro T hT
      rw [Finset.mem_powerset] at hT
      have haT : a ∉ T := fun h => Finset.notMem_erase a A (hT h)
      have hTA : T ⊆ A := hT.trans (Finset.erase_subset _ _)
      have hDA : A.erase a \ T ⊆ A := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
      have hcD : c ∉ A.erase a \ T := fun h => hcA (hDA h)
      have h1 := hIH (insert a T) (by
          rw [hcl]
          exact (Finset.insert_subset haA hTA).trans (hA.trans (Finset.subset_insert _ _)))
        (Finset.forall_mem_insert _ _ _ |>.2 ⟨hmc a haA, fun d hd => hmc d (hTA hd)⟩)
        (Finset.insert_nonempty _ _)
      have h2 := hIH (insert c (A.erase a \ T)) (by
          rw [hcl]
          exact Finset.insert_subset_insert _ (hDA.trans hA))
        (Finset.forall_mem_insert _ _ _ |>.2 ⟨hcc, fun d hd => hmc d (hDA hd)⟩)
        (Finset.insert_nonempty _ _)
      rw [Finset.card_insert_of_notMem haT] at h1
      rw [Finset.card_insert_of_notMem hcD] at h2
      refine IsMatched.mul ?_ h1 h2
      have := Finset.card_erase_of_mem haA
      have := Finset.card_le_card hT
      rw [Finset.card_sdiff_of_subset hT]
      omega
    rw [hΔ, hΔ₁]
    refine ((hfirst.add (IsMatched.sum hprod)).add (IsMatched.of_dvd (by omega) ?_)).congr ?_
    · rw [show 2 * A.card = 2 + 2 * (C.markedCount A - 1) by omega, pow_add]
      exact mul_dvd_mul_left _ (hE.dvd hbd)
    · rw [add_zero]
  · obtain ⟨E, hE, -, hΔ⟩ := khat_flip_mixed hL hC hN hA hw ha hb haA hbA hma hmb hne
    obtain ⟨E₁, -, hE₁, hΔ₁⟩ := khat_flip_mixed hQL hC hN₁ hA hw ha hb haA hbA hma hmb hne
    rw [hE₁ rfl, mul_zero, add_zero, skeinE_levelOne,
      show ((P.levelOne f).n : K) = 1 from Nat.cast_one, one_mul, ← map_pow] at hΔ₁
    obtain ⟨hv, hcl, hst, hmp⟩ := hC.merge hw ha hb (Or.inl hne) ⟨hma, hmb⟩
    rw [if_neg hne] at hcl
    have hm := two_le_markedCount haA hbA hma hmb hne
    have h := IH _ hv (by rw [hst]; exact hN) (Or.inr ⟨hmp.le, Or.inr ⟨le_rfl, hlen⟩⟩)
      (A.erase b) (by rw [hcl]; exact Finset.erase_subset_erase _ hA)
      (fun c hc => (merge_marked hma c).trans (hpure c (Finset.mem_of_mem_erase hc)))
      ⟨a, Finset.mem_erase.2 ⟨hne, haA⟩⟩
    rw [Finset.card_erase_of_mem hbA, show A.card - 1 = A.card - 2 + 1 by omega] at h
    rw [hΔ, hΔ₁]
    refine ((h.step (by omega)).add (IsMatched.of_dvd (by omega) ?_)).congr ?_
    · rw [show 2 * A.card = 4 + 2 * (C.markedCount A - 2) by omega, pow_add]
      exact mul_dvd_mul_left _ (hE.dvd hbd)
    · rw [add_zero]

/-- **The congruence with level one.** -/
theorem isLevelOne (hn : 0 < P.n) (hP : P.IsStandard) (hL : P.HasLocal ys ym ya ya' yf yf')
    (hQ : (P.levelOne f).IsStandard) {ya₁ ya₁' : Hk (P.levelOne f).s ((P.levelOne f).n + 1)}
    (hQL : (P.levelOne f).HasLocal 0 0 ya₁ ya₁' 0 0) :
    ∀ C : Config, C.IsValid → C.strands P.n C.classes ≤ N → IsLevelOne f P N C := by
  refine descent_induction ?_ ?_ ?_ ?_ ?_
  · intro C hk A hA _ hne
    obtain ⟨c, hc⟩ := hne
    have := hA hc
    simp [classes, hk] at this
  · intro C w hC hN h ih A hA hpure hne
    rw [← khat_withWord_move P hC h hN A,
      ← khat_withWord_move (P.levelOne f) hC h ((C.strands_one_le hn _).trans hN) A]
    exact ih A hA hpure hne
  · intro C u v i σ hC hN hw IH ih A hA hpure hne
    have h0 := ih A hA hpure hne
    cases σ
    · have hC' : (C.withWord (u ++ (i, true) :: v)).IsValid :=
        hC.withWord_flip (hw ▸ .flip u v i false)
      have h1 := flip_isMatched (C := C.withWord (u ++ (i, true) :: v)) hn hP hL hQL hC' hN rfl
        (fun C' hC'' hN'' h => IH C' hC'' hN'' (h.imp_right (And.imp_right (Or.imp_right
          (And.imp_right fun h => by simpa [withWord, hw] using h))))) hA hpure
      rw [show (C.withWord (u ++ (i, true) :: v)).withWord (u ++ (i, false) :: v) = C by
        rw [← hw]; rfl] at h1
      simpa using h0.sub h1
    · simpa using h0.add (flip_isMatched hn hP hL hQL hC hN hw IH hA hpure)
  · intro C m u v σ hC hN hk hw hu hv IH A hA hpure hne
    obtain ⟨hval, hcl⟩ := hC.dropTop_once hk hw hu hv
    have h0 := IH _ hval ((C.strands_dropTop_le _ _).trans hN) (smaller_dropTop hk _) A
      (hcl ▸ hA) hpure hne
    have hN₁ := (C.strands_one_le hn _).trans hN
    by_cases ha : C.lab m ∈ A
    swap
    · rw [khat_kink_of_notMem hP hC hk hN hw hu hv ha,
        khat_kink_of_notMem hQ hC hk hN₁ hw hu hv ha]
      exact h0
    have hm := hpure _ ha
    obtain ⟨E, hE, -, hk₀⟩ := khat_kink_marked hP hL hC hk hN hA hw hu hv ha hm
    obtain ⟨E₁, -, hE₁, hk₁⟩ := khat_kink_marked hQ hQL hC hk hN₁ hA hw hu hv ha hm
    rw [hE₁ rfl rfl, mul_zero, add_zero, cond_v_levelOne] at hk₁
    rw [hk₀, hk₁]
    have hpos : 0 < A.card := hne.card_pos
    have hcard := markedCount_eq_card hpure
    refine IsMatched.const_mul _ ((h0.add (IsMatched.of_dvd hpos ?_)).congr (add_zero _))
    rw [show 2 * A.card = 2 + 2 * (C.markedCount A - 1) by omega, pow_add]
    exact mul_dvd_mul_left _ (hE.dvd fun C' h h' _ => isBounded hP hL C' h h')
  · intro C m hC hN hk hw IH A hA hpure hne
    have hN₁ := (C.strands_one_le hn _).trans hN
    by_cases ha : C.lab m ∈ A
    swap
    · rw [khat_free_of_notMem hk hN hw ha, khat_free_of_notMem hk hN₁ hw ha]
      exact IH _ (hC.dropTop hk hw) ((C.strands_dropTop_le _ _).trans hN) (smaller_dropTop hk _)
        A (subset_classes_dropTop hk hA (Or.inl ha) _) hpure hne
    have hm := hpure _ ha
    have hp : ∀ p < m, C.lab p ≠ C.lab m := by
      intro p hp hpm
      have h := hC.sameCycle m (by omega) p (by omega) hpm.symm hm
      have hfix : wordPerm C.word m = m := by
        have := sizesAfter_apply_of_le (α := ℕ) hw id (le_refl m)
        rwa [sizesAfter_eq] at this
      obtain ⟨z, hz⟩ := h
      rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hz
      omega
    rcases eq_or_ne A {C.lab m} with rfl | hAne
    · rw [khat_free_singleton hL hk hN hw hp hm,
        khat_free_singleton hQL hk hN₁ hw hp hm]
      refine ⟨((P.v⁻¹ ^ P.n : Rˣ) : R) - ((P.v ^ P.n : Rˣ) : R), 0, ?_, ?_⟩
      · simp [Setting.levelOne, map_sub]
      · simp
    · rw [khat_free_of_forall_ne hk hN hw ha hp hAne,
        khat_free_of_forall_ne hk hN₁ hw ha hp hAne]
      exact IsMatched.zero

/-- **For marked classes the cumulant is `n ^ (m - 1)` times that at level one, modulo
`e ^ (2 m)`.** -/
theorem exists_khat_eq_levelOne (hn : 0 < P.n) (hP : P.IsStandard)
    (hL : P.HasLocal ys ym ya ya' yf yf') (he : f (skeinE P.s P.n) ≠ 0)
    (hv : (f P.v ^ P.n) ^ 2 ≠ 1) (hC : C.IsValid)
    (hN : C.strands P.n C.classes ≤ N) (hA : A ⊆ C.classes)
    (h : ∀ c ∈ A, C.marked c = true) (hne : A.Nonempty) :
    ∃ y r : R, C.khat (P.levelOne f) N A = f (skeinE P.s P.n ^ (2 * (A.card - 1)) * y) ∧
      C.khat P N A = skeinE P.s P.n ^ (2 * (A.card - 1)) *
        ((P.n : R) ^ (A.card - 1) * y + skeinE P.s P.n ^ 2 * r) :=
  isLevelOne hn hP hL (P.levelOne_isStandard f he hv) (P.levelOne_hasLocal f he) C hC hN A hA h hne

end Config

end LMOV.Configuration
