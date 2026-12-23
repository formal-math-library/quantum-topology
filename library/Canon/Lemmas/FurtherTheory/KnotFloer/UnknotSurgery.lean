/-
The surgeries on the unknot: the homology of the cones for every coefficient.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.SmallKnots
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeLabels

/-!
# Surgeries on the unknot

For every coefficient `p / q ≠ 0` and every residue `i` modulo `p` the homology of the surgery cone
of the unknot with the labels `⌊(i + p k) / q⌋` is the tower `T⁺`, the Floer homology of a lens
space in one of its `Spin^c` structures.

## Main definitions

* `FurtherTheory.SurgeryCone.TowerModule`: the module `T⁺`.

## Main results

* `FurtherTheory.SurgeryCone.exists_equiv_unknot_of_pos`,
  `FurtherTheory.SurgeryCone.exists_equiv_unknot_of_neg`: the homology with its degrees.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology KnotFloer KnotFloer.SurgeryFormula
  KnotFloer.PlusCone
open scoped Polynomial

namespace FurtherTheory.SurgeryCone

/-- The tower `T⁺`: the module over `F₂[U]` with a basis `0, 1, 2, …` in which `U` carries `n + 1`
to `n` and `0` to zero. -/
abbrev TowerModule : Type :=
  Module.AEval' (lowering Nat.ppred)

section Labels

variable {s : ℤ → ℤ} (P : TowerCone unknotComplex s)

/-- The labels of a level in a cone of the unknot. -/
theorem mem_labels_unknot (n R : ℤ) : n ∈ P.labels R ↔ P.σ n ≤ R ∨ P.σ (n + 1) ≤ R := by
  show -vee unknotComplex (s n) ≤ R - P.σ n ↔ _
  rw [vee_unknotComplex, P.σ_succ]
  omega

/-- The shifts grow at least as fast as a lower bound of the labels. -/
theorem add_mul_le_shift {c m n : ℤ} (hmn : m ≤ n) (h : ∀ k, m ≤ k → k < n → c ≤ s k) :
    P.σ m + c * (n - m) ≤ P.σ n := by
  induction n, hmn using Int.leInduction with
  | base => simp
  | succ n hn ih =>
    have h1 := h n hn (lt_add_one n)
    have h2 := ih fun k hk hkn => h k hk (hkn.trans (lt_add_one n))
    rw [P.σ_succ]
    linarith

/-- The shifts grow at most as fast as an upper bound of the labels. -/
theorem shift_le_add_mul {c m n : ℤ} (hmn : m ≤ n) (h : ∀ k, m ≤ k → k < n → s k ≤ c) :
    P.σ n ≤ P.σ m + c * (n - m) := by
  induction n, hmn using Int.leInduction with
  | base => simp
  | succ n hn ih =>
    have h1 := h n hn (lt_add_one n)
    have h2 := ih fun k hk hkn => h k hk (hkn.trans (lt_add_one n))
    rw [P.σ_succ]
    linarith

end Labels

variable (hC : HasFlipEquivalence unknotComplex) {s : ℤ → ℤ}

/-- The cone of the unknot for labels that change from negative to positive is a tower. -/
theorem exists_equiv_of_ascending (h₀ : ∀ n, 0 ≤ n → 0 ≤ s n) (h₁ : ∀ n < 0, s n ≤ -1) {N : ℤ}
    (h₂ : ∀ n, N ≤ n → 1 ≤ s n) :
    ∃ Φ : coneHomology unknotComplex hC s 1 ≃ₗ[(ZMod 2)[X]] TowerModule,
      ∀ k x, x ∈ coneHomologyDegree unknotComplex hC s 1 k ↔
        (Module.AEval'.of _).symm (Φ x) ∈
          supported (ZMod 2) (ZMod 2) {n : ℕ | 2 * (n : ℤ) = k} := by
  obtain ⟨P, hP⟩ := TowerCone.exists_of_isSphereClass hasSphereColumn_unknotComplex
    fun n => exists_isSphereClass_unknotComplex (s n)
  have hlab := mem_labels_unknot P
  have hup : ∀ n, 0 ≤ n → 0 ≤ P.σ n := fun n hn => by
    simpa [hP] using add_mul_le_shift P (c := 0) hn fun k hk _ => h₀ k hk
  have hdown : ∀ n, n ≤ 0 → -n ≤ P.σ n := fun n hn => by
    have := shift_le_add_mul P (c := -1) hn fun k _ hk => h₁ k hk
    omega
  have hfar : ∀ n, max 0 N ≤ n → n - max 0 N ≤ P.σ n := fun n hn => by
    have := add_mul_le_shift P (c := 1) hn fun k hk _ => h₂ k ((le_max_right 0 N).trans hk)
    have := hup (max 0 N) (le_max_left _ _)
    omega
  have hfin : ∀ R, (P.labels R).Finite := fun R => by
    refine (Set.finite_Icc (-(|R| + 1)) (|R| + max 0 N)).subset fun n hn => ?_
    have h := (hlab n R).1 hn
    have := le_abs_self R
    have := abs_nonneg R
    have := hdown n
    have := hdown (n + 1)
    have := hfar n
    have := hfar (n + 1)
    constructor <;> omega
  have hbot : ∀ R, ∀ n ∈ P.labels R, 0 ≤ R := fun R n hn => by
    have h := (hlab n R).1 hn
    have := hup n
    have := hdown n
    have := hup (n + 1)
    have := hdown (n + 1)
    omega
  obtain ⟨Φ, hΦ⟩ := P.exists_equiv_tower hC (fun R => ⟨-(|R| + 1), by
    have := le_abs_self R
    have := abs_nonneg R
    have := hdown (-(|R| + 1))
    omega⟩) hfin hbot ((hlab 0 0).2 (Or.inl hP.le)) (fun R n hn h => by
      have := (hlab _ _).1 h
      have := h₀ (n + 1) (by omega)
      have := P.σ_succ (n + 1)
      omega) fun R n hn h => by
      have := (hlab _ _).1 h
      have := h₁ n hn
      have := P.σ_succ n
      omega
  exact ⟨Φ, by simpa only [zero_add] using hΦ⟩

/-- The cone of the unknot for labels that change from positive to negative is a tower with odd
degrees. -/
theorem exists_equiv_of_descending (h₀ : ∀ n, 0 ≤ n → s n ≤ 0) (h₁ : ∀ n < 0, 0 ≤ s n) :
    ∃ Φ : coneHomology unknotComplex hC s 1 ≃ₗ[(ZMod 2)[X]] TowerModule,
      ∀ k x, x ∈ coneHomologyDegree unknotComplex hC s 1 k ↔
        (Module.AEval'.of _).symm (Φ x) ∈
          supported (ZMod 2) (ZMod 2) {n : ℕ | 2 * (n : ℤ) - 1 = k} := by
  obtain ⟨P, hP⟩ := TowerCone.exists_of_isSphereClass hasSphereColumn_unknotComplex
    fun n => exists_isSphereClass_unknotComplex (s n)
  have hlab := mem_labels_unknot P
  have hup : ∀ m n, 0 ≤ m → m ≤ n → P.σ n ≤ P.σ m := fun m n hm hn => by
    simpa using shift_le_add_mul P (c := 0) hn fun k hk _ => h₀ k (hm.trans hk)
  have hdown : ∀ m n, n ≤ 0 → m ≤ n → P.σ m ≤ P.σ n := fun m n hn hm => by
    simpa using add_mul_le_shift P (c := 0) hm fun k _ hk => h₁ k (hk.trans_le hn)
  have hmax : IsGreatest (Set.range P.σ) 0 := ⟨⟨0, hP⟩, by
    rintro _ ⟨n, rfl⟩
    rw [← hP]
    exact (le_total 0 n).elim (hup 0 n le_rfl) (hdown n 0 le_rfl)⟩
  have hzero : ∀ R, ∀ f ∈ P.balanced R, f = 0 := fun R f hf => Finsupp.ext fun n => by
    by_contra hn
    have h := (hlab n R).1 (by_contra fun h => hn (hf.1 n h))
    rcases le_or_gt 0 n with h0 | h0
    · have h1 := hup n (n + 1) h0 (by omega)
      exact hn (P.eq_zero_of_up hf fun m hm =>
        (hup (n + 1) _ (by omega) (by omega)).trans (by omega))
    · have h1 := hdown n (n + 1) (by omega) (by omega)
      exact hn (P.eq_zero_of_down hf fun m hm => (hdown _ n h0.le hm).trans (by omega))
  have hbasis : P.IsLevelBasis (fun i : Empty => i.elim) (fun i => i.elim) fun i => i.elim :=
    ⟨fun i => i.elim, fun i => i.elim, fun _ _ _ _ => Subsingleton.elim _ _,
      fun R f hf => ⟨0, zero_mem _, by rw [hzero R f hf, map_zero]⟩⟩
  obtain ⟨Φ, hΦ⟩ := P.exists_equiv_of_isGreatest hC hmax hbasis
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_congr (Equiv.sumEmpty ℕ Empty) (down := Sum.elim
    (fun k : ℕ => k.ppred.map Sum.inl) fun i : Empty => (i.elim : Option Empty).map Sum.inr)
    (down' := Nat.ppred) (by
      rintro (k | i)
      · cases k <;> simp
      · exact i.elim)
  refine ⟨Φ.trans Ψ, fun k x => (hΦ k x).trans (Eq.to_iff ?_ |>.trans (hΨ (Φ x) _))⟩
  congr 2
  ext (n | i)
  · simp
  · exact i.elim

/-- **Surgeries with a positive coefficient on the unknot.**  For `0 ≤ i < p` and `0 < q` the
homology of the cone with the labels `⌊(i + p k) / q⌋` is the tower `T⁺` with its bottom in degree
zero. -/
theorem exists_equiv_unknot_of_pos {p q i : ℤ} (hq : 0 < q) (hi : 0 ≤ i) (hip : i < p) :
    ∃ Φ : coneHomology unknotComplex hC (fun k => (i + p * k) / q) 1 ≃ₗ[(ZMod 2)[X]] TowerModule,
      ∀ k x, x ∈ coneHomologyDegree unknotComplex hC (fun k => (i + p * k) / q) 1 k ↔
        (Module.AEval'.of _).symm (Φ x) ∈
          supported (ZMod 2) (ZMod 2) {n : ℕ | 2 * (n : ℤ) = k} := by
  refine exists_equiv_of_ascending hC (N := q) (fun n hn => Int.ediv_nonneg ?_ hq.le)
    (fun n hn => ?_) fun n hn => (Int.le_ediv_iff_mul_le hq).2 ?_
  · nlinarith
  · have := Int.ediv_lt_of_lt_mul (a := i + p * n) (b := 0) hq (by nlinarith)
    omega
  · nlinarith

/-- **Surgeries with a negative coefficient on the unknot.**  For `p < i ≤ 0` and `0 < q` the
homology of the cone with the labels `⌊(i + p k) / q⌋` is the tower `T⁺` with its bottom in degree
`-1`. -/
theorem exists_equiv_unknot_of_neg {p q i : ℤ} (hq : 0 < q) (hi : i ≤ 0) (hip : p < i) :
    ∃ Φ : coneHomology unknotComplex hC (fun k => (i + p * k) / q) 1 ≃ₗ[(ZMod 2)[X]] TowerModule,
      ∀ k x, x ∈ coneHomologyDegree unknotComplex hC (fun k => (i + p * k) / q) 1 k ↔
        (Module.AEval'.of _).symm (Φ x) ∈
          supported (ZMod 2) (ZMod 2) {n : ℕ | 2 * (n : ℤ) - 1 = k} := by
  refine exists_equiv_of_descending hC (fun n hn => ?_) fun n hn => Int.ediv_nonneg ?_ hq.le
  · refine Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul hq ?_)
    nlinarith
  · nlinarith

end FurtherTheory.SurgeryCone
