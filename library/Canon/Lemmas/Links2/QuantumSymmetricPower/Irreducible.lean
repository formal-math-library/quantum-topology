/-
The quantum symmetric powers of the vector representation are irreducible.
-/
import Canon.Hopf.Irreducible
import Canon.Lemmas.Links2.QuantumSymmetricPower.Values

/-!
# The quantum symmetric powers are irreducible

For `q` not a root of unity the representation of `U_q(gl_N)` on the monomials of degree `n` is
irreducible: an invariant subspace contains a monomial, since the torus tells the monomials apart,
and the exchange operators lead from it to all the others.
-/

namespace Published2.QuantumSymmetricPower

open QuantumGroup

variable {k : Type*} [Field k] {q : kˣ} {N n : ℕ}

/-- For `q` not a root of unity distinct powers of `q` differ. -/
theorem zpow_ne_zpow (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {a b : ℕ} (h : a ≠ b) :
    q ^ (a : ℤ) ≠ q ^ (b : ℤ) := by
  wlog hab : a < b generalizing a b
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hab) h.symm)).symm
  intro e
  refine hq (b - a) (Nat.sub_pos_of_lt hab) ?_
  rw [zpow_natCast, zpow_natCast] at e
  rw [pow_sub _ hab.le, ← e, mul_inv_cancel]

/-- For `q` not a root of unity a quantum integer vanishes only at zero. -/
theorem qInt_ne_zero (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {m : ℕ} (h : m ≠ 0) :
    qInt q (m : ℤ) ≠ 0 := by
  have hv : (q : k) - (q : k)⁻¹ ≠ 0 := fun e => hq 2 two_pos <| by
    rw [pow_two, ← eq_inv_iff_mul_eq_one]
    exact Units.ext (by simpa using sub_eq_zero.1 e)
  rw [Ne, qInt_eq_zero_iff q hv]
  intro e
  refine hq (2 * m) (by omega) ?_
  rw [← e, ← zpow_natCast]
  push_cast
  rfl

/-- A nonzero subspace that the torus preserves contains a monomial. -/
theorem exists_single_mem (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    {W : Submodule k (Finset.finAntidiagonal N n →₀ k)}
    (hW : ∀ μ, ∀ w ∈ W, torus q μ w ∈ W) (h0 : W ≠ ⊥) :
    ∃ a, Finsupp.single a 1 ∈ W := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨m, hm⟩ : ∃ m, w.support.card = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 hw0
    by_cases hs : ∃ b ∈ w.support, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hs
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (Subtype.coe_injective.ne hba)
      -- the torus element at `j`, less its value at `a`, removes `a` from the support
      have hc : ∀ c : Finset.finAntidiagonal N n,
          (torus q (Pi.single j 1) w - ((q ^ (a.1 j : ℤ) : kˣ) : k) • w) c =
            (((q ^ (c.1 j : ℤ) : kˣ) : k) - ((q ^ (a.1 j : ℤ) : kˣ) : k)) * w c := fun c => by
        rw [Finsupp.sub_apply, Finsupp.smul_apply, torus_apply, smul_eq_mul, sub_mul]
        simp [Pi.single_apply]
      refine ih _ ?_ _ (W.sub_mem (hW (Pi.single j 1) w hw)
        (W.smul_mem ((q ^ (a.1 j : ℤ) : kˣ) : k) hw)) (fun h => ?_) rfl
      · rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun c hcs => ?_) |>.2 ⟨a, ha, ?_⟩)
        · rw [Finsupp.mem_support_iff, hc] at hcs
          exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hcs)
        · rw [Finsupp.mem_support_iff, hc, sub_self, zero_mul, not_not]
      · have := hc b
        rw [h, Finsupp.zero_apply, zero_eq_mul, sub_eq_zero] at this
        exact this.elim (fun e => zpow_ne_zpow hq hj (Units.ext e)) (Finsupp.mem_support_iff.1 hb)
    · push Not at hs
      refine ⟨a, ?_⟩
      obtain ⟨hc, e⟩ := Finsupp.support_eq_singleton.1
        (Finset.eq_singleton_iff_unique_mem.2 ⟨ha, hs⟩)
      rw [e] at hw
      have := W.smul_mem (w a)⁻¹ hw
      rwa [Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hc] at this

/-- The monomial `x_0 ^ n`. -/
def top (hN : 0 < N) (n : ℕ) : Finset.finAntidiagonal N n :=
  ⟨Pi.single ⟨0, hN⟩ n, by simp⟩

/-- An exchange with a nonzero coefficient keeps an invariant subspace. -/
theorem single_replace_mem (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    {W : Submodule k (Finset.finAntidiagonal N n →₀ k)} {i j : Fin N}
    (hW : ∀ w ∈ W, exchange q i j w ∈ W) {a : Finset.finAntidiagonal N n} (h : a.1 j ≠ 0)
    (ha : Finsupp.single a 1 ∈ W) : Finsupp.single (replace i j a h) 1 ∈ W := by
  have := W.smul_mem (qInt q (a.1 j : ℤ))⁻¹ (hW _ ha)
  rwa [exchange_single q i j h, one_mul, Finsupp.smul_single, smul_eq_mul,
    inv_mul_cancel₀ (qInt_ne_zero hq h)] at this

/-- The exponents after an exchange, without subtraction. -/
theorem replace_add (i j : Fin N) (a : Finset.finAntidiagonal N n) (h : a.1 j ≠ 0) (l : Fin N) :
    (replace i j a h).1 l + (Pi.single j 1 : Fin N → ℕ) l =
      a.1 l + (Pi.single i 1 : Fin N → ℕ) l := by
  have := single_le h l
  simp only [replace, Pi.add_apply, Pi.sub_apply]
  omega

/-- A subspace that the exchanges of neighbours preserve contains a monomial exactly when it
contains `x_0 ^ n`. -/
theorem single_mem_iff (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (hN : 0 < N)
    {W : Submodule k (Finset.finAntidiagonal N n →₀ k)}
    (hE : ∀ i j : Fin N, i.1 + 1 = j → ∀ w ∈ W, exchange q i j w ∈ W)
    (hF : ∀ i j : Fin N, i.1 + 1 = j → ∀ w ∈ W, exchange q j i w ∈ W)
    (a : Finset.finAntidiagonal N n) :
    Finsupp.single a 1 ∈ W ↔ Finsupp.single (top hN n) 1 ∈ W := by
  obtain ⟨m, hm⟩ : ∃ m, ∑ l, l.1 * a.1 l = m := ⟨_, rfl⟩
  induction m generalizing a with
  | zero =>
    have h0 : ∀ l : Fin N, l ≠ ⟨0, hN⟩ → a.1 l = 0 := fun l hl => by
      have := Finset.sum_eq_zero_iff.1 hm l (Finset.mem_univ l)
      exact (Nat.mul_eq_zero.1 this).resolve_left fun h => hl (Fin.ext h)
    have ha := Finset.mem_finAntidiagonal.1 a.2
    rw [Finset.sum_eq_single ⟨0, hN⟩ (fun l _ hl => h0 l hl) (by simp)] at ha
    rw [show a = top hN n from Subtype.ext (funext fun l => by
      rcases eq_or_ne l ⟨0, hN⟩ with rfl | hl
      · simp [top, ha]
      · simp [top, h0 l hl, hl])]
  | succ m ih =>
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hm.trans_ne m.succ_ne_zero)
    obtain ⟨hj0, hja⟩ := Nat.mul_ne_zero_iff.1 hj
    obtain ⟨i, hij⟩ : ∃ i : Fin N, i.1 + 1 = j := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
    have hne : i ≠ j := fun h => by simp [h] at hij
    have hi : (replace i j a hja).1 i ≠ 0 := by
      have := replace_add i j a hja i
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
      omega
    have hback : replace j i (replace i j a hja) hi = a := Subtype.ext (funext fun l => by
      have := replace_add i j a hja l
      have := replace_add j i (replace i j a hja) hi l
      omega)
    rw [← ih (replace i j a hja)]
    · refine ⟨single_replace_mem hq (hE i j hij) hja, fun h => ?_⟩
      rw [← hback]
      exact single_replace_mem hq (hF i j hij) hi h
    · have h1 : ∑ l : Fin N, l.1 * ((replace i j a hja).1 l + (Pi.single j 1 : Fin N → ℕ) l) =
          ∑ l : Fin N, l.1 * (a.1 l + (Pi.single i 1 : Fin N → ℕ) l) :=
        Finset.sum_congr rfl fun l _ => by rw [replace_add]
      simp only [mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hm] at h1
      omega

/-- **Irreducibility** for `q` not a root of unity. -/
theorem isIrreducible (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (hN : 0 < N) :
    Hopf.IsIrreducibleRep (rep q N n (hq 2 two_pos)) := by
  have : Nonempty (Finset.finAntidiagonal N n) := ⟨top hN n⟩
  refine ⟨inferInstance, fun W hW => or_iff_not_imp_left.2 fun h0 => ?_⟩
  have hE : ∀ i j : Fin N, i.1 + 1 = j → ∀ w ∈ W, exchange q i j w ∈ W := by
    rintro i j hij w hw
    have := hW (Uq.E k q (glLattice N) ⟨i, by omega⟩) w hw
    rw [rep_E] at this
    convert this
    exact hij.symm
  have hF : ∀ i j : Fin N, i.1 + 1 = j → ∀ w ∈ W, exchange q j i w ∈ W := by
    rintro i j hij w hw
    have := hW (Uq.F k q (glLattice N) ⟨i, by omega⟩) w hw
    rw [rep_F] at this
    convert this
    exact hij.symm
  obtain ⟨a, ha⟩ := exists_single_mem hq (fun μ w hw => by
    have := hW (Uq.K k q (glLattice N) μ) w hw
    rwa [rep_K] at this) h0
  refine eq_top_iff.2 fun x _ => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact W.zero_mem
  | add x y hx hy => exact W.add_mem (hx trivial) (hy trivial)
  | single b c =>
    have := W.smul_mem c ((single_mem_iff hq hN hE hF b).2 ((single_mem_iff hq hN hE hF a).1 ha))
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at this

end Published2.QuantumSymmetricPower
