/-
Monomials of a given degree and the exchange of two variables with quantum integers.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.QuantumGroup.Basic
import Canon.QuantumGroup.GlCartan
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The exchange of variables in the monomials of a given degree

The monomials `x^a` of degree `n` in `N` variables are indexed by the vectors of exponents
`a ∈ ℕ^N` with sum `n`. The operator `exchange q i j` takes `x^a` to `[a_j] x^(a - e_j + e_i)`, and
`torus q μ` scales `x^a` by `q ^ (μ, a)`.

* `exchange_commutator`, `exchange_comm`, `exchange_serre`, `exchange_serre'`: the relations of the
  exchange operators.

They are proved for Laurent monomials, where no exponent has to stay positive.
-/

namespace Published2.QuantumSymmetricPower

open QuantumGroup

variable {k : Type*} [Field k] {N n : ℕ}

/-- A variable that divides a monomial can be taken out. -/
theorem single_le {a : Fin N → ℕ} {j : Fin N} (h : a j ≠ 0) (l : Fin N) :
    (Pi.single j 1 : Fin N → ℕ) l ≤ a l := by
  rcases eq_or_ne l j with rfl | hl
  · rw [Pi.single_eq_same]
    exact Nat.one_le_iff_ne_zero.2 h
  · rw [Pi.single_eq_of_ne hl]
    exact Nat.zero_le _

/-- The exponents of a monomial with one factor `x_j` replaced by a factor `x_i`. -/
def replace (i j : Fin N) (a : Finset.finAntidiagonal N n) (h : a.1 j ≠ 0) :
    Finset.finAntidiagonal N n :=
  ⟨a.1 - Pi.single j 1 + Pi.single i 1, by
    have h1 : ∑ l, ((a.1 - Pi.single j 1 : Fin N → ℕ) l + (Pi.single j 1 : Fin N → ℕ) l) = n :=
      (Finset.sum_congr rfl fun l _ => Nat.sub_add_cancel (single_le h l)).trans
        (Finset.mem_finAntidiagonal.1 a.2)
    rw [Finset.mem_finAntidiagonal]
    simpa [Finset.sum_add_distrib] using h1⟩

/-- The operator `x^a ↦ [a_j] x^(a - e_j + e_i)`. -/
noncomputable def exchange (q : kˣ) (i j : Fin N) :
    Module.End k (Finset.finAntidiagonal N n →₀ k) :=
  Finsupp.linearCombination k fun a =>
    if h : a.1 j ≠ 0 then Finsupp.single (replace i j a h) (qInt q (a.1 j)) else 0

/-- The exchange operator on a multiple of a monomial that `x_j` divides. -/
theorem exchange_single (q : kˣ) (i j : Fin N) {a : Finset.finAntidiagonal N n} (h : a.1 j ≠ 0)
    (c : k) : exchange q i j (Finsupp.single a c) =
      Finsupp.single (replace i j a h) (c * qInt q (a.1 j)) := by
  simp [exchange, h]

/-- The exchange operator kills the monomials that `x_j` does not divide. -/
theorem exchange_single_of_eq_zero (q : kˣ) (i j : Fin N) {a : Finset.finAntidiagonal N n}
    (h : a.1 j = 0) (c : k) : exchange q i j (Finsupp.single a c) = 0 := by
  simp [exchange, h]

/-- The operator `x^a ↦ q ^ (μ, a) x^a`. -/
noncomputable def torus (q : kˣ) (μ : Fin N → ℤ) :
    Module.End k (Finset.finAntidiagonal N n →₀ k) :=
  Finsupp.linearCombination k fun a => Finsupp.single a ((q ^ ∑ i, μ i * a.1 i : kˣ) : k)

/-- The torus on a multiple of a monomial. -/
theorem torus_single (q : kˣ) (μ : Fin N → ℤ) (a : Finset.finAntidiagonal N n) (c : k) :
    torus q μ (Finsupp.single a c) =
      Finsupp.single a (c * ((q ^ ∑ i, μ i * a.1 i : kˣ) : k)) := by
  simp [torus]

/-- The torus scales the coefficients. -/
theorem torus_apply (q : kˣ) (μ : Fin N → ℤ) (x : Finset.finAntidiagonal N n →₀ k)
    (a : Finset.finAntidiagonal N n) :
    torus q μ x a = ((q ^ ∑ i, μ i * a.1 i : kˣ) : k) * x a := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, mul_add]
  | single b c =>
    rw [torus_single]
    rcases eq_or_ne b a with rfl | h
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_same, mul_comm]
    · rw [Finsupp.single_eq_of_ne' h, Finsupp.single_eq_of_ne' h, mul_zero]

/-! ### Laurent monomials -/

/-- The monomials of degree `n` among the Laurent monomials. -/
noncomputable def toLaurent :
    (Finset.finAntidiagonal N n →₀ k) →ₗ[k] ((Fin N → ℤ) →₀ k) :=
  Finsupp.lmapDomain k k fun a i => (a.1 i : ℤ)

/-- Distinct monomials are distinct as Laurent monomials. -/
theorem toLaurent_injective :
    Function.Injective (toLaurent : (Finset.finAntidiagonal N n →₀ k) →ₗ[k] _) :=
  Finsupp.mapDomain_injective fun _ _ h =>
    Subtype.ext (funext fun i => Int.ofNat_inj.1 (congrFun h i))

/-- A multiple of a monomial as a Laurent polynomial. -/
theorem toLaurent_single (a : Finset.finAntidiagonal N n) (c : k) :
    toLaurent (Finsupp.single a c) = Finsupp.single (fun i => (a.1 i : ℤ)) c :=
  Finsupp.mapDomain_single

/-- The exchange operator on Laurent monomials. -/
noncomputable def laurentExchange (q : kˣ) (i j : Fin N) : Module.End k ((Fin N → ℤ) →₀ k) :=
  Finsupp.linearCombination k fun b =>
    Finsupp.single (b - Pi.single j 1 + Pi.single i 1) (qInt q (b j))

/-- The exchange operator on a multiple of a Laurent monomial. -/
theorem laurentExchange_single (q : kˣ) (i j : Fin N) (b : Fin N → ℤ) (c : k) :
    laurentExchange q i j (Finsupp.single b c) =
      Finsupp.single (b - Pi.single j 1 + Pi.single i 1) (c * qInt q (b j)) := by
  simp [laurentExchange]

/-- The exchange operators agree. -/
theorem toLaurent_exchange (q : kˣ) (i j : Fin N) (x : Finset.finAntidiagonal N n →₀ k) :
    toLaurent (exchange q i j x) = laurentExchange q i j (toLaurent x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single a c =>
    rw [toLaurent_single, laurentExchange_single, exchange, Finsupp.linearCombination_single]
    split_ifs with h
    · rw [map_smul, toLaurent_single, Finsupp.smul_single, smul_eq_mul]
      congr 1
      ext l
      simp only [replace, Pi.add_apply, Pi.sub_apply, Nat.cast_add, Nat.cast_sub (single_le h l)]
      simp only [Pi.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    · rw [not_ne_iff.1 h, Nat.cast_zero, qInt_zero, mul_zero, Finsupp.single_zero, smul_zero,
        map_zero]

/-- The torus on Laurent monomials. -/
noncomputable def laurentTorus (q : kˣ) (μ : Fin N → ℤ) : Module.End k ((Fin N → ℤ) →₀ k) :=
  Finsupp.linearCombination k fun b => Finsupp.single b ((q ^ ∑ i, μ i * b i : kˣ) : k)

/-- The torus on a multiple of a Laurent monomial. -/
theorem laurentTorus_single (q : kˣ) (μ : Fin N → ℤ) (b : Fin N → ℤ) (c : k) :
    laurentTorus q μ (Finsupp.single b c) =
      Finsupp.single b (c * ((q ^ ∑ i, μ i * b i : kˣ) : k)) := by
  simp [laurentTorus]

/-- The torus operators agree. -/
theorem toLaurent_torus (q : kˣ) (μ : Fin N → ℤ) (x : Finset.finAntidiagonal N n →₀ k) :
    toLaurent (torus q μ x) = laurentTorus q μ (toLaurent x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single a c => rw [torus_single, toLaurent_single, toLaurent_single, laurentTorus_single]

/-- Two operators agree if they agree on the monomials, as Laurent polynomials. -/
theorem end_ext {f g : Module.End k (Finset.finAntidiagonal N n →₀ k)}
    (h : ∀ a : Finset.finAntidiagonal N n,
      toLaurent (f (Finsupp.single a 1)) = toLaurent (g (Finsupp.single a 1))) : f = g :=
  Finsupp.lhom_ext' fun a => LinearMap.ext_ring (toLaurent_injective (h a))

/-! ### The relations -/

/-- The trivial weight acts trivially. -/
theorem torus_zero (q : kˣ) : (torus q 0 : Module.End k (Finset.finAntidiagonal N n →₀ k)) = 1 :=
  end_ext fun a => by simp [torus_single]

/-- The torus operators multiply. -/
theorem torus_mul (q : kˣ) (μ ν : Fin N → ℤ) :
    (torus q μ * torus q ν : Module.End k (Finset.finAntidiagonal N n →₀ k)) = torus q (μ + ν) :=
  end_ext fun a => by
    simp [torus_single, add_mul, Finset.sum_add_distrib, zpow_add, mul_comm]

/-- The torus scales the exchange operators. -/
theorem torus_mul_exchange (q : kˣ) (μ : Fin N → ℤ) (i j : Fin N) :
    (torus q μ * exchange q i j : Module.End k (Finset.finAntidiagonal N n →₀ k)) =
      ((q ^ (μ i - μ j) : kˣ) : k) • (exchange q i j * torus q μ) :=
  end_ext fun a => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul, toLaurent_exchange,
      toLaurent_torus, toLaurent_single, laurentExchange_single, laurentTorus_single,
      Finsupp.smul_single, smul_eq_mul, one_mul]
    have e : ∑ l, μ l * ((fun m => (a.1 m : ℤ)) - Pi.single j 1 + Pi.single i 1 : Fin N → ℤ) l =
        μ i - μ j + ∑ l, μ l * a.1 l := by
      simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    rw [e, zpow_add, Units.val_mul]
    congr 1
    ring

/-- The commutator of an exchange with its reverse. -/
theorem exchange_commutator (q : kˣ) (hq : q ^ 2 ≠ 1) {i j : Fin N} (h : i ≠ j) :
    (exchange q i j * exchange q j i - exchange q j i * exchange q i j :
        Module.End k (Finset.finAntidiagonal N n →₀ k)) =
      ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (torus q (Pi.single i 1 - Pi.single j 1) -
        torus q (-(Pi.single i 1 - Pi.single j 1))) :=
  end_ext fun a => by
    have hne : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := fun e => hq <| by
      rw [pow_two, ← eq_inv_iff_mul_eq_one]
      exact Units.ext (sub_eq_zero.1 e)
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
      toLaurent_exchange, toLaurent_torus, toLaurent_single, laurentExchange_single,
      laurentTorus_single, Finsupp.smul_single, smul_eq_mul, one_mul, smul_sub]
    rw [show (fun m => (a.1 m : ℤ)) - Pi.single i 1 + Pi.single j 1 - Pi.single j 1 +
        Pi.single i 1 = fun m => (a.1 m : ℤ) by abel,
      show (fun m => (a.1 m : ℤ)) - Pi.single j 1 + Pi.single i 1 - Pi.single i 1 +
        Pi.single j 1 = fun m => (a.1 m : ℤ) by abel, ← Finsupp.single_sub, ← Finsupp.single_sub]
    have e : ∑ l, (Pi.single i 1 - Pi.single j 1 : Fin N → ℤ) l * a.1 l = a.1 i - a.1 j := by
      simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
    have e' : ∑ l, (-(Pi.single i 1 - Pi.single j 1) : Fin N → ℤ) l * a.1 l =
        -((a.1 i : ℤ) - a.1 j) := by
      rw [← e, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [Pi.neg_apply, neg_mul]
    congr 1
    have h1 := qInt_mul_qInt_sub_cyclic q (a.1 i : ℤ) (a.1 j) (-1)
    rw [qInt_neg_one, sub_neg_eq_add, show (-1 : ℤ) - a.1 i = -(a.1 i + 1) by ring, qInt_neg] at h1
    rw [e, e', ← mul_sub, ← sub_inv_mul_qInt, inv_mul_cancel_left₀ hne]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h,
      Pi.single_eq_of_ne h.symm, sub_zero]
    linear_combination h1

/-- Two exchanges commute if neither puts in the variable that the other takes out. -/
theorem exchange_comm (q : kˣ) {i j l m : Fin N} (h₁ : i ≠ m) (h₂ : l ≠ j) :
    (exchange q i j * exchange q l m : Module.End k (Finset.finAntidiagonal N n →₀ k)) =
      exchange q l m * exchange q i j :=
  end_ext fun a => by
    simp only [Module.End.mul_apply, toLaurent_exchange, toLaurent_single, laurentExchange_single,
      one_mul]
    congr 1
    · abel
    · rcases eq_or_ne j m with rfl | hjm
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne h₁.symm, Pi.single_eq_of_ne h₂.symm]
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne h₁.symm, Pi.single_eq_of_ne h₂.symm,
          Pi.single_eq_of_ne hjm, Pi.single_eq_of_ne hjm.symm, sub_zero, add_zero]
        ring

/-- Two nodes of the chain of `gl_N` are neighbours with Serre exponent `2`, or have exponent
`1`. -/
theorem serreExp_cases {i j : Fin (N - 1)} (h : i ≠ j) :
    (glCartan N).serreExp i j = 2 ∧ (i.1 + 1 = j ∨ j.1 + 1 = i) ∨
      (glCartan N).serreExp i j = 1 ∧ i.1 + 1 ≠ j ∧ j.1 + 1 ≠ i := by
  have hij : i.1 ≠ j.1 := Fin.val_ne_of_ne h
  change ((1 - CartanMatrix.A (N - 1) i j).toNat = 2 ∧ _) ∨
    (1 - CartanMatrix.A (N - 1) i j).toNat = 1 ∧ _
  simp only [CartanMatrix.A, Matrix.of_apply, if_neg h]
  split_ifs <;> omega

/-- The quantum Serre element of exponent `1`. -/
theorem qSerre_one {A : Type*} [Ring A] [Algebra k A] (v : kˣ) (x y : A) :
    qSerre k v 1 x y = x * y - y * x := by
  simp [qSerre, Finset.sum_range_succ, qBinomial, sub_eq_add_neg]

/-- The quantum Serre element of exponent `2`. -/
theorem qSerre_two {A : Type*} [Ring A] [Algebra k A] (v : kˣ) (x y : A) :
    qSerre k v 2 x y = x * (x * y) - qInt v 2 • (x * (y * x)) + y * (x * x) := by
  have h1 : qBinomial v 2 1 = qInt v 2 := qBinomial_one_right v 2
  have h2 : qBinomial v 2 2 = 1 := qBinomial_self v 2
  rw [qSerre, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h1, h2]
  simp [qBinomial_zero_right, pow_two, mul_assoc, sub_eq_add_neg]

/-- Three multiples of one Laurent monomial whose coefficients cancel. -/
private theorem single_sub_add_eq_zero {b b' b'' : Fin N → ℤ} {c c' c'' : k} (h : b' = b)
    (h' : b'' = b) (hc : c - c' + c'' = 0) :
    Finsupp.single b c - Finsupp.single b' c' + Finsupp.single b'' c'' = 0 := by
  rw [h, h', ← Finsupp.single_sub, ← Finsupp.single_add, hc, Finsupp.single_zero]

/-- The Serre relation of an exchange with one that puts in the variable which it takes out. -/
theorem exchange_serre (q : kˣ) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    qSerre k q 2 (exchange q i j : Module.End k (Finset.finAntidiagonal N n →₀ k))
      (exchange q j l) = 0 :=
  end_ext fun a => by
    rw [qSerre_two]
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      map_sub, map_add, map_smul, toLaurent_exchange, toLaurent_single, laurentExchange_single,
      Finsupp.smul_single, smul_eq_mul, one_mul, LinearMap.zero_apply, map_zero]
    refine single_sub_add_eq_zero (by abel) (by abel) ?_
    have h := qInt_two_mul q (a.1 j : ℤ)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm,
      Pi.single_eq_of_ne hjl, Pi.single_eq_of_ne hjl.symm, Pi.single_eq_of_ne hil.symm, sub_zero,
      add_zero, sub_add_cancel, add_sub_cancel_right]
    linear_combination -(qInt q (a.1 l : ℤ) * qInt q (a.1 j : ℤ)) * h

/-- The Serre relation of an exchange with one that takes out the variable which it puts in. -/
theorem exchange_serre' (q : kˣ) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) :
    qSerre k q 2 (exchange q i j : Module.End k (Finset.finAntidiagonal N n →₀ k))
      (exchange q l i) = 0 :=
  end_ext fun a => by
    rw [qSerre_two]
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      map_sub, map_add, map_smul, toLaurent_exchange, toLaurent_single, laurentExchange_single,
      Finsupp.smul_single, smul_eq_mul, one_mul, LinearMap.zero_apply, map_zero]
    refine single_sub_add_eq_zero (by abel) (by abel) ?_
    have h := qInt_two_mul q ((a.1 i : ℤ) + 1)
    rw [add_sub_cancel_right] at h
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
      Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hjl, sub_zero, add_zero, add_sub_cancel_right]
    linear_combination -(qInt q (a.1 j : ℤ) * qInt q ((a.1 j : ℤ) - 1)) * h

end Published2.QuantumSymmetricPower
