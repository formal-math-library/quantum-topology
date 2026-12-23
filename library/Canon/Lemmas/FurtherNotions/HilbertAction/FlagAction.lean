/-
The operators of all slopes on the K-theory of the Hilbert schemes, by the formula of Neguț.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagFormula
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagTransfer

/-!
# The action of all generators on the K-theory of the Hilbert schemes

An action of half of the elliptic Hall algebra on the localised K-theory of the Hilbert schemes in
which the generators `u_(1,m)` are given by the correspondence of the pairs of ideals has the matrix
coefficients of the flags of ideals for the generators of all slopes.

## Main results

* `FurtherNotions.HilbertAction.apply_nonnegativeU`: the matrix coefficients of all generators.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open Finset EllipticHall EllipticHall.HallAlgebra

variable {K : Type*} [Field K] [CharZero K] {q t : K}

open Classical in
/-- The operator that adds one box. -/
theorem chainOperator_singleton_apply (m : ℤ) (ν μ : YoungDiagram) :
    chainOperator q t [m] (Finsupp.single ν 1) μ = if ν ⋖ μ then
      q⁻¹ * (∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1) ^ m) *
        (tangentClass q t ν / nestedTangentClass q t ν μ) else 0 := by
  simp only [chainOperator_single_apply, chainVector_singleton_apply]
  split_ifs with h
  · rw [sum_eq_single ν (fun κ _ hκ => if_neg fun h => hκ h.1) fun hν =>
      absurd (YoungDiagram.mem_lowerCovers_iff_covBy.2 h) hν, if_pos ⟨rfl, h⟩, addedWeight,
      ← prod_zpow, coverFactor, pieriRatio_eq, tangentClass_eq, nestedTangentClass]
    generalize (1 - q⁻¹) * (1 - t⁻¹) = c
    ring
  · exact sum_eq_zero fun κ _ => if_neg fun h' => h h'.2

/-- **The matrix coefficients of all generators** of an action in which the `u_(1,m)` are given by
the correspondence of the pairs of ideals. -/
theorem apply_nonnegativeU (hqt : AlgebraicIndependent ℚ ![q, t])
    {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    (hA : ∀ (m : ℤ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ) = (1, m) → ∀ ν μ,
      (ν ⋖ μ → A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1) μ =
        q⁻¹ * (∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1) ^ m) *
          (tangentClass q t ν / nestedTangentClass q t ν μ)) ∧
      (¬ ν ⋖ μ → A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1) μ = 0))
    {N : ℕ} (hN : 0 < N) (M : ℤ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1) (hxN : (x : ℤ × ℤ) = (↑N, M))
    (ν μ : YoungDiagram) : A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1) μ =
      (-t) ^ N / ((q - 1) * (1 - t)) * flagCoefficient q t N (M - N) ν μ := by
  have hne : ∀ a b : ℕ, a ≠ 0 ∨ b ≠ 0 → q ^ a * t ^ b ≠ 1 := fun a b h e => by
    have := FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt (a := a) (b := b)
      (by rw [zpow_natCast, zpow_natCast]; exact e)
    omega
  have hA' : ∀ m : ℤ, hallImage A (1, m) = chainOperator q t [m] := fun m => by
    have h1 : ((1 : ℤ), m) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
    refine (hallImage_coe (E := Module.End K (YoungDiagram →₀ K)) A ⟨(1, m), h1⟩
      zero_le_one).trans ?_
    refine Finsupp.lhom_ext' fun ν => LinearMap.ext_ring (Finsupp.ext fun μ => ?_)
    classical
    refine Eq.trans ?_ (chainOperator_singleton_apply m ν μ).symm
    split_ifs with h
    exacts [(hA m _ _ rfl ν μ).1 h, (hA m _ _ rfl ν μ).2 h]
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨n, m, hg, e1, e2⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left M hN')
  have hk := Int.gcd_pos_of_ne_zero_left M hN'
  generalize Int.gcd N M = k at *
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  have hn : 0 < n := pos_of_mul_pos_left (by rw [← e1]; positivity) (by positivity)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  obtain rfl : N = (k + 1) * n := by
    rw [mul_comm]
    exact_mod_cast e1
  rw [mul_comm] at e2
  have h1 := (flagRelations_chainOperator hqt).smul_hallImage_smul (hqt.ne_zero 0) (hqt.ne_zero 1)
    (fun k hk => by simpa using hne k 0 (Or.inl hk.ne'))
    (by simpa using hne 0 1 (Or.inr one_ne_zero))
    (fun k hk => by rw [mul_pow]; exact hne k k (Or.inl hk.ne')) hA' (Int.natCast_pos.1 hn) hg k
  have h2 := mul_flagCoefficient hqt (Int.natCast_pos.1 hn) hg k.succ_pos ν μ
  have h3 : (x : ℤ × ℤ) = ((k + 1 : ℕ) : ℤ) • ((n : ℤ), m) := by
    rw [hxN, e2]
    simp
  rw [← h3, hallImage_coe (E := Module.End K (YoungDiagram →₀ K)) A x hx] at h1
  have h4 := congrArg (fun f : Module.End K (YoungDiagram →₀ K) => f (Finsupp.single ν 1) μ) h1
  simp only [LinearMap.smul_apply, Finsupp.smul_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
    smul_eq_mul] at h4
  rw [e2, h2, div_mul_eq_mul_div, ← h4, mul_div_cancel_left₀]
  refine neg_ne_zero.2 (mul_ne_zero (sub_ne_zero.2 fun e => ?_) (sub_ne_zero.2 fun e => ?_))
  · exact hne (k + 1) 0 (Or.inl k.succ_ne_zero) (by rw [pow_zero, mul_one]; exact e.symm)
  · exact hne 0 (k + 1) (Or.inr k.succ_ne_zero) (by rw [pow_zero, one_mul]; exact e.symm)

end FurtherNotions.HilbertAction

end
