/-
Derivations on the local rings of a weighted blow-up.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.BlowUpRing
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Exists
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Derivations on the local rings of a weighted blow-up

A derivation of the functions near a point, multiplied by a power of `T`, extends to the functions
near the points of the weighted blow-up that lie over it.

## Main results

* `FurtherNotions.WeightFiltration.exists_derivation_localRing_blowUp`
-/

open LaurentPolynomial

namespace FurtherNotions.WeightFiltration

/-- Let `R` be a formally étale algebra over the ring of functions on a weighted blow-up of `A`,
for instance a localisation, in which `T` becomes `s`, and let `D` be a derivation of an algebra
`A'` over `A`. If `sʳ D g` is divisible by `sᵐ` in `R` for the functions `g` of weight `m` that are
blown up, then `sʳ D` extends to a derivation of `R` that kills `s`. -/
theorem exists_derivation_of_blowUpRing {A A' R : Type*} [CommRing A] [Algebra ℚ A]
    {G : Set (A × ℕ)} [CommRing A'] [Algebra ℚ A'] [CommRing R] [Algebra ℚ R]
    [Algebra (blowUpRing G) R]
    [IsScalarTower ℚ (blowUpRing G) R] [Algebra.FormallyEtale (blowUpRing G) R]
    (α : A →+* A') (Φ : A' →+* R)
    (hΦ : ∀ a, Φ (α a) = algebraMap (blowUpRing G) R (algebraMap A _ a))
    {s : R} (hs : s = algebraMap (blowUpRing G) R ⟨T 1, T_mem_blowUpRing G⟩)
    (hs₀ : s ∈ nonZeroDivisors R) (D : Derivation ℚ A' A') (r : ℕ)
    (hD : ∀ p ∈ G, ∃ x : R, s ^ p.2 * x = s ^ r * Φ (D (α p.1))) :
    ∃ δ : Derivation ℚ R R, δ s = 0 ∧ ∀ a, δ (Φ (α a)) = s ^ r * Φ (D (α a)) := by
  let j := algebraMap R (Localization.Away s)
  have hj : Function.Injective j :=
    IsLocalization.injective _ (Submonoid.powers_le.2 hs₀)
  obtain ⟨su, hsu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s
  let ι : A[T;T⁻¹] →+* A'[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ α
  let ev : A'[T;T⁻¹] →+* Localization.Away s := LaurentPolynomial.eval₂ (j.comp Φ) su
  have hιC (a : A) : ι (C a) = C (α a) := AddMonoidAlgebra.mapRingHom_single ..
  have hιT (n : ℤ) : ι (T n) = T n :=
    (AddMonoidAlgebra.mapRingHom_single α n 1).trans (by rw [map_one]; rfl)
  have hsT (n : ℕ) : ev (T (-n)) * j (s ^ n) = 1 := by
    rw [LaurentPolynomial.eval₂_T, map_pow, ← hsu, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      zpow_neg, zpow_natCast, inv_mul_cancel, Units.val_one]
  have hevC (a : A') : ev (C a) = j (Φ a) := LaurentPolynomial.eval₂_C ..
  have hevT : ev (T 1) = j s := by
    rw [LaurentPolynomial.eval₂_T, zpow_one, hsu]
  let β : blowUpRing G →+* R := algebraMap (blowUpRing G) R
  have hβT : β ⟨T 1, T_mem_blowUpRing G⟩ = s := hs.symm
  -- the two ways from the ring of functions to the localisation agree
  have hθ (b : blowUpRing G) : ev (ι b) = j (β b) := by
    obtain ⟨b, hb⟩ := b
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      have hx' := hx
      obtain rfl | ⟨p, hp, rfl⟩ := hx
      · exact (congrArg ev (hιT 1)).trans (hevT.trans (congrArg j hβT.symm))
      · have h₁ : β ⟨C p.1 * T (-p.2), C_mul_T_mem_blowUpRing hp⟩ * s ^ p.2 = Φ (α p.1) := by
          rw [← hβT, ← map_pow, ← map_mul, hΦ, mul_comm, (T_pow_mul_eq_iff _).2 rfl]
        change ev (ι (C p.1 * T (-p.2))) = j (β ⟨C p.1 * T (-p.2), C_mul_T_mem_blowUpRing hp⟩)
        rw [map_mul, map_mul, hιC, hιT, hevC, ← h₁, map_mul, mul_assoc, mul_comm (j (s ^ p.2)),
          hsT, mul_one]
    | algebraMap a => exact (congrArg ev (hιC a)).trans ((hevC _).trans (congrArg j (hΦ a)))
    | add x y hx' hy' hx hy =>
      change ev (ι (x + y)) = j (β ((⟨x, hx'⟩ : blowUpRing G) + ⟨y, hy'⟩))
      rw [map_add, map_add, hx, hy, map_add, map_add]
    | mul x y hx' hy' hx hy =>
      change ev (ι (x * y)) = j (β ((⟨x, hx'⟩ : blowUpRing G) * ⟨y, hy'⟩))
      rw [map_mul, map_mul, hx, hy, map_mul, map_mul]
  have hd (b : blowUpRing G) : ∃ x, j x = j (s ^ r) * ev (coeffDerivation D (ι b)) := by
    obtain ⟨b, hb⟩ := b
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl | ⟨p, hp, rfl⟩ := hx
      · exact ⟨0, by simp [hιT]⟩
      · obtain ⟨x, hx⟩ := hD p hp
        refine ⟨x, ?_⟩
        have h₁ : coeffDerivation D (ι (C p.1 * T (-p.2))) = C (D (α p.1)) * T (-p.2) := by
          rw [map_mul, hιC, hιT, Derivation.leibniz, coeffDerivation_T, coeffDerivation_C,
            smul_zero, zero_add, smul_eq_mul, mul_comm]
        change j x = j (s ^ r) * ev (coeffDerivation D (ι (C p.1 * T (-p.2))))
        rw [h₁, map_mul, hevC, ← mul_assoc, ← map_mul, ← hx, map_mul]
        linear_combination (-j x) * hsT p.2
    | algebraMap a =>
      refine ⟨s ^ r * Φ (D (α a)), ?_⟩
      change _ = j (s ^ r) * ev (coeffDerivation D (ι (C a)))
      rw [hιC, coeffDerivation_C, hevC, map_mul]
    | add x y _ _ hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by simp only [map_add, hx', hy', mul_add]⟩
    | mul x y hx₀ hy₀ hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      refine ⟨β ⟨x, hx₀⟩ * y' + β ⟨y, hy₀⟩ * x', ?_⟩
      have h₁ := hθ ⟨x, hx₀⟩
      have h₂ := hθ ⟨y, hy₀⟩
      dsimp only at h₁ h₂ hx' hy' ⊢
      rw [map_mul ι, Derivation.leibniz, map_add, map_add, smul_eq_mul, smul_eq_mul, map_mul,
        map_mul, map_mul, map_mul, hx', hy', h₁, h₂]
      ring
  choose d hd using hd
  have hadd (x y : blowUpRing G) : d (x + y) = d x + d y := by
    refine hj ?_
    rw [map_add, hd, hd, hd, Subalgebra.coe_add, map_add, map_add, map_add, mul_add]
  have hmul (x y : blowUpRing G) : d (x * y) = x • d y + y • d x := by
    refine hj ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_add, map_mul, map_mul, ← hθ, ← hθ, hd, hd, hd,
      Subalgebra.coe_mul, map_mul ι, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul,
      map_mul]
    ring
  obtain ⟨δ, hδ⟩ := exists_derivation_extension_module (A := blowUpRing G) (R := R) (N := R)
    (.mk' (AddMonoidHom.toRatLinearMap (.mk' d hadd)) hmul)
  refine ⟨δ, ?_, fun a ↦ ?_⟩
  · rw [hs, hδ]
    refine hj ?_
    change j (d _) = j 0
    rw [hd, hιT, coeffDerivation_T, map_zero, map_zero, mul_zero]
  · rw [hΦ, hδ]
    refine hj ?_
    change j (d _) = _
    rw [hd]
    change j (s ^ r) * ev (coeffDerivation D (ι (C a))) = _
    rw [hιC, coeffDerivation_C, hevC, map_mul]

/-- The same for a derivation of a localisation `A'` of `A`. -/
theorem exists_derivation_localRing_blowUp {A A' R : Type*} [CommRing A] [Algebra ℚ A]
    {G : Set (A × ℕ)} [CommRing A'] [Algebra ℚ A'] [Algebra A A'] (M : Submonoid A)
    [IsLocalization M A'] [CommRing R] [Algebra ℚ R] [Algebra (blowUpRing G) R]
    [IsScalarTower ℚ (blowUpRing G) R] [Algebra.FormallyEtale (blowUpRing G) R] (Φ : A' →+* R)
    (hΦ : ∀ a, Φ (algebraMap A A' a) = algebraMap (blowUpRing G) R (algebraMap A _ a))
    {s : R} (hs : s = algebraMap (blowUpRing G) R ⟨T 1, T_mem_blowUpRing G⟩)
    (hs₀ : s ∈ nonZeroDivisors R) (D : Derivation ℚ A' A') (r : ℕ)
    (hD : ∀ p ∈ G, ∃ x : R, s ^ p.2 * x = s ^ r * Φ (D (algebraMap A A' p.1))) :
    ∃ δ : Derivation ℚ R R, δ s = 0 ∧ ∀ a, δ (Φ a) = s ^ r * Φ (D a) := by
  obtain ⟨δ, hδ, hδΦ⟩ := exists_derivation_of_blowUpRing (algebraMap A A') Φ hΦ hs hs₀ D r hD
  refine ⟨δ, hδ, fun a ↦ ?_⟩
  obtain ⟨⟨b, t⟩, hb⟩ := IsLocalization.surj M a
  have ht := (IsLocalization.map_units A' t).map Φ
  have h₁ := hδΦ b
  rw [← hb, D.leibniz, map_mul, δ.leibniz, hδΦ, map_add] at h₁
  simp only [smul_eq_mul, map_mul] at h₁
  refine ht.mul_left_cancel ?_
  linear_combination h₁

end FurtherNotions.WeightFiltration
