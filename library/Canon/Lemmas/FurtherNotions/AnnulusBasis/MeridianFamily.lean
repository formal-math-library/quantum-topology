/-
The curves that wind once around the solid torus, as operators on polynomials in power sums.
-/
import Canon.Lemmas.FurtherNotions.AnnulusBasis.PowerSums
import Canon.Lemmas.FurtherNotions.AnnulusBasis.Shifts

/-!
# The meridian and its translates in power sums

Under the identification of the skein of the solid torus with polynomials in power sums, the
elements `P_(n,e)` of the boundary torus, `e = ± 1`, form a family of operators whose brackets with
the variables are multiples of members of the family.  Its values at `1` are the sum of two
exponentials of power sums, one for each orientation of the core.

## Main definitions

* `FurtherNotions.AnnulusBasis.meridianOperator`: the operators of `P_(n,e)` on polynomials.
* `FurtherNotions.AnnulusBasis.weight`: the absolute values of the degrees of the variables.

## Main results

* `FurtherNotions.AnnulusBasis.isShiftFamily_meridian`: the brackets.
* `FurtherNotions.AnnulusBasis.meridian_apply_one`: the values at `1`.
* `FurtherNotions.AnnulusBasis.meridian_twist_mul`: the twisted product of two eigenvectors, one on
  either side, is an eigenvector.
-/

noncomputable section

open Homfly Homfly.FramedAnnulus Homfly.Cables Homfly.TorusAlgebra MvPolynomial SymmetricFunction
open EllipticHall (SatisfiesBracket qDiff qDiff_neg qDiff_ne_zero)

namespace FurtherNotions.AnnulusBasis

variable {K : Type*} [Field K] {v s : Kˣ} {P : ℤ × ℤ → TorusAlgebra v s}
  (hP : ∀ x, x ≠ 0 → IsSlopePowerSum v s x (P x))
  (hgen : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
  {ρ : TorusAlgebra v s →ₐ[K] Module.End K (AnnulusAlgebra v s)}
  (hρ : ρ.toLinearMap = FramedSkein.collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Skein.Lens.isCollarOfEnd_shell)
  (hbr : ∀ x y, SatisfiesBracket s P x y)
  {Θ : MvPolynomial (ℕ ⊕ ℕ) K ≃ₐ[K] AnnulusAlgebra v s}
  (hΘ : ∀ i, Θ (X i) = signedPowerSum v s (degree i))

/-- The operator of `P_(n,e)` on polynomials in power sums. -/
def meridianOperator (ρ : TorusAlgebra v s →ₐ[K] Module.End K (AnnulusAlgebra v s))
    (P : ℤ × ℤ → TorusAlgebra v s) (Θ : MvPolynomial (ℕ ⊕ ℕ) K ≃ₐ[K] AnnulusAlgebra v s)
    (e n : ℤ) : MvPolynomial (ℕ ⊕ ℕ) K →ₗ[K] MvPolynomial (ℕ ⊕ ℕ) K :=
  Θ.symm.toLinearMap ∘ₗ ρ (P (n, e)) ∘ₗ Θ.toLinearMap

include hP hgen hρ hbr hΘ in
/-- The brackets with the variables. -/
theorem isShiftFamily_meridian (e : ℤ) : IsShiftFamily degree
    (fun i => qDiff s (-(e * degree i))) (meridianOperator ρ P Θ e) := by
  intro n i f
  have h : ρ (P (n, e)) * ρ (P (degree i, 0)) = ρ (P (degree i, 0)) * ρ (P (n, e)) +
      qDiff s (-(e * degree i)) • ρ (P (n + degree i, e)) := by
    have h' := congrArg ρ (hbr (n, e) (degree i, 0))
    rw [map_sub, map_mul, map_mul, map_smul, sub_eq_iff_eq_add'] at h'
    simpa [EllipticHall.det] using h'
  have h' := congrArg Θ.symm (LinearMap.congr_fun h (Θ f))
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    apply_horizontal hP hgen hρ (degree_ne_zero i), ← hΘ, map_mul, AlgEquiv.symm_apply_apply] at h'
  simpa [meridianOperator] using h'

include hP hgen hρ hΘ in
/-- On one side the values at `1` are an exponential of power sums. -/
theorem meridian_side_apply_one [CharZero K] {f : ℕ → ℕ ⊕ ℕ} {u e : ℤ} (hu : u = 1 ∨ u = -1)
    (he : e = 1 ∨ e = -1) (hf : ∀ k : ℕ, degree (f k) = u * (k + 1 : ℕ)) (m : ℕ) :
    meridianOperator ρ P Θ e (u * (m + 1 : ℕ)) 1 =
      (-(((v ^ (u * e) : Kˣ) : K) / qDiff s (u * e))) •
        rename f (powerSumExp (fun j => qDiff s (-(e * (u * j)))) (m + 1)) := by
  set κ : ℕ → K := fun j => qDiff s (-(e * (u * j))) with hκ
  set γ : K := -(((v ^ (u * e) : Kˣ) : K) / qDiff s (u * e)) with hγ
  set κ₀ : K := qDiff s (u * e) * ((v ^ (-(u * e)) : Kˣ) : K) with hκ₀
  have hue : u * e ≠ 0 := mul_ne_zero (by omega) (by omega)
  have hq : qDiff s (u * e) ≠ 0 := qDiff_ne_zero s hgen hue
  have hκγ : κ₀ * γ = -1 := by
    have h1 : ((v ^ (-(u * e)) : Kˣ) : K) * ((v ^ (u * e) : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    rw [hκ₀, hγ, mul_neg, mul_div_assoc', mul_assoc, h1, mul_one, div_self hq]
  have hκ' : ∀ j : ℕ, qDiff s (u * e * j) = -κ j := fun j => by
    rw [hκ, ← qDiff_neg, neg_neg]
    congr 1
    ring
  have hX : ∀ (k : ℕ) (c : AnnulusAlgebra v s),
      Θ.symm (ρ (P (u * (k + 1 : ℕ), 0)) c) = X (f k) * Θ.symm c := fun k c => by
    rw [apply_horizontal hP hgen hρ (mul_ne_zero (by omega) (by omega)), ← hf, ← hΘ, map_mul,
      Θ.symm_apply_apply]
  set x : ℕ → MvPolynomial (ℕ ⊕ ℕ) K := fun m => Θ.symm (ρ (P (u * m, e)) 1) with hx
  have hx' : ∀ m : ℕ, meridianOperator ρ P Θ e (u * m) 1 = x m := fun m => by
    simp [meridianOperator, hx]
  set h : ℕ → MvPolynomial (ℕ ⊕ ℕ) K := fun m => rename f (powerSumExp κ m) with hh
  have hh0 : h 0 = 1 := by simp [hh, powerSumExp, completeOfPowerSum]
  have hnewton : ∀ m : ℕ, ((m : K) + 1) • h (m + 1) =
      ∑ i ∈ Finset.range (m + 1), κ (i + 1) • (X (f i) * h (m - i)) := fun m => by
    have h' := congrArg (rename f : _ → MvPolynomial (ℕ ⊕ ℕ) K) (succ_mul_completeOfPowerSum
      (fun j => C (κ j) * (X (j - 1) : MvPolynomial ℕ K)) m)
    simp only [map_mul, map_add, map_natCast, map_one, map_sum, rename_C, rename_X,
      Nat.add_sub_cancel] at h'
    have e : ((m : MvPolynomial (ℕ ⊕ ℕ) K) + 1) = C ((m : K) + 1) := by simp
    rw [e, C_mul'] at h'
    refine h'.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [mul_assoc, C_mul']
    rfl
  rw [hx']
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hterm : ∀ i ∈ Finset.range m, Θ.symm ((κ₀ * qDiff s (u * e * (1 + i : ℕ))) •
        ρ (P (u * (1 + i : ℕ), 0)) (ρ (P (u * (m + 1 - (1 + i) : ℕ), e)) 1)) =
          κ (i + 1) • (X (f i) * h (m - i)) := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have e1 : Θ.symm (ρ (P (u * (m + 1 - (1 + i) : ℕ), e)) 1) = γ • h (m - i) := by
        have h' := ih (m - i - 1) (by omega)
        rw [show m - i - 1 + 1 = m - i by omega] at h'
        rw [show m + 1 - (1 + i) = m - i by omega]
        exact h'
      have hc : κ₀ * -κ (i + 1) * γ = κ (i + 1) := by linear_combination -κ (i + 1) * hκγ
      rw [add_comm 1 i] at e1 ⊢
      rw [map_smul, hX, e1, hκ', mul_smul_comm, smul_smul, hc]
    have hn := congrArg Θ.symm (apply_newton hP hgen hρ u e hu he (m + 1) m.succ_pos)
    rw [Finset.sum_Ico_eq_sum_range, map_sub, map_sum, map_smul, map_smul, hX, map_one Θ.symm,
      mul_one, hκ', Nat.add_sub_cancel, Finset.sum_congr rfl hterm] at hn
    have hm := hnewton m
    rw [Finset.sum_range_succ, Nat.sub_self, hh0, mul_one] at hm
    have hne : ((m + 1 : ℕ) : K) * κ₀ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 m.succ_ne_zero)
      (left_ne_zero_of_mul (hκγ ▸ neg_ne_zero.2 one_ne_zero))
    refine smul_right_injective _ hne (hn.trans ?_)
    change _ = (((m + 1 : ℕ) : K) * κ₀) • γ • h (m + 1)
    rw [smul_smul, mul_assoc, hκγ, mul_neg_one, Nat.cast_succ, neg_smul, neg_smul, hm]
    abel

include hP hgen hρ hbr hΘ in
/-- The values at `1` are the sum of two exponentials of power sums. -/
theorem meridian_apply_one [CharZero K] {e : ℤ} (he : e = 1 ∨ e = -1) (n : ℤ) :
    meridianOperator ρ P Θ e n 1 =
      halfSeries Sum.inl 1 (fun m => qDiff s (-(e * m))) (-(((v ^ e : Kˣ) : K) / qDiff s e)) n +
        halfSeries Sum.inr (-1) (fun m => qDiff s (-(e * m)))
          (-(((v ^ (-e) : Kˣ) : K) / qDiff s (-e))) n := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · have h' := meridian_side_apply_one hP hgen hρ hΘ (f := Sum.inr) (u := -1) (Or.inr rfl) he
      (fun k => by simp [degree]) (n.natAbs - 1)
    rw [show ((-1 : ℤ) * ((n.natAbs - 1 + 1 : ℕ) : ℤ)) = n by omega] at h'
    rw [h', halfSeries, if_neg (by omega), zero_add, halfSeries, if_pos (by omega), neg_one_mul e,
      show (-1 * n).natAbs = n.natAbs - 1 + 1 by omega]
  · have h' := congrArg Θ.symm (apply_vertical hP hgen hρ hbr (n := e) (by omega))
    rw [map_smul, map_one Θ.symm] at h'
    have e1 : meridianOperator ρ P Θ e 0 1 = EllipticHall.Difference.vacuumEigen s v e • 1 := by
      simpa [meridianOperator] using h'
    rw [e1, halfSeries_zero, halfSeries_zero, ← C_add, ← C_eq_smul_one, qDiff_neg, div_neg, neg_neg,
      EllipticHall.Difference.vacuumEigen, qDiff, neg_neg, sub_div, sub_eq_neg_add]
  · have h' := meridian_side_apply_one hP hgen hρ hΘ (f := Sum.inl) (u := 1) (Or.inl rfl) he
      (fun k => by simp [degree]) (n.natAbs - 1)
    rw [show ((1 : ℤ) * ((n.natAbs - 1 + 1 : ℕ) : ℤ)) = n by omega] at h'
    rw [h', halfSeries, if_pos (by omega), halfSeries, if_neg (by omega), add_zero, one_mul e,
      show (1 * n).natAbs = n.natAbs - 1 + 1 by omega]

/-- The weights of the variables: the absolute values of the degrees. -/
def weight : ℕ ⊕ ℕ → K :=
  Sum.elim (fun k => k + 1) fun k => k + 1

include hP hgen hρ hbr hΘ in
/-- The twisted product of an eigenvector on the left and one on the right. -/
theorem meridian_twist_mul [CharZero K] {e : ℤ} (he : e = 1 ∨ e = -1)
    {U : MvPolynomial (ℕ ⊕ ℕ) K ≃ₗ[K] MvPolynomial (ℕ ⊕ ℕ) K} (h1 : U 1 = 1)
    (hU : ∀ i f, U (X i * f) = X i * U f - (weight i : K) • pderiv i.swap (U f))
    (hUd : ∀ i f, pderiv i (U f) = U (pderiv i f)) {f g : MvPolynomial ℕ K} {α β : K}
    (hα : meridianOperator ρ P Θ e 0 (rename Sum.inl f) = α • rename Sum.inl f)
    (hβ : meridianOperator ρ P Θ e 0 (rename Sum.inr g) = β • rename Sum.inr g) :
    meridianOperator ρ P Θ e 0 (U (rename Sum.inl f * rename Sum.inr g)) =
      (α + β - (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))) •
        U (rename Sum.inl f * rename Sum.inr g) := by
  have hc : (Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ))ᶜ = Set.range Sum.inr :=
    Set.isCompl_range_inl_range_inr.compl_eq
  have h := apply_twist_mul (d := degree) (w := weight) (τ := Sum.swap) hU hUd h1
    (S := Set.range Sum.inl) (by rintro (i | i) <;> simp)
    (isShiftFamily_meridian hP hgen hρ hbr hΘ e)
    (meridian_apply_one hP hgen hρ hbr hΘ he) halfSeries_mem_supported
    (fun n => hc ▸ halfSeries_mem_supported n) ?_ ?_ halfSeries_zero halfSeries_zero
    (rename_mem_supported _ f) (hc ▸ rename_mem_supported _ g) hα hβ
  · rw [h]
    congr 2
    have h2 : qDiff s 1 = (s : K) - ↑s⁻¹ := by simp [qDiff]
    rcases he with rfl | rfl
    · rw [qDiff_neg, div_neg, neg_neg, h2, zpow_one, zpow_neg_one]
      ring
    · rw [neg_neg, qDiff_neg, div_neg, neg_neg, h2, zpow_one, zpow_neg_one]
      ring
  · rintro (i | i) hi n
    · exact absurd ⟨i, rfl⟩ hi
    · have h := smul_pderiv_halfSeries (K := K) (f := Sum.inl) (ε := 1)
        (κ := fun m => qDiff s (-(e * m))) (c := -(((v ^ e : Kˣ) : K) / qDiff s e))
        Sum.inl_injective rfl i n
      refine h.trans (congrArg₂ _ ?_ (congrArg _ ?_))
      · rw [← qDiff_neg]
        congr 1
        simp only [degree, Sum.elim_inr]
        ring
      · simp only [degree, Sum.elim_inr]
        ring
  · rintro _ ⟨i, rfl⟩ n
    have h := smul_pderiv_halfSeries (K := K) (f := Sum.inr) (ε := -1)
      (κ := fun m => qDiff s (-(e * m))) (c := -(((v ^ (-e) : Kˣ) : K) / qDiff s (-e)))
      Sum.inr_injective rfl i n
    refine h.trans (congrArg₂ _ ?_ (congrArg _ ?_))
    · rw [← qDiff_neg]
      congr 1
      simp only [degree, Sum.elim_inl]
      ring
    · simp only [degree, Sum.elim_inl]
      ring

end FurtherNotions.AnnulusBasis
