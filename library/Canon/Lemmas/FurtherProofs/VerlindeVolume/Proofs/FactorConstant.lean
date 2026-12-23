/-
The constant of a simple factor.
-/
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Gaussian
import Canon.Lemmas.RootSystem.HighestExists

/-!
# The constant of a simple factor

The ratio of the Gaussian integrals over the group and over the torus of a simple factor does not
depend on the scale of the trace form, and it is the volume of the factor.

## Main results

* `FurtherProofs.VerlindeVolume.gaussian_ratio_eq`
-/

open Real Finset QuantumGroup

noncomputable section

namespace FurtherProofs.VerlindeVolume

/-- The powers of the constants of a factor. -/
theorem gaussian_ratio_aux {r N : ℕ} {t Θ W P q δ : ℝ} (ht : 0 < t) (hΘ : 0 < Θ) (hW : 0 < W)
    (hP : 0 < P) (hq : 0 < q) (hδ : 0 < δ) :
    √π ^ (r + 2 * N) / √t ^ (r + 2 * N) =
      ((2 * π) ^ (r + N) * (√δ * √Θ ^ r / (√2 ^ r * √q)) / (2 ^ N * P / Θ ^ N)) *
        (W⁻¹ * ((2 * π) ^ (2 * N) * (W * P * (√(2 * π) ^ r * √(q / δ) /
          √(2 * (4 * π ^ 2 * (t * Θ / 2))) ^ (r + 2 * N))))) := by
  have h1 : √(2 * π) = √2 * √π := Real.sqrt_mul zero_le_two _
  have h2 : √(q / δ) = √q / √δ := Real.sqrt_div hq.le _
  have h3 : √(2 * (4 * π ^ 2 * (t * Θ / 2))) = 2 * π * √t * √Θ := by
    rw [show 2 * (4 * π ^ 2 * (t * Θ / 2)) = (2 * π) ^ 2 * t * Θ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [h1, h2, h3]
  have e1 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have e2 : √Θ ≠ 0 := (Real.sqrt_pos.2 hΘ).ne'
  have e3 : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have e4 : √δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
  have e5 : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have e6 : √(2 : ℝ) ≠ 0 := by positivity
  have hΘ' : Θ = √Θ ^ 2 := (Real.sq_sqrt hΘ.le).symm
  have hπ' : π = √π ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  generalize √Θ = u at *
  generalize √t = v at *
  generalize √q = p at *
  generalize √δ = s at *
  generalize √(2 : ℝ) = y at *
  generalize √π = x at *
  rw [hΘ', hπ']
  field_simp
  ring

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- The values of the positive roots at a weight with positive coordinates have positive
product. -/
theorem prod_form_pos (hC : C.IsFiniteType) {x : I → ℤ} (hx : ∀ i, 0 < x i) :
    0 < ∏ β ∈ hC.finite_positiveRoots.toFinset, (C.form β x : ℝ) :=
  prod_pos fun β hβ => by
    have h := hC.finite_positiveRoots.mem_toFinset.1 hβ
    exact Int.cast_pos.2 (C.form_pos h.2 (CartanDatum.ne_zero_of_mem_roots h.1) hx)

/-- **The constant of a simple factor.** -/
theorem gaussian_ratio_eq (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {t : ℝ} (ht : 0 < t) :
    √π ^ (Fintype.card I + 2 * C.positiveRoots.ncard) /
        √t ^ (Fintype.card I + 2 * C.positiveRoots.ncard) =
      ((2 * π) ^ (Fintype.card I + C.positiveRoots.ncard) *
          √((C.cartan.det : ℝ) * ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ))) /
        ∏ β ∈ hC.finite_positiveRoots.toFinset,
          (2 * (C.form β C.rho : ℝ) / (C.rootNorm C.highestRoot : ℝ))) *
        ((Nat.card C.weylGroup : ℝ)⁻¹ * ((2 * π) ^ (2 * C.positiveRoots.ncard) *
          ((Nat.card C.weylGroup : ℝ) *
            (∏ β ∈ hC.finite_positiveRoots.toFinset, (C.form β C.rho : ℝ)) *
            (√(2 * π) ^ Fintype.card I * √((∏ i, (C.d i : ℝ)) / (C.cartan.det : ℝ)) /
              √(2 * (4 * π ^ 2 * (t * (C.rootNorm C.highestRoot : ℝ) / 2))) ^
                (Fintype.card I + 2 * C.positiveRoots.ncard))))) := by
  have hΘ : (0 : ℝ) < (C.rootNorm C.highestRoot : ℝ) :=
    Int.cast_pos.2 (C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hI).1)
  have hδ : (0 : ℝ) < (C.cartan.det : ℝ) := Int.cast_pos.2 hC.det_cartan_pos
  have hd : 0 < ∏ i, (C.d i : ℝ) := prod_pos fun i _ => Nat.cast_pos.2 (C.d_pos i)
  have hW : (0 : ℝ) < (Nat.card C.weylGroup : ℝ) := by
    have := hC.finite_weylGroup
    exact Nat.cast_pos.2 Nat.card_pos
  have hN : hC.finite_positiveRoots.toFinset.card = C.positiveRoots.ncard :=
    (Set.ncard_eq_toFinset_card _ hC.finite_positiveRoots).symm
  have h1 : √((C.cartan.det : ℝ) * ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ))) =
      √(C.cartan.det : ℝ) * √(C.rootNorm C.highestRoot : ℝ) ^ Fintype.card I /
        (√2 ^ Fintype.card I * √(∏ i, (C.d i : ℝ))) := by
    rw [Real.sqrt_mul hδ.le, prod_div_distrib, prod_mul_distrib, prod_const, prod_const, card_univ,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), sqrt_pow_eq hΘ.le,
      sqrt_pow_eq zero_le_two, mul_div_assoc]
  have h2 : ∏ β ∈ hC.finite_positiveRoots.toFinset,
      (2 * (C.form β C.rho : ℝ) / (C.rootNorm C.highestRoot : ℝ)) =
        2 ^ C.positiveRoots.ncard *
          (∏ β ∈ hC.finite_positiveRoots.toFinset, (C.form β C.rho : ℝ)) /
            (C.rootNorm C.highestRoot : ℝ) ^ C.positiveRoots.ncard := by
    rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_const, hN]
  rw [h1, h2, gaussian_ratio_aux (N := C.positiveRoots.ncard) (r := Fintype.card I) ht hΘ hW
    (prod_form_pos (x := C.rho) hC fun _ => Int.one_pos) hd hδ, mul_div_assoc (√(C.cartan.det : ℝ))]

end FurtherProofs.VerlindeVolume

end
