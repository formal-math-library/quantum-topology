/-
Matrices and complex structures over a circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FieldPath
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PeriodicTurn

/-!
# Frames over a circle

A smooth matrix of positive determinant over the product of a circle and a vector space is homotopic
to the identity or to one turn about a plane.  A given complex structure is carried to the standard
one, and the turn may be multiplied by the square of a function with values in the circle.

## Main results

* `FurtherProofs.PropertyP.exists_circleTurn`
-/

open scoped ContDiff Quaternion Manifold
open Set Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- The half turns are unit complex numbers. -/
theorem unitQuaternion_exp (θ : ℝ) :
    unitQuaternion unitI (Complex.exp ((θ / 2 : ℝ) * Complex.I)) = halfTurn θ := by
  simp only [unitQuaternion, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ext <;> simp <;> simp [unitI]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- **Matrices over a circle.**  There are unit quaternions `a` which carry `q` to the standard unit
and are homotopic to one, and up to them and the homotopy `γ` the matrix `M` is the rotation by the
power `m` of the angle, multiplied by the square of `r`. -/
theorem exists_circleTurn {M : ℝ × B → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun p => M p i j) (hM0 : ∀ p, 0 < (M p).det)
    (hMp : ∀ θ b, M (θ + 2 * π, b) = M (θ, b))
    {q : ℝ × B → ℍ[ℝ]} (hq : ContDiff ℝ ∞ q) (hq1 : ∀ p, q p * q p = -1)
    (hqp : ∀ θ b, q (θ + 2 * π, b) = q (θ, b))
    {r : ℝ × B → ℂ} (hr : ContDiff ℝ ∞ r) (hr1 : ∀ p, ‖r p‖ = 1)
    (hrp : ∀ θ b, r (θ + 2 * π, b) = r (θ, b)) :
    ∃ (m : ℕ) (γ : ℝ × ℝ × B → Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ × ℝ × B → ℍ[ℝ]),
      (∀ i j, ContDiff ℝ ∞ fun p => γ p i j) ∧ (∀ p, 0 < (γ p).det) ∧ (∀ p, γ (0, p) = 1) ∧
      (∀ t θ b, γ (t, θ + 2 * π, b) = γ (t, θ, b)) ∧
      ContDiff ℝ ∞ a ∧ (∀ p, ‖a p‖ = 1) ∧ (∀ p, a (0, p) = 1) ∧
      (∀ t θ b, a (t, θ + 2 * π, b) = a (t, θ, b)) ∧
      ∀ p, a (1, p) * q p * star (a (1, p)) = unitI ∧
        M p = γ (1, p) * (normalMatrix unitI ((r p ^ 2 * Complex.exp (p.1 * Complex.I)) ^ m) *
          pairTurn (a (1, p)) (a (1, p))) := by
  obtain ⟨w, hw, hw1, hqw, hwp⟩ := exists_conj_unitI hq hq1
  obtain ⟨H, hH, hH1, hH0, hHw, hHp⟩ := exists_unit_homotopy (by simp) hw hw1
  have h2π : 2 * π ≠ 0 := by positivity
  obtain ⟨ε, g, hg, hg0, hg1, hg2, hgp⟩ := exists_planeTurn_path
    (M := fun x : (Fin 2 → ℝ) × B => M (2 * π * x.1 0, x.2)) (fun i j => (hM i j).comp
      (by fun_prop)) (fun x => hM0 _) (Fin.forall_fin_two.2 ⟨fun x => by
        simp [mul_add, hMp], fun x => by simp⟩)
  obtain ⟨m, hm, hmε⟩ : ∃ m : ℕ, (m = 0 ∨ m = 1) ∧ (ε 0).val = m :=
    ⟨_, by generalize ε 0 = a; revert a; decide, rfl⟩
  have hrm : ContDiff ℝ ∞ fun p => unitQuaternion unitI (r p ^ m) :=
    (contMDiff_unitQuaternion contMDiff_const (hr.pow m).contMDiff).contDiff
  obtain ⟨K, hK, hK1, hK0, hKr, hKp⟩ := exists_unit_homotopy (by simp) hrm fun p =>
    norm_unitQuaternion unitI_mul_self (by rw [norm_pow, hr1, one_pow])
  let s (θ : ℝ) : Fin 2 → ℝ := (θ / (2 * π)) • Pi.single 0 1
  let u (p : ℝ × ℝ × B) : ℍ[ℝ] := K p * halfTurn (m * p.2.1) * H p
  have hu : ContDiff ℝ ∞ u := (hK.mul (contDiff_halfTurn.comp (by fun_prop))).mul hH
  have hu1 (p) : ‖u p‖ = 1 := by
    simp only [u, norm_mul, hK1, hH1, norm_halfTurn, mul_one]
  have hup (t θ b) : u (t, θ + 2 * π, b) = (-1) ^ m * u (t, θ, b) := by
    have h1 : K (t, θ + 2 * π, b) = K (t, θ, b) := hKp _ _ (fun b => by rw [hrp]) t b
    have h2 : H (t, θ + 2 * π, b) = H (t, θ, b) := hHp _ _ (hwp _ _ (hqp θ)) t b
    simp only [u, h1, h2]
    rcases hm with rfl | rfl
    · simp
    · simp [halfTurn_add]
  refine ⟨m, fun p => g (p.1, s p.2.1, p.2.2) * pairTurn (star (u p)) (star (u p)), H,
    fun i j => ?_, fun p => ?_, fun p => ?_, fun t θ b => ?_, hH, hH1, hH0,
      fun t θ b => hHp _ _ (hwp _ _ (hqp θ)) t b, fun p => ⟨?_, ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × B => (p.1, s p.2.1, p.2.2) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun p => star (u p) := LinearTransport.contDiff_quaternion_star.comp hu
    have h3 (k) : ContDiff ℝ ∞ fun p : ℝ × ℝ × B => g (p.1, s p.2.1, p.2.2) i k := (hg i k).comp h1
    have h4 (k) : ContDiff ℝ ∞ fun p => pairTurn (star (u p)) (star (u p)) k j :=
      (contDiff_pairTurn k j).comp (f := fun p => (star (u p), star (u p))) (h2.prodMk h2)
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (h3 k).mul (h4 k)
  · rw [Matrix.det_mul, det_pairTurn, norm_star, hu1]
    simpa using hg0 _
  · have h1 : u (0, p) = halfTurn (m * p.1) := by simp only [u, hK0, hH0, one_mul, mul_one]
    have h2 : torusAngle ε (s p.1) = m * p.1 := by
      simp only [torusAngle, Fin.sum_univ_two, hmε, s]
      simp
      field_simp
    simp only [hg1, h1, h2, ← pairTurn_halfTurn]
    exact pairTurn_mul_star (norm_halfTurn _) (norm_halfTurn _)
  · have h1 : (s (θ + 2 * π), b) = (s θ, b) + (Pi.single 0 1, 0) := by
      rw [Prod.mk_add_mk, add_zero]
      simp only [s]
      rw [add_div, div_self h2π, add_smul, one_smul]
    have h2 := hgp t 0 (s θ, b)
    simp only [← h1] at h2
    simp only [h2, hup]
    rcases hm with rfl | rfl
    · simp
    · simp [pairTurn_neg]
  · have h1 := self_mul_star_of_norm_eq_one (hw1 p)
    rw [hHw, hqw, mul_assoc, mul_assoc, mul_assoc, h1, mul_one, ← mul_assoc, h1, one_mul]
  · have h1 : (r p ^ 2 * Complex.exp (p.1 * Complex.I)) ^ m =
        r p ^ m * Complex.exp ((m * p.1 / 2 : ℝ) * Complex.I) *
          (r p ^ m * Complex.exp ((m * p.1 / 2 : ℝ) * Complex.I)) := by
      rcases hm with rfl | rfl
      · simp
      · have h1 : Complex.exp (p.1 * Complex.I) = Complex.exp ((p.1 / 2 : ℝ) * Complex.I) *
            Complex.exp ((p.1 / 2 : ℝ) * Complex.I) := by
          rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_halves]
        rw [Nat.cast_one, one_mul, pow_one, pow_one, h1]
        ring
    have h2 : 2 * π * s p.1 0 = p.1 := by simp [s, mul_div_cancel₀ _ h2π]
    have h3 : ‖r p ^ m * Complex.exp ((m * p.1 / 2 : ℝ) * Complex.I)‖ = 1 := by
      rw [norm_mul, norm_pow, hr1, one_pow, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [h1, normalMatrix_eq unitI_mul_self h3, unitQuaternion_mul unitI_mul_self,
      unitQuaternion_exp, ← pairTurn_mul, ← hKr, mul_assoc,
      pairTurn_star_mul (hu1 (1, p)) (hu1 (1, p)), mul_one, hg2, h2]

end FurtherProofs.PropertyP
