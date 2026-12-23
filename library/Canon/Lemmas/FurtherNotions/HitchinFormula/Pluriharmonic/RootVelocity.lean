/-
The velocity of representations near an abelian one.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Coplanar
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.HandleForm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Velocities of quadruples of quaternions at complex ones

Representations of the surface group of genus two near a reducible one come from quadruples of
quaternions by conjugating the members of each pair with the square root of their product.  For a
curve of quadruples that begins at complex ones the velocity of the conjugated members is computed.

## Main results

* `FurtherNotions.HitchinFormula.exists_half_eq`: the square root of a unit complex number.
* `FurtherNotions.HitchinFormula.exists_hasDerivAt_toRep`: the velocity.
-/

open FurtherTheory.Faithful.Tip Quaternion
open scoped ComplexConjugate Topology

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- A complex number is a unit quaternion if and only if it has modulus one. -/
theorem norm_coe_eq_one_iff {z : ℂ} : ‖(z : ℍ[ℝ])‖ = 1 ↔ ‖z‖ = 1 := by
  have h : (z : ℍ[ℝ]) = flat (z.re, z.im, 0) := by ext <;> simp
  rw [h, norm_flat_eq_one_iff, ← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

/-- The square root of a unit complex number, as a quaternion. -/
theorem exists_half_eq {q : ℂ} (hq : ‖q‖ = 1) (h : (‖(q : ℍ[ℝ])‖ : ℍ[ℝ]) + q ≠ 0) :
    ∃ r : ℂ, half q = r ∧ ‖r‖ = 1 ∧ r.re ≠ 0 ∧ q = r ^ 2 := by
  have hq' : ‖(q : ℍ[ℝ])‖ = 1 := norm_coe_eq_one_iff.2 hq
  have h1 : half q = (((‖(1 : ℍ[ℝ]) + q‖⁻¹ : ℝ) * (1 + q) : ℂ) : ℍ[ℝ]) := by
    rw [half, hq', Quaternion.coe_one]
    generalize ‖(1 : ℍ[ℝ]) + q‖⁻¹ = c
    ext <;> simp
    ring
  have h2 := norm_half h
  have h3 := half_mul_half h
  rw [h1] at h2 h3
  set r : ℂ := (‖(1 : ℍ[ℝ]) + q‖⁻¹ : ℝ) * (1 + q)
  rw [hq', inv_one, one_smul, ← Quaternion.coeComplex_mul] at h3
  have h4 : r * r = q := by
    refine Complex.ext ?_ ?_
    · simpa using congrArg (·.re) h3
    · simpa using congrArg (·.imI) h3
  rw [norm_coe_eq_one_iff] at h2
  refine ⟨r, h1, h2, fun h0 => h ?_, by rw [← h4, sq]⟩
  have h5 : r.im * r.im = 1 := by
    have h6 := Complex.normSq_eq_norm_sq r
    rwa [Complex.normSq_apply, h0, mul_zero, zero_add, h2, one_pow] at h6
  rw [hq', ← h4]
  ext <;> simp [h0, h5]

variable {F : ℝ → Quadruple} {F' : Quadruple} (hF : HasDerivAt F F' 0) {A : Fin 2 × Fin 2 → ℂ}
  (hA : ∀ x, ‖A x‖ = 1) (h0 : ∀ x, F 0 x = A x) (hsl : IsSlit (F 0)) {t η : Fin 2 × Fin 2 → ℝ}
  (hF' : ∀ x, F' x = flat (-(t x * (A x).im), t x * (A x).re, η x)) {r : ℂ} {i : Fin 2}
  (hr : half ((A (i, 0) * A (i, 1) : ℂ) : ℍ[ℝ]) = r) (hr0 : r.re ≠ 0)

include hF hA h0 hsl hF' hr hr0 in
/-- The velocity of the square root of a product. -/
theorem exists_hasDerivAt_root : ∃ x y : ℝ, r.re * x + r.im * y = 0 ∧
    HasDerivAt (fun u => root (F u (i, 0)) (F u (i, 1)))
      (flat (x, y, ((A (i, 0)).re * η (i, 1) + (A (i, 1)).re * η (i, 0)) / (2 * r.re))) 0 := by
  set R : ℝ → ℍ[ℝ] := fun u => root (F u (i, 0)) (F u (i, 1)) with hR
  set S : ℝ → ℍ[ℝ] := fun u => sym (F u (i, 0)) (F u (i, 1)) with hS
  have hS0 : S 0 = ((A (i, 0) * A (i, 1) : ℂ) : ℍ[ℝ]) := by
    simp only [hS, h0]
    ext <;> simp [sym] <;> ring
  have hR0 : R 0 = r := (congrArg half hS0).trans hr
  have hF1 : ∀ x, HasDerivAt (fun u => F u x) (F' x) 0 := hasDerivAt_pi.1 hF
  obtain ⟨X, hX⟩ : ∃ X, HasDerivAt R X 0 := ⟨_, ((contDiffAt_root hsl i).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hF⟩
  have hev : ∀ᶠ u in 𝓝 0, IsSlit (F u) := hF.continuousAt.eventually (eventually_isSlit hsl)
  have hS1 : ‖S 0‖ = 1 := by rw [hS0, norm_coe_eq_one_iff, norm_mul, hA, hA, one_mul]
  -- the square
  have h1 := hX.mul hX
  have h2 : HasDerivAt S _ 0 := (((hF1 (i, 0)).mul (hF1 (i, 1))).add
    ((hF1 (i, 1)).mul (hF1 (i, 0)))).const_smul (2⁻¹ : ℝ)
  have hS2 : ‖S 0‖ ≠ 0 := by rw [hS1]; exact one_ne_zero
  have h3 : HasDerivAt (fun u => ‖S u‖⁻¹) _ 0 :=
    ((h2.differentiableAt.norm ℝ (norm_ne_zero_iff.1 hS2)).inv hS2).hasDerivAt
  have h4 := h1.unique ((h3.smul h2).congr_of_eventuallyEq
    (hev.mono fun u hu => half_mul_half (hu i)))
  rw [hS1, hR0, hS0] at h4
  simp only [h0, hF'] at h4
  have e2 := congrArg (·.imJ) h4
  have e3 := congrArg (·.imK) h4
  simp at e2 e3
  -- the norm
  have h5 : HasDerivAt (fun u => ‖R u‖ ^ 2) _ 0 := hX.norm_sq
  have h6 := h5.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    (hev.mono fun u hu => by simp [R, hu.norm_root i]))
  rw [hR0, Quaternion.inner_def] at h6
  simp at h6
  refine ⟨X.re, X.imI, by linarith, hX.congr_deriv ?_⟩
  ext
  · rfl
  · rfl
  · exact (eq_div_iff (mul_ne_zero two_ne_zero hr0)).2 (by linarith)
  · exact (mul_eq_zero.1 (by linarith : r.re * X.imK = 0)).resolve_left hr0

include hF hA h0 hsl hF' hr hr0 in
/-- **The velocity of a representation** at complex values: the cocycle of the conjugated pair. -/
theorem exists_hasDerivAt_toRep (hr1 : ‖r‖ = 1) (j : Fin 2) : ∃ X : ℍ[ℝ],
    HasDerivAt (fun u => toRep (F u) (i, j)) X 0 ∧ X * (conj (A (i, j)) : ℂ) =
      imQuat (t (i, j)) (A (i, j) * conj r * (conj r * η (i, j) +
        (((A (i, 0)).re * η (i, 1) + (A (i, 1)).re * η (i, 0)) / (2 * r.re) : ℝ) *
          (A (i, j) - conj (A (i, j))))) := by
  obtain ⟨x, y, hxy, hR⟩ := exists_hasDerivAt_root hF hA h0 hsl hF' hr hr0
  have hR0 : root (F 0 (i, 0)) (F 0 (i, 1)) = r := by
    rw [← hr, root, h0, h0]
    congr 1
    ext <;> simp [sym] <;> ring
  have : StarModule ℝ ℍ[ℝ] := ⟨fun c q => by rw [Quaternion.star_smul, star_trivial c]⟩
  have h1 := (hR.star.mul (hasDerivAt_pi.1 hF (i, j))).mul hR
  refine ⟨_, h1, ?_⟩
  simp only [Pi.mul_apply]
  rw [hR0, h0, hF']
  generalize ((A (i, 0)).re * η (i, 1) + (A (i, 1)).re * η (i, 0)) / (2 * r.re) = g
  have hA1 := Complex.normSq_eq_norm_sq (A (i, j))
  rw [hA, one_pow, Complex.normSq_apply] at hA1
  have hr2 := Complex.normSq_eq_norm_sq r
  rw [hr1, one_pow, Complex.normSq_apply] at hr2
  generalize A (i, j) = a at hA1 ⊢
  generalize t (i, j) = t
  generalize η (i, j) = η
  ext <;> simp
  · linear_combination 2 * (a.re ^ 2 + a.im ^ 2) * hxy
  · linear_combination t * (a.re ^ 2 + a.im ^ 2) * hr2 + t * hA1
  · ring
  · ring

end FurtherNotions.HitchinFormula
