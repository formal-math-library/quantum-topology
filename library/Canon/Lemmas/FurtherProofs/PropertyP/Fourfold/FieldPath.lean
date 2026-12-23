/-
Paths of complex structures on the slices of a neck.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DegreeInvariance
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlanarMap
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TorusGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PathMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TurnedSpace

/-!
# Paths of complex structures

A complex structure on a framed manifold is a function with values in the imaginary units.  A change
of the frame by invertible matrices, which need not be rotations, still carries it to such a
function, and paths of matrices give paths of functions.  If at the start of a path the function is
the conjugate of a constant by a unit function, then so it is at its end, and the unit functions
have the same degree.

## Main definitions

* `FurtherProofs.PropertyP.unitTurn M s`: the complex structure `s` in the frame changed by `M`.
* `FurtherProofs.PropertyP.IsConjField f G d u q`: the function `q` is the conjugate of `d` by a
  unit function of the degree of `u`.

## Main results

* `FurtherProofs.PropertyP.IsConjField.of_path`
* `FurtherProofs.PropertyP.IsConjField.of_matrixPath`
-/

open scoped Quaternion Matrix Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {M O : Matrix (Fin 4) (Fin 4) ℝ} {s : ℍ[ℝ]}

/-- The coefficients of the complex structure in a changed frame. -/
theorem quaternionTurn_eq (M : Matrix (Fin 4) (Fin 4) ℝ) (hs : s.re = 0) :
    quaternionTurn M s = ⟨0, -((M 0 ᵥ* leftMatrix s) ⬝ᵥ M 1), -((M 0 ᵥ* leftMatrix s) ⬝ᵥ M 2),
      -((M 0 ᵥ* leftMatrix s) ⬝ᵥ M 3)⟩ := by
  ext <;> simp [quaternionTurn, selfDualTurn, minor, Matrix.mulVec, Matrix.vecMul, dotProduct,
    leftMatrix, Fin.sum_univ_three, Fin.sum_univ_four, hs] <;> ring

/-- Invertible matrices do not carry imaginary units to zero. -/
theorem quaternionTurn_ne_zero (hM : M.det ≠ 0) (hs : s * s = -1) : quaternionTurn M s ≠ 0 := by
  have hs0 := (im_of_mul_self hs).1
  intro h
  rw [quaternionTurn_eq M hs0] at h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, neg_eq_zero] at h1 h2 h3
  have h4 : M *ᵥ (M 0 ᵥ* leftMatrix s) = 0 := by
    funext i
    rw [Matrix.mulVec, dotProduct_comm]
    fin_cases i
    · simp [Matrix.vecMul, dotProduct, leftMatrix, Fin.sum_univ_four, hs0]
      ring
    exacts [h1, h2, h3]
  have h5 := Matrix.eq_zero_of_mulVec_eq_zero hM h4
  have h6 : M 0 ᵥ* leftMatrix s ᵥ* leftMatrix s = 0 := by rw [h5, Matrix.zero_vecMul]
  have h7 : leftMatrix (-1) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [leftMatrix]
  rw [Matrix.vecMul_vecMul, ← leftMatrix_mul, hs, h7, Matrix.vecMul_neg, Matrix.vecMul_one,
    neg_eq_zero] at h6
  exact hM (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun h6))

/-- A rotation, followed by any change of the frame. -/
theorem quaternionTurn_mul_left (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : O ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hs : s.re = 0) :
    quaternionTurn (M * O) s = quaternionTurn M (quaternionTurn O s) := by
  have h1 : ∀ i, (M * O) i = M i ᵥ* O := fun i => rfl
  have h2 : ∀ v w : Fin 4 → ℝ, (v ᵥ* O) ⬝ᵥ (w ᵥ* O) = v ⬝ᵥ w := fun v w => by
    rw [← Matrix.mulVec_transpose O w, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hO).1,
      Matrix.vecMul_one]
  have h3 : ∀ i, ((M * O) 0 ᵥ* leftMatrix s) ⬝ᵥ (M * O) i =
      (M 0 ᵥ* leftMatrix (quaternionTurn O s)) ⬝ᵥ M i := fun i => by
    rw [h1, h1, Matrix.vecMul_vecMul, mul_leftMatrix hO, ← Matrix.vecMul_vecMul, h2]
  rw [quaternionTurn_eq _ hs, quaternionTurn_eq M (s := quaternionTurn O s) hs]
  simp only [h3]
  rfl

/-- The complex structure `s` in the frame changed by the matrix `M`. -/
def unitTurn (M : Matrix (Fin 4) (Fin 4) ℝ) (s : ℍ[ℝ]) : ℍ[ℝ] :=
  ‖quaternionTurn M s‖⁻¹ • quaternionTurn M s

theorem unitTurn_mul_self (hM : M.det ≠ 0) (hs : s * s = -1) :
    unitTurn M s * unitTurn M s = -1 :=
  normalize_mul_self (im_of_mul_self hs).1 (quaternionTurn_ne_zero hM hs)

theorem unitTurn_eq (hO : O ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hs : s * s = -1) :
    unitTurn O s = quaternionTurn O s := by
  have h1 : quaternionTurn O s * quaternionTurn O s = -1 := by
    rw [← quaternionTurn_mul hO, hs, quaternionTurn_neg_one]
  have h2 := congrArg norm h1
  rw [norm_mul, norm_neg, norm_one] at h2
  rw [unitTurn, (mul_self_eq_one_iff.1 h2).resolve_right fun h =>
    absurd (norm_nonneg (quaternionTurn O s)) (by rw [h]; norm_num), inv_one, one_smul]

theorem unitTurn_mul_left (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : O ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hs : s * s = -1) :
    unitTurn (M * O) s = unitTurn M (quaternionTurn O s) := by
  rw [unitTurn, quaternionTurn_mul_left M hO (im_of_mul_self hs).1, unitTurn]

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {M : X → Matrix (Fin 4) (Fin 4) ℝ} {s : X → ℍ[ℝ]}

/-- The quotient of a smooth function by its norm is smooth. -/
theorem contMDiff_normalize {q : X → ℍ[ℝ]} (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) (h0 : ∀ x, q x ≠ 0) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ‖q x‖⁻¹ • q x := fun x =>
  (((contDiffAt_norm ℝ (h0 x)).comp_contMDiffAt (hq x)).inv₀ (norm_ne_zero_iff.2 (h0 x))).smul
    (hq x)

theorem contMDiff_quaternionTurn (hM : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => M x i j)
    (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => quaternionTurn (M x) (s x) :=
  contDiff_quaternionTurn.comp_contMDiff (f := fun x => (fun i j => M x i j, s x))
    ((contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 (hM i)).prodMk_space hs)

theorem contMDiff_unitTurn (hM : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => M x i j)
    (hM0 : ∀ x, (M x).det ≠ 0) (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs1 : ∀ x, s x * s x = -1) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => unitTurn (M x) (s x) :=
  contMDiff_normalize (contMDiff_quaternionTurn hM hs) fun x =>
    quaternionTurn_ne_zero (hM0 x) (hs1 x)

end Smooth

section Degree

open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame gaugeDegree)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The function `q` is the conjugate of `d` by an invariant unit function which has the same degree
as the unit function `u`. -/
def IsConjField [MeasurableSpace N] [BorelSpace N] {o : Manifold.Orientation (𝓡 3) N}
    (f : OrientedFrame o) (G : Type*) [Group G] [MulAction G N] (d : ℍ[ℝ]) (u q : N → ℍ[ℝ]) :
    Prop :=
  ∃ v ∈ InstantonFloer.Closed.gaugeGroup N, (∀ (g : G) y, v (g • y) = v y) ∧
    gaugeDegree f v = gaugeDegree f u ∧ ∀ y, q y = v y * d * star (v y)

variable [MeasurableSpace N] [BorelSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {f : OrientedFrame o} {G : Type*} [Group G] [MulAction G N] {u : N → ℍ[ℝ]} {d : ℍ[ℝ]}
  [CompactSpace N] [T2Space N]

/-- **The end of a path of complex structures.** -/
theorem IsConjField.of_path {q : ℝ × N → ℍ[ℝ]} (h : IsConjField f G d u fun y => q (0, y))
    (hq : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (hq1 : ∀ p, q p * q p = -1)
    (hqG : ∀ t (g : G) y, q (t, g • y) = q (t, y)) : IsConjField f G d u fun y => q (1, y) := by
  obtain ⟨v, hv, hvG, hvd, h0⟩ := h
  obtain ⟨w, hw, hw1, hw0, hwq, hwG⟩ := exists_conj_path hq hq1
  have hs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × N => star (w p) * v p.2 :=
    contDiff_mul.comp_contMDiff
      ((conjugation.contDiff.comp_contMDiff hw).prodMk_space (hv.1.comp contMDiff_snd))
  have hg : ∀ t : ℝ, (fun y => star (w (t, y)) * v y) ∈ InstantonFloer.Closed.gaugeGroup N :=
    fun t => ⟨hs.comp (contMDiff_const.prodMk contMDiff_id), fun y => by
      rw [norm_mul, Quaternion.norm_star, hw1, hv.2, one_mul]⟩
  refine ⟨fun y => star (w (1, y)) * v y, hg 1, fun g y => ?_, ?_, fun y => ?_⟩
  · dsimp only
    rw [hvG, hwG (g • y) y fun t => hqG t g y]
  · rw [gaugeDegree_eq_of_homotopy f hs hg 1 0, ← hvd]
    simp [hw0]
  · dsimp only at h0 ⊢
    rw [hwq, h0]
    simp only [star_mul, star_star, mul_assoc]

/-- **The end of a path of frames.** -/
theorem IsConjField.of_matrixPath {M : ℝ × N → Matrix (Fin 4) (Fin 4) ℝ} {s : N → ℍ[ℝ]}
    (h : IsConjField f G d u fun y => unitTurn (M (0, y)) (s y))
    (hM : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => M p i j) (hM0 : ∀ p, (M p).det ≠ 0)
    (hMG : ∀ t (g : G) y, M (t, g • y) = M (t, y)) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hs1 : ∀ y, s y * s y = -1) (hsG : ∀ (g : G) y, s (g • y) = s y) :
    IsConjField f G d u fun y => unitTurn (M (1, y)) (s y) :=
  h.of_path (q := fun p => unitTurn (M p) (s p.2))
    (contMDiff_unitTurn hM hM0 (hs.comp contMDiff_snd) fun p => hs1 p.2)
    (fun p => unitTurn_mul_self (hM0 p) (hs1 p.2)) fun t g y => by simp only [hMG, hsG]

end Degree

end FurtherProofs.PropertyP
