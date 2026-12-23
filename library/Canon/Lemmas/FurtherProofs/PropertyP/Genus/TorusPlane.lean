/-
Products of a torus and a covering of the plane in coordinates.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.PuncturedPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TorusFrame

/-!
# Coordinates of products with a torus

## Main definitions

* `FurtherProofs.PropertyP.torusBasis`: the basis of the coordinates.
* `FurtherProofs.PropertyP.PuncturedPlane.torusMatrix`: the frame of the product in this basis.
* `FurtherProofs.PropertyP.torusPlane`: the coordinates.

## Main results

* `FurtherProofs.PropertyP.mfderiv_torusPlane`
-/

open scoped Manifold ContDiff Matrix
open Set Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

/-- The basis of the product of a plane with coordinates and the complex plane. -/
def torusBasis (i : Fin 4) : (Fin 2 → ℝ) × ℂ :=
  (![(0, 1), (0, Complex.I), (Pi.single 0 1, 0), (Pi.single 1 1, 0)] : Fin 4 → (Fin 2 → ℝ) × ℂ) i

theorem sum_smul_torusBasis (c : Fin 4 → ℝ) :
    ∑ i, c i • torusBasis i = (![c 2, c 3], (⟨c 0, c 1⟩ : ℂ)) := by
  refine Prod.ext (funext fun i => ?_) (Complex.ext ?_ ?_)
  · fin_cases i <;> simp [torusBasis, Fin.sum_univ_four]
  · simp [torusBasis, Fin.sum_univ_four]
  · simp [torusBasis, Fin.sum_univ_four]

theorem det_planeTurn (θ : ℝ) : (planeTurn θ).det = 1 := by
  rw [← pairTurn_halfTurn, det_pairTurn, norm_halfTurn]
  norm_num

theorem contDiff_planeTurn (i j : Fin 4) : ContDiff ℝ ∞ fun θ => planeTurn θ i j := by
  fin_cases i <;> fin_cases j <;> first
    | exact contDiff_const | exact Real.contDiff_cos | exact Real.contDiff_sin
    | exact Real.contDiff_sin.neg

variable {k : ℕ} {Z : PuncturedPlane k}

namespace PuncturedPlane

/-- The frame of the product in the basis, at the end of a path from a rotation of the plane. -/
def torusMatrix (Z : PuncturedPlane k) (n : Fin 2 → ℤ) (p : (Fin 2 → ℝ) × ℂ) (t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  .diagonal (fun i => Real.exp (t * Real.log (![Z.factor p.2, Z.factor p.2, 2, 2] i))) *
    planeTurn (-(2 * Real.pi * ∑ i, n i * p.1 i))

theorem torusMatrix_zero (n : Fin 2 → ℤ) (p : (Fin 2 → ℝ) × ℂ) : Z.torusMatrix n p 0 =
    planeTurn (-(2 * Real.pi * ∑ i, n i * p.1 i)) := by
  simp [torusMatrix]

theorem det_torusMatrix_pos (n : Fin 2 → ℤ) (p : (Fin 2 → ℝ) × ℂ) (t : ℝ) :
    0 < (Z.torusMatrix n p t).det := by
  rw [torusMatrix, Matrix.det_mul, Matrix.det_diagonal, det_planeTurn, mul_one]
  exact Finset.prod_pos fun i _ => Real.exp_pos _

theorem periodic_torusMatrix (n : Fin 2 → ℤ) (t : ℝ) (i : Fin 2) :
    Function.Periodic (fun p => Z.torusMatrix n p t) (Pi.single i 1, 0) := fun p => by
  have h1 : -(2 * Real.pi * ∑ j, (n j : ℝ) * (p.1 j + (Pi.single i 1 : Fin 2 → ℝ) j)) =
      -(2 * Real.pi * ∑ j, n j * p.1 j) - n i * (2 * Real.pi) := by
    simp only [mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  simp only [torusMatrix, Prod.fst_add, Pi.add_apply, h1, planeTurn, Real.cos_sub_int_mul_two_pi,
    Real.sin_sub_int_mul_two_pi, Prod.snd_add, add_zero]

variable [NeZero k]

theorem torusMatrix_one (n : Fin 2 → ℤ) {p : (Fin 2 → ℝ) × ℂ} (hp : Z.toFun p.2 ≠ 0) :
    Z.torusMatrix n p 1 = !![Z.factor p.2, 0, 0, 0; 0, Z.factor p.2, 0, 0;
      0, 0, 2 * Real.cos (2 * Real.pi * ∑ i, n i * p.1 i),
        2 * Real.sin (2 * Real.pi * ∑ i, n i * p.1 i);
      0, 0, -2 * Real.sin (2 * Real.pi * ∑ i, n i * p.1 i),
        2 * Real.cos (2 * Real.pi * ∑ i, n i * p.1 i)] := by
  ext i j
  rw [torusMatrix, Matrix.diagonal_mul, planeTurn]
  fin_cases i <;> fin_cases j <;> simp [Real.exp_log, Z.factor_pos hp]

theorem contDiffAt_torusMatrix (n : Fin 2 → ℤ) (i j : Fin 4) {p : ℝ × (Fin 2 → ℝ) × ℂ}
    (hp : Z.toFun p.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) × ℂ => Z.torusMatrix n p.2 p.1 i j) p := by
  simp only [torusMatrix, Matrix.diagonal_mul]
  have h2 : ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) × ℂ => -(2 * Real.pi * ∑ i, n i * p.2.1 i) := by
    fun_prop
  refine ContDiffAt.mul (Real.contDiff_exp.contDiffAt.comp p (contDiff_fst.contDiffAt.mul ?_))
    ((contDiff_planeTurn i j).comp h2).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) × ℂ => Real.log (Z.factor p.2.2)) p :=
    (ContDiffAt.comp (g := Z.factor) p (Z.contDiffAt_factor hp) (by fun_prop)).log
      (Z.factor_pos hp).ne'
  fin_cases i
  exacts [h1, h1, contDiffAt_const (c := Real.log 2), contDiffAt_const (c := Real.log 2)]

end PuncturedPlane

variable [NeZero k]

/-- The coordinates of the torus and the plane. -/
def torusPlane (p : RootSpace k Z.toFun × EuclideanSpace ℝ (Fin 2)) : (Fin 2 → ℝ) × ℂ :=
  (p.2, p.1.proj)

theorem isLocalDiffeomorph_torusPlane : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2))
    𝓘(ℝ, (Fin 2 → ℝ) × ℂ) ∞ (torusPlane (Z := Z)) := fun p => by
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (torusPlane (Z := Z)) p :=
    ((RootSpace.isLocalDiffeomorph_proj 𝓘(ℝ, ℂ) ∞ p.1).prodMap
      ((EuclideanSpace.equiv (Fin 2) ℝ).toDiffeomorph.isLocalDiffeomorph p.2)).comp
        (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℂ)) ((Fin 2 → ℝ) × ℂ)
      ((Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℝ) ℂ (Fin 2 → ℝ) ∞).isLocalDiffeomorph _)
  rwa [← modelWithCornersSelf_prod (E := Fin 2 → ℝ) (F := ℂ),
    chartedSpaceSelf_prod (H := Fin 2 → ℝ) (H' := ℂ)] at h1

/-- The frame of the product in the basis. -/
theorem mfderiv_torusPlane (n : Fin 2 → ℤ)
    (p : RootSpace k Z.toFun × EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) torusPlane p
      (stableFrame Z.frame torusNormal (torusTangent n) i (p.1, FlatTorus.proj p.2) :
        ℂ × EuclideanSpace ℝ (Fin 2)) =
      ∑ j, Z.torusMatrix n (torusPlane p) 1 i j • torusBasis j := by
  have h1 := (((RootSpace.isLocalDiffeomorph_proj 𝓘(ℝ, ℂ) ∞
    p.1).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) p))
  have h2 := (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp p
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) p)
  have h3 (w : ℂ × EuclideanSpace ℝ (Fin 2)) :
      mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) torusPlane p w =
        (fun i => w.2 i, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) RootSpace.proj p.1 w.1 : ℂ)) := by
    have h := (h2.prodMk h1).mfderiv
    rw [← modelWithCornersSelf_prod (E := Fin 2 → ℝ) (F := ℂ),
      chartedSpaceSelf_prod (H := Fin 2 → ℝ) (H' := ℂ)] at h
    exact DFunLike.congr_fun h w
  have h4 : (stableFrame Z.frame torusNormal (torusTangent n) i (p.1, FlatTorus.proj p.2) :
      ℂ × EuclideanSpace ℝ (Fin 2)) = ∑ j, (Pi.single i 1 : Fin 4 → ℝ) j •
        stableFrame Z.frame torusNormal (torusTangent n) j (p.1, FlatTorus.proj p.2) := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul]
  have h5 : Manifold.FlatTorus.torusPhase n (FlatTorus.proj p.2) =
      Complex.exp ((2 * Real.pi * ∑ i, n i * p.2 i : ℝ) * Complex.I) := by
    rw [Manifold.FlatTorus.torusPhase_proj]
    congr 1
    push_cast
    ring
  rw [sum_smul_torusBasis, h4, Z.torusMatrix_one n (Z.toFun_proj_ne_zero p.1)]
  refine ((h3 _).trans (congrArg (fun w : ℂ × EuclideanSpace ℝ (Fin 2) =>
    ((fun i => w.2 i, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) RootSpace.proj p.1 w.1 : ℂ)) : (Fin 2 → ℝ) × ℂ))
      (sum_smul_stableFrame_torusTangent n _ _))).trans (Prod.ext (funext fun j => ?_) ?_)
  · simp only [h5, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    fin_cases i <;> fin_cases j <;> simp [torusPlane]
  · have h6 (a b c : ℝ) : (a • (c • (1 : ℂ)) + b • (c • Complex.I) : ℂ) = ⟨c * a, c * b⟩ := by
      apply Complex.ext <;> simp [mul_comm]
    refine (map_add (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) RootSpace.proj p.1) _ _).trans ?_
    rw [map_smul, map_smul, Z.mfderiv_proj_frame, Z.mfderiv_proj_frame]
    refine (h6 _ _ _).trans ?_
    fin_cases i <;> simp [torusPlane]

end FurtherProofs.PropertyP
