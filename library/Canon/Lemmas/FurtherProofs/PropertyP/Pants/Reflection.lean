/-
The reflection of the circles on the slices of the ends of the product of pants and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneTurn
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TurnedEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Half
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PantsTerm

/-!
# Reflecting the circles

The slices of each end of the product of the plane without two points and a surface cover the
product of the circle and the surface.  The reflection of the circle lifts to them.  It carries the
frame of the reversed neck to the frame of the neck, up to rotations by unit quaternions which
commute with the complex structure.

## Main definitions

* `FurtherProofs.PropertyP.coverReflection α l`: the reflection of the slices of the end `l`.
* `FurtherProofs.PropertyP.circleRotation α l n`: the rotation of the frame on these slices.
* `FurtherProofs.PropertyP.circleTurn α l n`: the unit quaternions.

## Main result

* `FurtherProofs.PropertyP.isNeckTurn_coverReflection`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Real Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### The reflection of the product -/

/-- The reflection of the circle reverses the rotation. -/
theorem mfderiv_inv_turnField (x : Circle) :
    mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => x⁻¹) x (turnField x) = -turnField x⁻¹ := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = x :=
    ⟨Complex.arg x / (2 * π), by rw [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]⟩
  have h3 : MDifferentiableAt (𝓡 1) (𝓡 1) (fun x : Circle => x⁻¹) (Circle.exp (2 * π * t)) :=
    (contMDiff_id.inv (n := ∞) _).mdifferentiableAt (by simp)
  have h4 := (h3.hasMFDerivAt.comp t (hasMFDerivAt_exp_two_pi t)).mfderiv
  have h5 := ((hasMFDerivAt_exp_two_pi (-t)).comp t
    (hasDerivAt_neg t).hasFDerivAt.hasMFDerivAt).mfderiv
  have h6 : (fun x : Circle => x⁻¹) ∘ (fun t : ℝ => Circle.exp (2 * π * t)) =
      (fun t : ℝ => Circle.exp (2 * π * t)) ∘ fun t => -t := funext fun t => by
    simp only [Function.comp_apply, mul_neg, Circle.exp_neg]
  rw [h6, h5] at h4
  have h7 : (mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => x⁻¹) (Circle.exp (2 * π * t))
      ((1 : ℝ) • turnField (Circle.exp (2 * π * t))) : EuclideanSpace ℝ (Fin 1)) =
        ((1 : ℝ) • (-1 : ℝ)) • turnField (Circle.exp (2 * π * -t)) :=
    (DFunLike.congr_fun h4 (1 : ℝ)).symm
  rw [one_smul, one_smul, mul_neg, Circle.exp_neg] at h7
  exact h7.trans (neg_one_smul ℝ (turnField (Circle.exp (2 * π * t))⁻¹ : EuclideanSpace ℝ (Fin 1)))

variable {R : Type} [TopologicalSpace R]

/-- The reflection of the circles. -/
def CircleProduct.flip (y : CircleProduct R) : CircleProduct R := (y.1⁻¹, y.2)

variable [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

theorem CircleProduct.contMDiff_flip :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (CircleProduct.flip : CircleProduct R → CircleProduct R) :=
  (CircleProduct.toProd R).symm.contMDiff.comp
    (((contMDiff_fst.inv).prodMk contMDiff_snd).comp (CircleProduct.toProd R).contMDiff)

/-- The reflection of the circles in the frame. -/
theorem mfderiv_flip_circleProductFrame (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (i : Fin 3)
    (y : CircleProduct R) : mfderiv (𝓡 3) (𝓡 3) CircleProduct.flip y (circleProductFrame n u i y) =
      ∑ k, ((if i = k then 1 else 0) - 2 * (n i y.2 * n k y.2)) •
        circleProductFrame n u k y.flip := by
  have h1 := (CircleProduct.toProd R).isLocalDiffeomorph
  let g (p : Circle × R) : Circle × R := (p.1⁻¹, p.2)
  have h2 : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) g (CircleProduct.toProd R y)
      ((mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => x⁻¹) y.1).prodMap (.id ℝ ℂ)) := by
    have h := HasMFDerivAt.prodMap (p := CircleProduct.toProd R y)
      ((contMDiff_id.inv (n := ∞) (I := 𝓡 1) y.1).mdifferentiableAt (by simp)).hasMFDerivAt
      (hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) y.2)
    rwa [mfderiv_id] at h
  refine ((h1 y.flip).mfderivToContinuousLinearEquiv (by simp)).injective ?_
  refine (mfderiv_comp_apply y ((h1 y.flip).mdifferentiableAt (by simp))
    (CircleProduct.contMDiff_flip.mdifferentiableAt (by simp)) _).symm.trans ?_
  refine (mfderiv_comp_apply (g := g) (f := CircleProduct.toProd R) y h2.mdifferentiableAt
    ((h1 y).mdifferentiableAt (by simp)) _).trans ?_
  have h3 (k : Fin 3) (y : CircleProduct R) : mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (CircleProduct.toProd R) y (circleProductFrame n u k y) =
        circleSliceFrame n u k (CircleProduct.toProd R y) := mfderiv_mpullback h1 _ _
  have h4 (a : Fin 3 → ℝ) : mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (CircleProduct.toProd R) y.flip
      (∑ k, a k • circleProductFrame n u k y.flip) =
        ∑ k, a k • circleSliceFrame n u k (CircleProduct.toProd R y.flip) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, h3]
  refine Eq.trans ?_ (h4 _).symm
  rw [h3, h2.mfderiv]
  refine Eq.trans ?_ (sum_smul_circleSliceFrame _ _).symm
  have h5 : ∑ k, ((if i = k then 1 else 0) - 2 * (n i y.2 * n k y.2)) * n k y.2 = -n i y.2 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
    rw [hn.sum_mul_self]
    ring
  have h6 : ∀ v : Fin 3 → ℂ, ∑ k, n k y.2 • v k = 0 →
      ∑ k, ((if i = k then 1 else 0) - 2 * (n i y.2 * n k y.2)) • v k = v i := fun v hv => by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, mul_smul, ← Finset.smul_sum, hv, smul_zero, sub_zero]
  refine Prod.ext ?_ (h6 _ (hn.sum_smul y.2)).symm
  refine Eq.trans ?_ (congrArg (fun c : ℝ =>
    c • (turnField y.1⁻¹ : EuclideanSpace ℝ (Fin 1))) h5.symm)
  refine (map_smul (mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => x⁻¹) y.1) (n i y.2) _).trans ?_
  refine (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => n i y.2 • v)
    (mfderiv_inv_turnField y.1)).trans ?_
  exact (smul_neg (n i y.2) (turnField y.1⁻¹ : EuclideanSpace ℝ (Fin 1))).trans
    (neg_smul _ _).symm

/-! ### The reflection of the covering -/

variable (α : Fin 2 → C(R, Circle)) (l : Fin 3)

omit [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] in
/-- The ratios of the functions are squares. -/
theorem circleProductRoots_flip (i : Fin 2) (y : CircleProduct R) :
    (circleProductRoots α l).toFun i y.flip =
      ((y.1 ^ (-endDegree l i) : Circle) : ℂ) ^ 2 * (circleProductRoots α l).toFun i y := by
  show ((y.1⁻¹ ^ endDegree l i * α i y.2 : Circle) : ℂ) =
    _ * ((y.1 ^ endDegree l i * α i y.2 : Circle) : ℂ)
  rw [← Circle.coe_pow, ← Circle.coe_mul, ← mul_assoc, sq, mul_assoc (y.1 ^ _), ← zpow_add,
    neg_add_cancel, zpow_zero, mul_one, inv_zpow']

/-- The reflection of the covering. -/
def coverFlip : (circleProductRoots α l).Cover → (circleProductRoots α l).Cover :=
  RootData.coverMap (circleProductRoots_flip α l)

omit [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] in
theorem coverFlip_coverFlip (y : (circleProductRoots α l).Cover) :
    coverFlip α l (coverFlip α l y) = y := by
  refine RootData.Cover.ext (Prod.ext (inv_inv _) rfl) fun i => ?_
  refine (RootData.root_coverMap _ i _).trans ((congrArg _ (RootData.root_coverMap _ i y)).trans ?_)
  rw [← mul_assoc, ← Circle.coe_mul]
  show (((((circleProductRoots α l).proj y).1⁻¹ ^ _ * _ : Circle)) : ℂ) * _ = _
  rw [inv_zpow', neg_neg, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one, one_mul]

theorem contMDiff_coverFlip : ContMDiff (𝓡 3) (𝓡 3) ∞ (coverFlip α l) :=
  RootData.contMDiff_coverMap _ CircleProduct.contMDiff_flip fun _ =>
    continuous_subtype_val.comp ((continuous_fst (X := Circle) (Y := R)).zpow _)

/-- **The reflection of the covering** as a diffeomorphism. -/
def coverReflection :
    (circleProductRoots α l).Cover ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (circleProductRoots α l).Cover where
  toFun := coverFlip α l
  invFun := coverFlip α l
  left_inv := coverFlip_coverFlip α l
  right_inv := coverFlip_coverFlip α l
  contMDiff_toFun := contMDiff_coverFlip α l
  contMDiff_invFun := contMDiff_coverFlip α l

/-- The reflection in the frame. -/
theorem mfderiv_coverReflection (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (i : Fin 3)
    (y : (circleProductRoots α l).Cover) :
    mfderiv (𝓡 3) (𝓡 3) (coverReflection α l) y
      ((circleProductRoots α l).liftFrame (circleProductFrame n u) i y) =
      ∑ k, ((if i = k then 1 else 0) - 2 * (n i ((circleProductRoots α l).proj y).2 *
        n k ((circleProductRoots α l).proj y).2)) •
        (circleProductRoots α l).liftFrame (circleProductFrame n u) k (coverReflection α l y) :=
  RootData.mfderiv_coverMap_liftFrame (circleProductRoots_flip α l) CircleProduct.contMDiff_flip
    (fun _ => continuous_subtype_val.comp ((continuous_fst (X := Circle) (Y := R)).zpow _))
    (fun i y => mfderiv_flip_circleProductFrame hn i y) i y

/-! ### The turn -/

theorem normalRotation_mul {n : Fin 3 → ℝ} (hn : ∑ i, n i * n i = 1) (c d : ℂ) :
    normalRotation c n * normalRotation d n = normalRotation (c * d) n := by
  rw [Fin.sum_univ_three] at hn
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases k <;> simp [normalRotation]
  · linear_combination -c.im * d.im * hn
  · linear_combination c.im * (d.re - 1) * n 0 * hn
  · linear_combination c.im * (d.re - 1) * n 1 * hn
  · linear_combination c.im * (d.re - 1) * n 2 * hn
  · linear_combination -(c.re - 1) * d.im * n 0 * hn
  · linear_combination (c.re - 1) * (d.re - 1) * n 0 * n 0 * hn
  · linear_combination (c.re - 1) * (d.re - 1) * n 0 * n 1 * hn
  · linear_combination (c.re - 1) * (d.re - 1) * n 0 * n 2 * hn
  · linear_combination -(c.re - 1) * d.im * n 1 * hn
  · linear_combination (c.re - 1) * (d.re - 1) * n 1 * n 0 * hn
  · linear_combination (c.re - 1) * (d.re - 1) * n 1 * n 1 * hn
  · linear_combination (c.re - 1) * (d.re - 1) * n 1 * n 2 * hn
  · linear_combination -(c.re - 1) * d.im * n 2 * hn
  · linear_combination (c.re - 1) * (d.re - 1) * n 2 * n 0 * hn
  · linear_combination (c.re - 1) * (d.re - 1) * n 2 * n 1 * hn
  · linear_combination (c.re - 1) * (d.re - 1) * n 2 * n 2 * hn

theorem transpose_normalRotation (d : ℂ) (n : Fin 3 → ℝ) :
    (normalRotation d n).transpose = normalRotation (conj d) n := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [normalRotation] <;> ring

theorem pairTurn_unitQuaternion_star {n : Fin 3 → ℝ} (hn : ∑ i, n i * n i = 1) {d : ℂ}
    (hd : ‖d‖ = 1) : pairTurn (unitQuaternion ⟨0, n 0, n 1, n 2⟩ d)
      (star (unitQuaternion ⟨0, n 0, n 1, n 2⟩ d)) = normalRotation (conj (d * d)) n := by
  rw [Fin.sum_univ_three] at hn
  have h1 : d.re ^ 2 + d.im ^ 2 = 1 := by
    simpa [hd, Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq d
  obtain ⟨s, h2, h3, h4, h5, hs⟩ : ∃ s : ℍ[ℝ], s.re = 0 ∧ s.imI = n 0 ∧ s.imJ = n 1 ∧ s.imK = n 2 ∧
    ⟨0, n 0, n 1, n 2⟩ = s := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  rw [hs]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [pairTurn, unitQuaternion, leftMatrix, rightMatrix, Matrix.mul_apply, Fin.sum_univ_four,
      normalRotation, h2, h3, h4, h5] <;>
    first
      | ring1
      | linear_combination -d.im ^ 2 * hn
      | linear_combination d.im ^ 2 * hn + (1 - n 0 ^ 2) * h1
      | linear_combination d.im ^ 2 * hn + (1 - n 1 ^ 2) * h1
      | linear_combination d.im ^ 2 * hn + (1 - n 2 ^ 2) * h1
      | linear_combination -(n 0 * n 1) * h1
      | linear_combination -(n 0 * n 2) * h1
      | linear_combination -(n 1 * n 2) * h1

/-- The opposite direction on the reflected circle is the conjugate. -/
theorem endDirection_inv (l : Fin 3) (x : Circle) :
    endDirection l x⁻¹ = conj (endDirection l x) := by
  have h := Circle.coe_inv_eq_conj x
  fin_cases l
  · exact (congrArg (fun z => -conj z) h).trans (map_neg _ _).symm
  · exact congrArg conj h
  · exact h

theorem norm_I_mul_endDirection (l : Fin 3) (x : Circle) : ‖Complex.I * endDirection l x‖ = 1 := by
  rw [norm_mul, Complex.norm_I, one_mul, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  exact norm_endDirection l x

/-- The rotation of the frame on the slices of the end `l`. -/
def circleRotation (n : Fin 3 → R → ℝ) (y : (circleProductRoots α l).Cover) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  endRotation n (EndSlices.copy l ((circleProductRoots α l).proj y))

/-- The unit quaternion which turns the frame. -/
def circleTurn (n : Fin 3 → R → ℝ) (y : (circleProductRoots α l).Cover) : ℍ[ℝ] :=
  unitQuaternion (normalField n ((circleProductRoots α l).proj y).2)
    (Complex.I * endDirection l ((circleProductRoots α l).proj y).1)

theorem pairTurn_circleTurn (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (y : (circleProductRoots α l).Cover) :
    pairTurn (circleTurn α l n y) (star (circleTurn α l n y)) *
        (circleRotation α l n (coverFlip α l y)).transpose =
      (circleRotation α l n y).transpose * normalRotation (-1) fun i =>
        n i ((circleProductRoots α l).proj y).2 := by
  have hn' := hn.sum_mul_self ((circleProductRoots α l).proj y).2
  set d := endDirection l ((circleProductRoots α l).proj y).1 with hd
  have h2 : ‖Complex.I * d‖ = 1 := norm_I_mul_endDirection l _
  have h1 : d * conj d = 1 := by
    rw [norm_mul, Complex.norm_I, one_mul] at h2
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]
    simp
  have h3 : circleRotation α l n (coverFlip α l y) = normalRotation (conj d) fun i =>
      n i ((circleProductRoots α l).proj y).2 :=
    congrArg (fun d => normalRotation d fun i => n i ((circleProductRoots α l).proj y).2)
      (endDirection_inv l _)
  have h4 : circleRotation α l n y = normalRotation d fun i =>
      n i ((circleProductRoots α l).proj y).2 := rfl
  rw [h3, h4, transpose_normalRotation, transpose_normalRotation, circleTurn]
  refine (congrArg (· * _) (pairTurn_unitQuaternion_star hn' h2)).trans ?_
  rw [normalRotation_mul hn', normalRotation_mul hn']
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_conj]
  linear_combination -conj d * h1 + conj d ^ 2 * d * Complex.I_mul_I

/-- **The reflection turns the frame of the neck.** -/
theorem sliceFrame_coverReflection (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (i : Fin 4)
    (y : (circleProductRoots α l).Cover) :
    let f := (circleProductRoots α l).liftFrame (circleProductFrame n u)
    let w := sliceFrame (fun i y => -f i y) (fun y => -circleRotation α l n y) i y
    ((w.1, mfderiv (𝓡 3) (𝓡 3) (coverReflection α l) y w.2) : ℝ × EuclideanSpace ℝ (Fin 3)) =
      ∑ k, pairTurn (circleTurn α l n y) (star (circleTurn α l n y)) i k •
        sliceFrame f (circleRotation α l n) k (coverReflection α l y) := by
  intro f w
  set P := pairTurn (circleTurn α l n y) (star (circleTurn α l n y))
  have key := pairTurn_circleTurn α l hn y
  have h0 : ∑ k, P i k * circleRotation α l n (coverReflection α l y) 0 k =
      -circleRotation α l n y 0 i := by
    refine (congrFun₂ key i 0).trans ?_
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [normalRotation_succ_zero, Complex.neg_im, Complex.one_im, neg_zero, zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero]
    exact mul_neg_one _
  let b (q m : Fin 3) : ℝ := (if q = m then 1 else 0) -
    2 * (n q ((circleProductRoots α l).proj y).2 * n m ((circleProductRoots α l).proj y).2)
  have h1 (m : Fin 3) : ∑ k, P i k * circleRotation α l n (coverReflection α l y) m.succ k =
      ∑ q, circleRotation α l n y q.succ i * b q m := by
    refine (congrFun₂ key i m.succ).trans ?_
    rw [Matrix.mul_apply, Fin.sum_univ_succ, normalRotation_zero_succ, Complex.neg_im,
      Complex.one_im, neg_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
    rw [normalRotation_succ_succ, Complex.neg_re, Complex.one_re]
    ring
  have h2 (a : Fin 3 → ℝ) : mfderiv (𝓡 3) (𝓡 3) (coverReflection α l) y (∑ q, a q • f q y) =
      ∑ m, (∑ q, a q * b q m) • f m (coverReflection α l y) := by
    rw [map_sum]
    simp only [map_smul, f, mfderiv_coverReflection α l hn, Finset.smul_sum, Finset.sum_smul,
      mul_smul]
    exact Finset.sum_comm
  have h3 (a : Fin 4 → ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
      ∑ k, a k • ((A 0 k, ∑ m : Fin 3, A m.succ k • v m) : ℝ × EuclideanSpace ℝ (Fin 3)) =
        (∑ k, a k * A 0 k, ∑ m : Fin 3, (∑ k, a k * A m.succ k) • v m) := by
    refine Prod.ext (Prod.fst_sum.trans rfl) (Prod.snd_sum.trans ?_)
    simp only [Prod.smul_snd, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm
  refine Eq.trans ?_ (h3 _ _ _).symm
  refine Prod.ext h0.symm ?_
  simp only [h1]
  refine Eq.trans ?_ (h2 _)
  have h4 (a : Fin 3 → ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
      ∑ q, -a q • -v q = ∑ q, a q • v q := Finset.sum_congr rfl fun q _ => neg_smul_neg _ _
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) (coverReflection α l) y)
    (h4 (fun q => circleRotation α l n y q.succ i) fun q => f q y)

theorem isSliceUnit_circleTurn (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    IsSliceUnit (𝓡 3) (circleTurn α l n) := by
  have hq : ContMDiff (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fun y : (circleProductRoots α l).Cover =>
      CircleProduct.toProd R ((circleProductRoots α l).proj y) :=
    (CircleProduct.toProd R).contMDiff.comp RootData.contMDiff_proj
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y : (circleProductRoots α l).Cover =>
      normalField n (CircleProduct.toProd R ((circleProductRoots α l).proj y)).2 :=
    hn.contMDiff_normalField.comp (contMDiff_snd.comp hq)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y : (circleProductRoots α l).Cover =>
      endDirection l (CircleProduct.toProd R ((circleProductRoots α l).proj y)).1 :=
    (contMDiff_endDirection l).comp (contMDiff_fst.comp hq)
  have h3 : ContDiff ℝ ∞ fun z : ℂ => Complex.I * z := contDiff_const.mul contDiff_id
  have h4 := contMDiff_unitQuaternion h1 (h3.comp_contMDiff h2)
  refine ⟨?_, fun y => ?_, fun g y => ?_⟩
  · exact h4
  · exact norm_unitQuaternion (hn.normalField_mul_self _) (norm_I_mul_endDirection l _)
  · rfl

/-- **The reflection turns the frame of the neck**, and the complex structure stays. -/
theorem isNeckTurn_coverReflection (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    IsNeckTurn (-(circleProductRoots α l).liftFrame (circleProductFrame n u))
      (-circleRotation α l n) (fun y => normalField n ((circleProductRoots α l).proj y).2)
      ((circleProductRoots α l).liftFrame (circleProductFrame n u)) (circleRotation α l n)
      (fun y => normalField n ((circleProductRoots α l).proj y).2) (coverReflection α l)
      (circleTurn α l n) fun y => star (circleTurn α l n y) := by
  have hp : ContMDiff (𝓡 3) (𝓡 3) ∞ (circleProductRoots α l).proj := RootData.contMDiff_proj
  have h1 := isSliceUnit_circleTurn α l hn
  have h2 : IsSliceUnit (𝓡 3) fun y => star (circleTurn α l n y) :=
    ⟨conjugation.contDiff.comp_contMDiff h1.contMDiff, fun y => (norm_star _).trans (h1.norm_eq y),
      fun g y => congrArg star (h1.smul_eq g y)⟩
  refine ⟨h1, h2, RootData.coverMap_smul (circleProductRoots_flip α l), fun i k => ?_, fun y => ?_,
    sliceFrame_coverReflection α l hn, fun y => ?_⟩
  · exact ((contMDiff_endRotation hn i k).comp
      ((EndSlices.isLocalDiffeomorph_copy l).contMDiff.comp hp)).neg
  · exact neg_mem_specialOrthogonalGroup (endRotation_mem hn _)
  · have h3 : circleTurn α l n y * normalField n ((circleProductRoots α l).proj y).2 =
        normalField n ((circleProductRoots α l).proj y).2 * circleTurn α l n y := by
      simp only [circleTurn, unitQuaternion, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one]
    show _ = circleTurn α l n y * normalField n ((circleProductRoots α l).proj y).2 * _
    rw [h3, mul_assoc, self_mul_star_of_norm_eq_one (h1.norm_eq y), mul_one]

end FurtherProofs.PropertyP
