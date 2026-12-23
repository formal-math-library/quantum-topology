/-
The complex structure of a system of tubes in space and time.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeOrbifold

/-!
# The complex structure of a system of tubes in space-time

The complex structure of a system of tubes on the product of the time and the 3-sphere, read in the
stereographic coordinates, is a field of complex structures on space-time.

## Main definitions and results

* `timeFirst`: the components of a vector of space-time.
* `TubeSystem.spaceComplex`: the complex structure at a point of space.
* `TubeSystem.continuous_spaceComplex`: it is continuous.
* `TubeSystem.zetaDeriv_spaceComplex`: near a curve it keeps its complex equation.
-/

open Set Filter Topology SingularInstanton Matrix Metric
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- The components of a vector of space-time, the time first. -/
def timeFirst : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => vecCons v.2 v.1
      invFun := fun c => (WithLp.toLp 2 fun k => c k.succ, c 0)
      left_inv := fun v => rfl
      right_inv := fun c => Matrix.cons_head_tail c
      map_add' := fun v w => by
        ext k
        refine Fin.cases rfl (fun i => rfl) k
      map_smul' := fun r v => by
        ext k
        refine Fin.cases rfl (fun i => rfl) k }

namespace TubeSystem

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (T : TubeSystem ι κ)

/-- The matrix of the complex structure at a point of space. -/
def spaceMatrix (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let x := toQuaternion (Knot.stereoInv p)
  productGram (sphereFrame (T.radius + 1) x) * T.complex τ x *
    productGram (sphereFrame (T.radius + 1) x)⁻¹

/-- The complex structure of a system of tubes at a point of space. -/
def spaceComplex (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  (timeFirst.symm : (Fin 4 → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ)).comp
    ((LinearMap.toContinuousLinearMap (T.spaceMatrix τ p).mulVecLin).comp
      (timeFirst : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] (Fin 4 → ℝ)))

variable {T}

/-- The values of the complex structure. -/
theorem timeFirst_spaceComplex (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    timeFirst (T.spaceComplex τ p v) = (T.spaceMatrix τ p).mulVec (timeFirst v) :=
  timeFirst.apply_symm_apply _

/-- The square of the complex structure. -/
theorem spaceComplex_spaceComplex (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    T.spaceComplex τ p (T.spaceComplex τ p v) = -v := by
  have h1 : T.spaceMatrix τ p * T.spaceMatrix τ p = -1 := by
    have hS := (det_sphereFrame_pos (T.radius + 1) (toQuaternion (Knot.stereoInv p))).ne'
    have h2 := frameStructure_mul_self (det_frame_pos (T := T) τ
      (toQuaternion (Knot.stereoInv p))).ne' (direction_dotProduct (T := T) τ (toQuaternion
        (Knot.stereoInv p)))
    rw [spaceMatrix]
    set S := sphereFrame (T.radius + 1) (toQuaternion (Knot.stereoInv p))
    set J := T.complex τ (toQuaternion (Knot.stereoInv p))
    have h3 : productGram S⁻¹ * productGram S = 1 := by
      rw [← productGram_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hS), productGram_one]
    have h4 : productGram S * productGram S⁻¹ = 1 := by
      rw [← productGram_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hS), productGram_one]
    have h5 : J * J = -1 := h2
    calc productGram S * J * productGram S⁻¹ * (productGram S * J * productGram S⁻¹)
        = productGram S * J * (productGram S⁻¹ * productGram S) * J * productGram S⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = -1 := by
          rw [h3, Matrix.mul_one, Matrix.mul_assoc (productGram S), h5, Matrix.mul_neg,
            Matrix.mul_one, Matrix.neg_mul, h4]
  refine timeFirst.injective ?_
  rw [timeFirst_spaceComplex, timeFirst_spaceComplex, mulVec_mulVec, h1, neg_mulVec, one_mulVec,
    map_neg]

/-- The complex structure is continuous. -/
theorem continuous_spaceComplex {τ : ℝ → ι → ℝ} (hτ : Continuous τ) :
    Continuous fun q : EuclideanSpace ℝ (Fin 3) × ℝ => T.spaceComplex (τ q.2) q.1 := by
  have hx : Continuous fun q : EuclideanSpace ℝ (Fin 3) × ℝ => toQuaternion (Knot.stereoInv q.1) :=
    continuous_toQuaternion.comp
      (continuous_subtype_val.comp (Knot.continuous_stereoInv.comp continuous_fst))
  have hn (q : EuclideanSpace ℝ (Fin 3) × ℝ) : ‖toQuaternion (Knot.stereoInv q.1)‖ = 1 :=
    (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (Knot.stereoInv q.1).2)
  have hJ : Continuous fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
      T.complex (τ q.2) (toQuaternion (Knot.stereoInv q.1)) := by
    refine continuous_matrix fun μ ν => ?_
    have h1 := (T.contDiffOn_complex μ ν).continuousOn.comp_continuous
      ((hτ.comp continuous_snd).prodMk hx) fun q => norm_ne_zero_iff.1 ((hn q).trans_ne one_ne_zero)
    refine h1.congr fun q => ?_
    simp [hn]
  have hS (i k : Fin 3) : ContDiff ℝ ∞ fun x => sphereFrame (T.radius + 1) x i k :=
    contDiff_sphereFrame _ i k
  have hP {A : EuclideanSpace ℝ (Fin 3) × ℝ → Matrix (Fin 3) (Fin 3) ℝ}
      (hA : ∀ i k, Continuous fun q => A q i k) : Continuous fun q => productGram (A q) := by
    refine continuous_matrix fun μ ν => ?_
    refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact hA k l
  have h1 := ((hP fun i k => (hS i k).continuous.comp hx).matrix_mul hJ).matrix_mul
    (hP fun i k => (contDiffOn_univ.1 (contDiffOn_inv_apply (fun i k => (hS i k).contDiffOn)
      (fun x _ => (det_sphereFrame_pos (T.radius + 1) x).ne') i k)).continuous.comp hx)
  refine continuous_clm_apply.2 fun v => timeFirst.symm.continuous.comp ?_
  exact h1.matrix_mulVec continuous_const

/-- **Near a curve the complex structure keeps its complex equation.** -/
theorem zetaDeriv_spaceComplex {j : κ} {τ : ι → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : 2 * ‖(T.curve j).zeta τ p‖ ^ 2 ≤ T.size) (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    (T.curve j).zetaDeriv τ p (T.spaceComplex τ p v).2 (T.spaceComplex τ p v).1 =
      Complex.I * (T.curve j).zetaDeriv τ p v.2 v.1 := by
  have hp : T.chart (toQuaternion (Knot.stereoInv p)) = p :=
    chart_stereoInv (j := j) (τ := τ) (by linarith [T.size_pos])
  have h1 := zetaForm_complex (j := j) (τ := τ) (x := toQuaternion (Knot.stereoInv p)) (hp.symm ▸ h)
    ((productGram (sphereFrame (T.radius + 1) (toQuaternion (Knot.stereoInv p)))⁻¹).mulVec
      (timeFirst v))
  have hS := (det_sphereFrame_pos (T.radius + 1) (toQuaternion (Knot.stereoInv p))).ne'
  rw [zetaForm, zetaForm, hp] at h1
  set S := sphereFrame (T.radius + 1) (toQuaternion (Knot.stereoInv p))
  set J := T.complex τ (toQuaternion (Knot.stereoInv p))
  have h2 : T.spaceComplex τ p v = timeFirst.symm ((productGram S).mulVec
      (J.mulVec ((productGram S⁻¹).mulVec (timeFirst v)))) := by
    rw [mulVec_mulVec, mulVec_mulVec]
    rfl
  have h3 : v =
      timeFirst.symm ((productGram S).mulVec ((productGram S⁻¹).mulVec (timeFirst v))) := by
    rw [mulVec_mulVec, ← productGram_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hS),
      productGram_one, one_mulVec, timeFirst.symm_apply_apply]
  rw [productGram_mulVec] at h2 h3
  conv_rhs => rw [h3]
  rw [h2]
  exact h1

end TubeSystem

end FurtherProofs.SingularCube
