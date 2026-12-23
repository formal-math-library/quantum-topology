/-
Almost complex structures and metrics on time and the 3-sphere for which finitely many moving curves
are complex curves.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.FrameStructure
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.SphereChart
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeSystem

/-!
# Complex structures for moving curves

Moving curves in space sweep out surfaces in `ℝ × S³`.  The vector field and the frame of a system
of tubes give a complex structure at each point for which the surfaces are complex curves, and a
metric with cone angle `π` along them for which it is orthogonal.

## Main definitions and results

* `TubeSystem.complex`, `TubeSystem.metric`: the structure and the metric at a point, for given
  times.
* `TubeSystem.zetaForm_complex`: near a curve the structure keeps its complex equation.
* `TubeSystem.transpose_mul_complex`: the structure is orthogonal.
-/

open Set Filter Topology SingularInstanton Matrix
open scoped Quaternion ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.SingularCube

/-- The structure of a unit vector on the two parts of a complex linear form. -/
private theorem parts_frameStructure {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0)
    {N g₀ g₁ r : ℝ} (hN : N ≠ 0) (h : N ^ 2 = g₀ ^ 2 + g₁ ^ 2 + r ^ 2) (c : Fin 4 → ℝ) :
    let d := (frameStructure A ![g₁ / N, -g₀ / N, r / N]).mulVec c
    N * A.mulVec (fun k => d k.succ) 2 =
        r * c 0 + g₀ * A.mulVec (fun k => c k.succ) 0 + g₁ * A.mulVec (fun k => c k.succ) 1 ∧
      r * d 0 + g₀ * A.mulVec (fun k => d k.succ) 0 + g₁ * A.mulVec (fun k => d k.succ) 1 =
        -(N * A.mulVec (fun k => c k.succ) 2) := by
  intro d
  have h1 := linearForm_frameStructure (n := ![g₁ / N, -g₀ / N, r / N]) hA 0 ![0, 0, N] c
  have h2 := linearForm_frameStructure (n := ![g₁ / N, -g₀ / N, r / N]) hA r ![g₀, g₁, 0] c
  simp only [dotProduct, Fin.sum_univ_three, cross_apply] at h1 h2
  simp at h1 h2
  constructor
  · refine h1.trans ?_
    field_simp
    ring
  · rw [add_assoc]
    refine h2.trans ?_
    field_simp
    linear_combination A.mulVec (fun k => c k.succ) 2 * h

variable {ι κ : Type*}

/-- The derivative of the complex equation of moving curves on the vector `w`, when the times run
with the speed `a`. -/
def PlaneCurve.zetaDeriv (C : PlaneCurve ι) (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) (a : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨w 2 - fderiv ℝ C.height (Diagram.vertProj p) (Diagram.vertProj w),
    -(fderiv ℝ (C.equation τ) (Diagram.vertProj p) (Diagram.vertProj w) +
      C.rate τ (Diagram.vertProj p) * a)⟩

/-- The frame of the plane and the vertical form with the slope `s`, divided by `N`. -/
def slopeFrame (s : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (N : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; -s (EuclideanSpace.single 0 1) / N, -s (EuclideanSpace.single 1 1) / N, N⁻¹]

namespace TubeSystem

variable [Fintype ι] [Fintype κ] (T : TubeSystem ι κ)

/-- The coordinates of a unit quaternion, as far as the tubes reach. -/
abbrev chart (x : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) := sphereChart (T.radius + 1) x

/-- The frame of the system of tubes at a point of the 3-sphere. -/
def frame (τ : ι → ℝ) (x : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  slopeFrame (T.slope τ (T.chart x)) ‖T.field τ (T.chart x)‖ * sphereFrame (T.radius + 1) x

/-- The direction of the vector field in this frame. -/
def direction (τ : ι → ℝ) (x : ℍ[ℝ]) : Fin 3 → ℝ :=
  fun k => T.field τ (T.chart x) k / ‖T.field τ (T.chart x)‖

/-- The complex structure of the system of tubes at a point. -/
def complex (τ : ι → ℝ) (x : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  frameStructure (T.frame τ x) (T.direction τ x)

/-- The derivative of the complex equation of a curve in the left-invariant frame. -/
def zetaForm (j : κ) (τ : ι → ℝ) (x : ℍ[ℝ]) (c : Fin 4 → ℝ) : ℂ :=
  (T.curve j).zetaDeriv τ (T.chart x) (c 0)
    (WithLp.toLp 2 ((sphereFrame (T.radius + 1) x).mulVec fun k => c k.succ))

variable {T}

omit [Fintype κ] in
/-- In the tubes the coordinates are those of the stereographic projection. -/
theorem chart_stereoInv {j : κ} {τ : ι → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : ‖(T.curve j).zeta τ p‖ ^ 2 < T.size) : T.chart (toQuaternion (Knot.stereoInv p)) = p := by
  refine sphereChart_stereoInv ?_
  by_contra h1
  exact ((T.far p (by linarith)).2 j τ).not_gt h

/-- The frame is positive. -/
theorem det_frame_pos (τ : ι → ℝ) (x : ℍ[ℝ]) : 0 < (T.frame τ x).det := by
  have h : (slopeFrame (T.slope τ (T.chart x)) ‖T.field τ (T.chart x)‖).det =
      ‖T.field τ (T.chart x)‖⁻¹ := by
    rw [slopeFrame, det_fin_three]
    simp
  rw [frame, det_mul, h]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 (field_ne_zero τ _))) (det_sphereFrame_pos _ x)

/-- The direction is a unit vector. -/
theorem direction_dotProduct (τ : ι → ℝ) (x : ℍ[ℝ]) :
    T.direction τ x ⬝ᵥ T.direction τ x = 1 := by
  have h := norm_ne_zero_iff.2 (field_ne_zero (T := T) τ (T.chart x))
  have h1 := EuclideanSpace.real_norm_sq_eq (T.field τ (T.chart x))
  have e : T.direction τ x ⬝ᵥ T.direction τ x =
      (∑ k, T.field τ (T.chart x) k ^ 2) / ‖T.field τ (T.chart x)‖ ^ 2 := by
    rw [dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [direction]; ring
  rw [e, ← h1, div_self (pow_ne_zero 2 h)]

/-- A linear form on the plane in coordinates. -/
theorem _root_.Diagram.apply_vertProj (l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : l (Diagram.vertProj w) =
      w 0 * l (EuclideanSpace.single 0 1) + w 1 * l (EuclideanSpace.single 1 1) := by
  have e : Diagram.vertProj w =
      w 0 • EuclideanSpace.single 0 (1 : ℝ) + w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext k
    fin_cases k <;> simp [Diagram.vertProj]
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Near a curve the complex equation in the frame. -/
theorem zetaForm_eq {j : κ} {τ : ι → ℝ} {x : ℍ[ℝ]}
    (h : 2 * ‖(T.curve j).zeta τ (T.chart x)‖ ^ 2 ≤ T.size) (c : Fin 4 → ℝ) :
    let l := fderiv ℝ ((T.curve j).equation τ) (Diagram.vertProj (T.chart x))
    T.zetaForm j τ x c = ⟨‖T.field τ (T.chart x)‖ * (T.frame τ x).mulVec (fun k => c k.succ) 2,
      -((T.curve j).rate τ (Diagram.vertProj (T.chart x)) * c 0 +
        l (EuclideanSpace.single 0 1) * (T.frame τ x).mulVec (fun k => c k.succ) 0 +
          l (EuclideanSpace.single 1 1) * (T.frame τ x).mulVec (fun k => c k.succ) 1)⟩ := by
  have hN := norm_ne_zero_iff.2 (field_ne_zero (T := T) τ (T.chart x))
  intro l
  rw [zetaForm, PlaneCurve.zetaDeriv, frame, ← mulVec_mulVec, slope_of_le h,
    Diagram.apply_vertProj, Diagram.apply_vertProj]
  set w := (sphereFrame (T.radius + 1) x).mulVec fun k => c k.succ
  refine Complex.ext ?_ ?_
  · simp [slopeFrame, mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  · simp [slopeFrame, mulVec, dotProduct, Fin.sum_univ_three, l]
    ring

/-- **Near a curve the structure keeps its complex equation.** -/
theorem zetaForm_complex {j : κ} {τ : ι → ℝ} {x : ℍ[ℝ]}
    (h : 2 * ‖(T.curve j).zeta τ (T.chart x)‖ ^ 2 ≤ T.size) (c : Fin 4 → ℝ) :
    T.zetaForm j τ x ((T.complex τ x).mulVec c) = Complex.I * T.zetaForm j τ x c := by
  have hN := norm_ne_zero_iff.2 (field_ne_zero (T := T) τ (T.chart x))
  set l := fderiv ℝ ((T.curve j).equation τ) (Diagram.vertProj (T.chart x)) with hl
  set r := (T.curve j).rate τ (Diagram.vertProj (T.chart x)) with hr
  have hd : T.direction τ x = ![l (EuclideanSpace.single 1 1) / ‖T.field τ (T.chart x)‖,
      -l (EuclideanSpace.single 0 1) / ‖T.field τ (T.chart x)‖, r / ‖T.field τ (T.chart x)‖] := by
    ext k
    rw [direction, field_of_le h]
    fin_cases k <;> rfl
  have h1 : ‖T.field τ (T.chart x)‖ ^ 2 = l (EuclideanSpace.single 0 1) ^ 2 +
      l (EuclideanSpace.single 1 1) ^ 2 + r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, field_of_le h, Fin.sum_univ_three]
    simp [PlaneCurve.velocity, hl, hr]
    ring
  obtain ⟨h2, h3⟩ := parts_frameStructure (det_frame_pos (T := T) τ x).ne' hN h1 c
  rw [zetaForm_eq h, zetaForm_eq h, complex, hd, h2, ← hl, ← hr, h3]
  refine Complex.ext ?_ ?_ <;> simp

omit [Fintype κ] in
/-- The derivative of the complex equation is linear. -/
theorem zetaForm_eq_sum (j : κ) (τ : ι → ℝ) (x : ℍ[ℝ]) (c : Fin 4 → ℝ) :
    T.zetaForm j τ x c = ∑ μ, c μ • T.zetaForm j τ x (Pi.single μ 1) := by
  have hv := map_add Diagram.vertProjL
  have hs := map_smul Diagram.vertProjL
  simp only [Diagram.vertProjL_apply] at hv hs
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := T.zetaForm j τ x
      map_add' := fun c d => by
        have e : (fun k : Fin 3 => (c + d) k.succ) = (fun k => c k.succ) + fun k => d k.succ := rfl
        simp only [zetaForm, PlaneCurve.zetaDeriv, e, mulVec_add, WithLp.toLp_add, hv, map_add]
        refine Complex.ext ?_ ?_ <;> simp <;> ring
      map_smul' := fun r c => by
        have e : (fun k : Fin 3 => (r • c) k.succ) = r • fun k => c k.succ := rfl
        simp only [zetaForm, PlaneCurve.zetaDeriv, e, mulVec_smul, WithLp.toLp_smul, hs, map_smul]
        refine Complex.ext ?_ ?_ <;> simp <;> ring }
  refine (LinearMap.pi_apply_eq_sum_univ L c).trans (Finset.sum_congr rfl fun μ _ => ?_)
  have e : (fun ν => if μ = ν then (1 : ℝ) else 0) = Pi.single μ 1 := by
    ext ν
    simp [Pi.single_apply, eq_comm]
  rw [e]
  rfl

/-- Near a curve the derivative of its complex equation is onto. -/
theorem surjective_zetaForm {j : κ} {τ : ι → ℝ} {x : ℍ[ℝ]}
    (h : 2 * ‖(T.curve j).zeta τ (T.chart x)‖ ^ 2 ≤ T.size) :
    Function.Surjective (T.zetaForm j τ x) := by
  intro z
  let c : Fin 4 → ℝ := vecCons 0 ((T.frame τ x)⁻¹.mulVec (Pi.single 2 1))
  have hc : T.zetaForm j τ x c ≠ 0 := fun h0 => by
    have h1 := congrArg Complex.re ((zetaForm_eq h c).symm.trans h0)
    have h2 : (T.frame τ x).mulVec (fun k => c k.succ) = Pi.single 2 1 := by
      show (T.frame τ x).mulVec ((T.frame τ x)⁻¹.mulVec (Pi.single 2 1)) = _
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_frame_pos τ x).ne'),
        one_mulVec]
    simp [h2, field_ne_zero] at h1
  set w := T.zetaForm j τ x c
  refine ⟨(z / w).re • c + (z / w).im • (T.complex τ x).mulVec c, ?_⟩
  have h1 : T.zetaForm j τ x ((z / w).re • c + (z / w).im • (T.complex τ x).mulVec c) =
      (z / w).re • w + (z / w).im • T.zetaForm j τ x ((T.complex τ x).mulVec c) := by
    have e := zetaForm_eq_sum (T := T) j τ x
    rw [e ((z / w).re • c + _), e ((T.complex τ x).mulVec c), show w = _ from e c,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by
      rw [smul_smul, smul_smul, ← add_smul]
      rfl
  rw [h1, zetaForm_complex h, Complex.real_smul, Complex.real_smul]
  have h2 : ((z / w).re : ℂ) * w + (z / w).im * (Complex.I * w) =
      ((z / w).re + (z / w).im * Complex.I) * w := by ring
  rw [h2, Complex.re_add_im, div_mul_cancel₀ _ hc]

variable (T) in
/-- The cone form `|dζ|² / (4 |ζ|)` of the complex equation of a curve. -/
def coneGram (j : κ) (τ : ι → ℝ) (x : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν =>
  (T.zetaForm j τ x (Pi.single μ 1) * conj (T.zetaForm j τ x (Pi.single ν 1))).re /
    (4 * ‖(T.curve j).zeta τ (T.chart x)‖)

variable (T) in
/-- The metric of the system of tubes at a point: the metric of the frame and the cone forms of the
curves near them. -/
def metric (τ : ι → ℝ) (x : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  productGram ((T.frame τ x)ᵀ * T.frame τ x) +
    ∑ j, T.weight 8 j τ (T.chart x) • T.coneGram j τ x

/-- Near a curve the structure keeps its cone form. -/
private theorem transpose_mul_coneGram {j : κ} {τ : ι → ℝ} {x : ℍ[ℝ]}
    (h : 2 * ‖(T.curve j).zeta τ (T.chart x)‖ ^ 2 ≤ T.size) :
    (T.complex τ x)ᵀ * T.coneGram j τ x * T.complex τ x = T.coneGram j τ x := by
  have h1 (μ : Fin 4) : ∑ α, T.complex τ x α μ • T.zetaForm j τ x (Pi.single α 1) =
      Complex.I * T.zetaForm j τ x (Pi.single μ 1) := by
    rw [← zetaForm_complex h, zetaForm_eq_sum, mulVec_single_one]
    rfl
  ext μ ν
  have h2 : ((T.complex τ x)ᵀ * T.coneGram j τ x * T.complex τ x) μ ν =
      ((∑ α, T.complex τ x α μ • T.zetaForm j τ x (Pi.single α 1)) *
        conj (∑ β, T.complex τ x β ν • T.zetaForm j τ x (Pi.single β 1))).re /
          (4 * ‖(T.curve j).zeta τ (T.chart x)‖) := by
    simp_rw [map_sum, Finset.sum_mul_sum, Complex.re_sum, Finset.sum_div, Matrix.mul_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, coneGram, Matrix.of_apply, transpose_apply]
    ring
  rw [h2, h1, h1, map_mul, Complex.conj_I, coneGram, Matrix.of_apply]
  congr 2
  linear_combination (-T.zetaForm j τ x (Pi.single μ 1) *
    conj (T.zetaForm j τ x (Pi.single ν 1))) * Complex.I_mul_I

/-- **The structure is orthogonal** for the metric. -/
theorem transpose_mul_complex (τ : ι → ℝ) (x : ℍ[ℝ]) :
    (T.complex τ x)ᵀ * T.metric τ x * T.complex τ x = T.metric τ x := by
  rw [metric, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  · exact transpose_mul_frameStructure (det_frame_pos τ x).ne' (direction_dotProduct τ x)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_or_gt (2 * T.size) (8 * ‖(T.curve j).zeta τ (T.chart x)‖ ^ 2) with h | h
    · rw [weight_of_ge h, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
    · rw [Matrix.mul_smul, Matrix.smul_mul, transpose_mul_coneGram (by linarith [T.size_pos])]

end TubeSystem

end FurtherProofs.SingularCube
