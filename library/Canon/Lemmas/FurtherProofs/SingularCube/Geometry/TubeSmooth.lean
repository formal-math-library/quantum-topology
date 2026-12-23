/-
The structures of a system of tubes are smooth.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeStructure

/-!
# The structures of a system of tubes are smooth

The matrices of the complex structure and of the frame of a system of tubes are smooth functions of
the times of the curves and of the point of the 3-sphere.

## Main results

* `TubeSystem.contDiffOn_weight`, `TubeSystem.contDiffOn_frame`, `TubeSystem.contDiffOn_direction`,
  `TubeSystem.contDiffOn_complex`.
-/

open Set Filter Topology SingularInstanton Matrix
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- The inverse of a smooth field of matrices is smooth. -/
theorem contDiffOn_inv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {A : E → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s)
    (h : ∀ x ∈ s, (A x).det ≠ 0) (i j : Fin 3) : ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ i j) s := by
  have h1 : ContDiffOn ℝ ∞ (fun x => (A x).det) s := by
    simp only [det_fin_three]
    have := hA
    fun_prop
  have h2 (x : E) : (A x)⁻¹ i j = ((A x).det)⁻¹ * (A x).adjugate i j := by
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  simp only [h2, adjugate_fin_three]
  refine (h1.inv h).mul ?_
  have := hA
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The product of smooth fields of matrices is smooth. -/
theorem contDiffOn_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {n : ℕ} {A B : E → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun x => B x i j) s) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (A x * B x) i j) s := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (hA i k).mul (hB k j)

/-- The product with the time of a smooth field of matrices is smooth. -/
theorem contDiffOn_productGram {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {A : E → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s)
    (μ ν : Fin 4) : ContDiffOn ℝ ∞ (fun x => productGram (A x) μ ν) s := by
  refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hA k l

namespace TubeSystem

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (T : TubeSystem ι κ)

omit [Fintype κ] in
/-- The weights are smooth on the sphere. -/
theorem contDiffOn_weight {m : ℝ} (hm : 2 ≤ m) (j : κ) : ContDiffOn ℝ ∞
    (fun p : (ι → ℝ) × ℍ[ℝ] => T.weight m j p.1 (T.chart (‖p.2‖⁻¹ • p.2))) {p | p.2 ≠ 0} :=
  contDiffOn_comp_sphereChart (T.contDiff_weight m j) T.radius_nonneg (lt_add_one _) (c := 0)
    fun τ y hy => weight_of_ge (mul_le_mul hm ((T.far y hy).2 j τ) T.size_pos.le (by linarith))

/-- The vector field is smooth on the sphere. -/
theorem contDiffOn_direction (k : Fin 3) : ContDiffOn ℝ ∞
    (fun p : (ι → ℝ) × ℍ[ℝ] => T.direction p.1 (‖p.2‖⁻¹ • p.2) k) {p | p.2 ≠ 0} := by
  refine contDiffOn_comp_sphereChart (r := T.radius) (R := T.radius + 1)
    (f := fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => T.field q.1 q.2 k / ‖T.field q.1 q.2‖)
    (c := (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) k) ?_ T.radius_nonneg
    (lt_add_one _) fun τ y hy => ?_
  · exact (contDiff_euclidean.1 T.contDiff_field k).div
      (T.contDiff_field.norm ℝ fun q => field_ne_zero _ _)
      fun q => norm_ne_zero_iff.2 (field_ne_zero _ _)
  · simp only [field_of_ge fun j => (T.far y hy).2 j τ, (T.far y hy).1]
    simp

/-- The frame is smooth on the sphere. -/
theorem contDiffOn_frame (i k : Fin 3) : ContDiffOn ℝ ∞
    (fun p : (ι → ℝ) × ℍ[ℝ] => T.frame p.1 (‖p.2‖⁻¹ • p.2) i k) {p | p.2 ≠ 0} := by
  have h1 (l : Fin 3) : ContDiffOn ℝ ∞ (fun p : (ι → ℝ) × ℍ[ℝ] =>
      slopeFrame (T.slope p.1 (T.chart (‖p.2‖⁻¹ • p.2)))
        ‖T.field p.1 (T.chart (‖p.2‖⁻¹ • p.2))‖ i l) {p | p.2 ≠ 0} := by
    refine contDiffOn_comp_sphereChart (r := T.radius) (R := T.radius + 1)
      (f := fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) =>
        slopeFrame (T.slope q.1 q.2) ‖T.field q.1 q.2‖ i l) (c := slopeFrame 0 1 i l) ?_
      T.radius_nonneg (lt_add_one _) fun τ y hy => ?_
    · have h2 : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => ‖T.field q.1 q.2‖ :=
        T.contDiff_field.norm ℝ fun q => field_ne_zero _ _
      have h3 (q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3)) : ‖T.field q.1 q.2‖ ≠ 0 :=
        norm_ne_zero_iff.2 (field_ne_zero _ _)
      have h4 (v : EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ ∞
          fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => -T.slope q.1 q.2 v / ‖T.field q.1 q.2‖ :=
        ((T.contDiff_slope.clm_apply contDiff_const).neg).div h2 h3
      fin_cases i
      · exact contDiff_const
      · exact contDiff_const
      · fin_cases l
        · exact h4 _
        · exact h4 _
        · exact h2.inv h3
    · simp only [field_of_ge fun j => (T.far y hy).2 j τ, (T.far y hy).1,
        slope_of_ge fun j => (T.far y hy).2 j τ]
      simp
  have h2 : ContDiffOn ℝ ∞ (fun p : (ι → ℝ) × ℍ[ℝ] => ‖p.2‖⁻¹ • p.2) {p | p.2 ≠ 0} :=
    ((contDiff_snd.contDiffOn.norm ℝ fun p hp => hp).inv
      fun p (hp : p.2 ≠ 0) => norm_ne_zero_iff.2 hp).smul contDiff_snd.contDiffOn
  simp only [frame, Matrix.mul_apply]
  exact ContDiffOn.sum fun l _ =>
    (h1 l).mul ((contDiff_sphereFrame (T.radius + 1) l k).comp_contDiffOn h2)

/-- **The complex structure is smooth** on the sphere. -/
theorem contDiffOn_complex (μ ν : Fin 4) : ContDiffOn ℝ ∞
    (fun p : (ι → ℝ) × ℍ[ℝ] => T.complex p.1 (‖p.2‖⁻¹ • p.2) μ ν) {p | p.2 ≠ 0} := by
  refine contDiffOn_mul_apply (contDiffOn_mul_apply (contDiffOn_productGram
    (contDiffOn_inv_apply T.contDiffOn_frame fun p _ => (det_frame_pos _ _).ne'))
      fun μ ν => ?_) (contDiffOn_productGram T.contDiffOn_frame) μ ν
  have h := T.contDiffOn_direction
  fin_cases μ <;> fin_cases ν <;>
    first | exact contDiffOn_const | exact h _ | exact (h _).neg

end TubeSystem

end FurtherProofs.SingularCube
