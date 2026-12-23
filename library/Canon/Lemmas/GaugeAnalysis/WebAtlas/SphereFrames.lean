/-
Orientation of bifold atlases of the three-sphere, and the two coordinate systems of it.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.InstantonFloer.Webs.SphereModel
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Lifts

/-!
# Frames on the three-sphere

The determinant of a point of the sphere followed by the images of the coordinate vectors is
multiplied by the Jacobian determinant under a change of coordinates, so a positive atlas of a
pair in the sphere is oriented.  The coordinates of space and those at infinity are the two
standard signed stereographic projections.

## Main results

* `GaugeAnalysis.WebAtlas.det_frame_comp`: the change of the determinant.
* `GaugeAnalysis.WebAtlas.isOriented_of_isPositiveAtlas`: positive atlases are oriented.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

attribute [local instance] fact_four

/-- A point followed by the images of the coordinate vectors. -/
def frame (f : E3 → Four) (x : E3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun (r c : Fin 4) =>
    (Fin.cons (f x) (fun μ => fderiv ℝ f x (EuclideanSpace.single μ 1)) : Fin 4 → Four) r c

theorem frame_congr {f g : E3 → Four} {x : E3} (e : f =ᶠ[𝓝 x] g) : frame f x = frame g x := by
  rw [frame, frame, e.self_of_nhds, e.fderiv_eq]

/-- The determinant of the frame under a change of coordinates. -/
theorem det_frame_comp {g : E3 → Four} {ψ : E3 → E3} {x : E3} (hg : DifferentiableAt ℝ g (ψ x))
    (hψ : DifferentiableAt ℝ ψ x) :
    (frame (fun r => g (ψ r)) x).det = (jacobian ψ x).det * (frame g (ψ x)).det := by
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (Fin.cons (Fin.cons 1 0)
    fun μ => Fin.cons 0 fun ν => jacobian ψ x ν μ)
  have hB : B.det = (jacobian ψ x).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [B, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
    rw [← Matrix.det_transpose (jacobian ψ x)]
    congr 1
  rw [← hB, ← Matrix.det_mul]
  congr 1
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases r using Fin.cases with
  | zero => simp [frame, B]
  | succ μ =>
    simp only [frame, B, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
    rw [fderiv_fun_comp x hg hψ, ContinuousLinearMap.comp_apply]
    have hv : fderiv ℝ ψ x (EuclideanSpace.single μ 1) =
        ∑ ν, jacobian ψ x ν μ • EuclideanSpace.single ν (1 : ℝ) := coord_ext fun k => by
      simp [jacobian, Pi.single_apply]
    rw [hv, map_sum]
    simp [map_smul]

variable {S : Set ThreeSphere} {A : BifoldAtlas 3 (𝓡 3) ThreeSphere S}

/-- Charts into the sphere are smooth into four-space at free points. -/
theorem differentiableAt_chart {i : A.Index} {x : E3} (hx : x ∈ A.domain i)
    (hf : IsFree (A.axes i) x) :
    DifferentiableAt ℝ (fun y => (A.chart i y : Four)) x := by
  have h := ((contMDiff_coe_sphere (m := ∞) (n := 3) (E := Four)).contMDiffAt).comp x
    (A.contMDiffAt_chart i x hx hf)
  exact (contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp)

/-- A positive atlas is oriented. -/
theorem isOriented_of_isPositiveAtlas (h : IsPositiveAtlas A) : A.IsOriented := by
  refine isOriented_of_free fun i j U ψ hl r hr hf => ?_
  have hfj := (isFree_lift hl hr).2 hf
  have hi : 0 < (frame (fun y => (A.chart i y : Four)) r).det := h i r (hl.2.1 hr) hf
  have hj : 0 < (frame (fun y => (A.chart j y : Four)) (ψ r)).det := h j _ (hl.2.2.1 hr) hfj
  have e : (fun y => (A.chart i y : Four)) =ᶠ[𝓝 r] fun y => (A.chart j (ψ y) : Four) := by
    filter_upwards [hl.1.mem_nhds hr] with y hy
    rw [hl.2.2.2.2 y hy]
  rw [frame_congr e, det_frame_comp (g := fun y => (A.chart j y : Four))
    (differentiableAt_chart (hl.2.2.1 hr) hfj) (lift_differentiableAt hl hr)] at hi
  exact (pos_iff_pos_of_mul_pos hi).2 hj

/-- The coordinates of space are the first standard projection. -/
theorem signedPoint_true : signedPoint (standardSigns true) = toSphere := by
  funext x
  refine sphere_ext fun k => ?_
  simp [signedPoint, standardSigns, toSphere]

/-- The coordinates at infinity are the second. -/
theorem signedPoint_false : signedPoint (standardSigns false) = fromInfinity := by
  funext x
  refine sphere_ext fun k => ?_
  rw [signedPoint_apply]
  fin_cases k <;> simp [standardSigns, fromInfinity] <;> ring

/-- The two standard projections are positive. -/
theorem det_frame_standard_pos (b : Bool) (x : E3) :
    0 < (frame (fun y => (signedPoint (standardSigns b) y : Four)) x).det := by
  unfold frame
  erw [det_signedPoint]
  refine mul_pos ?_ (by positivity)
  cases b <;> simp [standardSigns, Fin.prod_univ_four]

/-- The signed projections are injective. -/
theorem signedPoint_injective (ε : Fin 4 → ℤˣ) : Function.Injective (signedPoint ε) :=
  fun x y h => by rw [← coords_signedPoint ε x, ← coords_signedPoint ε y, h]

/-- A point seen in both coordinate systems has reciprocal norms. -/
theorem norm_mul_norm_eq_one {x y : E3} (h : toSphere x = fromInfinity y) : ‖x‖ * ‖y‖ = 1 := by
  have h3 := congrArg (fun p : ThreeSphere => (p : Four) 3) h
  simp [toSphere, fromInfinity] at h3
  rw [div_eq_div_iff (by positivity) (by positivity)] at h3
  have e : (‖x‖ * ‖y‖) ^ 2 = 1 := by linear_combination h3 / 2
  exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 e

/-- Every point of the sphere is a point of space or the point at infinity, and has coordinates
at infinity unless it is the origin of space. -/
theorem exists_coordinates (p : ThreeSphere) :
    (∃ x, toSphere x = p) ∧ (∃ y, y ≠ 0 ∧ fromInfinity y = p) ∨ (∃ x, ‖x‖ = 0 ∧ toSphere x = p) ∨
      ∃ y, ‖y‖ = 0 ∧ fromInfinity y = p := by
  by_cases ht : (p : Four) ∈ half (standardSigns true)
  · have hx := signedPoint_true ▸ signedPoint_coords (standardSigns true) ht
    by_cases hf : (p : Four) ∈ half (standardSigns false)
    · have hy := signedPoint_false ▸ signedPoint_coords (standardSigns false) hf
      refine Or.inl ⟨⟨_, hx⟩, _, fun h0 => ?_, hy⟩
      rw [h0] at hy
      have := congrArg (fun q : ThreeSphere => (q : Four) 3) hy
      simp [fromInfinity] at this
      simp [half, standardSigns, ← this] at ht
    · refine Or.inr (Or.inl ⟨_, ?_, hx⟩)
      have hle : (p : Four) 3 ≤ -1 := by
        simp [half, standardSigns] at hf
        linarith
      have := congrArg (fun q : ThreeSphere => (q : Four) 3) hx
      simp [toSphere] at this
      rw [div_eq_iff (by positivity)] at this
      refine le_antisymm ?_ (norm_nonneg _)
      nlinarith
  · have hf : (p : Four) ∈ half (standardSigns false) := by
      simp [half, standardSigns] at ht ⊢
      linarith
    have hy := signedPoint_false ▸ signedPoint_coords (standardSigns false) hf
    refine Or.inr (Or.inr ⟨_, ?_, hy⟩)
    have hle : 1 ≤ (p : Four) 3 := by simpa [half, standardSigns] using ht
    have := congrArg (fun q : ThreeSphere => (q : Four) 3) hy
    simp [fromInfinity] at this
    rw [div_eq_iff (by positivity)] at this
    refine le_antisymm ?_ (norm_nonneg _)
    nlinarith

end GaugeAnalysis.WebAtlas

end
