/-
Complex conjugation is an isometry of the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.PlaneFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Latitude

/-!
# Complex conjugation as an isometry

Complex conjugation of the homogeneous coordinates keeps the metric of Fubini and Study and the
orientation of the projective plane.

## Main definition

* `FurtherProofs.InstantonKnot.conjCoords`: complex conjugation of the homogeneous coordinates.

## Main results

* `FurtherProofs.InstantonKnot.ProjectiveCover.derivMatrix_mul_transpose`: maps which are covered
  by antiunitary maps are isometries.
* `FurtherProofs.InstantonKnot.lift_conjugate`: the unit vectors of the lines correspond.
* `FurtherProofs.InstantonKnot.derivMatrix_conjugate_mem`: complex conjugation.
-/

open scoped Manifold ContDiff InnerProductSpace ComplexConjugate Topology Matrix
open Set Filter Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] {n : ℕ} {B : ProjectiveBasis ℂ W n}

/-- The metric of Fubini and Study on vectors over the unit vector `p`. -/
private def form (p : W) : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => (⟪v, w⟫_ℂ - ⟪v, p⟫_ℂ * ⟪p, w⟫_ℂ).re)
    (fun v v' w => by simp only [inner_add_left, add_mul, Complex.sub_re, Complex.add_re]; ring)
    (fun c v w => by
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ) c v, inner_smul_left]
      simp
      ring)
    (fun v w w' => by simp only [inner_add_right, mul_add, Complex.sub_re, Complex.add_re]; ring)
    (fun c v w => by
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ) c w, inner_smul_right]
      simp
      ring)

private theorem form_apply (p v w : W) : form p v w = (⟪v, w⟫_ℂ - ⟪v, p⟫_ℂ * ⟪p, w⟫_ℂ).re := rfl

/-- The products of combinations of orthonormal vectors. -/
private theorem apply_sum_sum {V : Type*} [AddCommGroup V] [Module ℝ V] {L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {e : Fin n → V} (he : ∀ i j, L (e i) (e j) = if i = j then 1 else 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    L (∑ l, A i l • e l) (∑ l, A j l • e l) = (A * Aᵀ) i j := by
  simp [he, Matrix.mul_apply, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [FiniteDimensional ℝ W] (C : ProjectiveCover B I M)

namespace ProjectiveCover

variable {C} {hE : Module.finrank ℝ E = n} {k l : C.Index} {x : M}

/-- The frames are orthonormal. -/
private theorem form_pointDeriv (hk : x ∈ C.source k) (i j : Fin n) :
    form (C.lift k x B.point) (C.pointDeriv k x ((C.toMetricFrame hE).frame i x))
      (C.pointDeriv k x ((C.toMetricFrame hE).frame j x)) = if i = j then 1 else 0 := by
  set T := C.toMetricFrame hE
  have h1 (i j : Fin n) : form (C.lift k x B.point) (C.pointDeriv k x (T.gauge k i x))
      (C.pointDeriv k x (T.gauge k j x)) = if i = j then 1 else 0 := by
    have h2 (i : Fin n) : C.pointDeriv k x (T.gauge k i x) = _ := frameDeriv_lift_point hk i
    rw [h2, h2, form_apply]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      LinearIsometryEquiv.inner_map_map, B.inner_vec_point, B.inner_point_vec, B.inner_point_point]
    rw [← B.re_inner_vec]
    simp
    ring
  have h3 (i : Fin n) : C.pointDeriv k x (T.frame i x) =
      ∑ a, (T.turn k x)ᵀ i a • C.pointDeriv k x (T.gauge k a x) :=
    (congrArg (C.pointDeriv k x) (T.frame_eq_sum_gauge k i x)).trans
      ((map_sum (C.pointDeriv k x) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _))
  rw [h3, h3, apply_sum_sum h1, Matrix.transpose_transpose]
  exact (congrFun (congrFun (T.transpose_mul_turn k x) i) j).trans Matrix.one_apply

section Cover

variable {J : W →L[ℝ] W} {f : M → M} (hf : MDifferentiableAt I I f x) (hk : x ∈ C.source k)
  (hl : f x ∈ C.source l)
  (h : (fun y => C.lift l (f y) B.point) =ᶠ[𝓝 x] fun y => J (C.lift k y B.point))
include hf hk hl h

omit [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ W] in
/-- The derivatives of the unit vectors under a map which is covered by a map of vectors. -/
theorem map_pointDeriv (v : E) :
    J (C.pointDeriv k x v) = C.pointDeriv l (f x) (mfderiv I I f x v) := by
  have h1 := mfderiv_comp x ((contMDiffAt_lift hl B.point).mdifferentiableAt (by simp)) hf
  have h2 := mfderiv_comp x J.mdifferentiableAt
    ((contMDiffAt_lift hk B.point).mdifferentiableAt (by simp))
  rw [J.mfderiv_eq] at h2
  exact congrArg (fun L : E →L[ℝ] W => L v) (h2.symm.trans (h.mfderiv_eq.symm.trans h1))

/-- **Maps which are covered by antiunitary maps are isometries.** -/
theorem derivMatrix_mul_transpose (hJ : ∀ v w, ⟪J v, J w⟫_ℂ = conj ⟪v, w⟫_ℂ) :
    (C.toMetricFrame hE).derivMatrix (C.toMetricFrame hE) f x *
      ((C.toMetricFrame hE).derivMatrix (C.toMetricFrame hE) f x)ᵀ = 1 := by
  set T := C.toMetricFrame hE
  have h2 (p v w : W) : form (J p) (J v) (J w) = form p v w := by
    rw [form_apply, form_apply, hJ, hJ, hJ, ← map_mul, ← map_sub, Complex.conj_re]
  have h3 (i : Fin n) : J (C.pointDeriv k x (T.frame i x)) =
      ∑ j, T.derivMatrix T f x i j • C.pointDeriv l (f x) (T.frame j (f x)) :=
    (map_pointDeriv hf hk hl h _).trans
      ((congrArg (C.pointDeriv l (f x)) (T.mfderiv_frame_eq_sum T f x i)).trans
        ((map_sum (C.pointDeriv l (f x)) _ _).trans
          (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)))
  ext i j
  rw [Matrix.one_apply, ← form_pointDeriv (hE := hE) hk i j, ← h2, h3, h3, ← h.eq_of_nhds,
    apply_sum_sum (form_pointDeriv (hE := hE) hl)]

end Cover

end ProjectiveCover

/-- Complex conjugation of the coordinates. -/
def conjCoords : EuclideanSpace ℂ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 fun i => conj (v i)
      map_add' v w := by ext i; simp
      map_smul' r v := by ext i; simp }

theorem inner_conjCoords (v w : EuclideanSpace ℂ (Fin 3)) :
    ⟪conjCoords v, conjCoords w⟫_ℂ = conj ⟪v, w⟫_ℂ := by
  simp [conjCoords, PiLp.inner_apply]

theorem conjugate_mem_affine {i : Fin 3} {y : ProjectivePlane}
    (hy : y ∈ ProjectivePlane.affine i) : Circuit.conjugate y ∈ ProjectivePlane.affine i := by
  rwa [← Circuit.share_ne_zero_iff, Circuit.share_conjugate, Circuit.share_ne_zero_iff]

/-- The unit vectors with a positive coordinate correspond. -/
theorem lift_conjugate {i : Fin 3} {y : ProjectivePlane} (hy : y ∈ ProjectivePlane.affine i) :
    latitudeCover.lift (some i) (Circuit.conjugate y) planeBasis.point =
      conjCoords (latitudeCover.lift (some i) y planeBasis.point) := by
  obtain ⟨v, hv, rfl, h1, r, hr, hvi⟩ := exists_norm_eq_one hy
  rw [Circuit.conjugate_mk]
  refine (lift_planeCover_point _ ?_ hr ?_).trans
    (congrArg conjCoords (lift_planeCover_point hv h1 hr hvi)).symm
  · refine Eq.trans ?_ h1
    simp only [EuclideanSpace.norm_eq]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (Complex.norm_conj _))
  · exact (congrArg conj hvi).trans (Complex.conj_ofReal r)

/-- Complex conjugation keeps the orientation. -/
private theorem det_derivMatrix_conjugate_pos (T : MetricFrame (𝓡 4) ProjectivePlane n)
    (x : ProjectivePlane) : 0 < (T.derivMatrix T Circuit.conjugate x).det := by
  obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = -1 :=
    ⟨Circle.exp Real.pi, by rw [Circle.coe_exp, Complex.exp_pi_mul_I]⟩
  have h2 : ⇑(Circuit.planeEquiv 0 fun _ => u) = Circuit.conjugate :=
    funext fun p => Circuit.planeTurn_eq_conjugate (k := 0) (u := fun _ => u) (p := p) hu
  obtain ⟨B, hB, hB'⟩ := Circuit.exists_matrix_planeEquiv (k := 0) (u := fun _ => u)
    contDiff_const (.of_forall fun _ => hu) T x
  rw [h2] at hB'
  have h3 : T.derivMatrix T Circuit.conjugate x = B := T.eq_of_sum_smul_frame_eq fun i =>
    (T.mfderiv_frame_eq_sum T Circuit.conjugate x i).symm.trans (hB' i)
  exact h3 ▸ hB

/-- **Complex conjugation is an isometry** which keeps the orientation. -/
theorem derivMatrix_conjugate_mem (x : ProjectivePlane) :
    latitudeFrame.derivMatrix latitudeFrame Circuit.conjugate x ∈
      Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  obtain ⟨i, hi⟩ := ProjectivePlane.exists_mem_affine x
  have h2 := ProjectiveCover.derivMatrix_mul_transpose (C := latitudeCover) (hE := by simp)
    (k := some i) (l := some i) (Circuit.contMDiff_conjugate.mdifferentiableAt (by simp)) hi
    (conjugate_mem_affine hi) (by
      filter_upwards [(ProjectivePlane.isOpen_affine i).mem_nhds hi] with y hy
      exact lift_conjugate hy) inner_conjCoords
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
  have h4 := det_derivMatrix_conjugate_pos latitudeFrame x
  exact Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 h2,
    (mul_self_eq_one_iff.1 h3).resolve_right fun h => by linarith⟩

end FurtherProofs.InstantonKnot
