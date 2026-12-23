/-
The bivector which belongs to the sphere in the product of a sphere and a torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.BivectorDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SurfaceGauge

/-!
# The bivector of a sphere

On a manifold which is locally the product of a surface and a flat surface, the area form of the
first factor is parallel, hence a closed bivector.  On the product of a sphere and a torus it
belongs to the sphere: the degree of the line bundle is a multiple of the area of the torus.

## Main definition

* `FurtherProofs.InstantonKnot.surfaceBivector c`: the multiples of the area form.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.isClosedBivector`: it is closed.
* `FurtherProofs.InstantonKnot.surfaceDegree_wallLine`: the degree of the line bundle.
* `FurtherProofs.InstantonKnot.sum_surfaceBivector_deriv`: functions of the point of the torus
  have no derivatives along the sphere.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Metric Real

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {κ : M → ℝ}

/-- The multiples of the area form of the first two vectors of a frame. -/
def surfaceBivector (c : ℝ) : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => c * planeForm 0 1 i j

@[simp]
theorem surfaceBivector_apply (c : ℝ) (i j : Fin 4) :
    surfaceBivector c i j = c * planeForm 0 1 i j := rfl

private theorem surfaceBivector_eq (c : ℝ) :
    surfaceBivector c = LinearMap.toSpanSingleton ℝ _ (surfaceBivector 1) c := by
  ext i j
  simp

namespace MetricFrame.HasPlaneFactor

variable (hT : T.HasPlaneFactor κ)
include hT

/-- The area form of the first surface is parallel. -/
theorem isParallel_surfaceBivector :
    IsParallel (MetricBundle.trivial T ℝ) (MetricBundle.trivial T ℝ).forms.forms
      (LinearMap.toSpanSingleton ℝ _ (surfaceBivector 1)) where
  turn {k x} hk c := by
    have h1 (B : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) (i j : Fin 4) :
        (MetricBundle.trivial T ℝ).forms.forms.turn k x B i j =
          ∑ l, ∑ m, T.turn k x i l * T.turn k x j m * B l m := by
      rw [MetricBundle.forms_turn_apply, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [PiLp.smul_apply, MetricBundle.forms_turn_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun m _ => (mul_assoc _ _ _).symm
    have h2 := (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2
    have h3 := T.turn_mul_transpose k x
    have ht (i : Fin 4) : T.turn k x i 2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) i 2 ∧
        T.turn k x i 3 = (1 : Matrix (Fin 4) (Fin 4) ℝ) i 3 :=
      ⟨hT.turn hk i le_rfl, hT.turn hk i (by decide)⟩
    ext i j
    rw [h1]
    generalize T.turn k x = t at *
    have h4 (i : Fin 4) := congrFun (congrFun h3 i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, (ht _).1, (ht _).2]
      at h4
    have h22 := h4 2
    have h33 := h4 3
    simp [mul_self_add_mul_self_eq_zero] at h22 h33
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, ht] at h2
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, planeForm, Matrix.single_apply, h22, h33]
    all_goals grind
  form {k x} hk i c := by
    have h2 (l m : Fin 4) (h : 2 ≤ l) : T.connection k i x l m = 0 := hT.connection hk i m h
    have h3 := T.connection_swap k i
    have h1 (B : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) (j l : Fin 4) :
        (MetricBundle.trivial T ℝ).forms.forms.form k i x B j l =
          -(∑ m, T.connection k i x l m * B j m) - ∑ m, T.connection k i x j m * B m l := by
      rw [MetricBundle.forms_form_apply, PiLp.sub_apply, MetricBundle.forms_form_apply,
        WithLp.ofLp_sum, Finset.sum_apply]
      exact congrArg (· - _) (zero_sub _)
    ext j l
    rw [h1]
    have h4 := h3 0 0 x
    have h5 := h3 1 1 x
    fin_cases j <;> fin_cases l <;> simp [planeForm, Matrix.single_apply, h2]
    all_goals grind

/-- Its multiples with compact support. -/
theorem isBivector {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf' : HasCompactSupport f) :
    IsBivector T fun x => surfaceBivector (f x) where
  isSmooth := by
    rw [funext fun x => surfaceBivector_eq (f x)]
    exact hT.isParallel_surfaceBivector.isSmooth (MetricBundle.isSmooth_trivial.2 hf)
  hasCompactSupport := hf'.comp_left (g := surfaceBivector) (by ext i j; simp)
  swap x i j := by fin_cases i <;> fin_cases j <;> simp [planeForm]

/-- **The area form of the first surface is closed.** -/
theorem isClosedBivector [CompactSpace M] (c : ℝ) :
    IsClosedBivector T fun _ => surfaceBivector c := by
  have h : (MetricBundle.trivial T ℝ).IsSmooth fun _ : M => c :=
    MetricBundle.isSmooth_trivial.2 contMDiff_const
  obtain ⟨h1, h2, h3⟩ := hT.isBivector (f := fun _ => c) contMDiff_const (.of_compactSpace _)
  refine ⟨h1, h2, h3, fun x => Finset.sum_eq_zero fun i _ => ?_⟩
  rw [funext fun _ : M => surfaceBivector_eq c]
  exact (congrArg (fun a => a i) ((hT.isParallel_surfaceBivector.deriv (h.isDiffAt x) i).trans
    (by rw [MetricBundle.deriv_trivial, frameDeriv_fun_const, map_zero]))).trans rfl

end MetricFrame.HasPlaneFactor

/-- **The degree of the line bundle** over the sphere is a multiple of the area of the torus. -/
theorem surfaceDegree_wallLine (r c : ℝ) :
    (wallLine r).surfaceDegree (fun _ => surfaceBivector c) = 2 * c * (π / exp r) ^ 2 := by
  have h (x) : ∑ i, ∑ j, surfaceBivector c i j *
      ⟪((Complex.I : ℂ) : ℍ[ℝ]), (wallLine r).toQuaternionBundle.curvature 0 i j x⟫ = 2 * c := by
    simp only [curvature_wallLine, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_coeComplex, Complex.norm_I]
    simp [Fin.sum_univ_four, planeForm, Matrix.single_apply]
    ring
  simp only [LineBundle.surfaceDegree, h, integral_const, volume_wallMetric, smul_eq_mul]
  ring

/-- Functions of the point of the torus have no derivatives along the sphere. -/
theorem sum_surfaceBivector_deriv (r c : ℝ) {w : FlatTorus 2 → ℂ}
    (hw : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ w)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) (j : Fin 4) :
    ∑ i, surfaceBivector c i j •
      (wallLine r).toQuaternionBundle.deriv i (fun x => (w x.2 : ℍ[ℝ])) x = 0 := by
  have hw' := hw.comp (contMDiff_snd (I := 𝓡 2) (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  have h (i : Fin 4) : (wallLine r).toQuaternionBundle.deriv i (fun x => (w x.2 : ℍ[ℝ])) x =
      ((∑ j, (wallStretch r).toFun x i j • frameDeriv wallFrame.frame j (fun x => w x.2) x : ℂ) :
        ℍ[ℝ]) := by
    refine ((wallLine r).isParallel_ofComplex.deriv
      ((MetricBundle.isSmooth_trivial.2 hw').isDiffAt x) i).trans ?_
    rw [MetricBundle.deriv_trivial]
    exact congrArg Quaternion.ofComplex (frameDeriv_stretch (wallStretch r) i _ x)
  have h1 (i : Fin 4) : frameDeriv wallFrame.frame i (fun x => w x.2) x =
      Fin.append 0 (fun i => frameDeriv squareTorus.frame i w x.2) i :=
    frameDeriv_productFrame_comp_snd (m := 2) (n := 2) roundSphere.frame squareTorus.frame
      (hw.mdifferentiableAt (by simp)) i
  have h2 : (wallStretch r).toFun x = Matrix.diagonal ![1, 1, exp r, exp r] := rfl
  have h3 (f : Fin 2 → ℂ) : (Fin.append 0 f : Fin 4 → ℂ) 0 = 0 := rfl
  have h4 (f : Fin 2 → ℂ) : (Fin.append 0 f : Fin 4 → ℂ) 1 = 0 := rfl
  rw [Fin.sum_univ_four]
  simp only [h, h1, h2, Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  fin_cases j <;> simp [planeForm, h3, h4]

end FurtherProofs.InstantonKnot
