/-
The gravitational Chern–Simons integral under diffeomorphisms.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.DifferentialForm.DiffeomorphDeriv
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.Manifold.Integral.PreservesPullback
import Canon.Lemmas.Manifold.MetricPullback
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Manifold.GravitationalChernSimons

/-!
# The gravitational Chern–Simons integral under diffeomorphisms

An orientation-preserving diffeomorphism that carries one framing to another carries the
Gram–Schmidt frame of the pulled back metric to that of the metric, so the connection forms
correspond and the integrals agree.

## Main results

* `Manifold.frameConnectionEntry_mpullback`.
* `Manifold.IsGravitationalChernSimons.pullback`.
-/

open Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {e : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The differential carries a pulled back field to the field. -/
theorem mfderiv_mpullback (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (V : (y : N) → TangentSpace (𝓡 3) y)
    (x : M) :
    mfderiv (𝓡 3) (𝓡 3) φ x (VectorField.mpullback (𝓡 3) (𝓡 3) φ V x) = V (φ x) := by
  rw [VectorField.mpullback_apply, ← φ.mfderivToContinuousLinearEquiv_coe (by simp),
    ContinuousLinearMap.inverse_equiv]
  exact (φ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply _

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A field is determined by its image under the differential of a diffeomorphism. -/
theorem eq_mpullback_of_mfderiv_eq (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (V : (y : N) → TangentSpace (𝓡 3) y) {x : M} {v : TangentSpace (𝓡 3) x}
    (h : mfderiv (𝓡 3) (𝓡 3) φ x v = V (φ x)) :
    v = VectorField.mpullback (𝓡 3) (𝓡 3) φ V x :=
  (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
    (h.trans (mfderiv_mpullback φ V x).symm)

/-- The pulled back frame is a frame. -/
theorem isLocalFrameOn_mpullback (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i => VectorField.mpullback (𝓡 3) (𝓡 3) φ (e i)) univ := by
  have hsum : ∀ x i, VectorField.mpullback (𝓡 3) (𝓡 3) φ (e i) x =
      (φ.mfderivToContinuousLinearEquiv (by simp) x).symm (e i (φ x)) := fun x i =>
    (eq_mpullback_of_mfderiv_eq φ (e i)
      ((φ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply _)).symm
  refine ⟨fun {x} _ => ?_, fun {x} _ => ?_, fun i => ?_⟩
  · simp only [hsum]
    exact (he.linearIndependent (mem_univ (φ x))).map'
      (φ.mfderivToContinuousLinearEquiv (by simp) x).symm.toLinearEquiv.toLinearMap
      (LinearEquiv.ker _)
  · simp only [hsum]
    rw [show (range fun i => (φ.mfderivToContinuousLinearEquiv (by simp) x).symm (e i (φ x))) =
      (φ.mfderivToContinuousLinearEquiv (by simp) x).symm.toLinearEquiv.toLinearMap ''
        range (fun i => e i (φ x)) from range_comp _ _, Submodule.span_image,
      top_le_iff.1 (he.generating (mem_univ (φ x))), Submodule.map_top, LinearEquiv.range]
  · rw [contMDiffOn_univ]
    exact ContMDiff.mpullback_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i)) φ.contMDiff
      (fun x => ⟨φ.mfderivToContinuousLinearEquiv (by simp) x,
        φ.mfderivToContinuousLinearEquiv_coe (by simp)⟩) le_rfl

variable (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i => VectorField.mpullback (𝓡 3) (𝓡 3) φ (e i)) univ)

/-- The coframe of the pulled back frame is the pulled back coframe. -/
theorem coeff_mpullback (k : Fin 3) (x : M) (v : TangentSpace (𝓡 3) x) :
    he'.coeff k x v = he.coeff k (φ x) (mfderiv (𝓡 3) (𝓡 3) φ x v) := by
  set w := mfderiv (𝓡 3) (𝓡 3) φ x v
  have h : v = ∑ i, he.coeff i (φ x) w • VectorField.mpullback (𝓡 3) (𝓡 3) φ (e i) x := by
    refine (φ.mfderivToContinuousLinearEquiv (by simp) x).injective ?_
    show mfderiv (𝓡 3) (𝓡 3) φ x v = mfderiv (𝓡 3) (𝓡 3) φ x _
    rw [map_sum]
    simp only [map_smul, mfderiv_mpullback]
    exact he.coeff_sum_eq (fun y => (show TangentSpace (𝓡 3) y from w)) (mem_univ (φ x))
  conv_lhs => rw [h]
  exact he'.coeff_sum_smul (mem_univ x) _ k

/-- The structure functions of the pulled back frame are those of the frame. -/
theorem structureFunction_mpullback (i j k : Fin 3) (x : M) :
    structureFunction he' i j k x = structureFunction he i j k (φ x) := by
  have hd : ∀ l, MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun y => (⟨y, e l y⟩ : TangentBundle (𝓡 3) N)) (φ x) := fun l =>
    ((contMDiffOn_univ.1 (he.contMDiffOn l)) (φ x)).mdifferentiableAt (by simp)
  have : IsManifold (𝓡 3) (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have : IsManifold (𝓡 3) (minSmoothness ℝ 2) N := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) ENat.LEInfty.out
  unfold structureFunction
  beta_reduce
  rw [coeff_mpullback φ he he', ← VectorField.mpullback_mlieBracket (n := ∞) (hd i) (hd j)
    (φ.contMDiff x) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out),
    mfderiv_mpullback]

/-- The connection of the pulled back frame is the pullback of the connection. -/
theorem frameConnectionEntry_mpullback (k j : Fin 3) :
    frameConnectionEntry he' k j =
      pullback (𝓡 3) (𝓡 3) φ (frameConnectionEntry he k j) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  show (∑ i, frameLeviCivitaCoeff he' i j k x • he'.coeff i x) (v 0) =
    (∑ i, frameLeviCivitaCoeff he i j k (φ x) • he.coeff i (φ x))
      (mfderiv (𝓡 3) (𝓡 3) φ x (v 0))
  refine (LinearMap.sum_apply _ _ _).trans
    ((Finset.sum_congr rfl fun i _ => ?_).trans (LinearMap.sum_apply _ _ _).symm)
  show frameLeviCivitaCoeff he' i j k x * he'.coeff i x (v 0) =
    frameLeviCivitaCoeff he i j k (φ x) * he.coeff i (φ x) (mfderiv (𝓡 3) (𝓡 3) φ x (v 0))
  rw [coeff_mpullback φ he he']
  simp only [frameLeviCivitaCoeff, structureFunction_mpullback φ he he']

omit he he'

/-- The Chern–Simons form of a matrix of forms commutes with the pullback. -/
theorem matrixChernSimonsForm_pullback
    (A : Fin 3 → Fin 3 → (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) :
    matrixChernSimonsForm (fun i j => pullback (𝓡 3) (𝓡 3) φ (A i j)) =
      pullback (𝓡 3) (𝓡 3) φ (matrixChernSimonsForm A) := by
  simp only [matrixChernSimonsForm, extDeriv_pullback_diffeomorph]
  funext x
  simp only [← pullback_wedgeOne, Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  ext v
  simp [pullback_apply, ContinuousAlternatingMap.sum_apply, Finset.sum_apply]

/-- The connection forms of a frame are smooth. -/
theorem isSmoothForm_frameConnectionEntry
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (k j : Fin 3) :
    IsSmoothForm (𝓡 3) (frameConnectionEntry he k j) := by
  have heq : frameConnectionEntry he k j =
      ofFrame he fun i => frameLeviCivitaCoeff he i j k := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    show (∑ i, frameLeviCivitaCoeff he i j k x • he.coeff i x) (v 0) =
      ∑ i, he.coeff i x (v 0) • frameLeviCivitaCoeff he i j k x
    refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact mul_comm _ _
  rw [heq]
  refine isSmoothForm_ofFrame he fun i => ?_
  exact (((contMDiff_structureFunction he i j k).sub (contMDiff_structureFunction he j k i)).add
    (contMDiff_structureFunction he k i j)).div_const 2

/-- The Chern–Simons form of smooth forms is smooth. -/
theorem isSmoothForm_matrixChernSimonsForm
    {A : Fin 3 → Fin 3 → (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hA : ∀ i j, IsSmoothForm (𝓡 3) (A i j)) :
    IsSmoothForm (𝓡 3) (matrixChernSimonsForm A) := by
  refine CechDeRham.isSmoothForm_sum _ fun i _ => CechDeRham.isSmoothForm_sum _ fun j _ => ?_
  exact ((hA i j).wedgeOne _ (hA j i).extDeriv).add
    ((CechDeRham.isSmoothForm_sum _ fun k _ => (hA i j).wedgeOne _ ((hA j k).wedgeOne _ (hA k i))).const_smul _)

/-- **The gravitational Chern–Simons integral is natural.** -/
theorem IsGravitationalChernSimons.pullback [T2Space M] [CompactSpace M] [T2Space N]
    [CompactSpace N] {o : Orientation (𝓡 3) M} {o' : Orientation (𝓡 3) N}
    (hφ : o.Preserves o' φ)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun y : N => TangentSpace (𝓡 3) y)}
    {f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    {f' : (y : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) y}
    (hf : ∀ x v, f' (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x (f x v)) {s : ℝ}
    (h : IsGravitationalChernSimons o' g f' s) :
    IsGravitationalChernSimons o (pullbackMetric φ g) f s := by
  obtain ⟨e, hge, he, rfl⟩ := h
  have he' := isLocalFrameOn_mpullback φ he
  refine ⟨_, fun x i => ⟨fun j => ?_, ?_, ?_⟩, he', ?_⟩
  · rw [pullbackMetric_inner, mfderiv_mpullback, mfderiv_mpullback]
    exact (hge (φ x) i).1 j
  · have hmem := Submodule.mem_map_of_mem
      (f := (φ.mfderivToContinuousLinearEquiv (by simp) x).symm.toLinearEquiv.toLinearMap)
      (hge (φ x) i).2.1
    rw [Submodule.map_span, ← image_comp] at hmem
    have h1 : (φ.mfderivToContinuousLinearEquiv (by simp) x).symm.toLinearEquiv.toLinearMap
        (e i (φ x)) = VectorField.mpullback (𝓡 3) (𝓡 3) φ (e i) x :=
      eq_mpullback_of_mfderiv_eq φ (e i)
        ((φ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply _)
    rw [h1] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    show f x (EuclideanSpace.single j 1) =
      (φ.mfderivToContinuousLinearEquiv (by simp) x).symm (f' (φ x) (EuclideanSpace.single j 1))
    rw [hf]
    exact ((φ.mfderivToContinuousLinearEquiv (by simp) x).symm_apply_apply _).symm
  · rw [pullbackMetric_inner, mfderiv_mpullback, ← hf]
    exact (hge (φ x) i).2.2
  · rw [show frameConnectionEntry he' = fun k j =>
        Manifold.pullback (𝓡 3) (𝓡 3) φ (frameConnectionEntry he k j) from
      funext₂ fun k j => frameConnectionEntry_mpullback φ he he' k j,
      matrixChernSimonsForm_pullback]
    exact (congrArg (1 / (8 * Real.pi ^ 2) * ·) (integral_pullback_of_preserves
      (by simp) φ hφ (isSmoothForm_matrixChernSimonsForm
        (isSmoothForm_frameConnectionEntry he)))).symm

end Manifold

end
