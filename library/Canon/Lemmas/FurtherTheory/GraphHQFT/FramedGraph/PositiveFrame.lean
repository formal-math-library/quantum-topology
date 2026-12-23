/-
Positive frames of tangent vectors of a cobordism.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph
import Canon.Lemmas.Manifold.FieldAlongMap
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Positive frames

A frame of three tangent vectors near a positive one is positive, and a smooth map of space with
positive derivative is a local diffeomorphism.

## Main results

* `FurtherTheory.GraphHQFT.eventually_isPositiveFrame`: positivity is an open condition.
* `FurtherTheory.GraphHQFT.isLocalDiffeomorphAt_of_isPositiveFrame`: local diffeomorphisms.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {X : Type*} [TopologicalSpace X]

/-- A positive frame is linearly independent. -/
theorem IsPositiveFrame.linearIndependent {x : W.W}
    {v : Fin (2 + 1) → TangentSpace (𝓡∂ (2 + 1)) x} (h : IsPositiveFrame v) :
    LinearIndependent ℝ v := by
  have h1 : LinearIndependent ℝ (Matrix.of fun i j => chartCoords (v i) j).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero (right_ne_zero_of_mul h.ne')
  exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin (2 + 1) → ℝ)).toLinearMap h1

/-- The determinant of three vectors. -/
theorem det_map_apply (A : EuclideanSpace ℝ (Fin (2 + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1)))
    (v : Fin (2 + 1) → EuclideanSpace ℝ (Fin (2 + 1))) :
    (Matrix.of fun i j => A (v i) j).det = A.det * (Matrix.of fun i j => v i j).det := by
  let b := (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis
  have h : ∀ w : Fin (2 + 1) → EuclideanSpace ℝ (Fin (2 + 1)),
      (Matrix.of fun i j => w i j).det = b.det w := fun w => by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    rfl
  rw [h, h, ← Module.Basis.det_comp]
  rfl

/-- Frames near a positive frame are positive. -/
theorem eventually_isPositiveFrame {f : X → W.W}
    {v : Fin (2 + 1) → ∀ x, TangentSpace (𝓡∂ (2 + 1)) (f x)} {p : X}
    (hv : ∀ i, ContinuousAt (fun x => (⟨f x, v i x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W)) p)
    (h : IsPositiveFrame fun i => v i p) : ∀ᶠ x in 𝓝 p, IsPositiveFrame fun i => v i x := by
  have hf : ContinuousAt f p := (FiberBundle.continuousAt_totalSpace _ _).1 (hv 0) |>.1
  let w (i : Fin (2 + 1)) (x : X) : EuclideanSpace ℝ (Fin (2 + 1)) :=
    tangentCoordChange (𝓡∂ (2 + 1)) (f x) (f p) (f x) (v i x)
  have hw : ∀ i, ContinuousAt (w i) p := fun i =>
    ((FiberBundle.continuousAt_totalSpace _ _).1 (hv i)).2
  have hwp : ∀ i, w i p = chartCoords (v i p) := fun i =>
    tangentCoordChange_self (mem_extChartAt_source (f p))
  have hdet : ContinuousAt (fun x => ((W.orientation.sign (f p) : ℤ) : ℝ) *
      (Matrix.of fun i j => w i x j).det) p := by
    refine continuousAt_const.mul ((continuous_id.matrix_det).continuousAt.comp ?_)
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.comp (hw i)
  have hpos : 0 < ((W.orientation.sign (f p) : ℤ) : ℝ) * (Matrix.of fun i j => w i p j).det := by
    simp_rw [hwp]
    exact h
  filter_upwards [hdet.eventually (lt_mem_nhds hpos),
    hf.eventually (W.orientation.eventually_coherent (f p)),
    hf.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ (2 + 1)) (f p))] with x h1 h2 h3
  have h4 : ∀ i, chartCoords (v i x) =
      tangentCoordChange (𝓡∂ (2 + 1)) (f p) (f x) (f x) (w i x) := fun i =>
    ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, h3⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _))).symm
  have h5 := det_map_apply (tangentCoordChange (𝓡∂ (2 + 1)) (f p) (f x) (f x) :
    EuclideanSpace ℝ (Fin (2 + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) fun i => w i x
  have h6 : (((W.orientation.sign (f p) : ℤ) : ℝ)) * ((W.orientation.sign (f p) : ℤ) : ℝ) = 1 := by
    exact_mod_cast Int.units_coe_mul_self _
  show 0 < _ * (Matrix.of fun i j => chartCoords (v i x) j).det
  simp_rw [h4]
  refine (mul_pos h2 h1).trans_eq ?_
  rw [Units.val_mul, Int.cast_mul]
  refine Eq.trans ?_ (congrArg (((W.orientation.sign (f x) : ℤ) : ℝ) * ·) h5).symm
  linear_combination (((W.orientation.sign (f x) : ℤ) : ℝ) *
    (LinearMap.det (tangentCoordChange (𝓡∂ (2 + 1)) (f p) (f x) (f x) :
      EuclideanSpace ℝ (Fin (2 + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) *
      (Matrix.of fun i j => w i x j).det)) * h6

/-- The derivative of the map `f` in the direction `v`. -/
noncomputable def spaceVelocity (f : ℝ × ℝ × ℝ → W.W) (p v : ℝ × ℝ × ℝ) :
    TangentSpace (𝓡∂ (2 + 1)) (f p) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p v

/-- The three coordinate vectors of space. -/
def coordVector : Fin (2 + 1) → ℝ × ℝ × ℝ :=
  ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

theorem continuousAt_spaceVelocity {f : ℝ × ℝ × ℝ → W.W} {p : ℝ × ℝ × ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f) (v : ℝ × ℝ × ℝ) :
    ContinuousAt (fun p => (⟨f p, spaceVelocity f p v⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W)) p := by
  have h := Manifold.contMDiffOn_mfderiv_along (I := 𝓡∂ (2 + 1)) isOpen_univ hf.contMDiffOn
    (ξ := fun _ => v) (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn
  exact (h.continuousOn.continuousAt univ_mem)

/-- A linear map which sends the coordinate vectors to a positive frame is injective. -/
theorem IsPositiveFrame.injective {x : W.W} {L : ℝ × ℝ × ℝ →L[ℝ] TangentSpace (𝓡∂ (2 + 1)) x}
    (h : IsPositiveFrame fun i => L (coordVector i)) : Function.Injective L := by
  refine (injective_iff_map_eq_zero L).2 ?_
  rintro ⟨a, b, z⟩ h0
  have h1 : (a, b, z) = ∑ i, ![a, b, z] i • coordVector i := by
    simp [Fin.sum_univ_three, coordVector]
  rw [h1, map_sum] at h0
  simp_rw [map_smul] at h0
  have h3 := Fintype.linearIndependent_iff.1 h.linearIndependent ![a, b, z] h0
  exact Prod.ext (h3 0) (Prod.ext (h3 1) (h3 2))

/-- A map with positive derivative is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_isPositiveFrame {f : ℝ × ℝ × ℝ → W.W} {p : ℝ × ℝ × ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f)
    (h : IsPositiveFrame fun i => spaceVelocity f p (coordVector i)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun p => hf.contMDiffAt) ?_
  let L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p
  have hinj : Function.Injective L := IsPositiveFrame.injective h
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp)).1 hinj⟩

end FurtherTheory.GraphHQFT
