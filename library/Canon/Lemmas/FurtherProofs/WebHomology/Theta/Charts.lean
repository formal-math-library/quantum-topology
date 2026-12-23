/-
The orbifold of the theta web and its charts at the vertices.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SphereFrames
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.FurtherProofs.WebHomology.Theta
import Canon.Lemmas.FurtherProofs.WebHomology.Theta.Quotient
import Canon.Lemmas.FurtherProofs.WebHomology.VertexEdge

/-!
# Charts of the theta web

The stereographic projections of the three-sphere from its poles are charts at the vertices of the
theta web which lift to its orbifold.

## Main definition

* `FurtherProofs.WebHomology.Theta.pole`: the inverses of the projections.

## Main results

* `FurtherProofs.WebHomology.Theta.isConeChart`, `FurtherProofs.WebHomology.Theta.isConeLift`
-/

open scoped Manifold ContDiff
open Set Metric Manifold Topology
open InstantonWeb (ThreeSphere)
open InstantonWeb.SphereModel hiding Space3

noncomputable section

namespace FurtherProofs.WebHomology.Theta

open TightWeb Orbifold

/-- The three-sphere with the angle `π` along the theta web. -/
@[implicit_reducible]
def orbifoldSpace : OrbifoldSpace (𝓡 3) ThreeSphere :=
  letI := action
  isFiniteQuotient_fold.orbifoldSpace

/-- The inverse of the stereographic projection from each pole. -/
def pole (s : Bool) : Space → ThreeSphere := signedPoint ![1, 1, 1, if s then -1 else 1]

theorem base_pole (s : Bool) (x : Space) : base (pole s x) = (2 / (‖x‖ ^ 2 + 1)) • x :=
  PiLp.ext fun k => by
    fin_cases k <;> simp [base, pole, signedPoint_apply] <;> ring

theorem height_pole (s : Bool) (x : Space) :
    height (pole s x) = (if s then -1 else 1) * ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)) := by
  cases s <;> simp [height, pole, signedPoint_apply]

/-- The quotient map in the stereographic coordinates is the corner map. -/
theorem fold_pole (s : Bool) (x : Space) : fold (pole s x) = pole s (vertexMap x) := by
  have h : 1 + height (pole s x) ^ 2 = 2 * (‖x‖ ^ 4 + 1) / (‖x‖ ^ 2 + 1) ^ 2 := by
    rw [height_pole]
    cases s <;> simp <;> field_simp <;> ring
  refine ext ?_ ?_
  · rw [base_fold, base_pole, base_pole, h, vertexMap_smul (by positivity), norm_vertexMap,
      smul_smul]
    congr 1
    field_simp
  · rw [height_fold, h, height_pole, height_pole, norm_vertexMap]
    field_simp
    ring

theorem isLocalDiffeomorph_pole (s : Bool) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (pole s) := by
  intro x
  have h := injective_mfderiv_signedPoint ![1, 1, 1, if s then -1 else 1] x
  let L : Space →L[ℝ] Space := mfderiv (𝓡 3) (𝓡 3) (pole s) x
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun y => contMDiff_signedPoint _ y)
    ⟨h, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 h⟩

theorem isOpenEmbedding_pole (s : Bool) : IsOpenEmbedding (pole s) :=
  .of_continuous_injective_isOpenMap (continuous_signedPoint _)
    (GaugeAnalysis.WebAtlas.signedPoint_injective _) (isLocalDiffeomorph_pole s).isOpenMap

/-- The two projections differ by an inversion. -/
theorem pole_eq_iff (x y : Space) : pole false x = pole true y ↔ x ≠ 0 ∧ y = (‖x‖ ^ 2)⁻¹ • x := by
  constructor
  · intro h
    have h1 := congrArg height h
    have h2 := congrArg base h
    rw [height_pole, height_pole] at h1
    rw [base_pole, base_pole] at h2
    have h3 : ‖x‖ ^ 2 * ‖y‖ ^ 2 = 1 := by
      simp at h1
      field_simp at h1
      linarith
    have hx : x ≠ 0 := fun h => by simp [h] at h3
    refine ⟨hx, ?_⟩
    have h4 := congrArg (((‖y‖ ^ 2 + 1) / 2) • ·) h2
    have h5 : (‖y‖ ^ 2 + 1) / 2 * (2 / (‖x‖ ^ 2 + 1)) = (‖x‖ ^ 2)⁻¹ := by
      have := norm_pos_iff.2 hx
      field_simp
      linear_combination h3
    have h6 : (‖y‖ ^ 2 + 1) / 2 * (2 / (‖y‖ ^ 2 + 1)) = 1 := by field_simp
    rw [smul_smul, smul_smul, h5, h6, one_smul] at h4
    exact h4.symm
  · rintro ⟨hx, rfl⟩
    have hx' := norm_pos_iff.2 hx
    refine ext ?_ ?_
    · rw [base_pole, base_pole, norm_smul, smul_smul, Real.norm_of_nonneg (by positivity)]
      congr 1
      field_simp
      ring
    · rw [height_pole, height_pole, norm_smul, Real.norm_of_nonneg (by positivity)]
      simp
      field_simp
      ring

theorem exists_pole (p : ThreeSphere) : ∃ s x, pole s x = p := by
  obtain h | h : p.1 3 < 1 ∨ -p.1 3 < 1 := by
    by_contra! h
    linarith [h.1, h.2]
  · exact ⟨false, _, signedPoint_coords ![1, 1, 1, 1] (by simpa [half] using h)⟩
  · exact ⟨true, _, signedPoint_coords ![1, 1, 1, -1] (by simpa [half] using h)⟩

/-- The theta web. -/
def web : Set ThreeSphere := base ⁻¹' tripod

/-- Its vertices. -/
def vertices : Set ThreeSphere := base ⁻¹' {0}

theorem isConeChart (s : Bool) {B : Space ≃ₗᵢ[ℝ] Space} (hB : B '' tripod = tripod) :
    IsConeChart web vertices (pole s ∘ B) where
  isOpenEmbedding := (isOpenEmbedding_pole s).comp B.toHomeomorph.isOpenEmbedding
  isLocalDiffeomorphOn x := (B.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _).comp
    (hg := isLocalDiffeomorph_pole s _)
  preimage_web := Set.ext fun x => by
    have h : B x ∈ B '' tripod ↔ x ∈ tripod := B.injective.mem_set_image
    rwa [hB, ← smul_mem_tripod (c := 2 / (‖B x‖ ^ 2 + 1)) (by positivity), ← base_pole s] at h
  preimage_vertices := Set.ext fun x => by
    have h : 2 / (‖B x‖ ^ 2 + 1) ≠ 0 := by positivity
    rw [mem_preimage, vertices, mem_preimage, Function.comp_apply, base_pole, mem_singleton_iff,
      smul_eq_zero_iff_right h, map_eq_zero_iff B B.injective, mem_singleton_iff]

theorem isConeLift (s : Bool) {B C : Space ≃ₗᵢ[ℝ] Space}
    (h : ∀ x, vertexMap (C x) = B (vertexMap x)) :
    letI := orbifoldSpace
    IsConeLift (pole s ∘ B) (pole s ∘ C) := by
  let _ := orbifoldSpace
  exact ⟨fun x => (C.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x).comp
    (hg := isLocalDiffeomorph_pole s _), fun x => (fold_pole s (C x)).trans (congrArg _ (h x))⟩

/-- The three-sphere is an orbifold of the theta web. -/
theorem isBifold :
    letI := orbifoldSpace
    IsBifold web vertices := by
  let _ := orbifoldSpace
  refine isBifold_of_isConeLift (c := fun s => pole s ∘ LinearIsometryEquiv.refl ℝ Space)
    (f := pole) (fun s => isConeChart s (image_id _))
    (fun s => isConeLift s (C := .refl ℝ Space) fun _ => rfl) exists_pole fun y => ?_
  have h : 0 < (1 + height y ^ 2)⁻¹ := by positivity
  refine Iff.trans ?_ (vertexMap_notMem_tripod_iff.symm.trans ((smul_mem_tripod h).not.symm.trans
    (iff_of_eq (congrArg (· ∉ tripod) (base_fold y).symm))))
  exact forall_congr' fun g => imp_congr_left ⟨fun h =>
    (base_flip g y).symm.trans (congrArg base h), fun h => ext ((base_flip g y).trans h) rfl⟩

/-- The projections from the two poles have opposite orientations. -/
private theorem preservesAt_pole (s : Bool) {B : Space ≃ₗᵢ[ℝ] Space}
    (hB : LinearMap.det (B.toLinearEquiv : Space →ₗ[ℝ] Space) = if s then -1 else 1) (x : Space) :
    (Orientation.euclidean 3).PreservesAt (sphereOrientation 3) (pole s ∘ B) x := by
  have hd : ContMDiff (𝓡 3) (𝓡 3) ∞ (pole s ∘ B) :=
    (contMDiff_signedPoint _).comp B.toContinuousLinearEquiv.contDiff.contMDiff
  rw [preservesAt_euclidean_sphereOrientation_iff 3 ((hd x).mdifferentiableAt (by simp))]
  have h1 := GaugeAnalysis.WebAtlas.det_frame_comp (g := fun y => (pole s y : Four)) (ψ := B) (x := x)
    ((contDiff_signedPoint _).differentiable (by simp) _) (B.differentiable _)
  have h2 : (InstantonWeb.jacobian B x).det = if s then -1 else 1 := by
    rw [← hB, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    congr 1
    ext i j
    have h3 := congrArg (fun L : Space →L[ℝ] Space => L (EuclideanSpace.single j 1) i)
      (B.toContinuousLinearEquiv.fderiv (x := x))
    simpa [InstantonWeb.jacobian, LinearMap.toMatrix_apply] using h3
  have h3 : (GaugeAnalysis.WebAtlas.frame (fun y => (pole s y : Four)) (B x)).det = _ :=
    det_signedPoint _ (B x)
  rw [h2, h3, ← mul_assoc] at h1
  rw [Module.Basis.det_apply, ← Matrix.det_transpose]
  refine lt_of_lt_of_eq ?_ h1.symm
  refine mul_pos ?_ (by positivity)
  cases s <;> simp [Fin.prod_univ_four]

/-- **The theta web** in the three-sphere. -/
theorem isTheta {A : Space ≃ₗᵢ[ℝ] Space} (hA : A '' tripod = tripod)
    (hdet : LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) = -1) :
    IsTheta (sphereOrientation 3) web vertices A
      fun s => pole s ∘ (if s then A.symm else .refl ℝ Space : Space ≃ₗᵢ[ℝ] Space) where
  isConeChart s := isConeChart s (by
    cases s
    · exact image_id _
    · exact (congrArg (A.symm '' ·) hA).symm.trans (A.symm_image_image tripod))
  preservesAt s x _ := preservesAt_pole s (by
    cases s
    · exact LinearMap.det_id
    · have h := A.toLinearEquiv.det_symm_mul_det
      rw [hdet, mul_neg_one, neg_eq_iff_eq_neg] at h
      exact h) x
  eq_iff x y := (pole_eq_iff x (A.symm y)).trans (and_congr_right fun _ => by
    rw [A.symm_apply_eq, map_smul, eq_comm]
    rfl)
  exists_eq z := by
    obtain ⟨s, x, rfl⟩ := exists_pole z
    cases s
    · exact ⟨false, x, rfl⟩
    · exact ⟨true, A x, congrArg (pole true) (A.symm_apply_apply x)⟩

end FurtherProofs.WebHomology.Theta
