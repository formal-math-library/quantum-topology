/-
A positive diffeomorphism of the projective plane which reverses its second homology.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyModels
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologySweepDisc
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear

/-!
# Conjugation of the projective plane

The map `[x : y : z] ↦ [ȳ : x̄ : z̄]` preserves either orientation of the plane.  It covers the
exchange of the two hemispheres of the sphere, so it is minus one on second homology.

## Main definitions

* `HandleCalculus.Wall.planeConjugation`: the map.

## Main results

* `HandleCalculus.Wall.exists_diffeomorph_projectivePlane_neg`: it reverses second classes.
-/

open Set Function Topology Metric Manifold AlgebraicTopology SingularHomology
open Kirby (ProjectivePlane toR4)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Homogeneous coordinates conjugated, the first two exchanged. -/
private def conjCoords (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![conj (v 1), conj (v 0), conj (v 2)]

/-- They are not all zero. -/
private theorem conjCoords_ne_zero {v : Fin 3 → ℂ} (hv : v ≠ 0) : conjCoords v ≠ 0 := fun h => by
  refine hv (funext fun i => ?_)
  have h0 : conj (v 1) = 0 := congrFun h 0
  have h1 : conj (v 0) = 0 := congrFun h 1
  have h2 : conj (v 2) = 0 := congrFun h 2
  simp only [map_eq_zero] at h0 h1 h2
  fin_cases i
  exacts [h1, h0, h2]

/-- **Conjugation of the plane**, `[x : y : z] ↦ [ȳ : x̄ : z̄]`. -/
def planeConjugation (p : ProjectivePlane) : ProjectivePlane :=
  Projectivization.lift (fun v : { v : Fin 3 → ℂ // v ≠ 0 } =>
      ProjectivePlane.mk ⟨conjCoords v.1, conjCoords_ne_zero v.2⟩)
    (fun a b t h => ProjectivePlane.mk_eq_mk_iff.2 ⟨conj t, funext fun i => by
      fin_cases i <;> simp [conjCoords, h]⟩) p

/-- Conjugation in homogeneous coordinates. -/
theorem planeConjugation_mk (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    planeConjugation (ProjectivePlane.mk v) =
      ProjectivePlane.mk ⟨conjCoords v.1, conjCoords_ne_zero v.2⟩ :=
  rfl

/-- Conjugation is an involution. -/
theorem planeConjugation_planeConjugation (p : ProjectivePlane) :
    planeConjugation (planeConjugation p) = p := by
  obtain ⟨v, rfl⟩ := ProjectivePlane.surjective_mk p
  rw [planeConjugation_mk, planeConjugation_mk]
  refine ProjectivePlane.mk_eq_mk_iff.2 ⟨1, funext fun i => ?_⟩
  fin_cases i <;> simp [conjCoords]

/-- The chart to which conjugation carries a chart. -/
private def conjIndex : Fin 3 → Fin 3 := ![1, 0, 2]

/-- Conjugation of a chart of the plane, in real coordinates. -/
private def conjLinear : Fin 3 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)
  | 0 => fun x => !₂[x 0, -x 1, x 2, -x 3]
  | 1 => fun x => !₂[x 0, -x 1, x 2, -x 3]
  | 2 => fun x => !₂[x 2, -x 3, x 0, -x 1]

/-- Conjugation in affine coordinates is linear. -/
private theorem planeConjugation_chartInv (i : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    planeConjugation (ProjectivePlane.chartInv i x) =
      ProjectivePlane.chartInv (conjIndex i) (conjLinear i x) := by
  rw [ProjectivePlane.chartInv, planeConjugation_mk]
  refine ProjectivePlane.mk_eq_mk_iff.2 ⟨1, funext fun k => ?_⟩
  fin_cases i <;> fin_cases k <;>
    simp [conjCoords, conjIndex, conjLinear, ProjectivePlane.vec,
      Kirby.toR4_symm_apply, Fin.insertNth, Fin.succAboveCases, Complex.ext_iff]

/-- The linear maps are smooth. -/
private theorem contDiff_conjLinear (i : Fin 3) : ContDiff ℝ ∞ (conjLinear i) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases i <;> fin_cases k <;> simp [conjLinear] <;> fun_prop

/-- Conjugation is smooth. -/
theorem contMDiff_planeConjugation : ContMDiff (𝓡 4) (𝓡 4) ∞ planeConjugation := fun p => by
  obtain ⟨i, hi⟩ := ProjectivePlane.exists_mem_affine p
  refine (((ProjectivePlane.contMDiff_chartInv (conjIndex i)).comp
    (contDiff_conjLinear i).contMDiff).contMDiffAt.comp p
      (ProjectivePlane.contMDiffAt_chartFun hi)).congr_of_eventuallyEq ?_
  filter_upwards [(ProjectivePlane.isOpen_affine i).mem_nhds hi] with q hq
  conv_lhs => rw [← ProjectivePlane.chartInv_chartFun hq]
  exact planeConjugation_chartInv i _

/-- Conjugation as a diffeomorphism. -/
private def conjDiffeo : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane where
  toFun := planeConjugation
  invFun := planeConjugation
  left_inv := planeConjugation_planeConjugation
  right_inv := planeConjugation_planeConjugation
  contMDiff_toFun := contMDiff_planeConjugation
  contMDiff_invFun := contMDiff_planeConjugation

/-- Conjugation preserves the complex orientation. -/
private theorem preserves_conjDiffeo :
    ProjectivePlane.orientation.Preserves ProjectivePlane.orientation conjDiffeo := by
  have := simplyConnectedSpace_projectivePlane
  let L : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := conjLinear 2
      invFun := conjLinear 2
      map_add' := fun x y => by ext k; fin_cases k <;> simp [conjLinear] <;> ring
      map_smul' := fun c x => by ext k; fin_cases k <;> simp [conjLinear]
      left_inv := fun x => by ext k; fin_cases k <;> simp [conjLinear]
      right_inv := fun x => by ext k; fin_cases k <;> simp [conjLinear] }
  have hL : 0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, L, conjLinear]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hM]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have h1 : (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
      L.toContinuousLinearEquiv 0 :=
    Manifold.Orientation.euclidean_preserves_of_det_pos L.toContinuousLinearEquiv hL 0
  have hd : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) (ProjectivePlane.chartInv 2) x := fun x =>
    (ProjectivePlane.contMDiff_chartInv 2 x).mdifferentiableAt (by simp)
  have hLd : MDifferentiableAt (𝓡 4) (𝓡 4) L.toContinuousLinearEquiv 0 :=
    (L.toContinuousLinearEquiv.contDiff (n := 1)).contMDiff.mdifferentiableAt (by simp)
  refine Manifold.Orientation.preserves_of_connected conjDiffeo.isLocalDiffeomorph
    (x₀ := ProjectivePlane.chartInv 2 0) (Manifold.Orientation.PreservesAt.of_comp_right
      (ProjectivePlane.preservesAt_chartInv 2 0) ?_
      (conjDiffeo.contMDiff.mdifferentiableAt (by simp)) (hd 0))
  refine (Manifold.Orientation.PreservesAt.comp (f := L.toContinuousLinearEquiv)
    (ProjectivePlane.preservesAt_chartInv 2 _) h1 (hd _) hLd).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun x => (planeConjugation_chartInv 2 x).symm

/-- The reflection of the sphere in the plane of its equator. -/
private def flip₂ : C(S2, S2) :=
  ⟨fun p => ⟨!₂[(p : EuclideanSpace ℝ (Fin 3)) 0, (p : EuclideanSpace ℝ (Fin 3)) 1,
      -(p : EuclideanSpace ℝ (Fin 3)) 2], by
    have h := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, h,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp⟩, by fun_prop⟩

/-- The reflection is minus one on second homology. -/
private theorem push₂_flip₂ (γ : H₂ S2) : push₂ flip₂ γ = -γ := by
  let a : C(R2, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun v => !₂[v 0, v 1, Real.sqrt (1 - ‖v‖ ^ 2)], by fun_prop⟩
  let b : C(R2, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun v => !₂[v 0, v 1, -Real.sqrt (1 - ‖v‖ ^ 2)], by fun_prop⟩
  have hz : ∀ p : S2, Real.sqrt (1 - ‖capProj p‖ ^ 2) = |(p : EuclideanSpace ℝ (Fin 3)) 2| :=
    fun p => by
    have h := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h
    have hc : ‖capProj p‖ ^ 2 = (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, capProj]
    rw [hc, ← Real.sqrt_sq_eq_abs]
    simp at h
    congr 1
    linarith
  have hab : ∀ v, ‖v‖ = 1 → a v = b v := fun v hv => by simp [a, b, hv]
  let ι : C(S2, EuclideanSpace ℝ (Fin 3)) := ⟨Subtype.val, continuous_subtype_val⟩
  have e1 : glueCaps a b hab = ι := by
    ext1 p
    rcases le_total 0 ((p : EuclideanSpace ℝ (Fin 3)) 2) with hp | hp
    · rw [glueCaps_of_nonneg _ hp]
      ext k
      fin_cases k
      · simp [a, ι, capProj]
      · simp [a, ι, capProj]
      · simp [a, ι, hz, abs_of_nonneg hp]
    · rw [glueCaps_of_nonpos _ hp]
      ext k
      fin_cases k
      · simp [b, ι, capProj]
      · simp [b, ι, capProj]
      · simp [b, ι, hz, abs_of_nonpos hp]
  -- read in three-space less the origin
  let P : Set (EuclideanSpace ℝ (Fin 3)) := {0}ᶜ
  let a' : C(R2, P) := ⟨fun v => ⟨a v, fun h => by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
    simp [a] at h0 h1 h2
    have hv : v = 0 := by ext k; fin_cases k <;> simp [h0, h1]
    simp [hv] at h2⟩, a.continuous.subtype_mk _⟩
  let b' : C(R2, P) := ⟨fun v => ⟨b v, fun h => by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
    simp [b] at h0 h1 h2
    have hv : v = 0 := by ext k; fin_cases k <;> simp [h0, h1]
    simp [hv] at h2⟩, b.continuous.subtype_mk _⟩
  have hab' : ∀ v, ‖v‖ = 1 → a' v = b' v := fun v hv => Subtype.ext (hab v hv)
  obtain ⟨g, hg⟩ := exists_homotopyEquiv_punctured (EuclideanSpace ℝ (Fin 3))
  have e2 : glueCaps a' b' hab' = g.toFun := ContinuousMap.ext fun p => Subtype.ext <| by
    rw [hg]
    refine Eq.trans ?_ (congrArg (fun f : C(S2, EuclideanSpace ℝ (Fin 3)) => f p) e1)
    rcases le_total 0 ((p : EuclideanSpace ℝ (Fin 3)) 2) with hp | hp
    · rw [glueCaps_of_nonneg _ hp, glueCaps_of_nonneg _ hp]
      rfl
    · rw [glueCaps_of_nonpos _ hp, glueCaps_of_nonpos _ hp]
      rfl
  have e3 : glueCaps b' a' (fun v hv => (hab' v hv).symm) = g.toFun.comp flip₂ := by
    rw [← e2]
    ext1 p
    rw [ContinuousMap.comp_apply]
    rcases le_total 0 ((p : EuclideanSpace ℝ (Fin 3)) 2) with hp | hp
    · rw [glueCaps_of_nonneg _ hp, glueCaps_of_nonpos _ (by simp [flip₂, hp])]
      rfl
    · rw [glueCaps_of_nonpos _ hp, glueCaps_of_nonneg _ (by simp [flip₂, hp])]
      rfl
  have h := push₂_glueCaps_add hab' (fun v hv => (hab' v hv).symm) γ
  rw [push₂_glueCaps_self, e2, e3, ← push₂_comp, ← map_add] at h
  exact eq_neg_of_add_eq_zero_right ((singularHomologyLinearEquivOfHomotopyEquiv
    (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 g).injective (h.trans (map_zero _).symm))

/-- Conjugation covers the reflection. -/
private theorem sphereProj_planeConjugation (p : ↥({ProjectivePlane.origin}ᶜ : Set ProjectivePlane))
    (h : planeConjugation p.1 ≠ ProjectivePlane.origin) :
    ProjectivePlane.sphereProj ⟨planeConjugation p.1, h⟩ =
      flip₂ (ProjectivePlane.sphereProj p) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨v, rfl⟩ := ProjectivePlane.surjective_mk p
  refine Subtype.ext ?_
  show ProjectivePlane.projVec (planeConjugation (ProjectivePlane.mk v)) =
    !₂[(ProjectivePlane.projVec (ProjectivePlane.mk v)) 0,
      (ProjectivePlane.projVec (ProjectivePlane.mk v)) 1,
      -(ProjectivePlane.projVec (ProjectivePlane.mk v)) 2]
  rw [planeConjugation_mk, ProjectivePlane.projVec_mk, ProjectivePlane.projVec_mk]
  ext k
  fin_cases k <;> simp [conjCoords] <;> ring

/-- **A summand diffeomorphic to the plane has a positive diffeomorphism which is minus one on
second homology.** -/
theorem exists_diffeomorph_projectivePlane_neg {S : ClosedFour}
    {o : Manifold.Orientation (𝓡 4) ProjectivePlane}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane) (hψ : S.orientation.Preserves o ψ) :
    ∃ φ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ S.carrier, S.orientation.Preserves S.orientation φ ∧
      ∀ x, push₂ (⟨φ, φ.continuous⟩ : C(S.carrier, S.carrier)) x = -x := by
  have := simplyConnectedSpace_projectivePlane
  have hc : o.Preserves o conjDiffeo := by
    rcases Manifold.Orientation.eq_or_eq_neg o ProjectivePlane.orientation with rfl | rfl
    · exact preserves_conjDiffeo
    · exact Manifold.Orientation.preserves_neg_neg_iff.2 preserves_conjDiffeo
  refine ⟨(ψ.trans conjDiffeo).trans ψ.symm,
    (hψ.diffeomorph_trans hc).diffeomorph_trans hψ.diffeomorph_symm, fun x => ?_⟩
  let U : Set ProjectivePlane := {ProjectivePlane.origin}ᶜ
  have horig : planeConjugation ProjectivePlane.origin = ProjectivePlane.origin := by
    rw [ProjectivePlane.origin, planeConjugation_chartInv]
    congr 1
    ext k
    fin_cases k <;> simp [conjLinear]
  have hU : ∀ p ∈ U, planeConjugation p ∈ U := fun p hp h => hp <| by
    show p = ProjectivePlane.origin
    rw [← planeConjugation_planeConjugation p, show planeConjugation p = _ from h, horig]
  let c : C(U, U) := ⟨fun p => ⟨planeConjugation p.1, hU p.1 p.2⟩,
    (contMDiff_planeConjugation.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let e : C(S.carrier, ProjectivePlane) := ⟨ψ, ψ.continuous⟩
  let e' : C(ProjectivePlane, S.carrier) := ⟨ψ.symm, ψ.symm.continuous⟩
  obtain ⟨u, hu⟩ : ∃ u : H₂ U, push₂ (inclOf U) u = push₂ e x :=
    (bijective_push₂_compl (ProjectivePlane.isOpenEmbedding_chartInv 2)).2 (push₂ e x)
  have hi : push₂ c u = -u := by
    let g : ContinuousMap.HomotopyEquiv U S2 :=
      ⟨ProjectivePlane.sphereProj, ProjectivePlane.infinityLine,
        ProjectivePlane.homotopic_infinityLine_sphereProj,
        by rw [ProjectivePlane.sphereProj_infinityLine]⟩
    refine (singularHomologyLinearEquivOfHomotopyEquiv
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 g).injective ?_
    rw [map_neg]
    show push₂ g.toFun (push₂ c u) = -push₂ g.toFun u
    rw [push₂_comp, ← push₂_flip₂, push₂_comp]
    exact LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun p =>
      sphereProj_planeConjugation p _)) u
  show push₂ (e'.comp ((⟨planeConjugation, contMDiff_planeConjugation.continuous⟩ :
    C(ProjectivePlane, ProjectivePlane)).comp e)) x = -x
  rw [← push₂_comp, ← push₂_comp, ← hu]
  have hcomm : push₂ (⟨planeConjugation, contMDiff_planeConjugation.continuous⟩ :
      C(ProjectivePlane, ProjectivePlane)) (push₂ (inclOf U) u) = push₂ (inclOf U) (push₂ c u) := by
    rw [push₂_comp, push₂_comp]
    rfl
  rw [hcomm, hi, map_neg, map_neg, hu, push₂_comp]
  exact congrArg Neg.neg ((LinearMap.congr_fun (congrArg push₂
    (ContinuousMap.ext fun p => ψ.symm_apply_apply p)) x).trans (push₂_id x))

end HandleCalculus.Wall
