/-
An exchange in other orthogonal coordinates.
-/
import Canon.Lemmas.Bordism.GluckCriterion.TwoTubes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# Exchanges in other orthogonal coordinates

A sphere tube read through a symmetry of the sphere and one of the plane which together keep the
orientation is a sphere tube, and it is exchanged with the circle tube read through the
corresponding symmetries of space and of the circle.

## Main results

* `HandleCalculus.Wall.exists_reparam`: the exchange after the sign change of a sphere.
-/

open Set Function Filter Topology Metric Module
open Manifold.CircleSurgery (circleVector)
open Manifold (sphereEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

variable {Z M : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier}

/-- The radial retraction commutes with the linear isometries. -/
theorem sphereRetraction_map (A : R3 ≃ₗᵢ[ℝ] R3) {a : R3} (ha : a ≠ 0) :
    Schoenflies.sphereRetraction 2 (A a) = sphereEquiv A (Schoenflies.sphereRetraction 2 a) :=
  Subtype.ext <| by
    rw [Manifold.coe_sphereEquiv, Schoenflies.coe_sphereRetraction ha,
      Schoenflies.coe_sphereRetraction (show A a ≠ 0 by simpa using ha), map_smul, A.norm_map]

/-- The symmetries of sphere and plane as a diffeomorphism of the model tube. -/
def tubeSymmetry (A : R3 ≃ₗᵢ[ℝ] R3) (R : R2 ≃ₗᵢ[ℝ] R2) : SphereModel → SphereModel :=
  Prod.map (sphereEquiv A) R

/-- The symmetries are local diffeomorphisms. -/
theorem isLocalDiffeomorph_tubeSymmetry (A : R3 ≃ₗᵢ[ℝ] R3) (R : R2 ≃ₗᵢ[ℝ] R2) :
    IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ (tubeSymmetry A R) := fun q => by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let D : sphere (0 : R3) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ sphere (0 : R3) 1 :=
    { toEquiv := sphereEquiv A
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) A).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 2) A.symm).of_le le_top }
  have hA : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (sphereEquiv A) q.1 := D.isLocalDiffeomorph q.1
  exact hA.prodMap (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph q.2)

/-- A sphere tube read through symmetries whose determinants have one sign. -/
theorem IsSphereTube.symmetry (hF : IsSphereTube M F) (A : R3 ≃ₗᵢ[ℝ] R3) (R : R2 ≃ₗᵢ[ℝ] R2)
    (hdet : (0 < LinearMap.det (A.toLinearEquiv : R3 →ₗ[ℝ] R3) ∧
        0 < LinearMap.det (R.toLinearEquiv : R2 →ₗ[ℝ] R2)) ∨
      (LinearMap.det (A.toLinearEquiv : R3 →ₗ[ℝ] R3) < 0 ∧
        LinearMap.det (R.toLinearEquiv : R2 →ₗ[ℝ] R2) < 0)) :
    IsSphereTube M (F ∘ tubeSymmetry A R) where
  isLocalDiffeomorph q := IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_tubeSymmetry A R q)
    (hF.isLocalDiffeomorph _)
  injective := hF.injective.comp ((sphereEquiv A).injective.prodMap R.injective)
  preserves q := by
    have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hA : MDifferentiableAt (𝓡 2) (𝓡 2) (sphereEquiv A) q.1 :=
      ((Manifold.contMDiff_sphereEquiv (n := 2) A) q.1).mdifferentiableAt (by simp)
    have hR : MDifferentiableAt (𝓡 2) (𝓡 2) R q.2 :=
      (R.toContinuousLinearEquiv.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    refine Manifold.Orientation.PreservesAt.comp (hF.preserves _) ?_
      ((hF.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_tubeSymmetry A R q).mdifferentiableAt (by simp))
    rcases hdet with ⟨ha, hr⟩ | ⟨ha, hr⟩
    · exact Manifold.Orientation.PreservesAt.prodMap ((Manifold.preserves_sphereEquiv_iff 2 A).2 ha
        q.1) (Manifold.Orientation.euclidean_preserves_of_det_pos R.toContinuousLinearEquiv hr q.2)
        hA hR
    · have h1 := Manifold.Orientation.PreservesAt.prodMap
        ((Manifold.reverses_sphereEquiv_iff 2 A).2 ha q.1)
        ((Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff
          R.toContinuousLinearEquiv).2 hr q.2) hA hR
      rwa [Manifold.Orientation.neg_prod_neg] at h1

/-- **An exchange in other orthogonal coordinates.** -/
theorem IsExchange.symmetry (e : IsExchange Z M T F h) (A : R3 ≃ₗᵢ[ℝ] R3) (R : R2 ≃ₗᵢ[ℝ] R2)
    (ρ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (hρ : ∀ θ, circleVector (ρ θ) = R (circleVector θ))
    (hF : IsSphereTube M (F ∘ tubeSymmetry A R)) :
    IsExchange Z M (fun p => T (A p.1, ρ p.2)) (F ∘ tubeSymmetry A R) h := by
  set B : SphereModel → M.carrier := F ∘ tubeSymmetry A R
  set T' : CircleModel → Z.carrier := fun p => T (A p.1, ρ p.2)
  have hloc : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T' := fun p =>
    IsLocalDiffeomorphAt.comp (g := T) (f := Prod.map A ρ) _ _
      ((A.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph p.1).prodMap
        (ρ.isLocalDiffeomorph p.2)) (e.circleTube.isLocalDiffeomorph _)
  have hcore : circleCore T' = circleCore T := by
    ext z
    constructor
    · rintro ⟨p, hp : p.1 = 0, rfl⟩
      exact ⟨_, show A p.1 = 0 by simp [hp], rfl⟩
    · rintro ⟨p, hp : p.1 = 0, rfl⟩
      exact ⟨((0 : R3), ρ.symm p.2), rfl, congrArg T (Prod.ext (by simp [hp]) (by simp))⟩
  have hscore : sphereCore B = sphereCore F := by
    ext z
    constructor
    · rintro ⟨q, hq : q.2 = 0, rfl⟩
      exact ⟨_, show R q.2 = 0 by simp [hq], rfl⟩
    · rintro ⟨q, hq : q.2 = 0, rfl⟩
      exact ⟨((sphereEquiv A).symm q.1, 0), rfl,
        congrArg F (Prod.ext ((sphereEquiv A).apply_symm_apply _) (by simp [tubeSymmetry, hq]))⟩
  have htube : ∀ a : R3, a ≠ 0 → ∀ θ : Circle,
      h (T' (a, θ)) = B (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ) := fun a ha θ => by
    show h (T (A a, ρ θ)) = F (_, R (‖a‖ • circleVector θ))
    rw [e.map_tube (A a) (by simpa using ha), A.norm_map, map_smul, hρ, sphereRetraction_map A ha]
  -- the model map keeps the orientation, so the new circle tube is positive
  set S : CircleModel → SphereModel :=
    fun p => (Schoenflies.sphereRetraction 2 p.1, ‖p.1‖ • circleVector p.2)
  have hpres : ∀ p : CircleModel, p.1 ≠ 0 →
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt
        Z.orientation T' p := fun p hp => by
    have hS : MDifferentiableAt ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) S p := by
      refine ((Manifold.contMDiffAt_sphereRetraction hp).comp p contMDiffAt_fst).mdifferentiableAt
        (by simp) |>.prodMk (((contDiffAt_norm ℝ hp).contMDiffAt.comp p contMDiffAt_fst).smul
          ((Manifold.CircleSurgery.contMDiff_circleVector).comp contMDiff_snd).contMDiffAt
            |>.mdifferentiableAt (n := ∞) (by simp))
    have hn : ∀ {U : CircleModel → Z.carrier}, IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ U →
        ∀ {G : SphereModel → M.carrier}, (∀ a : R3, a ≠ 0 → ∀ θ : Circle,
          h (U (a, θ)) = G (S (a, θ))) → h ∘ U =ᶠ[𝓝 p] G ∘ S := fun {U} _ {G} hG => by
      filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp] with q hq
      exact hG q.1 hq q.2
    have hz : T p ∉ circleCore T := fun hc => hp (e.circleTube.mem_core_iff.1 hc)
    have hSo : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt
        ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) S p := by
      refine Manifold.Orientation.PreservesAt.of_comp_left (g := F) (e.sphereTube.preserves _) ?_
        ((e.sphereTube.isLocalDiffeomorph _).mdifferentiableAt (by simp)) hS
      exact (Manifold.Orientation.PreservesAt.comp (e.preservesAt _ hz) (e.circleTube.preserves p)
        ((e.isLocalDiffeomorphAt _ hz).mdifferentiableAt (by simp))
        ((e.circleTube.isLocalDiffeomorph p).mdifferentiableAt (by simp))).congr_of_eventuallyEq
          (hn e.circleTube.isLocalDiffeomorph fun a ha θ => e.map_tube a ha θ)
    have hz' : T' p ∉ circleCore T := fun hc => by
      have : A p.1 = 0 := e.circleTube.mem_core_iff.1 hc
      exact hp (by simpa using this)
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := h) (e.preservesAt _ hz') ?_
      ((e.isLocalDiffeomorphAt _ hz').mdifferentiableAt (by simp))
      ((hloc p).mdifferentiableAt (by simp))
    exact (Manifold.Orientation.PreservesAt.comp (hF.preserves (S p)) hSo
      ((hF.isLocalDiffeomorph _).mdifferentiableAt (by simp)) hS).congr_of_eventuallyEq
        (hn hloc htube).symm
  refine ⟨⟨hloc, fun p q hpq => ?_, fun p => ?_⟩, hF, fun z hz => e.isLocalDiffeomorphAt z
    (hcore ▸ hz), fun z hz => e.preservesAt z (hcore ▸ hz), hcore ▸ e.injOn,
    by rw [hcore, hscore, e.image_eq], htube⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (e.circleTube.injective hpq)
    exact Prod.ext (A.injective h1) (ρ.injective h2)
  · by_cases hp : p.1 = 0
    · refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
        (hloc p) (closure_mono (fun q hq => hpres q hq) ?_)
      obtain ⟨a, θ⟩ := p
      have := Module.punctured_nhds_neBot ℝ R3 0
      have h1 : a ∈ closure ({0}ᶜ : Set R3) := dense_compl_singleton 0 a
      exact closure_mono (fun q hq => hq.1) ((closure_prod_eq.ge
        (⟨h1, subset_closure (mem_univ θ)⟩ : (a, θ) ∈ closure ({0}ᶜ : Set R3) ×ˢ
          closure (univ : Set Circle))))
    · exact hpres p hp

/-- The sign of the circle. -/
def circleNeg : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun θ := Circle.exp Real.pi * θ
  invFun θ := (Circle.exp Real.pi)⁻¹ * θ
  left_inv θ := inv_mul_cancel_left _ θ
  right_inv θ := mul_inv_cancel_left _ θ
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

/-- The conjugation of the circle followed by its sign. -/
def circleReflect : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun θ := Circle.exp Real.pi * θ⁻¹
  invFun θ := Circle.exp Real.pi * θ⁻¹
  left_inv θ := by simp
  right_inv θ := by simp
  contMDiff_toFun := contMDiff_const.mul contMDiff_id.inv
  contMDiff_invFun := contMDiff_const.mul contMDiff_id.inv

/-- Half a turn changes the sign of the vector. -/
theorem circleVector_pi_mul (θ : Circle) :
    circleVector (Circle.exp Real.pi * θ) = -circleVector θ := by
  simp [circleVector, Circle.coe_exp, Complex.exp_pi_mul_I, map_neg]

/-- **The sign change of the sphere.**  For a sign `σ` the sphere tube read through `p ↦ σ • p`
has an exchange in coordinates of the plane which change the sign of the first one. -/
theorem exists_reparam (e : IsExchange Z M T F h) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (T' : CircleModel → Z.carrier) (A : R3 ≃ₗᵢ[ℝ] R3) (R : R2 ≃ₗᵢ[ℝ] R2),
      IsExchange Z M T' (F ∘ tubeSymmetry A R) h ∧ (∀ v, A v = σ • v) ∧
        ∀ t : ℝ, R (EuclideanSpace.single 0 t) = EuclideanSpace.single 0 (-t) := by
  have hneg2 : LinearMap.det ((LinearIsometryEquiv.neg ℝ (E := R2)).toLinearEquiv :
      R2 →ₗ[ℝ] R2) = 1 := by
    rw [show ((LinearIsometryEquiv.neg ℝ (E := R2)).toLinearEquiv : R2 →ₗ[ℝ] R2) =
      (-1 : ℝ) • LinearMap.id by ext v; simp, LinearMap.det_smul, LinearMap.det_id, mul_one,
      finrank_euclideanSpace_fin]
    norm_num
  rcases hσ with rfl | rfl
  · refine ⟨_, LinearIsometryEquiv.refl ℝ R3, LinearIsometryEquiv.neg ℝ, e.symmetry _ _ circleNeg
      (fun θ => ?_) (e.sphereTube.symmetry _ _ (Or.inl ⟨by simp, hneg2 ▸ one_pos⟩)),
      fun v => (one_smul ℝ v).symm, fun t => ?_⟩
    · exact circleVector_pi_mul θ
    · ext i
      fin_cases i <;> simp
  · set R : R2 ≃ₗᵢ[ℝ] R2 :=
      Manifold.CircleSurgery.planeConj.trans (LinearIsometryEquiv.neg ℝ (E := R2))
    have hR : ∀ w, R w = -!₂[w 0, -w 1] := fun w => by
      simp [R, Manifold.CircleSurgery.planeConj_apply]
    have hRd : LinearMap.det (R.toLinearEquiv : R2 →ₗ[ℝ] R2) < 0 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
        show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (R.toLinearEquiv : R2 →ₗ[ℝ] R2) =
            !![-1, 0; 0, 1] by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, hR],
        Matrix.det_fin_two_of]
      norm_num
    refine ⟨_, LinearIsometryEquiv.neg ℝ, R, e.symmetry _ _ circleReflect (fun θ => ?_)
      (e.sphereTube.symmetry _ _ (Or.inr ⟨?_, hRd⟩)), fun v => by simp, fun t => ?_⟩
    · show circleVector (Circle.exp Real.pi * θ⁻¹) = -Manifold.CircleSurgery.planeConj _
      rw [circleVector_pi_mul, ← Manifold.CircleSurgery.planeConj_circleVector θ⁻¹, inv_inv]
    · rw [show ((LinearIsometryEquiv.neg ℝ (E := R3)).toLinearEquiv : R3 →ₗ[ℝ] R3) =
        (-1 : ℝ) • LinearMap.id by ext v; simp, LinearMap.det_smul, LinearMap.det_id, mul_one,
        finrank_euclideanSpace_fin]
      norm_num
    · rw [hR]
      ext i
      fin_cases i <;> simp

end HandleCalculus.Wall

end
