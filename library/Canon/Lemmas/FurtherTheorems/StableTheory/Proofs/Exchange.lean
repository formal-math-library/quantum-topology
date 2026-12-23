/-
Exchanges of tubes read backwards, and those about circles.
-/
import Canon.Lemmas.Bordism.PuncturedSphereDisc
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Steps

/-!
# Exchanges of tubes

The exchange of a tube about a `p`-sphere for one about a `q`-sphere is the exchange of the second
one for the first one, read backwards.  That of a tube about a circle for one about a sphere is the
surgery on the circle, with tubes which preserve the orientations.

## Main results

* `FurtherTheorems.StableTheory.IsTubeStep.symm`: a step read backwards.
* `FurtherTheorems.StableTheory.IsTubeStep.isCircleStep`: a step at a circle is a surgery on it.
-/

open Set Function Metric Filter Topology
open HandleCalculus.Wall (ClosedFour CircleModel SphereModel IsExchange circleCore sphereCore)
open Manifold.CircleSurgery (circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

variable {p q : ℕ} {Z M : ClosedFour} {T : TubeModel p q → Z.carrier}
  {F : TubeModel q p → M.carrier} {h : Z.carrier → M.carrier}

/-- The core of a tube is closed. -/
theorem isClosed_core (hT : Continuous T) : IsClosed (core T) := by
  rw [core, show {x : TubeModel p q | x.2 = 0} = univ ×ˢ {0} by ext; simp]
  exact ((isCompact_univ.prod isCompact_singleton).image hT).isClosed

/-- A point of a tube is on the core if its normal coordinate vanishes. -/
theorem mem_core_iff (hT : Injective T) {x : TubeModel p q} : T x ∈ core T ↔ x.2 = 0 :=
  hT.mem_set_image

namespace IsTubeExchange

/-- An exchange of tubes, read backwards. -/
theorem exists_symm (e : IsTubeExchange p q Z M T F h) : ∃ g : M.carrier → Z.carrier,
    IsTubeExchange q p M Z F T g ∧ ∀ y ∉ core F, g y ∉ core T ∧ h (g y) = y := by
  have hT := isClosed_core e.isLocalDiffeomorph_source.contMDiff.continuous
  have hex : ∀ y, ∃ z, y ∉ core F → z ∉ core T ∧ h z = y := fun y => by
    by_cases hy : y ∈ core F
    · exact ⟨T (⟨EuclideanSpace.single 0 1, by simp⟩, 0), fun h1 => absurd hy h1⟩
    · obtain ⟨z, hz⟩ := e.image_eq.superset hy
      exact ⟨z, fun _ => hz⟩
  choose g hg using hex
  have hgh : ∀ z ∉ core T, g (h z) = z := fun z hz => by
    have h1 := hg (h z) (e.image_eq.subset ⟨z, hz, rfl⟩)
    exact e.injOn h1.1 hz h1.2
  have hloc : ∀ y ∉ core F, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g y := fun y hy => by
    obtain ⟨h1, h2⟩ := hg y hy
    have hd := e.isLocalDiffeomorphAt _ h1
    have h3 : ∀ᶠ w in 𝓝 (h (g y)), hd.localInverse w ∈ (core T)ᶜ := by
      refine hd.localInverse_contMDiffAt.continuousAt.eventually_mem ?_
      rw [hd.localInverse_left_inv hd.localInverse_mem_target]
      exact hT.isOpen_compl.mem_nhds h1
    have h4 : ∀ᶠ w in 𝓝 (h (g y)), h (hd.localInverse w) = w := hd.localInverse_eventuallyEq_right
    have h5 : hd.localInverse =ᶠ[𝓝 (h (g y))] g := by
      filter_upwards [h3, h4] with w h5 h6
      rw [← hgh _ h5, h6]
    have h6 := Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      hd.localInverse_isLocalDiffeomorphAt h5
    rwa [h2] at h6
  refine ⟨g, ⟨e.isLocalDiffeomorph_target, e.injective_target, e.isLocalDiffeomorph_source,
    e.injective_source, hloc, fun y hy => ?_, fun y hy y' hy' h1 => ?_, ?_, fun v u r hr => ?_⟩, hg⟩
  · obtain ⟨h1, h2⟩ := hg y hy
    refine Manifold.Orientation.PreservesAt.of_comp_left (e.preservesAt _ h1)
      ((Manifold.Orientation.preservesAt_id _ y).congr_of_eventuallyEq ?_)
      ((e.isLocalDiffeomorphAt _ h1).contMDiffAt.mdifferentiableAt (by simp))
      ((hloc y hy).contMDiffAt.mdifferentiableAt (by simp))
    have h3 := isClosed_core e.isLocalDiffeomorph_target.contMDiff.continuous
    filter_upwards [h3.isOpen_compl.mem_nhds hy] with w hw using ((hg w hw).2).symm
  · rw [← (hg y hy).2, ← (hg y' hy').2, h1]
  · refine subset_antisymm ?_ fun z hz => ⟨h z, e.image_eq.subset ⟨z, hz, rfl⟩, hgh z hz⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hg y hy).1
  · rw [← e.map_tube u v r hr]
    refine hgh _ fun h1 => ?_
    exact smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere v)
      ((mem_core_iff e.injective_source).1 h1)

end IsTubeExchange

variable {K : Type*} [TopologicalSpace K] {A B : FourOver K}

/-- Equivalent manifolds over a space, the other way round. -/
theorem FourOver.Equiv.symm (h : A.Equiv B) : B.Equiv A := by
  obtain ⟨φ, hφ, H, hH, h0, h1⟩ := h
  refine ⟨φ.symm, hφ.diffeomorph_symm, fun x => H (unitInterval.symm x.1, φ.symm x.2), ?_,
    fun y _ => ?_, fun y _ => ?_⟩
  · exact hH.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (φ.symm.continuous.comp continuous_snd)).continuousOn fun _ _ => notMem_empty _
  · show H (unitInterval.symm 0, φ.symm y) = B.map y
    rw [unitInterval.symm_zero, h1 _ (notMem_empty _), φ.apply_symm_apply]
  · show H (unitInterval.symm 1, φ.symm y) = A.map (φ.symm y)
    rw [unitInterval.symm_one, h0 _ (notMem_empty _)]

/-- **A step read backwards.** -/
theorem IsTubeStep.symm (hs : IsTubeStep p q A B) : IsTubeStep q p B A := by
  obtain ⟨T, F, h, e, H, hH, h0, h1⟩ := hs
  obtain ⟨g, e', hg⟩ := e.exists_symm
  refine ⟨F, T, g, e', fun x => H (unitInterval.symm x.1, g x.2), ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · refine hH.comp (ContinuousOn.prodMk (by fun_prop) fun x hx => ?_) fun x hx => (hg _ hx).1
    exact ((e'.isLocalDiffeomorphAt _ hx).contMDiffAt.continuousAt.comp
      continuous_snd.continuousAt).continuousWithinAt
  · show H (unitInterval.symm 0, g y) = B.map y
    rw [unitInterval.symm_zero, h1 _ (hg y hy).1, (hg y hy).2]
  · show H (unitInterval.symm 1, g y) = A.map (g y)
    rw [unitInterval.symm_one, h0 _ (hg y hy).1]

/-- The unit circle of the plane. -/
def unitPoint : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun θ := ⟨circleVector θ,
    mem_sphere_zero_iff_norm.2 (Manifold.CircleSurgery.norm_circleVector θ)⟩
  invFun v := PlanarDomain.dir (Complex.orthonormalBasisOneI.repr.symm v)
  left_inv θ := by
    show PlanarDomain.dir (Complex.orthonormalBasisOneI.repr.symm (circleVector θ)) = θ
    rw [circleVector, LinearIsometryEquiv.symm_apply_apply]
    simpa using PlanarDomain.dir_mul_coe one_pos θ
  right_inv v := by
    have hv : Complex.orthonormalBasisOneI.repr.symm v ≠ 0 := fun h =>
      ne_zero_of_mem_unit_sphere v (Complex.orthonormalBasisOneI.repr.symm.injective
        (h.trans (map_zero _).symm))
    refine Subtype.ext ?_
    show Complex.orthonormalBasisOneI.repr (PlanarDomain.dir _ : ℂ) = v
    rw [PlanarDomain.coe_dir hv, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere,
      Complex.ofReal_one, div_one, LinearIsometryEquiv.apply_symm_apply]
  contMDiff_toFun := by
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
    exact Manifold.CircleSurgery.contMDiff_circleVector.codRestrict_sphere _
  contMDiff_invFun := fun v => by
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
    have hv : Complex.orthonormalBasisOneI.repr.symm v ≠ 0 := fun h =>
      ne_zero_of_mem_unit_sphere v (Complex.orthonormalBasisOneI.repr.symm.injective
        (h.trans (map_zero _).symm))
    have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        Complex.orthonormalBasisOneI.repr.symm (v : EuclideanSpace ℝ (Fin 2))) v :=
      (Complex.orthonormalBasisOneI.repr.symm.contDiff.contMDiff.comp contMDiff_coe_sphere) v
    exact ContMDiffAt.comp (g := PlanarDomain.dir) v (PlanarDomain.contMDiffAt_dir hv) h1

/-- In an exchange about a positive tube of a circle the tube of the sphere is positive. -/
theorem isExchange_of_isCircleTube {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
    (hT : HandleCalculus.Wall.IsCircleTube Z T)
    (hF : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F) (hFi : Injective F)
    (hd : ∀ z ∉ circleCore T, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h z)
    (ho : ∀ z ∉ circleCore T, Z.orientation.PreservesAt M.orientation h z)
    (hi : InjOn h (circleCore T)ᶜ) (him : h '' (circleCore T)ᶜ = (sphereCore F)ᶜ)
    (hm : ∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle,
      h (T (a, θ)) = F (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ)) :
    IsExchange Z M T F h := by
  refine ⟨hT, ⟨hF, hFi, ?_⟩, hd, ho, hi, him, hm⟩
  let x : CircleModel := (EuclideanSpace.single 0 1, 1)
  have hx : x.1 ≠ 0 := by simp [x]
  have hxT : T x ∉ circleCore T := fun h1 => hx (hT.mem_core_iff.1 h1)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Manifold.connectedSpace_sphere 2
  have h1 : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt
      M.orientation (F ∘ BordismB.SphereDiscModel.exchange) x := by
    refine ((ho _ hxT).comp (hT.preserves x)
      ((hd _ hxT).contMDiffAt.mdifferentiableAt (by simp))
      ((hT.isLocalDiffeomorph x).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hx] with y hy
    exact hm y.1 hy y.2
  exact Manifold.Orientation.preserves_of_connected hF
    (Manifold.Orientation.PreservesAt.of_comp_right (Manifold.preservesAt_meridianSwap hx) h1
      ((hF _).contMDiffAt.mdifferentiableAt (by simp))
      ((BordismB.SphereDiscModel.contMDiffAt_exchange hx).mdifferentiableAt (by simp)))

/-- The tube about a circle, turned by an isometry of the normal space. -/
def circleTube (T : TubeModel 1 2 → Z.carrier)
    (σ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (x : CircleModel) : Z.carrier :=
  T (unitPoint x.2, σ x.1)

/-- The core of the turned tube. -/
theorem circleCore_circleTube (T : TubeModel 1 2 → Z.carrier)
    (σ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    circleCore (circleTube T σ) = core T := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (congrArg σ hx).trans (map_zero σ), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(0, unitPoint.symm x.1), rfl, congrArg T (Prod.ext ?_ ?_)⟩
    · exact unitPoint.apply_symm_apply _
    · exact (map_zero σ).trans hx.symm

/-- The turned tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circleTube {T : TubeModel 1 2 → Z.carrier}
    (hT : IsLocalDiffeomorph ((𝓡 1).prod (𝓡 (2 + 1))) (𝓡∂ 4) ∞ T)
    (σ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (circleTube T σ) := fun x => by
  have h1 : IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞
      (Prod.map σ unitPoint) x :=
    (σ.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x.1).prodMap
      (unitPoint.isLocalDiffeomorph x.2)
  exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ h1
    ((Diffeomorph.prodComm _ _ _ _ _).isLocalDiffeomorph _)) (hT _)

/-- One of the turned tubes preserves the orientation. -/
theorem exists_preserves_circleTube {T : TubeModel 1 2 → Z.carrier}
    (hT : IsLocalDiffeomorph ((𝓡 1).prod (𝓡 (2 + 1))) (𝓡∂ 4) ∞ T) :
    ∃ σ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
        Z.orientation (circleTube T σ) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have h1 := isLocalDiffeomorph_circleTube hT (LinearIsometryEquiv.refl ℝ _)
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) Z.orientation
    (n := ∞) (by simp) isPreconnected_univ fun x _ => h1 x with h2 | h2
  · exact ⟨_, fun x => h2 x (mem_univ x)⟩
  · have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by simp
    obtain ⟨σ, hσ⟩ : ∃ σ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) σ :=
      ⟨_, Manifold.Orientation.euclidean_reverses_reflection _ hv⟩
    have h4 : MDifferentiable (𝓡 3) (𝓡 3) σ := σ.contDiff.contMDiff.mdifferentiable one_ne_zero
    refine ⟨σ, fun x => ?_⟩
    have h3 := Manifold.Orientation.PreservesAt.prodMap (p := x) (hσ x.1)
      (Manifold.Orientation.preservesAt_id Surface.circleOrientation x.2) (h4 _)
      mdifferentiableAt_id
    rw [Manifold.Orientation.neg_prod] at h3
    exact Manifold.Orientation.PreservesAt.comp (f := Prod.map σ id)
      (g := circleTube T (LinearIsometryEquiv.refl ℝ _)) (h2 _ (mem_univ _)).of_neg_right h3
      ((h1 _).contMDiffAt.mdifferentiableAt (by simp)) ((h4 _).prodMap mdifferentiableAt_id)

/-- An exchange of a tube about a circle is a surgery on it. -/
theorem IsTubeExchange.exists_isExchange {T : TubeModel 1 2 → Z.carrier}
    {F : TubeModel 2 1 → M.carrier} (e : IsTubeExchange 1 2 Z M T F h) :
    ∃ (σ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (F' : SphereModel → M.carrier),
      IsExchange Z M (circleTube T σ) F' h := by
  obtain ⟨σ, hσ⟩ := exists_preserves_circleTube e.isLocalDiffeomorph_source
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  let τ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨Manifold.sphereEquiv σ, (Manifold.contMDiff_sphereEquiv (n := 2) σ).of_le le_top,
      (Manifold.contMDiff_sphereEquiv (n := 2) σ.symm).of_le le_top⟩
  have hc := circleCore_circleTube T σ
  have hτ : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (Prod.map τ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) := fun x =>
    (τ.isLocalDiffeomorph x.1).prodMap
      ((Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞).isLocalDiffeomorph x.2)
  have hcF : sphereCore (F ∘ Prod.map τ id) = core F := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(τ x.1, x.2), hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(τ.symm x.1, x.2), hx, congrArg F (Prod.ext (τ.apply_symm_apply _) rfl)⟩
  refine ⟨σ, F ∘ Prod.map τ id, isExchange_of_isCircleTube
    ⟨isLocalDiffeomorph_circleTube e.isLocalDiffeomorph_source σ, ?_, hσ⟩
    (fun x => IsLocalDiffeomorphAt.comp _ _ (hτ x) (e.isLocalDiffeomorph_target _))
    (e.injective_target.comp (τ.injective.prodMap injective_id)) (hc ▸ e.isLocalDiffeomorphAt)
    (hc ▸ e.preservesAt) (hc ▸ e.injOn) (hc ▸ hcF ▸ e.image_eq) fun a ha θ => ?_⟩
  · exact fun x y h1 => by
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (e.injective_source h1)
      exact Prod.ext (σ.injective h3) (unitPoint.injective h2)
  · have h1 := e.map_tube (unitPoint θ) (τ (Schoenflies.sphereRetraction 2 a)) ‖a‖
      (norm_pos_iff.2 ha)
    have h2 : ‖a‖ • (τ (Schoenflies.sphereRetraction 2 a) : EuclideanSpace ℝ (Fin 3)) = σ a := by
      show ‖a‖ • σ (Schoenflies.sphereRetraction 2 a : EuclideanSpace ℝ (Fin 3)) = σ a
      rw [← map_smul, Schoenflies.coe_sphereRetraction ha, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), one_smul]
    rw [h2] at h1
    exact h1

/-- **A step at a circle is a surgery on it.** -/
theorem IsTubeStep.isCircleStep (hs : IsTubeStep 1 2 A B) : IsCircleStep A B := by
  obtain ⟨T, F, h, e, hH⟩ := hs
  obtain ⟨σ, F', e'⟩ := e.exists_isExchange
  exact ⟨_, _, h, e', circleCore_circleTube T σ ▸ hH⟩

end FurtherTheorems.StableTheory
