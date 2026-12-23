/-
The frames along a parallel of a circle tube, seen in the sphere tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Tube
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The parallel seen in the sphere tube

The exchange of meridians sends the parallel of a circle tube to the circle about the core of the
sphere tube in one fibre.  There the radial vector and the velocity turn once together and the two
other vectors are constant, so the curve of frames is a turn and every class that is one on turns
is one on it.

## Main definitions

* `HandleCalculus.Wall.exchangeModel`: the exchange of the models.

## Main results

* `HandleCalculus.Wall.IsTurnOdd.apply_link`: the value on the curve is one.
-/

open Set Function Module Canon Filter Topology Metric
open Manifold.CircleSurgery (circleVector contMDiff_circleVector norm_circleVector retraction_smul)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace HandleCalculus.Wall

/-- The model of the sphere tube has dimension four. -/
theorem finrank_sphereModel :
    finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 4 := by
  simp

/-- The orientation of the model of a sphere tube. -/
abbrev sphereModelOrientation : Manifold.Orientation ((𝓡 2).prod (𝓡 2)) SphereModel :=
  (Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)

/-- The exchange of the meridians, on the models. -/
def exchangeModel (p : CircleModel) : SphereModel :=
  (Schoenflies.sphereRetraction 2 p.1, ‖p.1‖ • circleVector p.2)

/-- Off the core the exchange of the models is smooth. -/
theorem contMDiffAt_exchangeModel {p : CircleModel} (hp : p.1 ≠ 0) :
    ContMDiffAt ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) 2 exchangeModel p :=
  ((Schoenflies.contMDiffAt_sphereRetraction hp).comp p contMDiffAt_fst).prodMk
    (((contDiffAt_norm ℝ hp).contMDiffAt.comp p contMDiffAt_fst).smul
      ((contMDiff_circleVector.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt.comp p
        contMDiffAt_snd))

/-- The first coordinate vector, at which the parallel is taken. -/
def parallelPoint : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- It is a unit vector. -/
theorem norm_parallelPoint : ‖parallelPoint‖ = 1 := by
  rw [parallelPoint, PiLp.norm_single]
  simp

/-- It is not zero. -/
theorem parallelPoint_ne_zero : parallelPoint ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_parallelPoint]
  exact one_ne_zero

/-- The differential of the radial retraction at the chosen point. -/
private def radial : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv (𝓡 3) (𝓡 2) (Schoenflies.sphereRetraction 2) parallelPoint

/-- The retraction does not change along the ray. -/
private theorem radial_parallelPoint : radial parallelPoint = 0 := by
  have hd : MDifferentiableAt (𝓡 3) (𝓡 2) (Schoenflies.sphereRetraction 2) parallelPoint :=
    (Schoenflies.contMDiffAt_sphereRetraction parallelPoint_ne_zero).mdifferentiableAt (by simp)
  have hl : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun t : ℝ => t • parallelPoint) 1
      ((ContinuousLinearMap.id ℝ ℝ).smulRight parallelPoint) :=
    ((hasFDerivAt_id (1 : ℝ)).smul_const parallelPoint).hasMFDerivAt
  have hc : (fun t : ℝ => Schoenflies.sphereRetraction 2 (t • parallelPoint)) =ᶠ[𝓝 1]
      fun _ => Schoenflies.sphereRetraction 2 parallelPoint := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact retraction_smul ht parallelPoint_ne_zero
  have h := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
    ((((show HasMFDerivAt (𝓡 3) (𝓡 2) (Schoenflies.sphereRetraction 2) ((1 : ℝ) • parallelPoint)
      radial from (one_smul ℝ parallelPoint).symm ▸ hd.hasMFDerivAt).comp 1 hl).mfderiv).symm.trans
      (hc.mfderiv_eq.trans mfderiv_const))
  have h' : radial ((1 : ℝ) • parallelPoint) = 0 := h
  rwa [one_smul] at h'

/-- The velocity of the circle in the plane. -/
theorem mfderiv_circleVector (θ : Circle) :
    mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleVector θ (Surface.circleTangent θ) =
      Complex.orthonormalBasisOneI.repr (Complex.I * (θ : ℂ)) := by
  have he : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      Complex.orthonormalBasisOneI.repr (θ : ℂ)
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
  refine (DFunLike.congr_fun (he.comp θ ((Manifold.contMDiff_circle_coe (n := ∞)).mdifferentiableAt
    (by simp)).hasMFDerivAt).mfderiv (Surface.circleTangent θ)).trans ?_
  exact congrArg Complex.orthonormalBasisOneI.repr (Surface.mfderiv_coe_circleTangent θ)

/-- The differential of the plane coordinates of the circle. -/
private def velocity (θ : Circle) : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleVector θ

/-- The differential of the exchange of the models along the parallel. -/
private theorem mfderiv_exchangeModel (θ : Circle)
    (v : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) :
    mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) exchangeModel
        ((parallelPoint, θ) : CircleModel) v =
      (radial v.1, ⟪parallelPoint, v.1⟫ • circleVector θ + velocity θ v.2) := by
  refine (mfderiv_prod_eq_add_apply
    ((contMDiffAt_exchangeModel parallelPoint_ne_zero).mdifferentiableAt (by simp))).trans ?_
  have hn : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖)
      (innerSL ℝ parallelPoint) parallelPoint := by
    have h := (hasStrictFDerivAt_norm_sq parallelPoint).hasFDerivAt.sqrt
      (by simp [norm_parallelPoint])
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (Real.sqrt_sq (norm_nonneg x)).symm)
    ext x
    simp [norm_parallelPoint]
  have hd : MDifferentiableAt (𝓡 3) (𝓡 2) (Schoenflies.sphereRetraction 2) parallelPoint :=
    (Schoenflies.contMDiffAt_sphereRetraction parallelPoint_ne_zero).mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt (𝓡 3) ((𝓡 2).prod (𝓡 2))
      (fun a : EuclideanSpace ℝ (Fin 3) => exchangeModel (a, θ)) parallelPoint
      (radial.prod ((innerSL ℝ parallelPoint).smulRight (circleVector θ))) :=
    hd.hasMFDerivAt.prodMk (hn.smul_const (circleVector θ)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 1) ((𝓡 2).prod (𝓡 2))
      (fun z : Circle => exchangeModel (parallelPoint, z)) θ
      ((0 : TangentSpace (𝓡 1) θ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod
        (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleVector θ)) :=
    ((hasMFDerivAt_const (I' := 𝓡 2) (Schoenflies.sphereRetraction 2 parallelPoint) θ).prodMk
      (contMDiff_circleVector.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [exchangeModel, norm_parallelPoint])
  rw [h1.mfderiv, h2.mfderiv]
  show (radial v.1, ⟪parallelPoint, v.1⟫ • circleVector θ) +
    ((0 : EuclideanSpace ℝ (Fin 2)), velocity θ v.2) = _
  simp

/-- The translations of the plane factor of the model. -/
def planeTranslate (w : EuclideanSpace ℝ (Fin 2)) (x : SphereModel) : SphereModel :=
  (x.1, x.2 + w)

/-- The translations are smooth. -/
theorem contMDiff_planeTranslate (w : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ (planeTranslate w) :=
  contMDiff_fst.prodMk ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd)

/-- The differential of a translation is the identity. -/
theorem mfderiv_planeTranslate (w : EuclideanSpace ℝ (Fin 2)) (x : SphereModel)
    (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) (planeTranslate w) x v = v := by
  have h : HasMFDerivAt (𝓡 2) (𝓡 2) (fun y : EuclideanSpace ℝ (Fin 2) => y + w) x.2
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ((hasFDerivAt_id x.2).add_const w).hasMFDerivAt
  refine (DFunLike.congr_fun
    ((hasMFDerivAt_id (I := 𝓡 2) x.1).prodMap h).mfderiv v).trans ?_
  rw [mfderiv_id, h.mfderiv]
  rfl

/-- The translations preserve the orientation. -/
theorem preserves_planeTranslate (w : EuclideanSpace ℝ (Fin 2)) :
    sphereModelOrientation.Preserves sphereModelOrientation (planeTranslate w) := fun x => by
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (fun y : EuclideanSpace ℝ (Fin 2) => y + w) x.2 :=
    ((hasFDerivAt_id x.2).add_const w).hasMFDerivAt.mdifferentiableAt
  refine Manifold.Orientation.PreservesAt.prodMap
    ((Manifold.sphereOrientation 2).preservesAt_id x.1) ?_ mdifferentiableAt_id hd
  obtain ⟨A, hA, hAo⟩ := (Manifold.Orientation.euclidean 2).preservesAt_id x.2
  refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
  have h : HasMFDerivAt (𝓡 2) (𝓡 2) (fun y : EuclideanSpace ℝ (Fin 2) => y + w) x.2
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ((hasFDerivAt_id x.2).add_const w).hasMFDerivAt
  exact (DFunLike.congr_fun mfderiv_id v).trans (DFunLike.congr_fun h.mfderiv v).symm

/-- The vectors of the frames of the model along the parallel. -/
private theorem modelFrame_parallel (θ : Circle) (i : Fin 4) :
    (((Manifold.OrientedFrameBundle.otherHomeomorph finrank_circleModel
      (modelFrame (parallelPoint, θ))).1 i).2 :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) =
      ![(EuclideanSpace.single 0 1, 0), (EuclideanSpace.single 1 1, 0),
        (EuclideanSpace.single 2 1, 0), (0, Surface.circleTangent θ)] i :=
  coreBasis_cast θ i

/-- The vectors which the exchange of the models gives along the parallel. -/
private def linkVec (θ : Circle) : Fin 4 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ![(0, circleVector θ), (radial (EuclideanSpace.single 1 1), 0),
    (radial (EuclideanSpace.single 2 1), 0),
    (0, Complex.orthonormalBasisOneI.repr (Complex.I * (θ : ℂ)))]

/-- They depend continuously on the angle. -/
private theorem continuous_linkVec (i : Fin 4) : Continuous fun θ => linkVec θ i := by
  have hI : Continuous fun θ : Circle =>
      Complex.orthonormalBasisOneI.repr (Complex.I * (θ : ℂ)) :=
    Complex.orthonormalBasisOneI.repr.continuous.comp (continuous_const.mul continuous_subtype_val)
  fin_cases i
  exacts [continuous_const.prodMk contMDiff_circleVector.continuous, continuous_const,
    continuous_const, continuous_const.prodMk hI]

/-- The exchange of the models gives these vectors. -/
private theorem tangentMap_exchangeModel (θ : Circle) (i : Fin 4) :
    ((tangentMap ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) exchangeModel
      ((Manifold.OrientedFrameBundle.otherHomeomorph finrank_circleModel
        (modelFrame (parallelPoint, θ))).1 i)).2 :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = linkVec θ i := by
  show mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) exchangeModel
    ((parallelPoint, θ) : CircleModel) _ = _
  refine (congrArg _ (modelFrame_parallel θ i)).trans ((mfderiv_exchangeModel θ _).trans ?_)
  have hin : ∀ m : Fin 3, ⟪parallelPoint, EuclideanSpace.single m (1 : ℝ)⟫ =
      if m = 0 then 1 else 0 := fun m => by
    simp [parallelPoint, EuclideanSpace.inner_single_left, eq_comm]
  have hv0 : velocity θ 0 = 0 := map_zero _
  have hv1 : velocity θ (Surface.circleTangent θ) =
      Complex.orthonormalBasisOneI.repr (Complex.I * (θ : ℂ)) := mfderiv_circleVector θ
  have hr : radial (EuclideanSpace.single 0 1) = 0 := radial_parallelPoint
  fin_cases i <;> simp [linkVec, hin, hv1, hr]
  exacts [Prod.ext rfl ((congrArg (circleVector θ + ·) hv0).trans (add_zero _)),
    Prod.ext rfl hv0, Prod.ext rfl hv0, rfl]

/-- The turn of the first and last of them is all of them. -/
private theorem linkVec_rotate (θ : Circle) (i : Fin 4) :
    (if i = 0 then (θ : ℂ).re • linkVec 1 0 + (θ : ℂ).im • linkVec 1 3
      else if i = 3 then -(θ : ℂ).im • linkVec 1 0 + (θ : ℂ).re • linkVec 1 3
      else linkVec 1 i) = linkVec θ i := by
  fin_cases i
  · refine Prod.ext (by simp [linkVec]) (PiLp.ext fun l => ?_)
    fin_cases l <;> simp [linkVec, circleVector]
  · simp [linkVec]
  · simp [linkVec]
  · refine Prod.ext (by simp [linkVec]) (PiLp.ext fun l => ?_)
    fin_cases l <;> simp [linkVec, circleVector]

/-- Tangent vectors over one sphere point form a continuous family. -/
private theorem continuous_fibreVector {Y : Type*} [TopologicalSpace Y]
    (s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {f : Y → EuclideanSpace ℝ (Fin 2)}
    {d : Y → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hf : Continuous f)
    (hd : Continuous d) :
    Continuous fun y => (⟨((s, f y) : SphereModel), d y⟩ :
      TangentBundle ((𝓡 2).prod (𝓡 2)) SphereModel) := by
  have hs : Continuous fun v : EuclideanSpace ℝ (Fin 2) =>
      (⟨s, v⟩ : TangentBundle (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    (FiberBundle.totalSpaceMk_isInducing (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡 2) (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) s).continuous
  have ht : Continuous fun y =>
      (⟨f y, (d y).2⟩ : TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp
      (hf.prodMk (continuous_snd.comp hd))
  exact ((contMDiff_equivTangentBundleProd_symm (I := 𝓡 2)
    (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (I' := 𝓡 2)
    (M' := EuclideanSpace ℝ (Fin 2)) (n := 0)).continuous.comp
    ((hs.comp (continuous_fst.comp hd)).prodMk ht)).congr fun y => rfl

/-- **The value on the parallel.**  A class which is one on the turns over a set holding the fibre
of the chosen point is one on the curve of frames into which the exchange of the models carries
the frames along a parallel. -/
theorem IsTurnOdd.apply_link {O : Set SphereModel}
    (hO : ∀ w, (Schoenflies.sphereRetraction 2 parallelPoint, w) ∈ O)
    {u : singularHomology 1 ↥(framesOn sphereModelOrientation O) →+ ZMod 2} (hu : IsTurnOdd u)
    (γ : C(Circle, ↥(framesOn sphereModelOrientation O)))
    (hγ : ∀ θ i, (γ θ).1.1 i = tangentMap ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) exchangeModel
      ((Manifold.OrientedFrameBundle.otherHomeomorph finrank_circleModel
        (modelFrame (parallelPoint, θ))).1 i)) :
    u (closedCurveClass γ) = 1 := by
  let s₀ := Schoenflies.sphereRetraction 2 parallelPoint
  let Λ : EuclideanSpace ℝ (Fin 2) →
      C(↥(framesOn sphereModelOrientation univ), ↥(framesOn sphereModelOrientation univ)) :=
    fun w => pushOn (planeTranslate w) isOpen_univ
      ((contMDiff_planeTranslate w).of_le (by simp)).contMDiffOn
      (fun x _ => preserves_planeTranslate w x) (mapsTo_univ _ _)
  let e' := Manifold.OrientedFrameBundle.otherHomeomorph (o := sphereModelOrientation)
    finrank_sphereModel
  let p := e'.symm (Λ (-circleVector 1) ⟨(γ 1).1, trivial⟩).1
  have hfoot : ∀ θ i, ((γ θ).1.1 i).proj = ((s₀, circleVector θ) : SphereModel) := fun θ i => by
    rw [hγ]
    show exchangeModel (parallelPoint, θ) = _
    simp [exchangeModel, norm_parallelPoint, s₀]
  have hvec : ∀ θ i, (((γ θ).1.1 i).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =
      linkVec θ i := fun θ i => by
    rw [hγ]
    exact tangentMap_exchangeModel θ i
  have hp1 : p.1.1 = ((s₀, (0 : EuclideanSpace ℝ (Fin 2))) : SphereModel) := by
    show planeTranslate (-circleVector 1) ((γ 1).1.1 0).proj = _
    rw [hfoot]
    simp [planeTranslate]
  have hpvec : ∀ i, (Manifold.OrientedFrameBundle.vec p (Fin.cast finrank_sphereModel.symm i) :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = linkVec 1 i := fun i =>
    (mfderiv_planeTranslate _ _ _).trans (hvec 1 i)
  let k₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
    Fin.cast finrank_sphereModel.symm 0
  let k₃ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
    Fin.cast finrank_sphereModel.symm 3
  have hk : k₀ ≠ k₃ := by simp [k₀, k₃, Fin.ext_iff]
  have hpO : Manifold.OrientedFrameBundle.proj p ∈ O := by
    show p.1.1 ∈ O
    rw [hp1]
    exact hO 0
  let R : C(Circle, ↥(framesOn sphereModelOrientation O)) :=
    ⟨fun θ => ⟨e' (Manifold.OrientedFrameBundle.rotationLoop p k₀ k₃ hk θ), hpO⟩, by fun_prop⟩
  obtain ⟨δ, hδ, hRδ⟩ := exists_homotopic_isPlaneTurn finrank_sphereModel p hpO hk R
    fun _ => rfl
  have hrot : ∀ θ i, (((R θ).1.1 i).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =
      linkVec θ i := fun θ i => by
    let v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) →
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun l => Manifold.OrientedFrameBundle.vec p l
    show (if Fin.cast finrank_sphereModel.symm i = k₀
      then (θ : ℂ).re • v k₀ + (θ : ℂ).im • v k₃
      else if Fin.cast finrank_sphereModel.symm i = k₃
      then -(θ : ℂ).im • v k₀ + (θ : ℂ).re • v k₃
      else v (Fin.cast finrank_sphereModel.symm i)) = _
    have hv : ∀ j, v (Fin.cast finrank_sphereModel.symm j) = linkVec 1 j := hpvec
    simp only [k₀, k₃, (Fin.cast_injective _).eq_iff, hv, linkVec_rotate]
  have hGO : ∀ x : unitInterval × Circle,
      planeTranslate ((x.1 : ℝ) • circleVector x.2) p.1.1 ∈ O := fun x => by
    rw [hp1]
    simpa [planeTranslate] using hO _
  let G : unitInterval × Circle → ↥(framesOn sphereModelOrientation O) := fun x =>
    ⟨(Λ ((x.1 : ℝ) • circleVector x.2) ⟨(R x.2).1, trivial⟩).1, hGO x⟩
  have hG : ∀ x i, (G x).1.1 i =
      (⟨((s₀, (x.1 : ℝ) • circleVector x.2) : SphereModel), linkVec x.2 i⟩ :
        TangentBundle ((𝓡 2).prod (𝓡 2)) SphereModel) := fun x i => by
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ((mfderiv_planeTranslate _ _ _).trans (hrot x.2 i)))
    show planeTranslate _ p.1.1 = _
    rw [hp1]
    simp [planeTranslate]
  have hGc : Continuous G := by
    refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).subtype_mk _
    exact (continuous_fibreVector s₀ ((continuous_subtype_val.comp continuous_fst).smul
      (contMDiff_circleVector.continuous.comp continuous_snd))
      ((continuous_linkVec i).comp continuous_snd)).congr fun x => (hG x i).symm
  have h0 : ∀ θ, G (0, θ) = R θ := fun θ =>
    Subtype.ext (Subtype.ext (funext fun i => (hG (0, θ) i).trans
      (Bundle.TotalSpace.ext (Eq.trans (by simp) hp1.symm) (heq_of_eq (hrot θ i).symm))))
  have h1 : ∀ θ, G (1, θ) = γ θ := fun θ =>
    Subtype.ext (Subtype.ext (funext fun i => (hG (1, θ) i).trans
      (Bundle.TotalSpace.ext (Eq.trans (by simp) (hfoot θ i).symm) (heq_of_eq (hvec θ i).symm))))
  rw [← closedCurveClass_eq_of_homotopic ⟨⟨⟨G, hGc⟩, h0, h1⟩⟩,
    closedCurveClass_eq_of_homotopic hRδ]
  exact hu δ hδ

end HandleCalculus.Wall
