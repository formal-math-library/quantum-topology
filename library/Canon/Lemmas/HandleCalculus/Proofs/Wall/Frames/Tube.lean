/-
The loop of frames along the core of a circle tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Maps
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Obstruction
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Twist
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveProduct

/-!
# The frames along the core of a tube

The differential of a circle tube carries the three coordinate vectors of the normal space and
the velocity of the circle to a closed curve of positive frames over the core.  A class which is
one on the turns takes values on the curves of a tube and of its twist which differ by one.

## Main definitions

* `HandleCalculus.Wall.modelFrame`: the frames at the points of the model.
* `HandleCalculus.Wall.coreFrame`: the frames along the core of the model.
* `HandleCalculus.Wall.IsCircleTube.frameLoop`: the frames along the core of a tube.

## Main results

* `HandleCalculus.Wall.IsTurnOdd.apply_frameLoop_twist`: the twist changes the value.
-/

open Set Function Module Canon Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The orientation of the model of a circle tube. -/
abbrev modelOrientation : Manifold.Orientation ((𝓡 3).prod (𝓡 1)) CircleModel :=
  (Manifold.Orientation.euclidean 3).prod Surface.circleOrientation

/-- The model of a circle tube has dimension four. -/
theorem finrank_circleModel :
    finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) = 4 := by
  simp

/-- The three coordinate vectors followed by the velocity, as a basis at a point of the core. -/
def coreBasis (θ : Circle) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)))) ℝ
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) :=
  (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).prod
    ((show Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) from Surface.circleFrame θ).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm))).reindex
    (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 1)))

/-- The first three vectors of the basis are coordinate vectors of the normal space. -/
theorem coreBasis_inl (θ : Circle) (a : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :
    coreBasis θ (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 1)) (Sum.inl a)) =
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1, 0) := by
  rw [coreBasis, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply]
  simp

/-- The last vector of the basis is the velocity of the circle. -/
theorem coreBasis_inr (θ : Circle) (b : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    coreBasis θ (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 1)) (Sum.inr b)) = (0, Surface.circleTangent θ) := by
  rw [coreBasis, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply]
  simp only [Sum.elim_inr, Function.comp_apply]
  exact congrArg (fun v => ((0 : EuclideanSpace ℝ (Fin 3)), v))
    ((Basis.reindex_apply _ _ _).trans (Surface.circleFrame_apply θ _))

/-- The vectors of the basis, numbered by four indices. -/
theorem coreBasis_cast (θ : Circle) (i : Fin 4) :
    coreBasis θ (Fin.cast finrank_circleModel.symm i) =
      ![(EuclideanSpace.single 0 1, 0), (EuclideanSpace.single 1 1, 0),
        (EuclideanSpace.single 2 1, 0), (0, Surface.circleTangent θ)] i := by
  let σ := _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 1))
  have hl : ∀ (m : Fin 3) (j : Fin 4), (j : ℕ) = (m : ℕ) →
      coreBasis θ (Fin.cast finrank_circleModel.symm j) = (EuclideanSpace.single m 1, 0) :=
    fun m j hj => by
      rw [show Fin.cast finrank_circleModel.symm j =
        σ (Sum.inl (Fin.cast finrank_euclideanSpace_fin.symm m)) from
          Fin.ext (by simp [σ, _root_.Orientation.finSumFinrankEquiv, hj]), coreBasis_inl]
      rfl
  fin_cases i
  · exact hl 0 0 rfl
  · exact hl 1 1 rfl
  · exact hl 2 2 rfl
  · show coreBasis θ (Fin.cast finrank_circleModel.symm 3) = (0, Surface.circleTangent θ)
    rw [show Fin.cast finrank_circleModel.symm 3 = σ (Sum.inr ⟨0, by simp⟩) from
      Fin.ext (by simp [σ, _root_.Orientation.finSumFinrankEquiv]), coreBasis_inr]

/-- The coordinate vectors followed by the velocity, as positive frames at every point of the
model. -/
def modelFrame : C(CircleModel, Manifold.OrientedFrameBundle modelOrientation) where
  toFun x := ⟨((x : CircleModel), fun k => ⟨x, coreBasis x.2 k⟩), coreBasis x.2, by
    rw [Manifold.Orientation.prod_toFun, coreBasis]
    refine (_root_.Orientation.prod_basis_orientation _ _).symm.trans ?_
    congr 1
    exact Basis.orientation_reindex _ _, fun _ => rfl⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_id.prodMk (continuous_pi fun k => ?_)) _
    obtain ⟨s, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 1))).surjective k
    have hp : Continuous (equivTangentBundleProd (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (𝓡 1)
        Circle).symm := (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
    have hv : ∀ v : EuclideanSpace ℝ (Fin 3), Continuous fun a : EuclideanSpace ℝ (Fin 3) =>
        (⟨a, v⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := fun v =>
      (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := v)))
    rcases s with a | b
    · refine (hp.comp (f := fun x : CircleModel =>
        ((⟨x.1, EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1⟩ :
            TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
          (⟨x.2, 0⟩ : TangentBundle (𝓡 1) Circle))) (((hv _).comp continuous_fst).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) (M := Circle)) (IB := 𝓡 1)
          (n := 0)).continuous.comp continuous_snd))).congr fun x => ?_
      rw [coreBasis_inl]
      rfl
    · refine (hp.comp (f := fun x : CircleModel =>
        ((⟨x.1, 0⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
          (⟨x.2, Surface.circleTangent x.2⟩ : TangentBundle (𝓡 1) Circle)))
        (((hv 0).comp continuous_fst).prodMk
          (Surface.continuous_circleTangent.comp continuous_snd))).congr fun x => ?_
      rw [coreBasis_inr]
      rfl

/-- The positive frames along the core of the model. -/
def coreFrame : C(Circle, Manifold.OrientedFrameBundle modelOrientation) :=
  modelFrame.comp ⟨fun θ => (0, θ), Continuous.prodMk_right 0⟩

/-- The frames along the core of the model, as tuples of four vectors. -/
def coreLoop : C(Circle, ↥(framesOn modelOrientation univ)) :=
  ⟨fun θ => ⟨Manifold.OrientedFrameBundle.otherHomeomorph finrank_circleModel (coreFrame θ),
    trivial⟩, by fun_prop⟩

variable {Z : ClosedFour} {T T' : CircleModel → Z.carrier}

/-- A tube, on the frames. -/
def IsCircleTube.pushModel (hT : IsCircleTube Z T) {B : Set Z.carrier} {S : Set CircleModel}
    (hS : IsOpen S) (hB : MapsTo T S B) :
    C(↥(framesOn modelOrientation S), ↥(framesOn Z.orientation B)) :=
  pushOn T hS ((hT.isLocalDiffeomorph.contMDiff.of_le (by simp)).contMDiffOn)
    (fun x _ => hT.preserves x) hB

/-- The closed curve of frames along the core of a tube which lies in `B`. -/
def IsCircleTube.frameLoop (hT : IsCircleTube Z T) {B : Set Z.carrier}
    (hB : ∀ θ, T (0, θ) ∈ B) : C(Circle, ↥(framesOn Z.orientation B)) :=
  ⟨fun θ => ⟨(hT.pushModel isOpen_univ (mapsTo_univ T univ) (coreLoop θ)).1, hB θ⟩,
    (continuous_subtype_val.comp ((hT.pushModel isOpen_univ (mapsTo_univ T univ)).continuous.comp
      coreLoop.continuous)).subtype_mk _⟩

/-- Two tubes which agree near the core have the same frames there. -/
theorem IsCircleTube.frameLoop_congr (hT : IsCircleTube Z T) (hT' : IsCircleTube Z T')
    {B : Set Z.carrier} (hB : ∀ θ, T (0, θ) ∈ B) (hB' : ∀ θ, T' (0, θ) ∈ B)
    (h : ∀ θ : Circle, T' =ᶠ[𝓝 ((0 : EuclideanSpace ℝ (Fin 3)), θ)] T) :
    hT'.frameLoop hB' = hT.frameLoop hB := by
  refine ContinuousMap.ext fun θ => Subtype.ext (Subtype.ext (funext fun i => ?_))
  show tangentMap _ _ T' ((coreLoop θ).1.1 i) = tangentMap _ _ T ((coreLoop θ).1.1 i)
  have hp : ((coreLoop θ).1.1 i).proj = ((0, θ) : CircleModel) := rfl
  rw [tangentMap, tangentMap, hp, (h θ).mfderiv_eq, (h θ).eq_of_nhds]

/-- The frames of a tube moved by a diffeomorphism are moved by its differential. -/
theorem IsCircleTube.pushOn_frameLoop (hT : IsCircleTube Z T) (hT' : IsCircleTube Z T')
    {g : Z.carrier → Z.carrier} {B B' : Set Z.carrier} (hBo : IsOpen B)
    (hg : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ g) (hp : ∀ x ∈ B, Z.orientation.PreservesAt Z.orientation g x)
    (hm : MapsTo g B B') (hB : ∀ θ, T (0, θ) ∈ B) (hB' : ∀ θ, T' (0, θ) ∈ B')
    (h : T' = g ∘ T) (θ : Circle) :
    pushOn g hBo (hg.of_le (by simp)).contMDiffOn hp hm (hT.frameLoop hB θ) =
      hT'.frameLoop hB' θ := by
  subst h
  refine Subtype.ext (Subtype.ext (funext fun i => ?_))
  exact (tangentMap_comp_at ((coreLoop θ).1.1 i) (hg.mdifferentiableAt (by simp))
    (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))).symm

/-- The differential of the twist of the model on the core turns the normal space. -/
theorem mfderiv_twistModel_core (θ : Circle)
    (v : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) :
    mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) twistModel
        (((0 : EuclideanSpace ℝ (Fin 3)), θ) : CircleModel) v = (axialTwist θ v.1, v.2) := by
  refine (mfderiv_prod_eq_add_apply (contMDiff_twistModel.mdifferentiableAt (by simp))).trans ?_
  have h1 : HasMFDerivAt (𝓡 3) ((𝓡 3).prod (𝓡 1))
      (fun a : EuclideanSpace ℝ (Fin 3) => twistModel (a, θ)) 0
      ((axialTwist θ).prod 0) :=
    (axialTwist θ).hasFDerivAt.hasMFDerivAt.prodMk (hasMFDerivAt_const θ _)
  have h2 : HasMFDerivAt (𝓡 1) ((𝓡 3).prod (𝓡 1))
      (fun z : Circle => twistModel (0, z)) θ
      ((0 : TangentSpace (𝓡 1) θ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 1) θ))) := by
    have h := (hasMFDerivAt_const (I' := 𝓡 3) (0 : EuclideanSpace ℝ (Fin 3)) θ).prodMk
      (hasMFDerivAt_id (I := 𝓡 1) θ)
    exact h.congr_of_eventuallyEq
      (Eventually.of_forall fun z => Prod.ext (by simp [twistModel]) rfl)
  rw [h1.mfderiv, h2.mfderiv]
  show (axialTwist θ v.1, (0 : EuclideanSpace ℝ (Fin 1))) +
    ((0 : EuclideanSpace ℝ (Fin 3)), v.2) = (axialTwist θ v.1, v.2)
  simp

/-- The first two indices of the model frames. -/
private abbrev k₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))) :=
  ⟨0, by rw [finrank_circleModel]; norm_num⟩

/-- The second index of the model frames. -/
private abbrev k₁ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))) :=
  ⟨1, by rw [finrank_circleModel]; norm_num⟩

/-- The vectors of the model frames at a point, turned by the angle of a point of the circle. -/
theorem rotatedVec_coreFrame (θ : Circle)
    (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)))) :
    (Manifold.OrientedFrameBundle.rotatedVec (coreFrame θ) k₀ k₁ θ k :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) =
      (axialTwist θ (coreBasis θ k).1, (coreBasis θ k).2) := by
  obtain ⟨s, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 1))).surjective k
  have e0 : k₀ = _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 1)) (Sum.inl ⟨0, by simp⟩) :=
    Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv])
  have e1 : k₁ = _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 1)) (Sum.inl ⟨1, by simp⟩) :=
    Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv])
  have hrot : ∀ k, (Manifold.OrientedFrameBundle.rotatedVec (coreFrame θ) k₀ k₁ θ k :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) =
      if k = k₀ then (θ : ℂ).re • coreBasis θ k₀ + (θ : ℂ).im • coreBasis θ k₁
      else if k = k₁ then -(θ : ℂ).im • coreBasis θ k₀ + (θ : ℂ).re • coreBasis θ k₁
      else coreBasis θ k := fun _ => rfl
  rw [hrot, axialTwist_apply, e0, e1]
  simp only [(_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 1))).injective.eq_iff]
  rcases s with a | b
  · have ha : a = ⟨0, by simp⟩ ∨ a = ⟨1, by simp⟩ ∨ a = ⟨2, by simp⟩ := by
      have := a.2
      simp only [finrank_euclideanSpace_fin] at this
      simp only [Fin.ext_iff]
      omega
    rcases ha with rfl | rfl | rfl
    · rw [if_pos rfl, coreBasis_inl, coreBasis_inl]
      refine Prod.ext (PiLp.ext fun i => ?_) (by simp)
      fin_cases i <;> simp [BordismB.axialRotation]
    · rw [if_neg (by simp [Fin.ext_iff]), if_pos rfl, coreBasis_inl, coreBasis_inl]
      refine Prod.ext (PiLp.ext fun i => ?_) (by simp)
      fin_cases i <;> simp [BordismB.axialRotation]
    · rw [if_neg (by simp [Fin.ext_iff]), if_neg (by simp [Fin.ext_iff]), coreBasis_inl]
      refine Prod.ext (PiLp.ext fun i => ?_) rfl
      fin_cases i <;> simp [BordismB.axialRotation]
  · rw [if_neg (by simp), if_neg (by simp), coreBasis_inr]
    refine Prod.ext (PiLp.ext fun i => ?_) rfl
    fin_cases i <;> simp [BordismB.axialRotation]

/-- The frames of the model over a set about the core, turned by every angle. -/
def turnedCore {S : Set CircleModel} (hS : ∀ θ, ((0, θ) : CircleModel) ∈ S) :
    C(Circle × Circle, ↥(framesOn modelOrientation S)) :=
  ⟨fun p => ⟨Manifold.OrientedFrameBundle.otherHomeomorph finrank_circleModel
      (Manifold.OrientedFrameBundle.rotationLoop (coreFrame p.1) k₀ k₁ (by simp [Fin.ext_iff])
        p.2), hS p.1⟩,
    ((Homeomorph.continuous _).comp
      (continuous_rotationLoop coreFrame.continuous k₀ k₁ (by simp [Fin.ext_iff]))).subtype_mk _⟩

/-- The twist turns the frames at each point by its angle. -/
theorem tangentMap_twistModel_coreLoop {S : Set CircleModel}
    (hS : ∀ θ, ((0, θ) : CircleModel) ∈ S) (θ : Circle) (i : Fin 4) :
    tangentMap ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) twistModel ((coreLoop θ).1.1 i) =
      (turnedCore hS (θ, θ)).1.1 i :=
  Bundle.TotalSpace.ext (show twistModel (0, θ) = ((0, θ) : CircleModel) from
      Prod.ext (map_zero _) rfl)
    (heq_of_eq ((mfderiv_twistModel_core θ _).trans (rotatedVec_coreFrame θ _).symm))

/-- The turn by the angle zero leaves the frames. -/
theorem coreLoop_eq_turnedCore {S : Set CircleModel} (hS : ∀ θ, ((0, θ) : CircleModel) ∈ S)
    (θ : Circle) (i : Fin 4) : (coreLoop θ).1.1 i = (turnedCore hS (θ, 1)).1.1 i := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show _ = Manifold.OrientedFrameBundle.rotatedVec (coreFrame θ) k₀ k₁ 1 _
  unfold Manifold.OrientedFrameBundle.rotatedVec
  simp only [Circle.coe_one, Complex.one_re, Complex.one_im, neg_zero, one_smul, zero_smul,
    add_zero, zero_add]
  split_ifs with h1 h2
  exacts [h1 ▸ rfl, h2 ▸ rfl, rfl]

/-- The turns at one point of the core form a turn. -/
theorem isPlaneTurn_turnedCore {S : Set CircleModel} (hS : ∀ θ, ((0, θ) : CircleModel) ∈ S) :
    IsPlaneTurn ((frameIncl modelOrientation S).comp
      ((turnedCore hS).comp ((ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle)))) :=
  (Manifold.SpinStructureB.isPlaneTurn_iff finrank_circleModel (by norm_num) _).2
    ⟨coreFrame 1, rfl⟩

/-- **The twist changes the value.**  On the frames over an open set about the core a class which
is one on turns takes values on the twisted tube and on the tube which differ by one. -/
theorem IsTurnOdd.apply_frameLoop_twist {B : Set Z.carrier}
    {u : singularHomology 1 ↥(framesOn Z.orientation B) →+ ZMod 2} (hu : IsTurnOdd u)
    (hBo : IsOpen B) (hT : IsCircleTube Z T) (hB : ∀ θ, T (0, θ) ∈ B)
    (hB' : ∀ θ, linearTube T axialTwist (0, θ) ∈ B) :
    u (closedCurveClass (hT.twist.frameLoop hB')) = u (closedCurveClass (hT.frameLoop hB)) + 1 := by
  have hS : IsOpen (T ⁻¹' B) := hBo.preimage hT.isLocalDiffeomorph.contMDiff.continuous
  let push := hT.pushModel hS (mapsTo_preimage T B)
  have hdiag : hT.twist.frameLoop hB' = push.comp
      ((turnedCore hB).comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.id Circle))) := by
    refine ContinuousMap.ext fun θ => Subtype.ext (Subtype.ext (funext fun i => ?_))
    exact (tangentMap_comp_at _ (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_twistModel.mdifferentiableAt (by simp))).trans
        (congrArg (tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T)
          (tangentMap_twistModel_coreLoop hB θ i))
  have hone : hT.frameLoop hB = push.comp ((turnedCore hB).comp
      ((ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1))) :=
    ContinuousMap.ext fun θ => Subtype.ext (Subtype.ext (funext fun i =>
      congrArg (tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T) (coreLoop_eq_turnedCore hB θ i)))
  have hval : ∀ γ, u (closedCurveClass (push.comp γ)) =
      u.comp (singularHomologyMap 1 push) (closedCurveClass γ) := fun γ => by
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  rw [hdiag, hone, hval, hval,
    closedCurveClass_comp_prodMk (turnedCore hB) (ContinuousMap.id Circle)
      (ContinuousMap.id Circle), map_add]
  congr 1
  exact hu.pull hS _ (fun x _ => hT.preserves x) (mapsTo_preimage T B) _
    (isPlaneTurn_turnedCore hB)

end HandleCalculus.Wall
