/-
Good tubes after surgery on another tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Good

/-!
# Good tubes under thinning and surgery

A thinner copy of a good tube is good, the normal vectors along it being multiples of those of the
tube.  After surgery along one tube of a simply connected manifold into a spin manifold the image
of another good tube is good: off the first core there is one class which is one on turns.

## Main results

* `HandleCalculus.Wall.IsCircleTube.IsGood.thin`: thinner tubes.
* `HandleCalculus.Wall.IsCircleTube.IsGood.surgery`: the image after surgery.
-/

open Set Function Filter Topology Module Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z W : ClosedFour} {T U : CircleModel → Z.carrier} {G : SphereModel → W.carrier}
  {k : Z.carrier → W.carrier}

/-- The map which makes a circle tube thinner, on the model. -/
private def thinModel (r : ℝ) (p : CircleModel) : CircleModel := (squash r p.1, p.2)

/-- The differential of the thinning at the core multiplies the normal vectors. -/
private theorem hasMFDerivAt_thinModel (r : ℝ) (θ : Circle) :
    HasMFDerivAt ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) (thinModel r)
      (((0 : EuclideanSpace ℝ (Fin 3)), θ) : CircleModel)
      ((r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) := by
  have h := HasMFDerivAt.prodMap (p := (((0 : EuclideanSpace ℝ (Fin 3)), θ) : CircleModel))
    (hasFDerivAt_squash_zero r).hasMFDerivAt (hasMFDerivAt_id (I := 𝓡 1) θ)
  rw [(hasFDerivAt_squash_zero r).hasMFDerivAt.mfderiv, mfderiv_id] at h
  exact h

/-- A vector at a point of the core with its normal part multiplied. -/
private def stretch (x : ℝ × TangentBundle ((𝓡 3).prod (𝓡 1)) CircleModel) :
    TangentBundle ((𝓡 3).prod (𝓡 1)) CircleModel :=
  ⟨((0 : EuclideanSpace ℝ (Fin 3)), x.2.proj.2),
    (x.1 • (x.2.2.1 : EuclideanSpace ℝ (Fin 3)), x.2.2.2)⟩

/-- It depends continuously on the factor and the vector. -/
private theorem continuous_stretch : Continuous stretch := by
  have hp : Continuous (equivTangentBundleProd (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (𝓡 1)
      Circle).symm := (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  have hq : Continuous (equivTangentBundleProd (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (𝓡 1) Circle) :=
    (contMDiff_equivTangentBundleProd (n := 0)).continuous
  let e := tangentBundleModelSpaceHomeomorph (𝓡 3)
  have h1 : Continuous fun x : ℝ × TangentBundle ((𝓡 3).prod (𝓡 1)) CircleModel =>
      e.symm (((0 : EuclideanSpace ℝ (Fin 3))),
        x.1 • (e (equivTangentBundleProd (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (𝓡 1) Circle x.2).1).2) :=
    e.symm.continuous.comp (continuous_const.prodMk (continuous_fst.smul
      (continuous_snd.comp (e.continuous.comp (continuous_fst.comp (hq.comp continuous_snd))))))
  exact (hp.comp (h1.prodMk (continuous_snd.comp (hq.comp continuous_snd)))).congr fun x => rfl

/-- The frames along a thinner tube are those of the tube, stretched. -/
private theorem frameLoop_thin_apply (hT : IsCircleTube Z T) {r : ℝ} (hr : 0 < r) (θ : Circle)
    (i : Fin 4) :
    ((hT.thin hr).frameLoop (B := univ) (fun _ => mem_univ _) θ).1.1 i =
      tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T (stretch (r, (coreLoop θ).1.1 i)) := by
  show tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (T ∘ thinModel r) ((coreLoop θ).1.1 i) = _
  rw [tangentMap_comp_at _ (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    ((hasMFDerivAt_thinModel r θ).mdifferentiableAt)]
  refine congrArg (tangentMap _ _ T) (Bundle.TotalSpace.ext
    (Prod.ext (squash_zero r) rfl) (heq_of_eq ?_))
  show mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) (thinModel r)
    (((0 : EuclideanSpace ℝ (Fin 3)), θ) : CircleModel) _ = _
  rw [(hasMFDerivAt_thinModel r θ).mfderiv]
  rfl

/-- **A thinner copy of a good tube is good.** -/
theorem IsCircleTube.IsGood.thin {hT : IsCircleTube Z T} (hg : hT.IsGood) {r : ℝ} (hr : 0 < r) :
    (hT.thin hr).IsGood := by
  obtain ⟨u, hu, hu1⟩ := hg
  refine ⟨u, hu, Eq.trans ?_ hu1⟩
  have hpos : ∀ c : unitInterval, 0 < (1 - (c : ℝ)) * r + c := fun c => by
    rcases c.2.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 c.2.2) hr.le]
  let G : unitInterval × Circle → ↥(framesOn Z.orientation univ) := fun x =>
    (hT.thin (hpos x.1)).frameLoop (B := univ) (fun _ => mem_univ _) x.2
  have hG : Continuous G := by
    refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).subtype_mk _
    refine ((hT.isLocalDiffeomorph.contMDiff.continuous_tangentMap (by simp)).comp
      (continuous_stretch.comp ((show Continuous fun x : unitInterval × Circle =>
        (1 - (x.1 : ℝ)) * r + x.1 by fun_prop).prodMk ((continuous_apply i).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp
            (coreLoop.continuous.comp continuous_snd))))))).congr fun x => ?_
    exact (frameLoop_thin_apply hT (hpos x.1) x.2 i).symm
  refine congrArg u (closedCurveClass_eq_of_homotopic ⟨⟨⟨G, hG⟩, fun θ => ?_, fun θ => ?_⟩⟩)
  · refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    show ((hT.thin (hpos 0)).frameLoop (B := univ) (fun _ => mem_univ _) θ).1.1 i = _
    rw [frameLoop_thin_apply hT (hpos 0), frameLoop_thin_apply hT hr]
    simp
  · refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    show ((hT.thin (hpos 1)).frameLoop (B := univ) (fun _ => mem_univ _) θ).1.1 i = _
    rw [frameLoop_thin_apply hT (hpos 1)]
    refine congrArg (tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T)
      (Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ rfl)))
    simp [stretch]

/-- **Good tubes stay good under surgery**: in a simply connected manifold the image of a good
tube under surgery along another tube, with spin result, is good. -/
theorem IsCircleTube.IsGood.surgery [SimplyConnectedSpace Z.carrier] {hT : IsCircleTube Z T}
    (hg : hT.IsGood) (e : IsExchange Z W U G k) (hW : IsSpinOn W.orientation univ)
    (hd : ∀ p, T p ∉ circleCore U) (hkT : IsCircleTube W (k ∘ T)) : hkT.IsGood := by
  obtain ⟨w, hw⟩ := hW
  refine ⟨w, hw, ?_⟩
  obtain ⟨u, hu, hu1⟩ := hg
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hU := e.circleTube
  let γ := hT.frameLoop (B := (circleCore U)ᶜ) fun θ => hd (0, θ)
  have hdk : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 k (circleCore U)ᶜ := fun z hz =>
    (((e.isLocalDiffeomorphAt z hz).contMDiffAt).of_le (by simp)).contMDiffWithinAt
  let push := pushOn k hU.isClosed_core.isOpen_compl hdk e.preservesAt
    (mapsTo_univ k (circleCore U)ᶜ)
  have : PathConnectedSpace ↥(circleCore U)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 hU.isPathConnected_compl_core
  have hsub : Subsingleton (singularHomology 1 ↥(circleCore U)ᶜ) := by
    have := hU.subsingleton_homologyOne_compl
    exact (AlgebraicTopology.singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ)
      (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm 1 _).toEquiv.subsingleton
  have huw := (hu.restrictHom (subset_univ (circleCore U)ᶜ)).eq_of_subsingleton hE (γ 1)
    (fun δ => AddMonoidHom.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero])
    (hw.pull hU.isClosed_core.isOpen_compl hdk e.preservesAt (mapsTo_univ k _))
  have h1 := DFunLike.congr_fun huw (closedCurveClass γ)
  rw [restrictHom_closedCurveClass, AddMonoidHom.comp_apply,
    singularHomologyMap_closedCurveClass] at h1
  refine Eq.trans (congrArg (fun c => w (closedCurveClass c)) ?_) (h1.symm.trans hu1)
  refine ContinuousMap.ext fun θ => Subtype.ext (Subtype.ext (funext fun i => ?_))
  exact tangentMap_comp_at ((coreLoop θ).1.1 i)
    ((e.isLocalDiffeomorphAt _ (hd (0, θ))).contMDiffAt.mdifferentiableAt (by simp))
    (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))

end HandleCalculus.Wall

end
