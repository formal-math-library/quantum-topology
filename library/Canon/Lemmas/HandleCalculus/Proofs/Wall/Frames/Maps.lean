/-
Frames over open sets along local diffeomorphisms.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Basic
import Canon.Lemmas.Manifold.FramesSpinClass
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.SpinHalfPlane

/-!
# Frames along local diffeomorphisms

A continuously differentiable map of an open set which preserves orientation at its points
carries positive frames to positive frames and turns to turns, so classes that are odd on turns
pull back along it.  Four-space is spin.

## Main definitions

* `HandleCalculus.Wall.pushOn`: the map of frames over open sets.

## Main results

* `HandleCalculus.Wall.IsTurnOdd.pull`: classes odd on turns pull back.
* `HandleCalculus.Wall.isSpinOn_euclidean`: four-space is spin.
-/

open Set Function Module Canon
open scoped Manifold Topology ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {o' : Manifold.Orientation J N}
  {S : Set M} {T : Set N} {g : M → N}

/-- A map preserving orientation at a point carries the positive frames there to positive
frames. -/
theorem isPositiveTangentFrame_tangentMap {e : Fin 4 → TangentBundle I M}
    (he : IsPositiveTangentFrame o.toOther e) (hg : o.PreservesAt o' g (e 0).proj) :
    IsPositiveTangentFrame o'.toOther fun i => tangentMap I J g (e i) := by
  obtain ⟨x, hn, hx, hp⟩ := he
  rw [hx 0] at hg
  obtain ⟨hd, hA⟩ := (o.preservesAt_iff_other o' g x).1 hg
  refine ⟨g x, hd.trans hn, fun i => congrArg g (hx i), ?_⟩
  refine (iff_of_eq (congrArg _ (funext fun i => ?_))).2 ((hA _).1 hp)
  show mfderiv I J g (e _).proj (e _).2 = _
  rw [hx]
  rfl

/-- A map preserving orientation on an open set carries the frames over it to frames over the
target. -/
theorem tangentMap_mem_framesOn (hp : ∀ x ∈ S, o.PreservesAt o' g x) (hm : MapsTo g S T)
    (e : ↥(framesOn o S)) :
    ∃ h : IsPositiveTangentFrame o'.toOther fun i => tangentMap I J g (e.1.1 i),
      (⟨_, h⟩ : Canon.PositiveFrames o'.toOther 4) ∈ framesOn o' T :=
  ⟨isPositiveTangentFrame_tangentMap e.1.2 (hp _ e.2), hm e.2⟩

/-- The frames over an open set, carried by a map that preserves orientation there. -/
def pushOn (g : M → N) (hS : IsOpen S) (hd : ContMDiffOn I J 1 g S)
    (hp : ∀ x ∈ S, o.PreservesAt o' g x) (hm : MapsTo g S T) :
    C(↥(framesOn o S), ↥(framesOn o' T)) where
  toFun e := ⟨⟨_, (tangentMap_mem_framesOn hp hm e).fst⟩, (tangentMap_mem_framesOn hp hm e).snd⟩
  continuous_toFun := by
    refine (Continuous.subtype_mk (continuous_pi fun i => ?_)
      fun e => (tangentMap_mem_framesOn hp hm e).fst).subtype_mk
      fun e => (tangentMap_mem_framesOn hp hm e).snd
    have hproj : ∀ e : ↥(framesOn o S), (e.1.1 i).proj ∈ S := fun e => by
      obtain ⟨x, -, hx, -⟩ := e.1.2
      rw [(hx i).trans (hx 0).symm]
      exact e.2
    refine ContinuousOn.comp_continuous (g := tangentMap I J g)
      (s := (Bundle.TotalSpace.proj ⁻¹' S : Set (TangentBundle I M))) ?_
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)) hproj
    refine (hd.continuousOn_tangentMapWithin le_rfl hS.uniqueMDiffOn).congr fun v hv => ?_
    exact (tangentMapWithin_eq_tangentMap (hS.uniqueMDiffWithinAt hv)
      ((hd.contMDiffAt (hS.mem_nhds hv)).mdifferentiableAt one_ne_zero)).symm

/-- A carried turn is a turn. -/
theorem isPlaneTurn_pushOn (hS : IsOpen S) (hd : ContMDiffOn I J 1 g S)
    (hp : ∀ x ∈ S, o.PreservesAt o' g x) (hm : MapsTo g S T) {γ : C(Circle, ↥(framesOn o S))}
    (hγ : IsPlaneTurn ((frameIncl o S).comp γ)) :
    IsPlaneTurn ((frameIncl o' T).comp ((pushOn g hS hd hp hm).comp γ)) := by
  obtain ⟨e, he⟩ := hγ
  obtain ⟨x, -, hx, -⟩ := e.2
  have heS : e ∈ framesOn o S := by
    show (e.1 0).proj ∈ S
    rw [← (he 0 0).1]
    exact (γ (Circle.exp 0)).2
  refine ⟨(pushOn g hS hd hp hm ⟨e, heS⟩).1, fun t i => ⟨congrArg g (he t i).1, ?_⟩⟩
  intro v
  let L : E →L[ℝ] E' := differential I J g x
  have hv : ∀ k, v k = L (e.1 k).2 := fun k => by
    show mfderiv I J g (e.1 k).proj (e.1 k).2 = _
    rw [hx]
    rfl
  show mfderiv I J g ((γ (Circle.exp t)).1.1 i).proj ((γ (Circle.exp t)).1.1 i).2 = _
  let u : Fin 4 → E := fun k => (e.1 k).2
  have h1 : ((γ (Circle.exp t)).1.1 i).proj = (e.1 i).proj := (he t i).1
  have h2 : (((γ (Circle.exp t)).1.1 i).2 : E) =
      if i = 0 then Real.cos t • u 0 + Real.sin t • u 1
      else if i = 1 then -Real.sin t • u 0 + Real.cos t • u 1 else u i := (he t i).2
  rw [h1, hx, h2, hv, hv, hv]
  show L (if i = 0 then Real.cos t • u 0 + Real.sin t • u 1
    else if i = 1 then -Real.sin t • u 0 + Real.cos t • u 1 else u i) = _
  split_ifs
  · exact (L.map_add _ _).trans (congrArg₂ _ (L.map_smul _ _) (L.map_smul _ _))
  · exact (L.map_add _ _).trans (congrArg₂ _ (L.map_smul _ _) (L.map_smul _ _))
  · rfl

/-- A class odd on turns pulls back to one. -/
theorem IsTurnOdd.pull {u : singularHomology 1 ↥(framesOn o' T) →+ ZMod 2} (hu : IsTurnOdd u)
    (hS : IsOpen S) (hd : ContMDiffOn I J 1 g S) (hp : ∀ x ∈ S, o.PreservesAt o' g x)
    (hm : MapsTo g S T) :
    IsTurnOdd (u.comp (singularHomologyMap 1 (pushOn g hS hd hp hm))) := fun γ hγ => by
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  exact hu _ (isPlaneTurn_pushOn hS hd hp hm hγ)

/-- An open set carried by a local diffeomorphism preserving orientation into a spin set is
spin. -/
theorem IsSpinOn.pull (hT : IsSpinOn o' T) (hS : IsOpen S) (hd : ContMDiffOn I J 1 g S)
    (hp : ∀ x ∈ S, o.PreservesAt o' g x) (hm : MapsTo g S T) : IsSpinOn o S :=
  let ⟨_, hu⟩ := hT
  ⟨_, hu.pull hS hd hp hm⟩

section Euclidean

/-- The components of the frames of four-space form positive frames. -/
theorem components_mem_positiveFrames
    (p : Manifold.OrientedFrameBundle (Manifold.Orientation.euclidean 4)) :
    (fun i : Fin 4 => ((Manifold.OrientedFrameBundle.vec p
      (finCongr finrank_euclideanSpace_fin.symm i)) : EuclideanSpace ℝ (Fin 4))) ∈
        Manifold.ClosedBall.PositiveFrames 4 := by
  obtain ⟨b, hb, hv⟩ := p.2
  have hvec : ∀ k, Manifold.OrientedFrameBundle.vec p k = b k := fun k => by
    change (p.1.2 k).2 = b k
    rw [hv k]
  let bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) := b
  show 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
    (fun i : Fin 4 => (Manifold.OrientedFrameBundle.vec p
      (finCongr finrank_euclideanSpace_fin.symm i) : EuclideanSpace ℝ (Fin 4)))
  simp only [hvec]
  have hdet : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => bE (finCongr finrank_euclideanSpace_fin.symm i)) =
      (Matrix.of fun a c : Fin 4 =>
        bE (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm c) a).det := by
    rw [Basis.det_apply]
    congr 1
  refine lt_of_lt_of_eq ?_ hdet.symm
  exact (Manifold.orientation_eq_euclidean_iff bE p.1.1).1 hb

/-- The map of the frames of four-space to their components. -/
def componentsMap : C(Manifold.OrientedFrameBundle (Manifold.Orientation.euclidean 4),
    Manifold.ClosedBall.PositiveFrames 4) where
  toFun p := ⟨_, components_mem_positiveFrames p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_snd.comp (tangentBundleModelSpaceHomeomorph _).continuous).comp
      ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val))

/-- The components of a turn are a turn. -/
theorem componentsMap_comp_rotationLoop
    (q : Manifold.OrientedFrameBundle (Manifold.Orientation.euclidean 4))
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) (h : i ≠ j) :
    componentsMap.comp (Manifold.OrientedFrameBundle.rotationLoop q i j h) =
      Manifold.ClosedBall.PositiveFrames.rotationLoop (componentsMap q)
        (finCongr finrank_euclideanSpace_fin i) (finCongr finrank_euclideanSpace_fin j)
        (fun hij => h ((finCongr finrank_euclideanSpace_fin).injective hij)) := by
  refine ContinuousMap.ext fun z => Subtype.ext (funext fun k => ?_)
  rw [ContinuousMap.comp_apply, Manifold.ClosedBall.PositiveFrames.coe_rotationLoop]
  show Manifold.OrientedFrameBundle.rotatedVec q i j z
    (finCongr finrank_euclideanSpace_fin.symm k) = _
  unfold Manifold.OrientedFrameBundle.rotatedVec Manifold.ClosedBall.PositiveFrames.rotate
  have hk : ∀ l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))),
      finCongr finrank_euclideanSpace_fin.symm k = l ↔
        k = finCongr finrank_euclideanSpace_fin l :=
    fun l => ⟨fun hl => by rw [← hl]; exact Fin.ext rfl, fun hl => by rw [hl]; exact Fin.ext rfl⟩
  simp only [hk]
  split_ifs <;> rfl

/-- Four-space is spin. -/
theorem isSpinOn_euclidean : IsSpinOn (Manifold.Orientation.euclidean 4) univ := by
  let p₀ : Manifold.OrientedFrameBundle (Manifold.Orientation.euclidean 4) :=
    Classical.choice (Manifold.nonempty_orientedFrameBundle_euclidean 4)
  obtain ⟨ξ, hξ⟩ := Manifold.ClosedBall.PositiveFrames.exists_monoidHom_four (componentsMap p₀)
  let σ : Manifold.SpinStructureB (Manifold.Orientation.euclidean 4) p₀ :=
    ⟨ξ.comp (FundamentalGroup.map componentsMap p₀), fun q i j h g hg => by
      have h1 := hg.map componentsMap
      rw [componentsMap_comp_rotationLoop] at h1
      exact hξ _ _ _ _ _ h1⟩
  let τ := Manifold.SpinStructureB.otherEquiv p₀ finrank_euclideanSpace_fin (by norm_num) σ
  refine ⟨τ.monodromy.comp (singularHomologyMap 1
    (frameIncl (Manifold.Orientation.euclidean 4) univ)), fun γ hγ => ?_⟩
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  exact τ.monodromy_planeTurn _ hγ

/-- The reflection in a coordinate hyperplane reverses the orientation of four-space. -/
theorem preservesAt_neg_reflection_four (x : EuclideanSpace ℝ (Fin 4)) :
    (-Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
      (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection x := by
  let v₁ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let r : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (ℝ ∙ v₁)ᗮ.reflection
  refine ⟨r.toLinearEquiv, fun u => ?_, ?_⟩
  · have hd : HasFDerivAt (r : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
        (r.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        x :=
      r.toContinuousLinearEquiv.hasFDerivAt
    exact (DFunLike.congr_fun hd.hasMFDerivAt.mfderiv u).symm
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    rw [Manifold.Orientation.neg_toFun]
    refine (_root_.Orientation.map_neg _ _).trans ?_
    refine neg_eq_iff_eq_neg.2 ((congrArg
      (fun F : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) =>
        _root_.Orientation.map _ F ((Manifold.Orientation.euclidean 4).toFun x)) ?_).trans
      (Manifold.Orientation.map_smul_reflection_eq_neg (x := v₁) (by simp [v₁]) one_ne_zero
        one_pos _))
    ext v : 1
    simp [r]

end Euclidean

end HandleCalculus.Wall
