/-
The values of a spin structure on the frames that a map carries from Euclidean space.
-/
import Canon.Kirby.SurgeryMeridian.Sanity
import Canon.Lemmas.FundamentalGroup.CocycleExtension
import Canon.Lemmas.FundamentalGroup.CocycleHom
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.FurtherNotions.SpinSurface.OpenFrames

/-!
# Spin structures read in a ball

Let `b` be a map of an open subset `O` of `ℝ⁴` into an oriented four-manifold which is smooth and
preserves orientation.  A frame of the image is given by a point `x` of `O` and a positive frame
`w` of `ℝ⁴`.  So a spin structure of the image has on a loop of frames the value `Φ x * ξ w`, where
`Φ` depends on the loop of the points alone, and `ξ` is the sign of the loops of positive frames.

## Main results

* `FurtherNotions.SpinSurface.exists_carriedFrames`,
  `FurtherNotions.SpinSurface.exists_lift_carriedFrames`: frames carried from Euclidean space.
* `FurtherNotions.SpinSurface.exists_isCocycleOn_forall_apply_eq`: the two factors.
* `FurtherNotions.SpinSurface.exists_isCocycleOn_forall_boundaryVectors`: the value on the frames of
  the spheres about the origin.
* `FurtherNotions.SpinSurface.apply_eq_of_convex`: the case of a convex set, where `Φ` is trivial.
-/

open Set Topology Module Manifold TopologicalSpace
open scoped Manifold

noncomputable section

namespace FurtherNotions.SpinSurface

open VanKampen OrientedFrameBundle FundamentalGroup

/-- A closed curve in a product is represented by the pair of classes that represent its
coordinates. -/
theorem representsLoop_prodMk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
    {y : Y} {α : C(Circle, X)} {β : C(Circle, Y)} {a : FundamentalGroup X x}
    {b : FundamentalGroup Y y} (ha : RepresentsLoop a α) (hb : RepresentsLoop b β) :
    RepresentsLoop ((prodMulEquiv x y).symm (a, b)) (α.prodMk β) := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  have h := (prodMulEquiv x y).apply_symm_apply (a, b)
  refine ⟨p.prod q, (prodMulEquiv (α 1) (β 1)).injective (Prod.ext ?_ ?_)⟩
  · refine (map_fundamentalGroupMulEquivOfPath ContinuousMap.fst (p.prod q) _).trans ?_
    refine (congrArg (fundamentalGroupMulEquivOfPath p) (congrArg Prod.fst h)).trans ?_
    exact hp
  · refine (map_fundamentalGroupMulEquivOfPath ContinuousMap.snd (p.prod q) _).trans ?_
    refine (congrArg (fundamentalGroupMulEquivOfPath q) (congrArg Prod.snd h)).trans ?_
    exact hq

/-- A character of the fundamental group of a path connected set is a cocycle on the paths of the
set: the values on closed curves agree. -/
theorem exists_isCocycleOn_forall_representsLoop {X : Type*} [TopologicalSpace X] {O : Set X}
    (hO : IsPathConnected O) {x : X} (hx : x ∈ O) (φ : FundamentalGroup O ⟨x, hx⟩ →* ℤˣ) :
    ∃ Φ : ∀ a b : X, Path a b → ℤˣ, IsCocycleOn O Φ ∧ ∀ (γ : C(Circle, O)) g,
      RepresentsLoop g γ → Φ _ _ ((circleLoop γ).map continuous_subtype_val) = φ g := by
  obtain ⟨Φ, hΦ, hval⟩ := exists_isCocycleOn_of_hom hO hx φ
  refine ⟨Φ, hΦ, fun γ g ⟨q, hq⟩ => ?_⟩
  let l : Path (⟨x, hx⟩ : O) ⟨x, hx⟩ := q.trans ((circleLoop γ).trans q.symm)
  have hg : g = fromPath (Path.Homotopic.Quotient.mk l) := by
    rw [← (fundamentalGroupMulEquivOfPath q).symm_apply_apply g, hq]
    rfl
  have h1 : ∀ {a b : O} (p : Path a b) t, p.map continuous_subtype_val t ∈ O := fun p t => (p t).2
  have h2 := hval (l.map continuous_subtype_val) (h1 l)
  have h3 : Φ _ _ (l.map continuous_subtype_val) =
      Φ _ _ ((circleLoop γ).map continuous_subtype_val) := by
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm,
      hΦ.1 _ _ (h1 q) (Path.trans_mem (h1 _) (Path.symm_mem (h1 _))),
      hΦ.1 _ _ (h1 _) (Path.symm_mem (h1 _)), hΦ.symm _ (h1 q), mul_left_comm, mul_inv_cancel,
      mul_one]
  rw [← h3, h2, hg, Int.units_inv_eq_self]
  rfl

/-- The positive frames of Euclidean space form a path connected space. -/
theorem pathConnectedSpace_positiveFrames (n : ℕ) :
    PathConnectedSpace (ClosedBall.PositiveFrames n) := by
  have : PathConnectedSpace ↥(Matrix.DetPos (Fin n)) :=
    isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos
  have hdet : ∀ w : Fin n → EuclideanSpace ℝ (Fin n),
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det w = (Matrix.of fun a k => w k a).det :=
    fun w => by
      rw [Basis.det_apply]
      congr 1
  let f : ↥(Matrix.DetPos (Fin n)) → ClosedBall.PositiveFrames n := fun A =>
    ⟨fun k => WithLp.toLp 2 fun a => A.1 a k, by
      show 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det _
      rw [hdet]
      exact A.2⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    exact (continuous_apply k).comp ((continuous_apply a).comp continuous_subtype_val)
  refine Function.Surjective.pathConnectedSpace (f := f) (fun w => ?_) hf
  refine ⟨⟨Matrix.of fun a k => w.1 k a, ?_⟩, Subtype.ext (funext fun k => rfl)⟩
  show 0 < (Matrix.of fun a k => w.1 k a).det
  rw [← hdet]
  exact w.2

/-- The frames of `ℝⁿ`: a point and `n` vectors of positive determinant. -/
def euclideanFrames (n : ℕ) :
    EuclideanSpace ℝ (Fin n) × ClosedBall.PositiveFrames n ≃ₜ
      OrientedFrameBundle (Manifold.Orientation.euclidean n) where
  toFun p := ⟨(p.1, fun i => ⟨p.1, p.2.1 (finCongr finrank_euclideanSpace_fin i)⟩), by
    obtain ⟨x, w, hw⟩ := p
    have hli := ClosedBall.PositiveFrames.linearIndependent_and_span_eq_top hw
    let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
      (Basis.mk hli.1 hli.2.ge).reindex (finCongr finrank_euclideanSpace_fin.symm)
    have hc : ∀ i, c i = w (finCongr finrank_euclideanSpace_fin i) := fun i => by
      simp [c, Basis.reindex_apply]
    refine ⟨c, (orientation_eq_euclidean_iff c x).2 ?_, fun i => ?_⟩
    · rw [ClosedBall.PositiveFrames, mem_ofPred_eq, Basis.det_apply] at hw
      convert hw using 2
      ext a k
      rw [Matrix.of_apply, hc, Basis.toMatrix_apply]
      rfl
    · exact congrArg (Bundle.TotalSpace.mk x) (hc i).symm⟩
  invFun p := (p.1.1, ⟨fun i => vec p (finCongr finrank_euclideanSpace_fin.symm i), by
    obtain ⟨c, hc, hv⟩ := p.2
    let c' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) := c
    have hvec : (fun i => vec p (finCongr finrank_euclideanSpace_fin.symm i) :
        Fin n → EuclideanSpace ℝ (Fin n)) =
          fun i => c' (finCongr finrank_euclideanSpace_fin.symm i) := funext fun i => by
      change (p.1.2 _).2 = c _
      rw [hv]
    show 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (fun i =>
      vec p (finCongr finrank_euclideanSpace_fin.symm i) : Fin n → EuclideanSpace ℝ (Fin n))
    rw [hvec, Basis.det_apply]
    exact (orientation_eq_euclidean_iff c' p.1.1).1 hc⟩)
  left_inv p := rfl
  right_inv p := eq_of_forall_vec_eq _ _ rfl fun i => rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_fst.prodMk (continuous_pi fun i => ?_)) _
    exact (tangentBundleModelSpaceHomeomorph (𝓡 n)).symm.continuous.comp (continuous_fst.prodMk
      ((continuous_apply (finCongr finrank_euclideanSpace_fin i)).comp
        (continuous_subtype_val.comp continuous_snd)))
  continuous_invFun := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph (𝓡 n)).continuous.comp
      ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)))

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) 1 W] {oW : Manifold.Orientation (𝓡∂ 4) W} {U : Opens W}
  {b : EuclideanSpace ℝ (Fin 4) → W} {O : Set (EuclideanSpace ℝ (Fin 4))}

/-- The inclusion of an open subset does not change the vectors of a frame. -/
theorem vec_push_subtypeVal (p : OrientedFrameBundle (oW.restrictOpens U))
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
    (vec (push (oW.restrictOpens_preserves U) contMDiff_subtype_val p) i :
      EuclideanSpace ℝ (Fin 4)) = vec p i :=
  (vec_pushMap p i).trans
    (congrArg (fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A (vec p i))
      (mfderiv_opens_subtype_val U p.1.1))

/-- A smooth map that preserves orientation carries the frames of an open subset of `ℝ⁴` to frames
of the manifold. -/
theorem exists_carriedFrames (hO : IsOpen O) (hb : ContMDiffOn (𝓡 4) (𝓡∂ 4) 1 b O)
    (hor : ∀ x ∈ O, (Manifold.Orientation.euclidean 4).PreservesAt oW b x)
    (hU : ∀ x ∈ O, b x ∈ U) :
    ∃ P : C(O × ClosedBall.PositiveFrames 4, OrientedFrameBundle (oW.restrictOpens U)),
      ∀ p, ((P p).1.1 : W) = b p.1 ∧ ∀ i, (vec (P p) i : EuclideanSpace ℝ (Fin 4)) =
        mfderiv (𝓡 4) (𝓡∂ 4) b p.1 (p.2.1 (finCongr finrank_euclideanSpace_fin i)) := by
  let Γ : C(O × ClosedBall.PositiveFrames 4,
      OrientedFrameBundle (Manifold.Orientation.euclidean 4)) :=
    (euclideanFrames 4 : C(_, OrientedFrameBundle (Manifold.Orientation.euclidean 4))).comp
      ⟨fun p => ((p.1 : EuclideanSpace ℝ (Fin 4)), p.2), by fun_prop⟩
  obtain ⟨Γ', hΓ'⟩ := exists_imageFamily hO hb hor Γ fun p => p.1.2
  have hval := oW.restrictOpens_preserves U
  have hc : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 (Subtype.val : U → W) := contMDiff_subtype_val
  have he := isEmbedding_push hval hc IsEmbedding.subtypeVal
  have hmem : ∀ p, proj (Γ' p) ∈ U := fun p => by
    rw [proj_apply, (hΓ' p).1]
    exact hU _ p.1.2
  choose f hf using fun p => mem_range_push hval hc (Γ' p) ⟨⟨proj (Γ' p), hmem p⟩, rfl⟩
  refine ⟨⟨f, he.isInducing.continuous_iff.2 (Γ'.continuous.congr fun p => (hf p).symm)⟩,
    fun p => ⟨?_, fun i => ?_⟩⟩
  · exact (congrArg (fun r => r.1.1) (hf p)).trans (hΓ' p).1
  · refine (vec_push_subtypeVal (f p) i).symm.trans ?_
    rw [hf]
    exact congrArg (fun t : TangentBundle (𝓡∂ 4) W => (t.2 : EuclideanSpace ℝ (Fin 4)))
      ((hΓ' p).2 i)

/-- A family of frames over the image of an embedded open subset of `ℝ⁴` is carried from it. -/
theorem exists_lift_carriedFrames (hO : IsOpen O) (hb : ContMDiffOn (𝓡 4) (𝓡∂ 4) 1 b O)
    (hor : ∀ x ∈ O, (Manifold.Orientation.euclidean 4).PreservesAt oW b x)
    (he : IsEmbedding fun x : O => b x) {K : Type*} [TopologicalSpace K]
    (Δ : C(K, OrientedFrameBundle oW)) (hΔ : ∀ k, proj (Δ k) ∈ b '' O) :
    ∃ (y : C(K, O)) (w : C(K, ClosedBall.PositiveFrames 4)), ∀ k, (Δ k).1.1 = b (y k) ∧
      ∀ i, (vec (Δ k) i : EuclideanSpace ℝ (Fin 4)) =
        mfderiv (𝓡 4) (𝓡∂ 4) b (y k) ((w k).1 (finCongr finrank_euclideanSpace_fin i)) := by
  let V : Opens (EuclideanSpace ℝ (Fin 4)) := ⟨O, hO⟩
  have hv : ContMDiff (𝓡 4) (𝓡 4) 1 (Subtype.val : V → EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_subtype_val
  have hvo := (Manifold.Orientation.euclidean 4).restrictOpens_preserves V
  have hbd : ∀ x : V, MDifferentiableAt (𝓡 4) (𝓡∂ 4) b x := fun x =>
    ((hb x x.2).contMDiffAt (hO.mem_nhds x.2)).mdifferentiableAt one_ne_zero
  have hc : ContMDiff (𝓡 4) (𝓡∂ 4) 1 fun x : V => b x := hb.comp_contMDiff hv fun x => x.2
  have hp : ((Manifold.Orientation.euclidean 4).restrictOpens V).Preserves oW fun x : V => b x :=
    fun x => (hor x x.2).comp (hvo x) (hbd x) (hv.mdifferentiableAt one_ne_zero)
  choose f hf using fun k => mem_range_push hp hc (Δ k) (by
    obtain ⟨x, hx, hxk⟩ := hΔ k
    exact ⟨⟨x, hx⟩, hxk⟩)
  have hfc : Continuous f := (isEmbedding_push hp hc he).isInducing.continuous_iff.2
    (Δ.continuous.congr fun k => (hf k).symm)
  refine ⟨⟨fun k => (f k).1.1, continuous_fst.comp (continuous_subtype_val.comp hfc)⟩,
    ⟨fun k => ((euclideanFrames 4).symm (push hvo hv (f k))).2, by fun_prop⟩,
    fun k => ⟨(congrArg (fun r => r.1.1) (hf k)).symm, fun i => ?_⟩⟩
  have h1 : (vec (push hvo hv (f k)) i : EuclideanSpace ℝ (Fin 4)) =
      mfderiv (𝓡 4) (𝓡 4) (Subtype.val : V → EuclideanSpace ℝ (Fin 4)) (f k).1.1 (vec (f k) i) :=
    vec_pushMap _ _
  have h2 : (vec (Δ k) i : EuclideanSpace ℝ (Fin 4)) =
      mfderiv (𝓡 4) (𝓡∂ 4) (fun x : V => b x) (f k).1.1 (vec (f k) i) :=
    (congrArg (fun r : OrientedFrameBundle oW => (vec r i : EuclideanSpace ℝ (Fin 4)))
      (hf k)).symm.trans (vec_pushMap _ _)
  have h3 := mfderiv_comp (f k).1.1 (hbd (f k).1.1)
    (hv.mdifferentiableAt (x := (f k).1.1) one_ne_zero)
  refine h2.trans ((congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
    L (vec (f k) i)) h3).trans ?_)
  exact congrArg (mfderiv (𝓡 4) (𝓡∂ 4) b ((f k).1.1 : EuclideanSpace ℝ (Fin 4))) h1.symm

/-- The carried frames turn with the frames of `ℝ⁴`. -/
theorem comp_sliceRight_rotationLoop
    {P : C(O × ClosedBall.PositiveFrames 4, OrientedFrameBundle (oW.restrictOpens U))}
    (hP : ∀ p, ((P p).1.1 : W) = b p.1 ∧ ∀ i, (vec (P p) i : EuclideanSpace ℝ (Fin 4)) =
      mfderiv (𝓡 4) (𝓡∂ 4) b p.1 (p.2.1 (finCongr finrank_euclideanSpace_fin i)))
    (y : O) (w : ClosedBall.PositiveFrames 4) {i j : Fin 4} (h : i ≠ j) :
    P.comp ((sliceRight y).comp (ClosedBall.PositiveFrames.rotationLoop w i j h)) =
      rotationLoop (P (y, w)) (finCongr finrank_euclideanSpace_fin.symm i)
        (finCongr finrank_euclideanSpace_fin.symm j) ((finCongr _).injective.ne h) := by
  refine ContinuousMap.ext fun z => eq_of_forall_vec_eq _ _ ?_ fun l => ?_
  · exact Subtype.ext ((hP _).1.trans (hP (y, w)).1.symm)
  · let k := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm
    let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (𝓡 4) (𝓡∂ 4) b (y : EuclideanSpace ℝ (Fin 4))
    let v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) → EuclideanSpace ℝ (Fin 4) := vec (P (y, w))
    have hv : ∀ l, v (k l) = L (w.1 l) := fun l => (hP (y, w)).2 (k l)
    refine ((hP _).2 l).trans ?_
    obtain ⟨l, rfl⟩ := k.surjective l
    show L (if l = i then (z : ℂ).re • w.1 i + (z : ℂ).im • w.1 j
        else if l = j then -(z : ℂ).im • w.1 i + (z : ℂ).re • w.1 j else w.1 l) =
      if k l = k i then (z : ℂ).re • v (k i) + (z : ℂ).im • v (k j)
        else if k l = k j then -(z : ℂ).im • v (k i) + (z : ℂ).re • v (k j) else v (k l)
    simp only [k.injective.eq_iff, hv]
    split_ifs <;> simp

variable [ConnectedSpace U] {q : OrientedFrameBundle (oW.restrictOpens U)}

/-- **The values of a spin structure on carried frames.**  On a loop of frames with the points `x`
and the vectors `w` the value is the product of the values of a cocycle on `x` and of the sign of
the loop `w` of positive frames. -/
theorem exists_isCocycleOn_forall_apply_eq (hO : IsOpen O) (hOc : IsPathConnected O)
    (hb : ContMDiffOn (𝓡 4) (𝓡∂ 4) 1 b O)
    (hor : ∀ x ∈ O, (Manifold.Orientation.euclidean 4).PreservesAt oW b x)
    (hU : ∀ x ∈ O, b x ∈ U) (s : SpinStructureB (oW.restrictOpens U) q)
    (w₀ : ClosedBall.PositiveFrames 4) :
    ∃ (Φ : ∀ x y : EuclideanSpace ℝ (Fin 4), Path x y → ℤˣ)
      (ξ : FundamentalGroup (ClosedBall.PositiveFrames 4) w₀ →* ℤˣ), IsCocycleOn O Φ ∧
      (∀ w i j h g, RepresentsLoop g (ClosedBall.PositiveFrames.rotationLoop w i j h) →
        ξ g = -1) ∧
      ∀ (x : C(Circle, O)) (w : C(Circle, ClosedBall.PositiveFrames 4))
        (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U))),
        (∀ z, ((δ z).1.1 : W) = b (x z) ∧ ∀ i, (vec (δ z) i : EuclideanSpace ℝ (Fin 4)) =
          mfderiv (𝓡 4) (𝓡∂ 4) b (x z) ((w z).1 (finCongr finrank_euclideanSpace_fin i))) →
        ∀ g g', RepresentsLoop g δ → RepresentsLoop g' w →
          s.1 g = Φ _ _ ((circleLoop x).map continuous_subtype_val) * ξ g' := by
  obtain ⟨P, hP⟩ := exists_carriedFrames hO hb hor hU
  obtain ⟨x₀, hx₀⟩ := hOc.nonempty
  let y : O := ⟨x₀, hx₀⟩
  obtain ⟨e⟩ := OrientedFrameBundle.joined q (P (y, w₀))
  let ζ : FundamentalGroup (O × ClosedBall.PositiveFrames 4) (y, w₀) →* ℤˣ :=
    s.1.comp ((fundamentalGroupMulEquivOfPath e).symm.toMonoidHom.comp (FundamentalGroup.map P _))
  have hζ : ∀ (γ : C(Circle, O × ClosedBall.PositiveFrames 4)) u g, RepresentsLoop u γ →
      RepresentsLoop g (P.comp γ) → s.1 g = ζ u := fun γ u g hu hg => by
    have h1 : RepresentsLoop ((fundamentalGroupMulEquivOfPath e).symm (FundamentalGroup.map P _ u))
        (P.comp γ) := (representsLoop_mulEquivOfPath_iff e).1 (by
      rw [MulEquiv.apply_symm_apply]
      exact hu.map P)
    exact hg.map_eq s.1 h1
  let m := (prodMulEquiv y w₀).symm.toMonoidHom
  obtain ⟨Φ, hΦ, hval⟩ := exists_isCocycleOn_forall_representsLoop hOc hx₀
    (ζ.comp (m.comp (MonoidHom.inl _ _)))
  have hOp : PathConnectedSpace O := isPathConnected_iff_pathConnectedSpace.1 hOc
  have hFr : PathConnectedSpace (OrientedFrameBundle (oW.restrictOpens U)) :=
    ⟨⟨q⟩, fun p p' => OrientedFrameBundle.joined p p'⟩
  refine ⟨Φ, ζ.comp (m.comp (MonoidHom.inr _ _)), hΦ, fun w i j h g hg => ?_,
    fun x w δ hδ g g' hg hg' => ?_⟩
  · obtain ⟨u, hu⟩ := exists_representsLoop q (P.comp ((sliceRight y).comp
        (ClosedBall.PositiveFrames.rotationLoop w i j h)))
    have h1 := hζ _ _ u (hg.map (sliceRight y)) hu
    have h2 : m (1, g) = FundamentalGroup.map (sliceRight y) w₀ g :=
      (prodMulEquiv _ _).injective (((prodMulEquiv _ _).apply_symm_apply _).trans
        (prodMulEquiv_map_inr _ _ g).symm)
    refine (congrArg ζ h2).trans (h1.symm.trans ?_)
    rw [comp_sliceRight_rotationLoop hP] at hu
    exact s.2 _ _ _ _ u hu
  · have hPδ : P.comp (x.prodMk w) = δ := ContinuousMap.ext fun z => eq_of_forall_vec_eq _ _
      (Subtype.ext ((hP _).1.trans (hδ z).1.symm)) fun i => ((hP _).2 i).trans ((hδ z).2 i).symm
    obtain ⟨a, ha⟩ := exists_representsLoop y x
    have h1 := hζ _ _ g (representsLoop_prodMk ha hg') (hPδ.symm ▸ hg)
    have h2 : (prodMulEquiv y w₀).symm (a, g') = m (a, 1) * m (1, g') := by
      rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
      rfl
    rw [hval x a ha, h1, h2, map_mul]
    rfl

/-- **A spin structure read in a ball.**  The cocycle `Φ` gives the values on the loops of frames
with constant vectors, up to homotopy; on the frames that consist of the position vector and of a
loop of frames of the 3-sphere the value is the product of `Φ` and of the spin structure of the
sphere. -/
theorem exists_isCocycleOn_forall_boundaryVectors (hO : IsOpen O) (hOc : IsPathConnected O)
    (hb : ContMDiffOn (𝓡 4) (𝓡∂ 4) 1 b O)
    (hor : ∀ x ∈ O, (Manifold.Orientation.euclidean 4).PreservesAt oW b x)
    (hU : ∀ x ∈ O, b x ∈ U) (s : SpinStructureB (oW.restrictOpens U) q) :
    ∃ Φ : ∀ x y : EuclideanSpace ℝ (Fin 4), Path x y → ℤˣ, IsCocycleOn O Φ ∧
      (∀ (x : C(Circle, O)) (w : C(Circle, ClosedBall.PositiveFrames 4))
        (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U))), w.Nullhomotopic →
        (∀ z, ((δ z).1.1 : W) = b (x z) ∧ ∀ i, (vec (δ z) i : EuclideanSpace ℝ (Fin 4)) =
          mfderiv (𝓡 4) (𝓡∂ 4) b (x z) ((w z).1 (finCongr finrank_euclideanSpace_fin i))) →
        ∀ g, RepresentsLoop g δ → s.1 g = Φ _ _ ((circleLoop x).map continuous_subtype_val)) ∧
      ∀ (x : C(Circle, O)) (c : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
        (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U))),
        (∀ z, ((δ z).1.1 : W) = b (x z) ∧ ∀ i, (vec (δ z) i : EuclideanSpace ℝ (Fin 4)) =
          mfderiv (𝓡 4) (𝓡∂ 4) b (x z)
            (ClosedBall.boundaryVectors 3 (c z) (finCongr finrank_euclideanSpace_fin i))) →
        ∀ g, RepresentsLoop g δ → ∀ (q₀ : OrientedFrameBundle (sphereOrientation 3))
          (σ₀ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀ →* ℤˣ),
          IsGeneralisedSpinClass (-1) σ₀ → ∀ u, RepresentsLoop u c →
            s.1 g = Φ _ _ ((circleLoop x).map continuous_subtype_val) * σ₀ u := by
  have hS := connectedSpace_sphere 3
  obtain ⟨p₀, -⟩ := OrientedFrameBundle.exists_proj_eq (sphereOrientation 3) (by simp)
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let v : C(OrientedFrameBundle (sphereOrientation 3), ClosedBall.PositiveFrames 4) :=
    ⟨fun p => ⟨ClosedBall.boundaryVectors 3 p, ClosedBall.boundaryVectors_mem p⟩,
      (ClosedBall.continuous_boundaryVectors 3).subtype_mk _⟩
  obtain ⟨Φ, ξ, hΦ, hξ, hval⟩ := exists_isCocycleOn_forall_apply_eq hO hOc hb hor hU s (v p₀)
  refine ⟨Φ, hΦ, fun x w δ hw hδ g hg => ?_, fun x c δ hδ g hg q₀ σ₀ hσ₀ u hu => ?_⟩
  · have := pathConnectedSpace_positiveFrames 4
    obtain ⟨g', hg'⟩ := exists_representsLoop (v p₀) w
    have h1 : ξ g' = 1 := by rw [hg'.eq_one_iff_nullhomotopic.2 hw, map_one ξ]
    rw [hval x w δ hδ g g' hg hg', h1, mul_one]
  · have : PathConnectedSpace (OrientedFrameBundle (sphereOrientation 3)) :=
      ⟨⟨p₀⟩, fun p p' => OrientedFrameBundle.joined p p'⟩
    obtain ⟨u', hu'⟩ := exists_representsLoop p₀ c
    let σ : GeneralisedSpinStructure (sphereOrientation 3) p₀ (-1 : ℤˣ) :=
      ⟨ξ.comp (FundamentalGroup.map v p₀), fun p i j h g hg => by
        refine hξ (v p) (finCongr finrank_euclideanSpace_fin i).succ
          (finCongr finrank_euclideanSpace_fin j).succ
          (fun h' => h ((finCongr _).injective (Fin.succ_injective _ h'))) _ ?_
        convert hg.map v using 1
        exact ContinuousMap.ext fun z => Subtype.ext
          (ClosedBall.boundaryVectors_rotationLoop p i j h z).symm⟩
    rw [← Kirby.SurgeryMeridianSanity.apply_eq_of_sphere (by decide) σ hσ₀ hu' hu]
    exact hval x (v.comp c) δ hδ g _ hg (hu'.map v)

/-- Over a convex set a spin structure has the values of the spin structure of the 3-sphere on the
frames that consist of the position vector and of a loop of frames of the sphere. -/
theorem apply_eq_of_convex (hO : IsOpen O) (hOc : Convex ℝ O)
    (hb : ContMDiffOn (𝓡 4) (𝓡∂ 4) 1 b O)
    (hor : ∀ x ∈ O, (Manifold.Orientation.euclidean 4).PreservesAt oW b x)
    (hU : ∀ x ∈ O, b x ∈ U) (s : SpinStructureB (oW.restrictOpens U) q) {x : C(Circle, O)}
    {c : C(Circle, OrientedFrameBundle (sphereOrientation 3))}
    {δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U))}
    (hδ : ∀ z, ((δ z).1.1 : W) = b (x z) ∧ ∀ i, (vec (δ z) i : EuclideanSpace ℝ (Fin 4)) =
      mfderiv (𝓡 4) (𝓡∂ 4) b (x z)
        (ClosedBall.boundaryVectors 3 (c z) (finCongr finrank_euclideanSpace_fin i)))
    {g : FundamentalGroup (OrientedFrameBundle (oW.restrictOpens U)) q} (hg : RepresentsLoop g δ)
    {q₀ : OrientedFrameBundle (sphereOrientation 3)}
    {σ₀ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀ →* ℤˣ}
    (hσ₀ : IsGeneralisedSpinClass (-1) σ₀)
    {u : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀}
    (hu : RepresentsLoop u c) : s.1 g = σ₀ u := by
  obtain ⟨Φ, hΦ, -, hval⟩ := exists_isCocycleOn_forall_boundaryVectors hO
    (hOc.isPathConnected ⟨_, (x 1).2⟩) hb hor hU s
  rw [hval x c δ hδ g hg q₀ σ₀ hσ₀ u hu, hΦ.eq_one_of_convex hOc subset_rfl _ fun t => (x _).2,
    one_mul]

end FurtherNotions.SpinSurface
