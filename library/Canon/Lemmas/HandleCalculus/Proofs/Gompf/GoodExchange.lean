/-
Surgery on good circle tubes about contractible circles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.GoodNull
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SumTurns
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ThickExchange
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Good
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.LoopPlanes

/-!
# Surgery on good circles

Let no turn bound in a connected closed four-manifold.  The surgery on a good tube about a
contractible circle is the connected sum with a product of two spheres.  Positive local
diffeomorphisms into another such manifold keep goodness, so the surgery does not change it for the
other circles.

## Main results

* `HandleCalculus.Wall.IsCircleTube.isGoodNull_comp_iff`: goodness is kept by local diffeomorphisms.
* `HandleCalculus.Wall.IsExchange.isGoodNull_comp_iff`: the surgery keeps it for other tubes.
* `HandleCalculus.Wall.IsExchange.isGoodNull`: tubes with a sum for surgery are good.
* `HandleCalculus.Wall.IsCircleTube.IsGoodNull.exists_exchange`: the surgery on a good tube.
-/

open Set Function Filter Topology Canon
open BordismB (IsSphereProductSum)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z M : ClosedFour} {T U : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h k : Z.carrier → M.carrier} {O : Set Z.carrier}

private theorem hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin

/-- **Pushed frames.**  If no turn bounds, a positive local diffeomorphism of an open set keeps
apart the closed curves of frames which are contractible and those which are not, the feet being
contractible in the set. -/
theorem nullhomotopic_pushOn_iff [ConnectedSpace Z.carrier] [ConnectedSpace M.carrier]
    {z : Z.carrier} (hz : ¬TurnBounds univ z) {m : M.carrier} (hm : ¬TurnBounds univ m)
    (hO : IsOpen O) (hd : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 k O)
    (hp : ∀ x ∈ O, Z.orientation.PreservesAt M.orientation k x)
    {γ : C(Circle, ↥(framesOn Z.orientation O))}
    (hγ : ((footOn Z.orientation O).comp γ).Nullhomotopic) :
    ((frameIncl M.orientation univ).comp
      ((pushOn k hO hd hp (mapsTo_univ k O)).comp γ)).Nullhomotopic ↔
      ((frameIncl Z.orientation O).comp γ).Nullhomotopic := by
  rcases nullhomotopic_or_isPlaneTurn hE hγ with hn | ⟨δ, hδ, hγδ⟩
  · exact iff_of_true ((hn.comp_right _).comp_right _) (hn.comp_right _)
  · exact iff_of_false
      (fun ⟨y, hy⟩ => not_nullhomotopic_of_isPlaneTurn hm
        (isPlaneTurn_pushOn hO hd hp (mapsTo_univ k O) hδ)
        ⟨y, ((ContinuousMap.Homotopic.refl _).comp
          ((ContinuousMap.Homotopic.refl _).comp hγδ.symm)).trans hy⟩)
      fun ⟨y, hy⟩ => not_nullhomotopic_of_isPlaneTurn hz hδ
        ⟨y, ((ContinuousMap.Homotopic.refl _).comp hγδ.symm).trans hy⟩

/-- **Local diffeomorphisms keep goodness.** -/
theorem IsCircleTube.isGoodNull_comp_iff [ConnectedSpace Z.carrier] [ConnectedSpace M.carrier]
    {z : Z.carrier} (hz : ¬TurnBounds univ z) {m : M.carrier} (hm : ¬TurnBounds univ m)
    (hU : IsCircleTube Z U) (hkU : IsCircleTube M (k ∘ U)) (hO : IsOpen O)
    (hk : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ k x ∧
      Z.orientation.PreservesAt M.orientation k x)
    (c : C(Circle, ↥O)) (hc : ∀ θ, (c θ : Z.carrier) = U (0, θ)) (hn : c.Nullhomotopic) :
    hkU.IsGoodNull ↔ hU.IsGoodNull := by
  have hd : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 k O := fun x hx =>
    ((hk x hx).1.contMDiffAt.of_le (by simp)).contMDiffWithinAt
  have hUO : ∀ θ, U (0, θ) ∈ O := fun θ => hc θ ▸ (c θ).2
  have h1 := nullhomotopic_pushOn_iff hz hm hO hd (fun x hx => (hk x hx).2)
    (γ := hU.frameLoop hUO) (by
      convert hn using 1
      exact ContinuousMap.ext fun θ => Subtype.ext (hc θ).symm)
  have h2 : (pushOn k hO hd (fun x hx => (hk x hx).2) (mapsTo_univ k O)).comp (hU.frameLoop hUO) =
      hkU.frameLoop fun _ => mem_univ _ := by
    refine ContinuousMap.ext fun θ => Subtype.ext (Subtype.ext (funext fun i => ?_))
    exact (tangentMap_comp_at ((coreLoop θ).1.1 i)
      ((hk _ (hUO θ)).1.contMDiffAt.mdifferentiableAt (by simp))
      (hU.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))).symm
  rw [h2] at h1
  refine and_congr (iff_of_true ?_ ?_) (not_congr h1)
  · convert hn.comp_right (⟨O.domRestrict k, continuousOn_iff_continuous_domRestrict.1
      hd.continuousOn⟩ : C(↥O, M.carrier)) using 1
    exact ContinuousMap.ext fun θ => (congrArg k (hc θ)).symm
  · convert hn.comp_right (⟨Subtype.val, continuous_subtype_val⟩ : C(↥O, Z.carrier)) using 1
    exact ContinuousMap.ext fun θ => (hc θ).symm

/-- Closed curves off the core of a circle tube are contractible there if they are so in the
manifold. -/
theorem IsCircleTube.nullhomotopic_off_core [ConnectedSpace Z.carrier] (hT : IsCircleTube Z T) :
    ∀ {γ : C(Circle, ↥(circleCore T)ᶜ)}, ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(circleCore T)ᶜ, Z.carrier)).comp γ).Nullhomotopic → γ.Nullhomotopic := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) Z.carrier
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  rw [← FurtherTheorems.StableTheory.range_coreMap]
  exact fun {_} hγ =>
    FurtherTheorems.StableTheory.nullhomotopic_off_core (by simp) hT.isOpenEmbedding hγ

/-- **The surgery keeps the goodness of the other tubes.** -/
theorem IsExchange.isGoodNull_comp_iff [ConnectedSpace Z.carrier] [ConnectedSpace M.carrier]
    (e : IsExchange Z M T F h) {z : Z.carrier} (hz : ¬TurnBounds univ z) {m : M.carrier}
    (hm : ¬TurnBounds univ m) (hU : IsCircleTube Z U) (hUT : ∀ θ, U (0, θ) ∉ circleCore T)
    (hhU : IsCircleTube M (h ∘ U)) (hn : hU.coreMap.Nullhomotopic) :
    hhU.IsGoodNull ↔ hU.IsGoodNull :=
  hU.isGoodNull_comp_iff hz hm hhU e.circleTube.isClosed_core.isOpen_compl
    (fun x hx => ⟨e.isLocalDiffeomorphAt x hx, e.preservesAt x hx⟩)
    ⟨fun θ => ⟨U (0, θ), hUT θ⟩, hU.coreMap.continuous.subtype_mk hUT⟩ (fun _ => rfl)
    (e.circleTube.nullhomotopic_off_core hn)

/-- **Tubes with a surgery in which no turn bounds are good.** -/
theorem IsExchange.isGoodNull [ConnectedSpace Z.carrier] [ConnectedSpace M.carrier]
    (e : IsExchange Z M T F h) {z : Z.carrier} (hz : ¬TurnBounds univ z) {m : M.carrier}
    (hm : ¬TurnBounds univ m) (hn : e.circleTube.coreMap.Nullhomotopic) :
    e.circleTube.IsGoodNull := by
  have hT := e.circleTube
  refine ⟨hn, fun hf => ?_⟩
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : PathConnectedSpace ↥(range T) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_range hT.isOpenEmbedding.continuous)
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace SphereModel := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace ↥(range F) :=
    e.sphereTube.isOpenEmbedding.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  -- the frames along the parallel are contractible in the manifold
  let γ := hT.parallelLoop
  let γT : C(Circle, ↥(framesOn Z.orientation (range T))) :=
    ⟨fun θ => ⟨(γ θ).1, mem_range_self _⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  obtain ⟨v, -, hv⟩ := exists_isTurnOdd_nullhomotopic (hT.nullhomotopic_of_range hn) hz
  have h1 := (hv γT).1 ((congrArg v (hT.closedCurveClass_frameLoop_eq_parallel mem_range_self
    (γ := γT) fun _ => rfl)).symm.trans ((hv _).2 hf))
  -- so are those in the surgery
  have hO := hT.isClosed_core.isOpen_compl
  have hd : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 h (circleCore T)ᶜ := fun x hx =>
    ((e.isLocalDiffeomorphAt x hx).contMDiffAt.of_le (by simp)).contMDiffWithinAt
  let push := pushOn h hO hd e.preservesAt (mapsTo_univ h _)
  have h2 := (nullhomotopic_pushOn_iff hz hm hO hd e.preservesAt (γ := γ) (hT.nullhomotopic_off_core
      (hT.nullhomotopic_of_range hn ((footOn Z.orientation (range T)).comp γT)))).2 h1
  -- but they turn once over a disc
  obtain ⟨w, hw, hw0⟩ := exists_isTurnOdd_nullhomotopic (S := range F) (fun δ =>
    (show δ.Nullhomotopic from
      ⟨_, homotopic_of_simplyConnected _ (.const _ (δ 1))⟩).comp_right _) hm
  let γF : C(Circle, ↥(framesOn M.orientation (range F))) :=
    ⟨fun θ => ⟨(push (γ θ)).1, _, (e.map_tube _ parallelPoint_ne_zero θ).symm⟩,
      (continuous_subtype_val.comp (push.continuous.comp γ.continuous)).subtype_mk _⟩
  exact one_ne_zero ((e.apply_parallel e.sphereTube.isOpenEmbedding.isOpen_range
    (fun _ => mem_range_self _) hw γF fun _ _ => rfl).symm.trans ((hw0 γF).2 h2))

/-- **The surgery on a good tube** about a contractible circle is a sum with `S² × S²` if no turn
bounds. -/
theorem IsCircleTube.IsGoodNull.exists_exchange [ConnectedSpace Z.carrier] {hT : IsCircleTube Z T}
    (hg : hT.IsGoodNull) (hZ : ∀ z : Z.carrier, ¬TurnBounds univ z) :
    ∃ (W : ClosedFour) (G : SphereModel → W.carrier) (k : Z.carrier → W.carrier),
      IsSphereProductSum Z W ∧ IsExchange Z W T G k := by
  obtain ⟨x, hx⟩ := exists_isInteriorPoint Z
  obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum Z hx
  have := hW.connectedSpace
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) Z.carrier
  obtain ⟨B, Q, Q₂, -, -, hQ⟩ := exists_planesModel
  obtain ⟨T₀, F₀, h₀, W', F₀', h₀', i, e, -, -, hi, hTi⟩ := exists_smallTube_ball hW hQ
  have hn₀ := e.circleTube.nullhomotopic_of_ball hi hTi
  have hg₀ := e.isGoodNull (hZ x) (not_turnBounds_sphereProductSum hW hZ (h₀ x)) hn₀
  obtain ⟨y, hy⟩ := hg.1
  obtain ⟨z, hz⟩ := hn₀
  obtain ⟨Φ, ε, hΦ, hε, hcase⟩ := e.circleTube.exists_isotopy_pair_of_homotopic hT
    (hy.trans ((ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined y z)).trans hz.symm))
  rcases hcase with heq | heq
  · obtain ⟨_, k, hk⟩ := e.exists_of_eq_near (Φ 1).symm (hΦ.preserves 1).diffeomorph_symm hε
      (symm_eq_near heq)
    obtain ⟨G, hG⟩ := hk.exists_of_thin hT hε
    exact ⟨W, G, k, hW, hG⟩
  · exact absurd hg₀ ((e.circleTube.isGoodNull_twist_iff (hZ x) ⟨z, hz⟩).1
      ((e.circleTube.twist.isGoodNull_congr (hT.comp_isotopy hΦ 1) hε fun p hp => heq p hp).1
        ((hT.isGoodNull_comp_isotopy hΦ 1).2 hg)))

end HandleCalculus.Wall
