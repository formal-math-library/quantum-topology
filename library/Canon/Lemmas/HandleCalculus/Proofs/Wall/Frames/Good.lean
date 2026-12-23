/-
Good circle tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Even
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Link
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes
import Canon.Other.Proofs.Lemmas.Topology.CircleHom

/-!
# Good circle tubes

A circle tube of a spin manifold is good if the spin structure is one on the frames along it, the
normal coordinate vectors followed by the velocity.  An exchange of a tube with a spin manifold
shows that the tube is good, the parallel being a turn about the sphere.  So in a simply connected
manifold of even form the good tubes are those with surgery a sum with `S² × S²`.

## Main definitions

* `HandleCalculus.Wall.IsCircleTube.IsGood`: the good tubes.

## Main results

* `HandleCalculus.Wall.IsCircleTube.isGood_twist_iff`: the twist changes goodness.
* `HandleCalculus.Wall.IsExchange.apply_parallel`: the value of an exchange on the parallel.
* `HandleCalculus.Wall.IsExchange.isGood`: a tube with spin surgery is good.
* `HandleCalculus.Wall.IsCircleTube.IsGood.exists_exchange`: the surgery on a good tube.
-/

open Set Function Filter Topology Module Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z M : ClosedFour} {T T' : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier}

/-- A circle tube is good if some class modulo two on the frames which is one on every turn is one
on the frames along the tube. -/
def IsCircleTube.IsGood (hT : IsCircleTube Z T) : Prop :=
  ∃ u : singularHomology 1 ↥(framesOn Z.orientation univ) →+ ZMod 2, IsTurnOdd u ∧
    u (closedCurveClass (hT.frameLoop (B := univ) fun _ => mem_univ _)) = 1

/-- A simply connected manifold has one class which is one on all turns. -/
theorem IsTurnOdd.eq_univ [SimplyConnectedSpace Z.carrier]
    {u v : singularHomology 1 ↥(framesOn Z.orientation univ) →+ ZMod 2} (hu : IsTurnOdd u)
    (hv : IsTurnOdd v) : u = v := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have : SimplyConnectedSpace ↥(univ : Set Z.carrier) :=
    (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨x⟩ : Nonempty Z.carrier := inferInstance
  obtain ⟨p, -⟩ := Manifold.OrientedFrameBundle.exists_proj_eq Z.orientation
    (by rw [hE]; norm_num) x
  let p₀ : ↥(framesOn Z.orientation univ) :=
    ⟨Manifold.OrientedFrameBundle.otherHomeomorph hE p, trivial⟩
  refine hu.eq_of_subsingleton hE p₀
    (fun δ => addMonoidHom_ext_closedCurveClass fun γ => ?_) hv
  rw [closedCurveClass_eq_zero, map_zero, map_zero]

/-- The class is one on a good tube. -/
theorem IsCircleTube.IsGood.apply_eq_one [SimplyConnectedSpace Z.carrier]
    {hT : IsCircleTube Z T} (hg : hT.IsGood)
    {u : singularHomology 1 ↥(framesOn Z.orientation univ) →+ ZMod 2} (hu : IsTurnOdd u) :
    u (closedCurveClass (hT.frameLoop (B := univ) fun _ => mem_univ _)) = 1 := by
  obtain ⟨v, hv, hv1⟩ := hg
  rwa [hu.eq_univ hv]

/-- Goodness is seen near the core. -/
theorem IsCircleTube.isGood_congr (hT : IsCircleTube Z T) (hT' : IsCircleTube Z T') {ε : ℝ}
    (hε : 0 < ε) (h : ∀ p : CircleModel, ‖p.1‖ ≤ ε → T' p = T p) : hT'.IsGood ↔ hT.IsGood := by
  have hgerm : ∀ θ : Circle, T' =ᶠ[𝓝 (((0 : EuclideanSpace ℝ (Fin 3)), θ) : CircleModel)] T :=
    fun θ => by
    filter_upwards [(continuous_norm.comp continuous_fst).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show ‖((0 : EuclideanSpace ℝ (Fin 3)), θ).1‖ < ε by simpa))] with p hp
    exact h p (le_of_lt hp)
  simp only [IsGood, hT.frameLoop_congr hT' (fun _ => mem_univ _) (fun _ => mem_univ _) hgerm]

/-- **Goodness is kept by ambient isotopies.** -/
theorem IsCircleTube.isGood_comp_isotopy (hT : IsCircleTube Z T) {U : Set Z.carrier}
    {Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier} (hΦ : IsAmbientIsotopy Z U Φ) :
    (hT.comp_isotopy hΦ 1).IsGood ↔ hT.IsGood := by
  have hval : ∀ u : singularHomology 1 ↥(framesOn Z.orientation univ) →+ ZMod 2,
      u (closedCurveClass ((hT.comp_isotopy hΦ 1).frameLoop (B := univ) fun _ => mem_univ _)) =
        u (closedCurveClass (hT.frameLoop (B := univ) fun _ => mem_univ _)) := fun u =>
    hΦ.apply_moveFrames isOpen_univ (subset_univ U) u 1 fun θ =>
      (hT.pushOn_frameLoop (hT.comp_isotopy hΦ 1) isOpen_univ (Φ 1).contMDiff
        (fun x _ => hΦ.preserves 1 x) (hΦ.mapsTo (subset_univ U) 1) _ _ rfl θ).symm
  simp only [IsGood, hval]

/-- **The twist changes goodness** in a simply connected spin manifold. -/
theorem IsCircleTube.isGood_twist_iff [SimplyConnectedSpace Z.carrier] (hT : IsCircleTube Z T)
    (hsp : IsSpinOn Z.orientation univ) : hT.twist.IsGood ↔ ¬hT.IsGood := by
  obtain ⟨u, hu⟩ := hsp
  have h := hu.apply_frameLoop_twist isOpen_univ hT (fun _ => mem_univ _) fun _ => mem_univ _
  constructor
  · intro h' hg
    rw [h'.apply_eq_one hu, hg.apply_eq_one hu] at h
    exact one_ne_zero ((add_eq_left).1 h.symm)
  · intro hn
    refine ⟨u, hu, h.trans ?_⟩
    have hne : u (closedCurveClass (hT.frameLoop (B := univ) fun _ => mem_univ _)) ≠ 1 :=
      fun h1 => hn ⟨u, hu, h1⟩
    generalize u (closedCurveClass (hT.frameLoop (B := univ) fun _ => mem_univ _)) = a at hne
    revert a
    decide

/-- The complement of the core of a circle tube of a connected manifold is path connected. -/
theorem IsCircleTube.isPathConnected_compl_core [PathConnectedSpace Z.carrier]
    (hT : IsCircleTube Z T) : IsPathConnected (circleCore T)ᶜ := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  refine isPathConnected_of_isOpen_union_of_inter hT.isClosed_core.isOpen_compl hT.isOpen_range
    (eq_univ_of_forall fun z => ?_) ?_
  · by_cases hz : z ∈ circleCore T
    · exact Or.inr (image_subset_range _ _ hz)
    · exact Or.inl hz
  · have hset : (circleCore T)ᶜ ∩ range T = T '' ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ ×ˢ univ) := by
      ext z
      constructor
      · rintro ⟨hz, p, rfl⟩
        exact ⟨p, ⟨mt hT.mem_core_iff.2 hz, trivial⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨mt hT.mem_core_iff.1 hp.1, p, rfl⟩
    rw [hset]
    exact ((isPathConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).prod
      isPathConnected_univ).image hT.isLocalDiffeomorph.contMDiff.continuous

/-- The frames along the parallel of a circle tube, which lie off its core. -/
def IsCircleTube.parallelLoop (hT : IsCircleTube Z T) :
    C(Circle, ↥(framesOn Z.orientation (circleCore T)ᶜ)) :=
  ⟨fun θ => ⟨(hT.pushModel isOpen_univ (mapsTo_univ T univ)
      ⟨Manifold.OrientedFrameBundle.otherHomeomorph finrank_circleModel
        (modelFrame (parallelPoint, θ)), trivial⟩).1,
      fun hc => parallelPoint_ne_zero (hT.mem_core_iff.1 hc)⟩,
    (continuous_subtype_val.comp ((hT.pushModel isOpen_univ (mapsTo_univ T univ)).continuous.comp
      (by fun_prop))).subtype_mk _⟩

/-- The frames along the core have the class of those along the parallel, over an open set holding
the tube. -/
theorem IsCircleTube.closedCurveClass_frameLoop_eq_parallel (hT : IsCircleTube Z T)
    {O : Set Z.carrier} (hTO : ∀ p, T p ∈ O)
    {γ : C(Circle, ↥(framesOn Z.orientation O))} (hγ : ∀ θ, (γ θ).1 = (hT.parallelLoop θ).1) :
    closedCurveClass (hT.frameLoop (B := O) fun θ => hTO (0, θ)) = closedCurveClass γ := by
  let P : C(CircleModel, ↥(framesOn Z.orientation O)) :=
    (hT.pushModel isOpen_univ fun p _ => hTO p).comp
      ⟨fun x => ⟨Manifold.OrientedFrameBundle.otherHomeomorph finrank_circleModel (modelFrame x),
        trivial⟩, by fun_prop⟩
  exact closedCurveClass_eq_of_homotopic
    ⟨⟨P.comp ⟨fun x : unitInterval × Circle => ((x.1 : ℝ) • parallelPoint, x.2), by fun_prop⟩,
      fun θ => by
        show P (((0 : unitInterval) : ℝ) • parallelPoint, θ) = _
        rw [Set.Icc.coe_zero, zero_smul]
        rfl,
      fun θ => by
        show P (((1 : unitInterval) : ℝ) • parallelPoint, θ) = _
        rw [Set.Icc.coe_one, one_smul]
        exact Subtype.ext (hγ θ).symm⟩⟩

/-- The frames along the parallel have the class of those along the core. -/
theorem IsCircleTube.closedCurveClass_parallelLoop (hT : IsCircleTube Z T)
    {γ : C(Circle, ↥(framesOn Z.orientation univ))} (hγ : ∀ θ, (γ θ).1 = (hT.parallelLoop θ).1) :
    closedCurveClass γ = closedCurveClass (hT.frameLoop (B := univ) fun _ => mem_univ _) :=
  (hT.closedCurveClass_frameLoop_eq_parallel (fun _ => mem_univ _) hγ).symm

/-- **The value on the parallel.**  If off the core of a circle tube a map is a positive local
diffeomorphism into a sphere tube which exchanges the meridians, then a class which is one on the
turns over an open set holding the fibre of the sphere tube over the point of the parallel is one
on the image of the frames along the parallel. -/
theorem IsCircleTube.apply_parallel (hT : IsCircleTube Z T) (hF : IsSphereTube M F)
    (hloc : ∀ p : CircleModel, p.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h (T p))
    (hpres : ∀ p : CircleModel, p.1 ≠ 0 → Z.orientation.PreservesAt M.orientation h (T p))
    (hmap : ∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle,
      h (T (a, θ)) = F (Schoenflies.sphereRetraction 2 a, ‖a‖ • Manifold.CircleSurgery.circleVector θ))
    {B : Set M.carrier} (hBo : IsOpen B)
    (hB : ∀ w, F (Schoenflies.sphereRetraction 2 parallelPoint, w) ∈ B)
    {v : singularHomology 1 ↥(framesOn M.orientation B) →+ ZMod 2} (hv : IsTurnOdd v)
    (γ : C(Circle, ↥(framesOn M.orientation B)))
    (hγ : ∀ θ i, (γ θ).1.1 i =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) h ((hT.parallelLoop θ).1.1 i)) :
    v (closedCurveClass γ) = 1 := by
  let O : Set SphereModel := F ⁻¹' B
  have hO : IsOpen O := hBo.preimage hF.isLocalDiffeomorph.contMDiff.continuous
  have hd : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) 1 F O :=
    ((hF.isLocalDiffeomorph.contMDiff.of_le (by simp)).contMDiffOn)
  let em := Manifold.OrientedFrameBundle.otherHomeomorph (o := modelOrientation) finrank_circleModel
  let S₀ : Set CircleModel := {p | p.1 ≠ 0}
  have hS₀ : IsOpen S₀ := isOpen_ne.preimage continuous_fst
  have hev : ∀ p ∈ S₀, h ∘ T =ᶠ[𝓝 p] F ∘ exchangeModel := fun p hp => by
    filter_upwards [hS₀.mem_nhds hp] with q hq
    exact hmap q.1 hq q.2
  have hq : ∀ p ∈ S₀, modelOrientation.PreservesAt sphereModelOrientation exchangeModel p :=
    fun p hp =>
    Manifold.Orientation.PreservesAt.of_comp_left (hF.preserves _)
      ((Manifold.Orientation.PreservesAt.comp
        (hpres p hp) (hT.preserves p)
        ((hloc p hp).contMDiffAt.mdifferentiableAt
          (by simp))
        (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))).congr_of_eventuallyEq
          (hev p hp))
      (hF.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      ((contMDiffAt_exchangeModel hp).mdifferentiableAt (by simp))
  let γ₀ : C(Circle, ↥(framesOn sphereModelOrientation univ)) :=
    (pushOn exchangeModel hS₀
      (fun p hp => ((contMDiffAt_exchangeModel hp).of_le (by simp)).contMDiffWithinAt) hq
      (mapsTo_univ _ _)).comp
      ⟨fun θ => ⟨em (modelFrame (parallelPoint, θ)), parallelPoint_ne_zero⟩, by fun_prop⟩
  let γS : C(Circle, ↥(framesOn sphereModelOrientation O)) :=
    ⟨fun θ => ⟨(γ₀ θ).1, hB _⟩,
      (continuous_subtype_val.comp γ₀.continuous).subtype_mk _⟩
  let pushF : C(↥(framesOn sphereModelOrientation O), ↥(framesOn M.orientation B)) :=
    pushOn F hO hd (fun x _ => hF.preserves x) (mapsTo_preimage F B)
  have hcomp : γ = pushF.comp γS := by
    refine ContinuousMap.ext fun θ => Subtype.ext (Subtype.ext (funext fun i => ?_))
    let w := (em (modelFrame (parallelPoint, θ))).1 i
    have hp : w.proj ∈ S₀ := parallelPoint_ne_zero
    rw [hγ]
    show tangentMap (𝓡∂ 4) (𝓡∂ 4) h (tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T w) =
      tangentMap ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F
        (tangentMap ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) exchangeModel w)
    rw [← tangentMap_comp_at w
        ((hloc _ hp).contMDiffAt.mdifferentiableAt
          (by simp)) (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)),
      ← tangentMap_comp_at w (hF.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
        ((contMDiffAt_exchangeModel hp).mdifferentiableAt (by simp)),
      tangentMap, tangentMap, (hev _ hp).mfderiv_eq, (hev _ hp).eq_of_nhds]
  have hlink := IsTurnOdd.apply_link (fun w => show _ ∈ O from hB w)
    (u := v.comp (singularHomologyMap 1 pushF))
    (hv.pull hO hd (fun x _ => hF.preserves x) (mapsTo_preimage F B)) γS fun θ i => rfl
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at hlink
  rw [hcomp]
  exact hlink

/-- **The value of an exchange on the parallel.** -/
theorem IsExchange.apply_parallel (e : IsExchange Z M T F h) {B : Set M.carrier} (hBo : IsOpen B)
    (hB : ∀ w, F (Schoenflies.sphereRetraction 2 parallelPoint, w) ∈ B)
    {v : singularHomology 1 ↥(framesOn M.orientation B) →+ ZMod 2} (hv : IsTurnOdd v)
    (γ : C(Circle, ↥(framesOn M.orientation B)))
    (hγ : ∀ θ i, (γ θ).1.1 i =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) h ((e.circleTube.parallelLoop θ).1.1 i)) :
    v (closedCurveClass γ) = 1 :=
  e.circleTube.apply_parallel e.sphereTube
    (fun _ hp => e.isLocalDiffeomorphAt _ (mt e.circleTube.mem_core_iff.1 hp))
    (fun _ hp => e.preservesAt _ (mt e.circleTube.mem_core_iff.1 hp)) e.map_tube hBo hB hv γ hγ

/-- **A tube with spin surgery is good.**  In a simply connected spin manifold a tube exchanged
with a sphere tube of a spin manifold is good. -/
theorem IsExchange.isGood [SimplyConnectedSpace Z.carrier] (e : IsExchange Z M T F h)
    (hZ : IsSpinOn Z.orientation univ) (hM : IsSpinOn M.orientation univ) :
    e.circleTube.IsGood := by
  obtain ⟨u, hu⟩ := hZ
  obtain ⟨v, hv⟩ := hM
  refine ⟨u, hu, ?_⟩
  have hT := e.circleTube
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  let γ := hT.parallelLoop
  let Pa : C(Circle, ↥(framesOn Z.orientation univ)) :=
    ⟨fun θ => ⟨(γ θ).1, trivial⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  rw [← hT.closedCurveClass_parallelLoop (γ := Pa) fun θ => rfl]
  have : PathConnectedSpace ↥(circleCore T)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 hT.isPathConnected_compl_core
  have hd : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 h (circleCore T)ᶜ := fun z hz =>
    (((e.isLocalDiffeomorphAt z hz).contMDiffAt).of_le (by simp)).contMDiffWithinAt
  let push := pushOn h hT.isClosed_core.isOpen_compl hd e.preservesAt
    (mapsTo_univ h (circleCore T)ᶜ)
  have hv₂ : IsTurnOdd (v.comp (singularHomologyMap 1 push)) :=
    hv.pull hT.isClosed_core.isOpen_compl hd e.preservesAt (mapsTo_univ h _)
  have hsub : Subsingleton (singularHomology 1 ↥(circleCore T)ᶜ) := by
    have := hT.subsingleton_homologyOne_compl
    exact (AlgebraicTopology.singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ)
      (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm 1 _).toEquiv.subsingleton
  have huv := (hu.restrictHom (subset_univ (circleCore T)ᶜ)).eq_of_subsingleton hE (γ 1)
    (fun δ => AddMonoidHom.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]) hv₂
  have h1 := DFunLike.congr_fun huv (closedCurveClass γ)
  rw [restrictHom_closedCurveClass, AddMonoidHom.comp_apply,
    singularHomologyMap_closedCurveClass] at h1
  exact h1.trans (e.apply_parallel isOpen_univ (fun _ => mem_univ _) hv _ fun θ i => rfl)

/-- **The surgery on a good tube** of a simply connected manifold of even form is a sum with
`S² × S²`. -/
theorem IsCircleTube.IsGood.exists_exchange [SimplyConnectedSpace Z.carrier] (hev : HasEvenForm Z)
    {hT : IsCircleTube Z T} (hg : hT.IsGood) :
    ∃ (r : ℝ) (W : ClosedFour) (G : SphereModel → W.carrier) (k : Z.carrier → W.carrier),
      0 < r ∧ BordismB.IsSphereProductSum Z W ∧ IsExchange Z W (thinCircle r T) G k := by
  obtain ⟨x, hx⟩ := exists_isInteriorPoint Z
  obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum Z hx
  have := simplyConnectedSpace_sphereProductSum hW
  obtain ⟨B, Q, Q₂, -, -, hQ⟩ := exists_planesModel
  obtain ⟨T₀, F₀, h₀, W', F₀', h₀', e, -, -⟩ := exists_smallTube hW hQ
  have hsp := isSpinOn_univ_of_hasEvenForm hev
  have hg₀ := e.isGood hsp (isSpinOn_univ_of_hasEvenForm (hev.sphereProductSum hW))
  obtain ⟨Φ, ε, hΦ, hε, hcase⟩ := e.circleTube.exists_isotopy_pair hT
  rcases hcase with heq | heq
  · obtain ⟨G, k, hk⟩ := e.exists_of_eq_near (Φ 1).symm (hΦ.preserves 1).diffeomorph_symm hε
      (symm_eq_near heq)
    exact ⟨ε, W, G, k, hε, hW, hk⟩
  · exact absurd hg₀ ((e.circleTube.isGood_twist_iff hsp).1
      ((e.circleTube.twist.isGood_congr (hT.comp_isotopy hΦ 1) hε fun p hp => heq p hp).1
        ((hT.isGood_comp_isotopy hΦ).2 hg)))

end HandleCalculus.Wall
