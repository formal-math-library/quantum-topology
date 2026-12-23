/-
Classes on the frames off a pair of spheres differ by a multiple of the degree.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Good
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Meridian.CircleMap
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Other.Proofs.Lemmas.Topology.FirstCohomologyUnion

/-!
# Two classes on the frames off both cores

The spin structures of the two surgeries of a pair of spheres give two classes on the frames off
both cores.  They differ by a class of that set, whose first homology is carried by one meridian;
a map to the circle of degree one on the meridian reads the multiple.

## Main results

* `HandleCalculus.Wall.winding_closedCurveClass`: the winding of a class is the degree.
* `HandleCalculus.Wall.IsTurnOdd.exists_eq_add_degree`: two classes differ by a multiple of the
  degree.
* `HandleCalculus.Wall.IsExchange.exists_isTurnOdd_off`: the class carried by an exchange.
* `HandleCalculus.Wall.IsExchange.exists_isTurnOdd_compl`: the class which reads goodness.
* `HandleCalculus.Wall.IsSpherePair.surjective_map_meridian`: a meridian carries the homology.
-/

open Set Function Filter Topology Module Canon
open Manifold.CircleSurgery (circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z Z' M : ClosedFour}

/-- The power maps of the circle. -/
private def power (n : ℤ) : C(Circle, Circle) := ⟨fun z => z ^ n, continuous_zpow n⟩

/-- The classes of the powers add up. -/
private theorem closedCurveClass_power_add (a b : ℤ) :
    closedCurveClass (power (a + b)) = closedCurveClass (power a) + closedCurveClass (power b) := by
  let g : C(Circle × Circle, Circle) := ⟨fun p => p.1 * p.2, continuous_mul⟩
  have h := closedCurveClass_comp_prodMk g (power a) (power b)
  rwa [show g.comp ((power a).prodMk (power b)) = power (a + b) from
      ContinuousMap.ext fun z => (zpow_add z a b).symm,
    show g.comp ((power a).prodMk (ContinuousMap.const _ (power b 1))) = power a from
      ContinuousMap.ext fun z => by simp [g, power],
    show g.comp ((ContinuousMap.const _ (power a 1)).prodMk (power b)) = power b from
      ContinuousMap.ext fun z => by simp [g, power]] at h

/-- **The winding of the class of a closed curve** in the circle is its degree. -/
theorem winding_closedCurveClass (c : C(Circle, Circle)) :
    GreatCircle.winding (closedCurveClass c) = Circle.degree c := by
  have hd : Circle.degree c = Circle.degree (power (Circle.degree c)) :=
    (Circle.degree_zpow _).symm
  rw [closedCurveClass_eq_of_homotopic (Circle.homotopic_of_degree_eq hd)]
  let N : ℤ →+ ℤ := AddMonoidHom.mk' (fun n => GreatCircle.winding (closedCurveClass (power n)))
    fun a b => by rw [closedCurveClass_power_add, map_add]
  have h1 : N = AddMonoidHom.id ℤ := AddMonoidHom.ext_int (by
    show GreatCircle.winding (closedCurveClass (power 1)) = 1
    rw [show power 1 = ContinuousMap.id Circle from ContinuousMap.ext fun z => zpow_one z,
      closedCurveClass_eq_loopHomologyClass]
    exact GreatCircle.winding_turn)
  exact DFunLike.congr_fun h1 (Circle.degree c)

/-- A map onto first homology with one choice of coefficients is onto with the other. -/
private theorem surjective_singularHomologyMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {μ : C(X, Y)} (hμ : Surjective (SingularHomology.integralH1.map μ)) :
    Surjective (singularHomologyMap 1 μ) := fun y => by
  let e := fun (A : Type) (_ : TopologicalSpace A) =>
    AlgebraicTopology.singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ (ULift.{0} ℤ))
      (B := ModuleCat.of ℤ ℤ) ULift.moduleEquiv 1 A
  obtain ⟨x, hx⟩ := hμ ((e Y inferInstance).symm y)
  refine ⟨e X inferInstance x, Eq.trans ?_ ((e Y inferInstance).apply_symm_apply y)⟩
  rw [← hx]
  exact (congrArg (fun φ => φ.hom x)
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso).hom.naturality (TopCat.ofHom μ))).symm

/-- A curve in a component of an open set, and a retraction of the set to that component. -/
private theorem exists_retraction {W : Set M.carrier} (hW : IsOpen W) (x₀ : ↥W) :
    ∃ r : C(↥W, ↥(pathComponentIn W x₀.1)),
      (∀ (y : ↥W) (hy : y.1 ∈ pathComponentIn W x₀.1), r y = ⟨y.1, hy⟩) ∧
      ∀ y : ↥W, y.1 ∉ pathComponentIn W x₀.1 → r y = ⟨x₀.1, mem_pathComponentIn_self x₀.2⟩ := by
  classical
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M.carrier
  let C : Set M.carrier := pathComponentIn W x₀.1
  have hclopen : IsClopen (Subtype.val ⁻¹' C : Set ↥W) := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun y hy => mem_of_superset
      (((hW.pathComponentIn y.1).preimage continuous_subtype_val).mem_nhds
        (mem_pathComponentIn_self y.2)) fun z hz hzC => hy ?_⟩,
      (hW.pathComponentIn _).preimage continuous_subtype_val⟩
    show y.1 ∈ C
    rw [show C = pathComponentIn W z.1 from (pathComponentIn_congr hzC).symm,
      pathComponentIn_congr hz]
    exact mem_pathComponentIn_self y.2
  refine ⟨⟨fun y => if h : y.1 ∈ C then ⟨y.1, h⟩ else ⟨x₀.1, mem_pathComponentIn_self x₀.2⟩, ?_⟩,
    fun y hy => dif_pos hy, fun y hy => dif_neg hy⟩
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y.1 ∈ C
  · refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2
      (continuous_subtype_val.continuousAt.congr ?_)
    filter_upwards [hclopen.isOpen.mem_nhds hy] with z hz
    simp only [comp_apply]
    rw [dif_pos (show z.1 ∈ C from hz)]
  · refine continuousAt_const (y := (⟨x₀.1, mem_pathComponentIn_self x₀.2⟩ : ↥C)).congr ?_
    filter_upwards [hclopen.isClosed.isOpen_compl.mem_nhds hy] with z hz
    rw [dif_neg (show z.1 ∉ C from hz)]

/-- The difference of two classes on the curves of frames over one component, pulled back by a
retraction. -/
private theorem exists_componentClass {W : Set M.carrier}
    {u v : singularHomology 1 ↥(framesOn M.orientation W) →+ ZMod 2} (hu : IsTurnOdd u)
    (hv : IsTurnOdd v) (x₀ : ↥W) (r : C(↥W, ↥(pathComponentIn W x₀.1)))
    (hr : ∀ (y : ↥W) (hy : y.1 ∈ pathComponentIn W x₀.1), r y = ⟨y.1, hy⟩) :
    ∃ δ : singularHomology 1 ↥W →+ ZMod 2,
      (∀ μ : C(Circle, ↥W), (∀ θ θ', r (μ θ) = r (μ θ')) → δ (closedCurveClass μ) = 0) ∧
      ∀ γ : C(Circle, ↥(framesOn M.orientation W)),
        (footOn M.orientation W (γ 1)).1 ∈ pathComponentIn W x₀.1 →
        v (closedCurveClass γ) = u (closedCurveClass γ) +
          δ (closedCurveClass ((footOn M.orientation W).comp γ)) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  let C : Set M.carrier := pathComponentIn W x₀.1
  have : PathConnectedSpace ↥C :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_pathComponentIn x₀.2)
  have hCW : C ⊆ W := pathComponentIn_subset
  obtain ⟨p, hp⟩ := Manifold.OrientedFrameBundle.exists_proj_eq M.orientation
    (by rw [hE]; norm_num) x₀.1
  let p₀ : ↥(framesOn M.orientation C) :=
    ⟨Manifold.OrientedFrameBundle.otherHomeomorph hE p, by
      show Canon.PositiveFrames.foot M.orientation.toOther 4 _ ∈ C
      rw [← proj_otherHomeomorph_symm hE, Homeomorph.symm_apply_apply,
        show Manifold.OrientedFrameBundle.proj p = x₀.1 from hp]
      exact mem_pathComponentIn_self x₀.2⟩
  obtain ⟨δ, hδ⟩ := (hu.restrictHom hCW).exists_sub hE p₀ (hv.restrictHom hCW)
  refine ⟨δ.comp (singularHomologyMap 1 r), fun μ hμ => ?_, fun γ hγ1 => ?_⟩
  · rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
      show r.comp μ = ContinuousMap.const _ (r (μ 1)) from ContinuousMap.ext fun θ => hμ θ 1,
      closedCurveClass_const, map_zero]
  · have hγC : ∀ θ, (γ θ).1 ∈ framesOn M.orientation C := fun θ => by
      have : PathConnectedSpace Circle :=
        Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
      obtain ⟨q⟩ := PathConnectedSpace.joined (1 : Circle) θ
      let f : C(Circle, M.carrier) :=
        ⟨fun z => (footOn M.orientation W (γ z)).1,
          continuous_subtype_val.comp ((footOn M.orientation W).comp γ).continuous⟩
      exact JoinedIn.trans hγ1
        ⟨q.map f.continuous, fun t => (footOn M.orientation W (γ (q t))).2⟩
    let γC : C(Circle, ↥(framesOn M.orientation C)) :=
      ⟨fun θ => ⟨(γ θ).1, hγC θ⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    have h := hδ γC
    rw [restrictHom_closedCurveClass, restrictHom_closedCurveClass] at h
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    have hc : (footOn M.orientation C).comp γC = r.comp ((footOn M.orientation W).comp γ) :=
      ContinuousMap.ext fun θ => (hr (footOn M.orientation W (γ θ)) (hγC θ)).symm
    rw [← hc]
    exact h

/-- **Two classes differ by a multiple of the degree.**  If one closed curve carries the first
homology of an open set and a map to the circle has odd degree on it, the difference of two classes
which are one on turns is a fixed multiple of the degree of the foot of a curve of frames. -/
theorem IsTurnOdd.exists_eq_add_degree {W : Set M.carrier} (hW : IsOpen W)
    {u v : singularHomology 1 ↥(framesOn M.orientation W) →+ ZMod 2} (hu : IsTurnOdd u)
    (hv : IsTurnOdd v) {μ : C(Circle, ↥W)} (hμ : Surjective (singularHomologyMap 1 μ))
    {g : C(↥W, Circle)} (hgμ : Odd (Circle.degree (g.comp μ))) :
    ∃ k : ZMod 2, ∀ γ : C(Circle, ↥(framesOn M.orientation W)),
      v (closedCurveClass γ) = u (closedCurveClass γ) +
        k * (Circle.degree (g.comp ((footOn M.orientation W).comp γ)) : ZMod 2) := by
  let ψ : singularHomology 1 ↥W →+ ZMod 2 :=
    ((Int.castAddHom (ZMod 2)).comp GreatCircle.winding).comp (singularHomologyMap 1 g)
  have hψ : ∀ c : C(Circle, ↥W), ψ (closedCurveClass c) = (Circle.degree (g.comp c) : ZMod 2) :=
    fun c => by
      show ((GreatCircle.winding (singularHomologyMap 1 g (closedCurveClass c)) : ℤ) : ZMod 2) = _
      rw [singularHomologyMap_closedCurveClass, winding_closedCurveClass]
  -- a class of the set is its value on the curve times the degree
  have hmul : ∀ (δ : singularHomology 1 ↥W →+ ZMod 2) y,
      δ y = δ (closedCurveClass μ) * ψ y := fun δ y => by
    obtain ⟨a, rfl⟩ := hμ y
    refine DFunLike.congr_fun (addMonoidHom_ext_circle (u := δ.comp (singularHomologyMap 1 μ))
      (v := ((AddMonoidHom.mulLeft (δ (closedCurveClass μ))).comp ψ).comp
        (singularHomologyMap 1 μ)) ?_) a
    show δ (singularHomologyMap 1 μ (closedCurveClass (ContinuousMap.id Circle))) =
      δ (closedCurveClass μ) * ψ (singularHomologyMap 1 μ (closedCurveClass (ContinuousMap.id _)))
    rw [← closedCurveClass_eq_map, hψ, (ZMod.intCast_eq_one_iff_odd).2 hgμ, mul_one]
  obtain ⟨r, hr, -⟩ := exists_retraction hW (μ 1)
  obtain ⟨δ, -, hδ⟩ := exists_componentClass hu hv (μ 1) r hr
  refine ⟨δ (closedCurveClass μ), fun γ => ?_⟩
  by_cases hγ : (footOn M.orientation W (γ 1)).1 ∈ pathComponentIn W (μ 1).1
  · exact (hδ γ hγ).trans (congrArg _ ((hmul δ _).trans (congrArg _ (hψ _))))
  -- away from the curve both sides vanish
  let x₁ := footOn M.orientation W (γ 1)
  obtain ⟨r', hr', hr'0⟩ := exists_retraction hW x₁
  have hμC : ∀ θ, (μ θ).1 ∉ pathComponentIn W x₁.1 := fun θ hc => hγ (by
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    obtain ⟨q⟩ := PathConnectedSpace.joined (1 : Circle) θ
    exact JoinedIn.trans (⟨q.map (continuous_subtype_val.comp μ.continuous),
      fun t => (μ (q t)).2⟩ : JoinedIn W (μ 1).1 (μ θ).1) (JoinedIn.symm hc))
  obtain ⟨δ', hδ'0, hδ'⟩ := exists_componentClass hu hv x₁ r' hr'
  have hv0 : v (closedCurveClass γ) = u (closedCurveClass γ) :=
    (hδ' γ (mem_pathComponentIn_self x₁.2)).trans ((congrArg _ ((hmul δ' _).trans
      ((congrArg (· * _) (hδ'0 μ fun θ θ' =>
        (hr'0 _ (hμC θ)).trans (hr'0 _ (hμC θ')).symm)).trans (zero_mul _)))).trans (add_zero _))
  -- the foot stays in its component, on which the degree is even
  let rW : C(↥W, ↥W) := (⟨fun y => ⟨y.1, pathComponentIn_subset y.2⟩,
    continuous_subtype_val.subtype_mk _⟩ : C(↥(pathComponentIn W x₁.1), ↥W)).comp r'
  have hψ0 : (ψ.comp (singularHomologyMap 1 rW)) (closedCurveClass μ) = 0 := by
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
      show rW.comp μ = ContinuousMap.const _ (rW (μ 1)) from ContinuousMap.ext fun θ =>
        Subtype.ext (congrArg (fun y : ↥(pathComponentIn W x₁.1) => y.1)
          ((hr'0 _ (hμC θ)).trans (hr'0 _ (hμC 1)).symm)),
      closedCurveClass_const, map_zero]
  have hdeg : ψ (closedCurveClass ((footOn M.orientation W).comp γ)) = 0 := by
    have h : ψ (closedCurveClass (rW.comp ((footOn M.orientation W).comp γ))) = 0 :=
      ((congrArg ψ (singularHomologyMap_closedCurveClass _ _)).symm.trans
        (hmul (ψ.comp (singularHomologyMap 1 rW)) _)).trans
          ((congrArg (· * _) hψ0).trans (zero_mul _))
    rwa [show rW.comp ((footOn M.orientation W).comp γ) = (footOn M.orientation W).comp γ from ?_]
      at h
    refine ContinuousMap.ext fun θ => Subtype.ext ?_
    have hθ : (footOn M.orientation W (γ θ)).1 ∈ pathComponentIn W x₁.1 := by
      have : PathConnectedSpace Circle :=
        Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
      obtain ⟨q⟩ := PathConnectedSpace.joined (1 : Circle) θ
      exact ⟨q.map (continuous_subtype_val.comp ((footOn M.orientation W).comp γ).continuous),
        fun t => (footOn M.orientation W (γ (q t))).2⟩
    exact congrArg (fun y : ↥(pathComponentIn W x₁.1) => y.1) (hr' _ hθ)
  rw [hv0, ← hψ, hdeg, mul_zero, add_zero]

/-- **The class carried by an exchange.**  A class on the frames of the source which is one on
turns gives one on the frames over an open set off the sphere, with the same values on the curves
of frames which correspond. -/
theorem IsExchange.exists_isTurnOdd_push {T : CircleModel → Z.carrier}
    {F : SphereModel → M.carrier} {h : Z.carrier → M.carrier} (e : IsExchange Z M T F h)
    {u : singularHomology 1 ↥(framesOn Z.orientation univ) →+ ZMod 2} (hu : IsTurnOdd u)
    {W : Set M.carrier} (hW : IsOpen W) (hWF : W ⊆ (sphereCore F)ᶜ) :
    ∃ u' : singularHomology 1 ↥(framesOn M.orientation W) →+ ZMod 2, IsTurnOdd u' ∧
      ∀ (γ' : C(Circle, ↥(framesOn M.orientation W)))
        (γ : C(Circle, ↥(framesOn Z.orientation univ))),
        (∀ θ i, ((γ θ).1.1 i).proj ∉ circleCore T ∧
          (γ' θ).1.1 i = tangentMap (𝓡∂ 4) (𝓡∂ 4) h ((γ θ).1.1 i)) →
        u' (closedCurveClass γ') = u (closedCurveClass γ) := by
  classical
  have : Nonempty Z.carrier := ⟨T (0, 1)⟩
  let g : M.carrier → Z.carrier := invFunOn h (circleCore T)ᶜ
  have hgh : ∀ z ∉ circleCore T, g (h z) = z := fun z hz => e.injOn.leftInvOn_invFunOn hz
  have hex : ∀ y ∈ W, ∃ z ∉ circleCore T, h z = y := fun y hy => e.exists_apply_eq (hWF hy)
  have hev : ∀ z ∉ circleCore T, g ∘ h =ᶠ[𝓝 z] id := fun z hz => by
    filter_upwards [e.circleTube.isClosed_core.isOpen_compl.mem_nhds hz] with w hw
    exact hgh w hw
  have hgd : ∀ z ∉ circleCore T, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g (h z) := fun z hz =>
    Manifold.isLocalDiffeomorphAt_of_comp_right (e.isLocalDiffeomorphAt z hz)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞).isLocalDiffeomorph z) (hev z hz).symm)
  have hd : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 g W := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hex y hy
    exact ((hgd z hz).contMDiffAt.of_le (by simp)).contMDiffWithinAt
  have hp : ∀ y ∈ W, M.orientation.PreservesAt Z.orientation g y := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hex y hy
    exact Manifold.Orientation.PreservesAt.of_comp_right (e.preservesAt z hz)
      ((Z.orientation.preservesAt_id z).congr_of_eventuallyEq (hev z hz).symm)
      ((hgd z hz).contMDiffAt.mdifferentiableAt (by simp))
      ((e.isLocalDiffeomorphAt z hz).contMDiffAt.mdifferentiableAt (by simp))
  let push := pushOn g hW hd hp (mapsTo_univ g W)
  refine ⟨u.comp (singularHomologyMap 1 push), hu.pull hW hd hp (mapsTo_univ g W),
    fun γ' γ hγ => ?_⟩
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  congr 2
  refine ContinuousMap.ext fun θ => Subtype.ext (Subtype.ext (funext fun i => ?_))
  obtain ⟨hw, hh⟩ := hγ θ i
  show tangentMap (𝓡∂ 4) (𝓡∂ 4) g ((γ' θ).1.1 i) = (γ θ).1.1 i
  rw [hh, ← tangentMap_comp_at _ ((hgd _ hw).contMDiffAt.mdifferentiableAt (by simp))
    ((e.isLocalDiffeomorphAt _ hw).contMDiffAt.mdifferentiableAt (by simp))]
  rw [tangentMap, (hev _ hw).mfderiv_eq, (hev _ hw).eq_of_nhds, mfderiv_id]
  rfl

/-- The class carried by an exchange, on the tubes which correspond. -/
theorem IsExchange.exists_isTurnOdd_off {T : CircleModel → Z.carrier}
    {F : SphereModel → M.carrier} {h : Z.carrier → M.carrier} (e : IsExchange Z M T F h)
    {u : singularHomology 1 ↥(framesOn Z.orientation univ) →+ ZMod 2} (hu : IsTurnOdd u)
    {W : Set M.carrier} (hW : IsOpen W) (hWF : W ⊆ (sphereCore F)ᶜ) :
    ∃ u' : singularHomology 1 ↥(framesOn M.orientation W) →+ ZMod 2, IsTurnOdd u' ∧
      ∀ {U : CircleModel → M.carrier} {V : CircleModel → Z.carrier} (hU : IsCircleTube M U)
        (hV : IsCircleTube Z V) (hUW : ∀ θ, U (0, θ) ∈ W),
        h ∘ V = U → (∀ θ, V (0, θ) ∉ circleCore T) →
        u' (closedCurveClass (hU.frameLoop hUW)) =
          u (closedCurveClass (hV.frameLoop (B := univ) fun _ => mem_univ _)) := by
  obtain ⟨u', hu', huv⟩ := e.exists_isTurnOdd_push hu hW hWF
  refine ⟨u', hu', fun {U V} hU hV hUW hUV hVT => huv _ _ fun θ i => ⟨hVT θ, ?_⟩⟩
  subst hUV
  exact tangentMap_comp_at ((coreLoop θ).1.1 i)
    ((e.isLocalDiffeomorphAt _ (hVT θ)).contMDiffAt.mdifferentiableAt (by simp))
    (hV.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))

/-- **The class which reads goodness.**  A spin source with trivial fundamental group puts on the
frames off the sphere one class which is one exactly on the tubes that come from good ones. -/
theorem IsExchange.exists_isTurnOdd_compl [SimplyConnectedSpace Z.carrier]
    {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier} {h : Z.carrier → M.carrier}
    (e : IsExchange Z M T F h) (hsp : IsSpinOn Z.orientation univ) :
    ∃ u : singularHomology 1 ↥(framesOn M.orientation (sphereCore F)ᶜ) →+ ZMod 2, IsTurnOdd u ∧
      ∀ {U : CircleModel → M.carrier} {V : CircleModel → Z.carrier} (hU : IsCircleTube M U)
        (hV : IsCircleTube Z V), h ∘ V = U → ∀ hUF : ∀ θ, U (0, θ) ∈ (sphereCore F)ᶜ,
        (∀ θ, V (0, θ) ∉ circleCore T) →
        (hV.IsGood ↔ u (closedCurveClass (hU.frameLoop hUF)) = 1) := by
  obtain ⟨u, hu⟩ := hsp
  obtain ⟨u', hu', huv⟩ :=
    e.exists_isTurnOdd_off hu e.sphereTube.isClosed_core.isOpen_compl subset_rfl
  refine ⟨u', hu', fun {U V} hU hV hUV hUF hVT => ?_⟩
  rw [huv hU hV hUF hUV hVT]
  exact ⟨fun hg => hg.apply_eq_one hu, fun h1 => ⟨u, hu, h1⟩⟩

/-- A meridian carries the first homology off the cores of a pair of spheres. -/
theorem IsSpherePair.surjective_map_meridian {F F' : SphereModel → M.carrier}
    (hp : IsSpherePair Z Z' M F F') (hfin : (sphereCore F ∩ sphereCore F').Finite)
    {T : CircleModel → Z.carrier} {h : Z.carrier → M.carrier} (e : IsExchange Z M T F h)
    {T' : CircleModel → Z'.carrier} {h' : Z'.carrier → M.carrier} (e' : IsExchange Z' M T' F' h')
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {r : ℝ} (hr : 0 < r)
    (hd : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ r → F (s, v) ∉ sphereCore F') :
    Surjective (singularHomologyMap 1 (e.sphereTube.meridian s hr hd)) :=
  have := hp.left.1
  have := hp.right.1
  surjective_singularHomologyMap (e.sphereTube.bijective_map_meridian e'.sphereTube hfin
    e.subsingleton_homologyOne_compl e'.subsingleton_homologyOne_compl hp.classesOff_eq s hr hd).2

end HandleCalculus.Wall
