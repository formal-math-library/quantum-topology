/-
The spin characterization of the surface of a sublink, on the boundary of the 2-handlebody.
-/
import Canon.Lemmas.FurtherNotions.SpinSurface.Characterization
import Canon.Lemmas.FurtherNotions.SpinSurface.FrameCollar
import Canon.Lemmas.FurtherNotions.SpinSurface.MeridianSign
import Canon.Lemmas.FurtherNotions.SpinSurface.Models.BallFrames
import Canon.Lemmas.FurtherNotions.SpinSurface.SimplyConnected
import Canon.ReshetikhinTuraev.Refined.Witnesses

/-!
# The spin characterization of a sublink near the boundary

Let `W` be the 2-handlebody of a framed link, `C` a sublink, and `F_C` the closed surface made of
the cores attached along `C` and of a surface in the ball.  A spin structure of `W ∖ F_C` that
extends across no component of `F_C` is read in the ball: it differs from the one of `ℝ⁴` by the
sign character of the complement of the surface.  So its restriction to the boundary of `W` differs
from the spin structure of the 3-sphere by `-1` on the meridians of `C`, and by `1` on those of the
other components: it is the spin structure whose characteristic sublink is `C`.

## Main results

* `FurtherNotions.SpinSurface.IsSpinCharacterization.exists_ballSign`: the sign character in the ball.
* `FurtherNotions.SpinSurface.IsSpinCharacterization.isMeridianValue`: the restriction to the boundary.
* `FurtherNotions.SpinSurface.IsSublinkSpinStructure`: the spin structure of the boundary that belongs
  to a sublink.
-/

open Set Topology Metric Manifold TopologicalSpace SimplyConnectedFour VanKampen
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SpinSurface

open OrientedFrameBundle FundamentalGroup

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {C : Finset (Fin m)} {S : Set (EuclideanSpace ℝ (Fin 4))}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- The map of the 0-handle is smooth in the open ball. -/
theorem contMDiffOn_ball (h : Lasagna.IsHandleMaps oW T b η) :
    ContMDiffOn (𝓡 4) (𝓡∂ 4) 1 b (ball 0 1) := by
  obtain ⟨φ, hφ⟩ := h
  exact (contMDiffOn_smoothBall hφ).mono (ball_subset_smoothBall T)

/-- The map of the 0-handle is an open embedding of the open ball. -/
theorem isOpenEmbedding_ball (h : Lasagna.IsHandleMaps oW T b η) :
    IsOpenEmbedding fun x : ball (0 : EuclideanSpace ℝ (Fin 4)) 1 => b x := by
  have hc : Continuous fun x : ball (0 : EuclideanSpace ℝ (Fin 4)) 1 => b x :=
    (h.continuousOn_ball.mono ball_subset_closedBall).domRestrict
  have hi : Function.Injective fun x : ball (0 : EuclideanSpace ℝ (Fin 4)) 1 => b x :=
    fun x y hxy => Subtype.ext (h.injOn_ball (ball_subset_closedBall x.2)
      (ball_subset_closedBall y.2) hxy)
  let V : Opens (EuclideanSpace ℝ (Fin 4)) := ⟨ball 0 1, isOpen_ball⟩
  exact .of_continuous_injective_isOpenMap hc hi (Brouwer.isOpenMap_of_continuous_of_injective
    (N := V) rfl (𝓡∂ 4).continuous (𝓡∂ 4).injective
    (fun p => ⟨chartAt _ p, mem_chart_source _ p⟩) (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩)
    hc hi)

/-- The open ball without a capping surface is path connected. -/
theorem isPathConnected_ball_diff (hS : IsCappingSurface L C S) (T : Knot.Tube L) :
    IsPathConnected (ball 0 1 \ raySurface S) := by
  let V : Opens (EuclideanSpace ℝ (Fin 4)) := ⟨ball 0 1, isOpen_ball⟩
  have hV : ConnectedSpace V := isConnected_iff_connectedSpace.1
    ((convex_ball 0 1).isPathConnected ⟨0, mem_ball_self one_pos⟩).isConnected
  have hcl := isClosed_raySurface hS.isCompact.isClosed
  have h1 := (isConnected_of_compl_subset (hcl.preimage continuous_subtype_val)
    (fun x hx => exists_chart_opens (fun y hy => exists_planeChart_raySurface hS T hy) V hx)
    (subset_refl (Subtype.val ⁻¹' raySurface S : Set V)ᶜ)).image Subtype.val
      continuous_subtype_val.continuousOn
  have h2 : Subtype.val '' (Subtype.val ⁻¹' raySurface S : Set V)ᶜ = ball 0 1 \ raySurface S :=
    Subtype.image_preimage_coe (ball 0 1) (raySurface S)ᶜ
  rw [h2] at h1
  exact (isOpen_ball.sdiff hcl).isConnected_iff_isPathConnected.1 h1

/-- The complement of the closed surface, read in the open ball. -/
theorem ball_mem_iff (h : Lasagna.IsHandleMaps oW T b η) (hS : IsCappingSurface L C S) {U : Opens W}
    (hU : (U : Set W) = (closedSurface b η C S)ᶜ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ ball 0 1) : b x ∈ U ↔ x ∉ raySurface S := by
  rw [← SetLike.mem_coe, hU, mem_compl_iff,
    ball_mem_closedSurface_iff h hS (ball_subset_closedBall hx),
    mem_raySurface_iff (mem_ball_zero_iff.1 hx).le]

/-- At every point of the surface in the ball there is an arbitrarily small disc of frames of `ℝ⁴`
on whose rim a spin characterization has the value `-1`. -/
theorem IsSpinCharacterization.exists_ballDisc (h : Lasagna.IsHandleMaps oW T b η)
    (hS : IsCappingSurface L C S) {U : Opens W} [ConnectedSpace U]
    {q : OrientedFrameBundle (oW.restrictOpens U)} {s : SpinStructureB (oW.restrictOpens U) q}
    (hs : IsSpinCharacterization s (closedSurface b η C S)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ ball 0 1 ∩ raySurface S) {N : Set (EuclideanSpace ℝ (Fin 4))} (hN : N ∈ 𝓝 y) :
    ∃ (x : C(closedBall (0 : ℂ) 1, EuclideanSpace ℝ (Fin 4)))
      (w : C(closedBall (0 : ℂ) 1, ClosedBall.PositiveFrames 4))
      (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U))), (∀ k, x k ∈ N ∩ ball 0 1) ∧
      (∀ z, ((δ z).1.1 : W) = b (x (Circle.toClosedBall z)) ∧
        ∀ i, (vec (δ z) i : EuclideanSpace ℝ (Fin 4)) =
          mfderiv (𝓡 4) (𝓡∂ 4) b (x (Circle.toClosedBall z))
            ((w (Circle.toClosedBall z)).1 (finCongr finrank_euclideanSpace_fin i))) ∧
      ∀ g, RepresentsLoop g δ → s.1 g = -1 := by
  have hor : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt oW b x := by
    obtain ⟨φ, -, -, -, -, h5⟩ := h
    exact h5
  have hopen : IsOpen (b '' (interior N ∩ ball 0 1)) := by
    have h1 := (isOpenEmbedding_ball h).isOpenMap _
      ((isOpen_interior (s := N)).preimage continuous_subtype_val)
    rwa [← image_image b Subtype.val, Subtype.image_preimage_coe, inter_comm] at h1
  have hW : SimplyConnectedSpace W := by
    obtain ⟨φ, hφ⟩ := h
    exact simplyConnectedSpace hφ
  have hW' := h.t2Space
  have hyF : b y ∈ closedSurface b η C S := (ball_mem_closedSurface_iff h hS
    (ball_subset_closedBall hy.1)).2 ((mem_raySurface_iff (mem_ball_zero_iff.1 hy.1).le).1 hy.2)
  obtain ⟨δ, Δ, hΔ, hδ, hneg⟩ := exists_disc_forall_apply_eq (q := q)
    (isCompact_closedSurface h hS).isClosed (fun x hx => exists_planeChart h hS hx) hs.1 hyF hopen
    ⟨y, ⟨mem_interior_iff_mem_nhds.2 hN, hy.1⟩, rfl⟩
  obtain ⟨x, w, hxw⟩ := exists_lift_carriedFrames (isOpen_interior.inter isOpen_ball)
    ((contMDiffOn_ball h).mono inter_subset_right) (fun x hx => hor x hx.2)
    ((isOpenEmbedding_ball h).isEmbedding.comp (IsEmbedding.inclusion inter_subset_right)) Δ hΔ
  have hrim : ∀ z, push (oW.restrictOpens_preserves U) contMDiff_subtype_val (δ z) =
      Δ (Circle.toClosedBall z) := fun z =>
    (isImageFrame_push (oW.restrictOpens_preserves U) contMDiff_subtype_val (δ z)).eq (hδ z)
  refine ⟨⟨fun k => x k, by fun_prop⟩, w, δ, fun k => ⟨interior_subset (x k).2.1, (x k).2.2⟩,
    fun z => ⟨(congrArg (fun r => r.1.1) (hrim z)).trans (hxw _).1, fun i => ?_⟩,
    hneg s (hs.2 _ hyF)⟩
  rw [← vec_push_subtypeVal, hrim]
  exact (hxw _).2 i

/-- **The sign character in the ball.**  A spin structure of the complement of the closed surface
that extends across none of its components is read in the ball by a cocycle `Φ` with values `±1`
that has the value `-1` on loops arbitrarily near every point of the surface. -/
theorem IsSpinCharacterization.exists_ballSign (h : Lasagna.IsHandleMaps oW T b η)
    (hS : IsCappingSurface L C S) {U : Opens W} [ConnectedSpace U]
    {q : OrientedFrameBundle (oW.restrictOpens U)} {s : SpinStructureB (oW.restrictOpens U) q}
    (hs : IsSpinCharacterization s (closedSurface b η C S)) :
    ∃ Φ : ∀ x y : EuclideanSpace ℝ (Fin 4), Path x y → ℤˣ,
      IsCocycleOn (ball 0 1 \ raySurface S) Φ ∧
      (∀ y ∈ ball 0 1 ∩ raySurface S, TwistsAt (raySurface S) Φ y) ∧
      ∀ (x : C(Circle, ↥(ball 0 1 \ raySurface S)))
        (c : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
        (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U))),
        (∀ z, ((δ z).1.1 : W) = b (x z) ∧ ∀ i, (vec (δ z) i : EuclideanSpace ℝ (Fin 4)) =
          mfderiv (𝓡 4) (𝓡∂ 4) b (x z)
            (ClosedBall.boundaryVectors 3 (c z) (finCongr finrank_euclideanSpace_fin i))) →
        ∀ g, RepresentsLoop g δ → ∀ (q₀ : OrientedFrameBundle (sphereOrientation 3))
          (σ₀ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀ →* ℤˣ),
          IsGeneralisedSpinClass (-1) σ₀ → ∀ u, RepresentsLoop u c →
            s.1 g = Φ _ _ ((FundamentalGroup.circleLoop x).map continuous_subtype_val) * σ₀ u := by
  have hcl := isClosed_raySurface hS.isCompact.isClosed
  have hor : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt oW b x := by
    obtain ⟨φ, -, -, -, -, h5⟩ := h
    exact h5
  obtain ⟨Φ, hΦ, hdisc, hval⟩ := exists_isCocycleOn_forall_boundaryVectors (isOpen_ball.sdiff hcl)
    (isPathConnected_ball_diff hS T) ((contMDiffOn_ball h).mono sdiff_subset)
    (fun x hx => hor x hx.1) (fun x hx => (ball_mem_iff h hS hs.1 hx.1).2 hx.2) s
  refine ⟨Φ, hΦ, fun y hy N hN => ?_, hval⟩
  obtain ⟨x, w, δ, hx, hδ, hneg⟩ := hs.exists_ballDisc h hS hy hN
  let x' : C(Circle, ↥(ball 0 1 \ raySurface S)) :=
    ⟨fun z => ⟨x (Circle.toClosedBall z), (hx _).2,
      (ball_mem_iff h hS hs.1 (hx _).2).1 ((hδ z).1 ▸ (δ z).1.1.2)⟩, by fun_prop⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : PathConnectedSpace (OrientedFrameBundle (oW.restrictOpens U)) :=
    ⟨⟨q⟩, fun p p' => OrientedFrameBundle.joined p p'⟩
  obtain ⟨g, hg⟩ := exists_representsLoop q δ
  have h1 := hdisc x' (w.comp Circle.toClosedBall) δ
    (((id_nullhomotopic _).comp_right w).comp_left Circle.toClosedBall) hδ g hg
  exact ⟨_, (FundamentalGroup.circleLoop x').map continuous_subtype_val,
    fun t => ⟨(hx _).1, (x' _).2.2⟩, h1.symm.trans (hneg g hg)⟩

/-- **The values near the boundary.**  At the radii near `1`, on the frames over the meridian of a
component that consist of the position vector and of a frame of the sphere, a spin characterization
has the value of the spin structure of the sphere, times `-1` if the component is in `C`. -/
theorem IsSpinCharacterization.eventually_apply_eq (h : Lasagna.IsHandleMaps oW T b η)
    (hS : IsCappingSurface L C S) {U : Opens W} [ConnectedSpace U]
    {q : OrientedFrameBundle (oW.restrictOpens U)} {s : SpinStructureB (oW.restrictOpens U) q}
    (hs : IsSpinCharacterization s (closedSurface b η C S)) (k : Fin m) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ (c : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
      (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U))),
      (∀ z, (c z).1.1 = T.positiveMeridian k z) →
      (∀ z, ((δ z).1.1 : W) = b (r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4))) ∧
        ∀ i, (vec (δ z) i : EuclideanSpace ℝ (Fin 4)) = mfderiv (𝓡 4) (𝓡∂ 4) b
          (r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4)))
          (ClosedBall.boundaryVectors 3 (c z) (finCongr finrank_euclideanSpace_fin i))) →
      ∀ g, RepresentsLoop g δ → ∀ {q₀ : OrientedFrameBundle (sphereOrientation 3)}
        {σ₀ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀ →* ℤˣ},
        IsGeneralisedSpinClass (-1) σ₀ → ∀ u, RepresentsLoop u c →
          s.1 g = (if k ∈ C then -1 else 1) * σ₀ u := by
  have hcl := isClosed_raySurface hS.isCompact.isClosed
  have hflat : ∀ x ∈ raySurface S, IsFlatAt (ℝ × ℝ) (raySurface S) x := fun x hx => by
    obtain ⟨c, hc⟩ := exists_planeChart_raySurface hS T hx
    exact isFlatAt_of_planeChart c hc
  obtain ⟨Φ, hΦ, ht, hval⟩ := hs.exists_ballSign h hS
  obtain ⟨Ψ, hΨ, ht'⟩ := hasTwistedSign_univ hcl hflat
  rw [univ_inter] at ht'
  filter_upwards [nhdsWithin_le_nhds (eventually_apply_meridian hS T hΨ ht' k),
    self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with r hr hr1 hr0
  intro c δ hc hδ g hg q₀ σ₀ hσ₀ u hu
  have hx : ∀ z, r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4)) ∈ ball 0 1 := fun z => by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr0.le]
    exact hr1
  have hc' : Continuous fun z => r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4)) :=
    (continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp c.continuous))).const_smul r
  let x : C(Circle, ↥(ball 0 1 \ raySurface S)) := ⟨fun z => ⟨_, hx z,
    (ball_mem_iff h hS hs.1 (hx z)).1 ((hδ z).1 ▸ (δ z).1.1.2)⟩, hc'.subtype_mk _⟩
  let p := (FundamentalGroup.circleLoop x).map continuous_subtype_val
  have hp : ∀ t : unitInterval,
      p t = r • (T.positiveMeridian k (Circle.exp (2 * Real.pi * t)) :
        EuclideanSpace ℝ (Fin 4)) := fun t => congrArg (fun y :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => r • (y : EuclideanSpace ℝ (Fin 4))) (hc _)
  rw [hval x c δ hδ g hg q₀ σ₀ hσ₀ u hu, eq_of_twistsAt hcl isOpen_ball (convex_ball 0 1)
    (fun y hy => hflat y hy.2) hΦ (hΨ.mono (sdiff_subset_sdiff_left (subset_univ _))) ht
    (fun y hy => ht' y hy.2) p fun t => (x _).2, hr p hp]

variable {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L.toLink} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {j : M → W}
  {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}

/-- **The restriction to the boundary.**  A spin structure of the boundary which is the restriction
of a spin characterization of the closed surface `F_C` has the value `-1` on the meridians of the
components in `C`, and the value `1` on those of the other components. -/
theorem IsSpinCharacterization.isMeridianValue [ConnectedSpace M]
    (hg : Kirby.IsSurgeryExterior L T M o g) (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : IsBoundaryMap o oW T g b j) (hS : IsCappingSurface L.toLink C S) {U : Opens W}
    [ConnectedSpace U] {i : M → U} (hi : ∀ y, (i y : W) = j y)
    {F : C(OrientedFrameBundle o, OrientedFrameBundle (oW.restrictOpens U))}
    {p : OrientedFrameBundle o} {σ : SpinStructureB o p}
    {s : SpinStructureB (oW.restrictOpens U) (F p)}
    (hs : IsSpinCharacterization s (closedSurface b η C S)) (hσ : σ.IsBoundaryOf i F s)
    (k : Fin m) : GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T k
      (if k ∈ C then -1 else 1) := by
  obtain ⟨a, ha⟩ := Kirby.RefinedWitness.exists_isMeridianValue σ T
    (hg.2.2.1.of_le (by simp)) hg.2.2.2 k
  obtain ⟨q₀, σ₀, hσ₀, c, c', hc, hcc', ⟨u, hu⟩, u', hu'⟩ := ha.1
  obtain ⟨hid, -, -, ⟨hd, hF, -⟩, hval⟩ := hσ
  have hfar : ∀ z l, (c z).1.1 ∉ T l '' univ ×ˢ ball (0 : ℂ) 2 := fun z l => by
    rintro ⟨⟨t, w⟩, ⟨-, hw⟩, h1⟩
    have h2 : ‖w‖ = 2 := by
      rw [hc] at h1
      simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk] at h1
      split_ifs at h1 <;> rw [(T.injective h1).2.1] <;> simp [Circle.norm_coe]
    exact (mem_ball_zero_iff.1 hw).ne h2
  let v : C(Circle, ClosedBall.PositiveFrames 4) :=
    ⟨fun z => ⟨ClosedBall.boundaryVectors 3 (c z), ClosedBall.boundaryVectors_mem _⟩,
      ((ClosedBall.continuous_boundaryVectors 3).comp c.continuous).subtype_mk _⟩
  have h1 := apply_eq_of_eventually hg hW hj (hd := hd) hfar hcc' (γ := F.comp c')
    (fun z => ⟨(congrArg Subtype.val (hF (c' z)).1).trans (hi _), fun l => ?_⟩) (v := v)
    (fun _ _ => rfl) s (e := (if k ∈ C then -1 else 1) * σ₀ u) ?_ (hu'.map F)
  · have h2 := (ha.2 q₀ σ₀ hσ₀ c c' hc hcc' u u' hu hu').symm.trans ((hval u').trans h1)
    exact mul_right_cancel h2 ▸ ha
  · obtain rfl : (fun y => (i y : W)) = j := funext hi
    have h1 := mfderiv_comp (c' z).1.1 ((contMDiff_subtype_val (n := 1) (I := 𝓡∂ 4)
      (U := U)).mdifferentiableAt (x := i (c' z).1.1) one_ne_zero)
      (hid.mdifferentiableAt one_ne_zero)
    rw [mfderiv_opens_subtype_val] at h1
    refine (congrArg (fun t : TangentBundle (𝓡∂ 4) U => (t.2 : EuclideanSpace ℝ (Fin 4)))
      ((hF (c' z)).2.2 l)).trans ?_
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
      A (vec (c' z) l)) h1.symm
  · filter_upwards [hs.eventually_apply_eq ⟨φ, hW⟩ hS k] with r hr δ hδ g hg
    exact hr c δ hc hδ g hg hσ₀ u hu

/-- **The spin structure of a sublink.**  Let `M` be given by surgery on the framed link `L`, so
that it is the boundary of the 2-handlebody `W` of `L`.  The spin structure `σ` of `M` belongs to
the sublink `C` if it is the restriction of a spin structure `s` of `W ∖ F_C` which extends over no
component of the closed surface `F_C`: the cores of the handles attached along `C`, capped off by a
surface `S` in the ball that `C` bounds. -/
def IsSublinkSpinStructure [ConnectedSpace M] (L : Knot.IntFramedLink (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L.toLink)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (C : Finset (Fin m))
    {p : OrientedFrameBundle o} (σ : SpinStructureB o p) : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
    (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W)
    (φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W) (b : EuclideanSpace ℝ (Fin 4) → W)
    (η : Fin m → ℂ × ℂ → W) (j : M → W) (S : Set (EuclideanSpace ℝ (Fin 4))) (U : Opens W)
    (_ : ConnectedSpace U) (i : M → U)
    (F : C(OrientedFrameBundle o, OrientedFrameBundle (oW.restrictOpens U)))
    (s : SpinStructureB (oW.restrictOpens U) (F p)),
    Kirby.IsTwoHandlebodyData oW T φ b η ∧ IsBoundaryMap o oW T g b j ∧
      IsCappingSurface L.toLink C S ∧ (U : Set W) = (closedSurface b η C S)ᶜ ∧
      (∀ x ∈ closedSurface b η C S,
        ¬ ExtendsAcross s (connectedComponentIn (closedSurface b η C S) x)) ∧
      (∀ y, (i y : W) = j y) ∧ σ.IsBoundaryOf i F s

/-- The spin structure of the sublink `C` has the value `-1` on the meridians of the components in
`C`, and the value `1` on those of the other components. -/
theorem IsSublinkSpinStructure.isMeridianValue [ConnectedSpace M]
    (hg : Kirby.IsSurgeryExterior L T M o g) {p : OrientedFrameBundle o} {σ : SpinStructureB o p}
    (h : IsSublinkSpinStructure L T g C σ) (k : Fin m) :
    GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T k
      (if k ∈ C then -1 else 1) := by
  obtain ⟨W, _, _, _, oW, φ, b, η, j, S, U, _, i, F, s, hW, hj, hS, hU, hs, hi, hσ⟩ := h
  exact IsSpinCharacterization.isMeridianValue hg hW hj hS hi ⟨hU, hs⟩ hσ k

end FurtherNotions.SpinSurface
