/-
The spin structure of the ball part of the complement of a closed surface.
-/
import Canon.Lemmas.FurtherNotions.SpinSurface.Characterization
import Canon.Lemmas.FurtherNotions.SpinSurface.ConeMap
import Canon.Lemmas.FurtherNotions.SpinSurface.FrameCollar
import Canon.Lemmas.FurtherNotions.SpinSurface.MeridianSign
import Canon.Lemmas.FurtherNotions.SpinSurface.Models.BallFrames
import Canon.Lemmas.FurtherNotions.SpinSurface.OpenSpin
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.ContractibleSpin
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Pattern.CocycleLoop

/-!
# The ball part of the complement of the closed surface

Let `W` be a 2-handlebody and `F` the closed surface in it that consists of cores of handles and
of a surface in the ball.  Off the cocores `W` is contractible, so it has a spin structure there,
and it embeds in `ℝ⁴` such that `F` goes into the surface with the rays.  The product of this
structure with the sign character of the surface with the rays is a spin structure off `F` and off
the cocores which extends across no component of `F`.

## Main results

* `FurtherNotions.SpinSurface.isConnected_compl_union_cocores`: the complement of the surface and of the
  cocores is connected.
* `FurtherNotions.SpinSurface.exists_spin_ballPart`: the spin structure, with its values on the framed
  meridians of the surface and of the link.
-/

open scoped Manifold ContDiff
open Metric Set Topology TopologicalSpace Manifold VanKampen SimplyConnectedFour

noncomputable section

namespace FurtherNotions.SpinSurface

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {C : Finset (Fin m)} {S : Set (EuclideanSpace ℝ (Fin 4))}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

/-- The value of a cocycle on a closed curve. -/
theorem segOn_circle {X H : Type*} [TopologicalSpace X] [Group H] (Φ : ∀ a b : X, Path a b → H)
    (f : C(Circle, X)) : segOn Φ (fun t => f (Circle.exp t)) 0 (2 * Real.pi) =
      Φ _ _ (FundamentalGroup.circleLoop f) := by
  rw [segOn_eq Φ (by fun_prop)]
  refine congr_of_forall_eq Φ _ _ fun t => ?_
  show f (Circle.exp (0 + t * (2 * Real.pi - 0))) = f (Circle.exp (2 * Real.pi * t))
  rw [zero_add, sub_zero, mul_comm]

/-- Off the cocores, the map to `ℝ⁴` carries the closed surface, and only its points, to the surface
with the rays. -/
theorem coneMap_mem_raySurface_iff (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hS : IsCappingSurface L C S) {p : W} (hp : p ∉ cocores η) :
    coneMap φ p ∈ raySurface S ↔ p ∈ closedSurface b η C S := by
  have h := isHandleMaps hW
  rcases exists_ball_or_handle hW p with ⟨x, hx, rfl⟩ | ⟨i, q, hq, rfl⟩
  · rw [coneMap_ball hW hx, mem_raySurface_iff (mem_closedBall_zero_iff.1 hx),
      ball_mem_closedSurface_iff h hS hx]
  · have h0 : 0 < ‖q.1‖ := norm_pos_iff.2 fun h0 => hp ((handle_mem_cocores_iff hW hq).2 h0)
    rw [coneMap_handle hW i hq, smul_mem_raySurface_iff (norm_eq_of_mem_sphere _)
      (one_le_inv₀ h0 |>.2 (mem_closedBall_zero_iff.1 hq.1)), apply_mem_cappingSurface_iff hS,
      handle_mem_closedSurface_iff h hS hq]

/-- A chart of the closed surface off the cocores is carried to a chart of the surface with the
rays. -/
theorem isOpenEmbedding_coneMap_symm (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (c : PlaneChart (ℝ × ℝ) W (closedSurface b η C S)) (hc : c.source ⊆ (cocores η)ᶜ) :
    IsOpenEmbedding fun q => coneMap φ (c.toHomeomorph.symm q : c.source) := by
  have h1 : IsEmbedding fun q : ℂ × ℝ × ℝ =>
      (⟨(c.toHomeomorph.symm q : c.source), hc (c.toHomeomorph.symm q).2⟩ : ↥(cocores η)ᶜ) :=
    (IsEmbedding.inclusion hc).comp c.toHomeomorph.symm.isEmbedding
  have h2 := (isClosedEmbedding_coneMap hW).isEmbedding.comp h1
  refine .of_continuous_injective_isOpenMap h2.continuous h2.injective ?_
  refine Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ × ℝ × ℝ)
    (F := EuclideanSpace ℝ (Fin 4)) ?_ continuous_id Function.injective_id
    (fun p => ⟨OpenPartialHomeomorph.refl _, mem_univ p⟩)
    (fun p => ⟨OpenPartialHomeomorph.refl _, mem_univ p⟩) h2.continuous h2.injective
  simp [Module.finrank_prod, Complex.finrank_real_complex]

/-- The complement of the cocores. -/
def offCocores (hW : Kirby.IsTwoHandlebodyData oW T φ b η) : Opens W :=
  ⟨(cocores η)ᶜ, (isClosed_cocores hW).isOpen_compl⟩

/-- The closed surface is closed. -/
theorem isClosed_closedSurface (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hS : IsCappingSurface L C S) : IsClosed (closedSurface b η C S) := by
  have h := isHandleMaps hW
  have := h.t2Space
  exact (isCompact_closedSurface h hS).isClosed

/-- The complement of the cocores and of the closed surface is connected. -/
theorem isConnected_compl_union_cocores (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hS : IsCappingSurface L C S) : IsConnected (closedSurface b η C S ∪ cocores η)ᶜ := by
  have h := isHandleMaps hW
  have : ContractibleSpace (offCocores hW) := contractibleSpace_compl_cocores hW
  have h1 := isConnected_of_compl_subset (M := offCocores hW)
    ((isClosed_closedSurface hW hS).preimage continuous_subtype_val)
    (fun x hx => exists_chart_opens (fun y hy => exists_planeChart h hS hy) (offCocores hW) hx)
    Subset.rfl
  convert h1.image _ continuous_subtype_val.continuousOn using 1
  ext p
  constructor
  · intro hp
    exact ⟨⟨p, fun h => hp (Or.inr h)⟩, fun h => hp (Or.inl h), rfl⟩
  · rintro ⟨p, hp, rfl⟩ (h | h)
    exacts [hp h, p.2 h]

open OrientedFrameBundle FundamentalGroup in
/-- **The spin structure of the ball part.**  A spin structure `τ` of the complement of the cocores
and a sign cocycle `Φ` of `ℝ⁴` off the surface with the rays give a spin structure off the cocores
and the closed surface. -/
theorem exists_spin_mul (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (hS : IsCappingSurface L C S)
    {A : Opens W} [ConnectedSpace A] (hA : (A : Set W) = (closedSurface b η C S ∪ cocores η)ᶜ)
    {Φ : ∀ x y : EuclideanSpace ℝ (Fin 4), Path x y → ℤˣ}
    (hΦ : IsCocycleOn (univ \ raySurface S) Φ) [ConnectedSpace (offCocores hW)]
    (hAX : A ≤ offCocores hW) {q : OrientedFrameBundle (oW.restrictOpens A)}
    (τ : SpinStructureB (oW.restrictOpens (offCocores hW)) (inclFrames hAX q)) :
    ∃ s : SpinStructureB (oW.restrictOpens A) q,
      ∀ (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens A))) (g : FundamentalGroup _ q),
        RepresentsLoop g δ → s.1 g = τ.1 (FundamentalGroup.map (inclFrames hAX) q g) *
          segOn Φ (fun t => coneMap φ (proj (δ (Circle.exp t)) : A)) 0 (2 * Real.pi) := by
  let f : C(A, EuclideanSpace ℝ (Fin 4)) := ⟨fun p => coneMap φ p,
    (isClosedEmbedding_coneMap hW).continuous.comp (continuous_inclusion hAX)⟩
  have hf : ∀ p : A, f p ∈ univ \ raySurface S := fun p => by
    have hp : (p : W) ∈ (closedSurface b η C S ∪ cocores η)ᶜ := hA ▸ p.2
    exact ⟨trivial, fun h => hp (Or.inl ((coneMap_mem_raySurface_iff hW hS
      fun h => hp (Or.inr h)).1 h))⟩
  obtain ⟨ε, -, hε⟩ := hΦ.exists_monoidHom_isConj f hf (proj q)
  refine ⟨SpinStructureB.twist ε (SpinStructureB.pullMap (preserves_inclusion hAX)
    (contMDiff_inclusion hAX) rfl τ), fun δ g hg => ?_⟩
  have h1 := hε _ _ (hg.map proj)
  rw [isConj_iff_eq, Int.units_inv_eq_self] at h1
  exact congrArg (τ.1 (FundamentalGroup.map (inclFrames hAX) q g) * ·) h1

open OrientedFrameBundle PlaneChart in
/-- **Framed meridians.**  At a point of the closed surface off the cocores there is a disc of
frames that meets the surface only in the component of the point, and a sign cocycle of `ℝ⁴` has
the value `-1` on the image of its rim. -/
theorem exists_frameDisc (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (hS : IsCappingSurface L C S)
    {A : Opens W} (hA : (A : Set W) = (closedSurface b η C S ∪ cocores η)ᶜ)
    (hAX : A ≤ offCocores hW) {Φ : ∀ x y : EuclideanSpace ℝ (Fin 4), Path x y → ℤˣ}
    (hΦ : IsCocycleOn (univ \ raySurface S) Φ)
    (ht : ∀ y ∈ raySurface S, TwistsAt (raySurface S) Φ y) {x : W}
    (hx : x ∈ closedSurface b η C S) (hxc : x ∉ cocores η) :
    ∃ (Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle (oW.restrictOpens (offCocores hW))))
      (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens A))),
      (∀ w, ((proj (Δ w) : offCocores hW) : W) ∈
        (A : Set W) ∪ connectedComponentIn (closedSurface b η C S) x) ∧
      (∀ z, inclFrames hAX (δ z) = Δ (Circle.toClosedBall z)) ∧
      segOn Φ (fun t => coneMap φ (proj (δ (Circle.exp t)) : A)) 0 (2 * Real.pi) = -1 := by
  have h := isHandleMaps hW
  set X := offCocores hW
  obtain ⟨c, hc⟩ := exists_chart_opens (fun y hy => exists_planeChart h hS hy) X
    (x := ⟨x, hxc⟩) hx
  obtain ⟨p, hp⟩ := exists_proj_eq (oW.restrictOpens X) (by simp) ⟨x, hxc⟩
  have hpx : ((proj p : X) : W) = x := congrArg Subtype.val hp
  have hpF : ((proj p : X) : W) ∈ closedSurface b η C S := hpx.symm ▸ hx
  obtain ⟨c₁, c₂, -, -, hc₂, hcirc⟩ := exists_frameChart c p hpF (hp ▸ hc) isOpen_univ trivial
  -- the disc of frames
  let Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle (oW.restrictOpens X)) :=
    ⟨fun w => (c₂.toHomeomorph.symm (w, 0) : c₂.source),
      (isOpenEmbedding_symm c₂).continuous.comp (by fun_prop)⟩
  have hΔA : ∀ w : closedBall (0 : ℂ) 1, (w : ℂ) ≠ 0 →
      ((proj (Δ w) : X) : W) ∈ (A : Set W) := fun w hw => by
    rw [hA]
    exact fun h => h.elim (fun h => hw ((symm_mem_iff c₂ (w, 0)).1 h)) (proj (Δ w) : X).2
  have hrange : ∀ z : Circle, Δ (Circle.toClosedBall z) ∈ range (inclFrames (o := oW) hAX) :=
    fun z => by
      rw [range_inclFrames]
      exact hΔA _ (Circle.coe_ne_zero z)
  choose δ hδ using hrange
  have hδc : Continuous δ := by
    refine (isOpenEmbedding_inclFrames (o := oW) hAX).isInducing.continuous_iff.2 ?_
    exact (Δ.continuous.comp Circle.toClosedBall.continuous).congr fun z => (hδ z).symm
  refine ⟨Δ, ⟨δ, hδc⟩, fun w => ?_, hδ, ?_⟩
  · by_cases hw : (w : ℂ) = 0
    · right
      have h1 := ((isPreconnected_inter_source c₂).image _
        (continuous_subtype_val.comp proj.continuous).continuousOn).subset_connectedComponentIn
        (F := closedSurface b η C S) (x := x) ⟨p, ⟨hpF, hc₂⟩, hpx⟩ ?_
      · exact h1 ⟨Δ w, ⟨(symm_mem_iff c₂ (w, 0)).2 hw, (c₂.toHomeomorph.symm (w, 0)).2⟩, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hy.1
    · exact Or.inl (hΔA w hw)
  · let c' := ofOpen X.isOpen c₁
    have hc' : c'.source ⊆ (cocores η)ᶜ := by
      rintro _ ⟨q, rfl⟩
      exact Subtype.prop _
    have hψ := isOpenEmbedding_coneMap_symm hW c' hc'
    have hψC : ∀ q, coneMap φ (c'.toHomeomorph.symm q : c'.source) ∈ raySurface S ↔ q.1 = 0 :=
      fun q => (coneMap_mem_raySurface_iff hW hS (hc' (Subtype.prop _))).trans (symm_mem_iff c' q)
    have h1 := (ht _ ((hψC 0).2 rfl)).apply_circleLoop hψ hψC
      (hΦ.mono (sdiff_subset_sdiff_left (subset_univ _))) ⟨0, rfl⟩ one_pos 0
    have h2 : ∀ z : Circle, coneMap φ (proj (δ z) : A) =
        coneMap φ (c'.toHomeomorph.symm ((z : ℂ), 0) : c'.source) := fun z => by
      have h3 : (proj (inclFrames hAX (δ z)) : X) = circle c₁ z := by
        rw [hδ]
        exact hcirc z
      exact congrArg (fun y : X => coneMap φ y) h3
    let f : C(Circle, EuclideanSpace ℝ (Fin 4)) :=
      ⟨fun z => coneMap φ (c'.toHomeomorph.symm ((z : ℂ), 0) : c'.source),
        hψ.continuous.comp (f := fun z : Circle => ((z : ℂ), (0 : ℝ × ℝ))) (by fun_prop)⟩
    refine ((segOn_congr Φ fun t _ => h2 _).trans (segOn_circle Φ f)).trans
      ((congr_of_forall_eq Φ _ _ fun t => congrArg (fun w : ℂ =>
        coneMap φ (c'.toHomeomorph.symm (w, 0) : c'.source)) ?_).trans h1)
    rw [Circle.coe_exp]
    push_cast
    rw [one_mul]

/-- The sign of the positive meridians of the sphere, also after a small dilatation. -/
theorem eventually_segOn_positiveMeridian (hS : IsCappingSurface L C S) (T : Knot.Tube L)
    {Φ : ∀ x y : EuclideanSpace ℝ (Fin 4), Path x y → ℤˣ}
    (hΦ : IsCocycleOn (univ \ raySurface S) Φ)
    (ht : ∀ y ∈ raySurface S, TwistsAt (raySurface S) Φ y) (k : Fin m) :
    ∀ᶠ r in 𝓝 (1 : ℝ), segOn Φ (fun t => r • (T.positiveMeridian k (Circle.exp t) :
      EuclideanSpace ℝ (Fin 4))) 0 (2 * Real.pi) = if k ∈ C then -1 else 1 := by
  filter_upwards [eventually_apply_meridian hS T hΦ ht k] with r hr
  let f : C(Circle, EuclideanSpace ℝ (Fin 4)) :=
    ⟨fun z => r • (T.positiveMeridian k z : EuclideanSpace ℝ (Fin 4)), by fun_prop⟩
  exact (segOn_circle Φ f).trans (hr (FundamentalGroup.circleLoop f) fun t => rfl)

/-- Every component of the closed surface has a point off the cocores. -/
theorem exists_mem_component_notMem_cocores (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hS : IsCappingSurface L C S) {x : W} (hx : x ∈ closedSurface b η C S) :
    ∃ y ∈ connectedComponentIn (closedSurface b η C S) x, y ∉ cocores η := by
  have h := isHandleMaps hW
  by_cases hxc : x ∈ cocores η
  · obtain ⟨i, q, ⟨h0, h1⟩, rfl⟩ := mem_iUnion.1 hxc
    have hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
      ⟨by simp [mem_singleton_iff.1 h0], h1⟩
    obtain ⟨hi, h2⟩ := (handle_mem_closedSurface_iff h hS hq).1 hx
    have hc : ContinuousOn (fun w => η i (w, 0)) (closedBall (0 : ℂ) 1) :=
      (h.continuousOn_handle i).comp (by fun_prop) fun w hw => ⟨hw, by simp⟩
    refine ⟨η i (1, 0), ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _
      hc).subset_connectedComponentIn ⟨q.1, hq.1, by rw [← h2]⟩ ?_ ⟨1, by simp, rfl⟩, ?_⟩
    · exact (subset_biUnion_of_mem (u := fun i => (fun w => η i (w, 0)) '' closedBall (0 : ℂ) 1)
        (show i ∈ (C : Set (Fin m)) from hi)).trans subset_union_right
    · rw [handle_mem_cocores_iff hW (by simp)]
      exact one_ne_zero
  · exact ⟨x, mem_connectedComponentIn hx, hxc⟩

open OrientedFrameBundle FundamentalGroup in
/-- **The ball part of the complement of the closed surface.**  Off the closed surface and the
cocores there is a spin structure that has the value `-1` on a framed meridian of every component
of the surface; on the frames of the spheres in the ball over the positive meridians it is the
structure of the sphere, times `-1` for the components that bound the surface. -/
theorem exists_spin_ballPart (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hS : IsCappingSurface L C S) {A : Opens W} [ConnectedSpace A]
    (hA : (A : Set W) = (closedSurface b η C S ∪ cocores η)ᶜ)
    (q : OrientedFrameBundle (oW.restrictOpens A)) :
    ∃ s : SpinStructureB (oW.restrictOpens A) q,
      (∀ x ∈ closedSurface b η C S, ∃ (Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle oW))
        (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens A))),
        (∀ w, (proj (Δ w) : W) ∈
          (A : Set W) ∪ connectedComponentIn (closedSurface b η C S) x) ∧
        IsImageLoop (Subtype.val : A → W) δ (Δ.comp Circle.toClosedBall) ∧
        ∀ g, RepresentsLoop g δ → s.1 g = -1) ∧
      ∀ k, ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ (c : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
        (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens A))),
        (∀ z, (c z).1.1 = T.positiveMeridian k z) →
        (∀ z, ((δ z).1.1 : W) = b (r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4))) ∧
          ∀ i, (vec (δ z) i : EuclideanSpace ℝ (Fin 4)) = mfderiv (𝓡 4) (𝓡∂ 4) b
            (r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4)))
            (ClosedBall.boundaryVectors 3 (c z) (finCongr finrank_euclideanSpace_fin i))) →
        ∀ g, RepresentsLoop g δ → ∀ {q₀ : OrientedFrameBundle (sphereOrientation 3)}
          {σ₀ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀ →* ℤˣ},
          IsGeneralisedSpinClass (-1) σ₀ → ∀ u, RepresentsLoop u c →
            s.1 g = (if k ∈ C then -1 else 1) * σ₀ u := by
  have hXc : ContractibleSpace (offCocores hW) := contractibleSpace_compl_cocores hW
  have hAX : A ≤ offCocores hW := fun x hx h =>
    (hA ▸ hx : x ∈ (closedSurface b η C S ∪ cocores η)ᶜ) (Or.inr h)
  obtain ⟨Φ, hΦ, ht⟩ := hasTwistedSign_univ (E := ℝ × ℝ) (isClosed_raySurface hS.isCompact.isClosed)
    fun x hx => by
      obtain ⟨c, hc⟩ := exists_planeChart_raySurface hS T hx
      exact isFlatAt_of_planeChart c hc
  rw [univ_inter] at ht
  obtain ⟨τ⟩ := nonempty_spinStructureB_of_contractibleSpace (inclFrames (o := oW) hAX q)
  obtain ⟨s, hs⟩ := exists_spin_mul hW hS hA hΦ hAX τ
  refine ⟨s, fun x hx => ?_, fun k => ?_⟩
  · obtain ⟨y, hy, hyc⟩ := exists_mem_component_notMem_cocores hW hS hx
    obtain ⟨Δ, δ, hΔ, hδ, hval⟩ := exists_frameDisc hW hS hA hAX hΦ ht
      (connectedComponentIn_subset _ _ hy) hyc
    refine ⟨(openFrames oW (offCocores hW)).comp Δ, δ, fun w => ?_, fun z => ?_, fun g hg => ?_⟩
    · rw [connectedComponentIn_eq hy]
      exact hΔ w
    · have h1 : openFrames oW (offCocores hW) (Δ (Circle.toClosedBall z)) =
          openFrames oW A (δ z) := by
        rw [← hδ, openFrames_inclFrames]
      exact h1 ▸ isImageFrame_push (oW.restrictOpens_preserves A) contMDiff_subtype_val (δ z)
    · have h1 : (inclFrames hAX).comp δ = Δ.comp Circle.toClosedBall := ContinuousMap.ext hδ
      have h2 := hg.map (inclFrames hAX)
      rw [h1] at h2
      rw [hs δ g hg, hval, h2.eq_one_iff_nullhomotopic.2
        (Circle.nullhomotopic_of_extends_closedBall Δ), map_one, one_mul]
  · filter_upwards [nhdsWithin_le_nhds (eventually_segOn_positiveMeridian hS T hΦ ht k),
      self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with r hr hr1 hr0
    intro c δ hc hδ g hg q₀ σ₀ hσ₀ u hu
    have hx : ∀ z, r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4)) ∈ ball 0 1 := fun z => by
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr0.le]
      exact hr1
    rw [hs δ g hg, mul_comm]
    congr 1
    · rw [← hr]
      refine segOn_congr Φ fun t _ => ?_
      show coneMap φ ((δ (Circle.exp t)).1.1 : A) = _
      rw [(hδ _).1, coneMap_ball hW (ball_subset_closedBall (hx _)), hc]
    · refine apply_eq_of_convex (δ := (inclFrames hAX).comp δ) (c := c) isOpen_ball
        (convex_ball 0 1) ((contMDiffOn_smoothBall hW).mono (ball_subset_smoothBall T)) hW.2.2.2.2
        (fun x hx => ball_notMem_cocores hW (ball_subset_closedBall hx)) τ
        (x := ⟨fun z => ⟨_, hx z⟩, ?_⟩) (fun z => ⟨(hδ z).1, fun i => ?_⟩) (hg.map _) hσ₀ hu
      · exact ((continuous_subtype_val.comp (continuous_fst.comp
          (continuous_subtype_val.comp c.continuous))).const_smul r).subtype_mk _
      · have h1 : (vec (inclFrames hAX (δ z)) i : EuclideanSpace ℝ (Fin 4)) = vec (δ z) i :=
          (vec_pushMap (δ z) i).trans (DFunLike.congr_fun (mfderiv_inclusion hAX (δ z).1.1) _)
        exact h1.trans ((hδ z).2 i)

end FurtherNotions.SpinSurface
