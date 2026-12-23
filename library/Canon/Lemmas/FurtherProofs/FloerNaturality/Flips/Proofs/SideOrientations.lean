/-
Orientations of the boundaries of sides which are joined by steps.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.SidePairs

/-!
# Orientations of the boundaries of sides

In a reading of steps the boundaries of the sides are oriented surfaces. When two sides are joined
by steps at rest near the basepoint, their boundaries agree there, and have the same orientation.

## Main result

* `FurtherProofs.FloerNaturality.SideReading.preservesOrientationAt_of_isCompositeOff`.
-/

noncomputable section

open CategoryTheory Set Filter Metric Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface SimpleClosedCurve

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {R : SideReading S T} {U V W : BasedSide X}

/-- Near the basepoint the map is the identity of the manifold, restricted to the boundaries, and it
is differentiable there. -/
private def IsGerm (R : SideReading S T) (g : R.surface U → R.surface V) : Prop :=
  MDifferentiableAt (𝓡 2) (𝓡 2) g (R.surface U).point ∧
    ∀ᶠ x in 𝓝 (R.surface U).point, R.incl V (g x) = R.incl U x

private theorem IsGerm.apply_point {g : R.surface U → R.surface V} (h : IsGerm R g) :
    g (R.surface U).point = (R.surface V).point :=
  (R.isSmoothEmbedding V).isEmbedding.injective
    (h.2.self_of_nhds.trans ((R.incl_point U).trans (R.incl_point V).symm))

private theorem IsGerm.comp {g : R.surface U → R.surface V} {g' : R.surface V → R.surface W}
    (h' : IsGerm R g') (h : IsGerm R g) : IsGerm R (g' ∘ g) := by
  have h1 := h.apply_point
  refine ⟨.comp _ (h1 ▸ h'.1) h.1, ?_⟩
  filter_upwards [h.2, h.1.continuousAt.eventually (h1 ▸ h'.2)] with x hx hx'
  exact hx'.trans hx

private theorem IsGerm.eventuallyEq {g g' : R.surface U → R.surface V} (h : IsGerm R g)
    (h' : ∀ᶠ x in 𝓝 (R.surface U).point, R.incl V (g' x) = R.incl U x) :
    g' =ᶠ[𝓝 (R.surface U).point] g := by
  filter_upwards [h.2, h'] with x hx hx'
  exact (R.isSmoothEmbedding V).isEmbedding.injective (hx'.trans hx.symm)

private theorem isGerm_id : IsGerm R (id : R.surface U → R.surface U) :=
  ⟨mdifferentiableAt_id, .of_forall fun _ => rfl⟩

/-- Near the basepoint the boundaries of two sides which are joined by steps agree, with their
orientations. -/
private theorem exists_isGerm {P : BasedSide X → Prop} {K : Set X.carrier} {φ : S.obj U ≅ S.obj W}
    (hφ : S.IsCompositeOff P K φ) (hw : X.basepoint ∈ K) :
    ∃ (g : R.surface U → R.surface W) (g' : R.surface W → R.surface U), IsGerm R g ∧ IsGerm R g' ∧
      PreservesOrientationAt (R.surface U).surface.orientation (R.surface W).surface.orientation g
        (R.surface U).point := by
  induction hφ with
  | refl U => exact ⟨id, id, isGerm_id, isGerm_id, preservesOrientationAt_id _⟩
  | @carry U V d _ _ _ h hd =>
    obtain ⟨g, hg⟩ := R.exists_diffeo d h
    have h1 : IsGerm R g := ⟨g.toDiffeomorph.contMDiff.mdifferentiable (by simp) _,
      ((R.incl U).continuous.continuousAt.eventually
        ((R.incl_point U).symm ▸ hd _ hw)).mono fun x hx => (hg x).trans hx⟩
    refine ⟨g, g.symm, h1, ⟨g.symm.toDiffeomorph.contMDiff.mdifferentiable (by simp) _,
      (g.symm.toDiffeomorph.continuous.continuousAt.eventually
        (g.symm.map_point.symm ▸ h1.2)).mono fun y hy => ?_⟩, g.isOrientationPreserving _⟩
    exact hy.symm.trans (congrArg (R.incl V) (g.toDiffeomorph.apply_symm_apply y))
  | @bend U V ψ φ _ _ hψ hwψ _ hφ =>
    obtain ⟨K', _, h, -, ⟨D, -, hD, hDK⟩, -, hh, -⟩ := R.exists_bend hψ hwψ hφ
    set B := ψ.symm '' closedBall 0 128
    have hB : IsClosed B := ((isCompact_closedBall _ _).image_of_continuousOn
      (ψ.continuousOn_symm.mono hψ.closedBall_subset)).isClosed
    have hwB : X.basepoint ∉ B := by
      rintro ⟨p, hp, h⟩
      exact hwψ (h ▸ ψ.map_target (hψ.closedBall_subset hp))
    have hfr {x : X.carrier} (hx : x ∉ B) : x ∈ frontier V.carrier ↔ x ∈ frontier U.carrier :=
      mem_frontier_iff_of_isBendIn hψ fun h' =>
        hx (image_mono (closedBall_subset_closedBall (by norm_num)) h')
    have hK' {y : R.surface V} (hy : R.incl V y ∉ B) : y ∉ K'.curve.range := by
      rintro ⟨t, rfl⟩
      exact hy (hDK t ▸ (hD (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)).2)
    have h0 (V : BasedSide X) : ∀ᶠ y in 𝓝 (R.surface V).point, R.incl V y ∉ B :=
      (R.incl V).continuous.continuousAt.eventually
        (hB.isOpen_compl.mem_nhds (by rwa [R.incl_point]))
    have h1 : K'.base.point ∉ K'.cap.centres := K'.cap.mapsTo_toFun K'.notMem
    have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) (fun y : K'.base => K'.cap.invFun y) K'.base.point :=
      (CutAndCap.contMDiffAt_invFun h1).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt (𝓡 2) (𝓡 2) (fun y : R.surface V => (K'.cap.toFun y : K'.base))
        (R.surface V).point := (CutAndCap.contMDiffAt_toFun K'.notMem).mdifferentiableAt (by simp)
    have h4 : PreservesOrientationAt K'.base.surface.orientation (R.surface V).surface.orientation
        (fun y : K'.base => K'.cap.invFun y) K'.base.point :=
      CutAndCap.preservesOrientationAt_invFun h1
    have h5 := h.toDiffeomorph.contMDiff.mdifferentiable (by simp) (R.surface U).point
    refine ⟨(fun y : K'.base => K'.cap.invFun y) ∘ h,
      h.symm ∘ fun y : R.surface V => (K'.cap.toFun y : K'.base),
      ⟨.comp _ (h.map_point ▸ h2) h5, (h0 U).mono fun x hx => ?_⟩,
      ⟨.comp _ (h.symm.toDiffeomorph.contMDiff.mdifferentiable (by simp) _) h3,
        (h0 V).mono fun y hy => ?_⟩,
      .comp (h.map_point ▸ h4) (h.isOrientationPreserving _) (h.map_point ▸ h2) h5⟩
    · obtain ⟨y, hy⟩ := (R.range_incl V).ge ((hfr hx).2 ((R.range_incl U).le (mem_range_self x)))
      exact (congrArg (R.incl V) ((congrArg K'.cap.invFun (hh x y hy.symm hx)).trans
        (K'.cap.leftInvOn (hK' (hy ▸ hx))))).trans hy
    · obtain ⟨x, hx⟩ := (R.range_incl U).ge ((hfr hy).1 ((R.range_incl V).le (mem_range_self y)))
      exact (congrArg (R.incl U) ((congrArg h.symm (hh x y hx (hx ▸ hy))).symm.trans
        (h.toDiffeomorph.symm_apply_apply x))).trans hx
  | @symm U V φ _ ih =>
    obtain ⟨g, g', hg, hg', ho⟩ := ih
    refine ⟨g', g, hg', hg, ?_⟩
    rw [← hg.apply_point]
    exact ho.of_comp_right ((preservesOrientationAt_id _).congr
      (isGerm_id.eventuallyEq (hg'.comp hg).2)) (hg.apply_point ▸ hg'.1) hg.1
  | trans _ _ ih ih' =>
    obtain ⟨g, g', hg, hg', ho⟩ := ih
    obtain ⟨k, k', hk, hk', ho'⟩ := ih'
    exact ⟨k ∘ g, g' ∘ k', hk.comp hg, hg'.comp hk',
      .comp (hg.apply_point ▸ ho') ho (hg.apply_point ▸ hk.1) hg.1⟩

/-- **Orientations.** The boundaries of two sides which are joined by steps at rest near the
basepoint have the same orientation there. -/
theorem SideReading.preservesOrientationAt_of_isCompositeOff {P : BasedSide X → Prop}
    {K : Set X.carrier} {φ : S.obj U ≅ S.obj W} (hφ : S.IsCompositeOff P K φ)
    (hw : X.basepoint ∈ K) {g : R.surface U → R.surface W}
    (hg : ∀ᶠ x in 𝓝 (R.surface U).point, R.incl W (g x) = R.incl U x) :
    PreservesOrientationAt (R.surface U).surface.orientation (R.surface W).surface.orientation g
      (R.surface U).point := by
  obtain ⟨g', -, h, -, ho⟩ := exists_isGerm (R := R) hφ hw
  exact ho.congr (h.eventuallyEq hg)

end FurtherProofs.FloerNaturality

end
