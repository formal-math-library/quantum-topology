import Canon.Bridge.Proofs.SpinModular.FrameClasses.Presentation
import Canon.Bridge.Proofs.WRT.LinkTracePresentation
import Canon.Kirby.SurgeryMeridian
import Canon.Lemmas.Kirby.TraceManifold
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.PairValue

/-!
# Surgery on a link with framed loops beside it

The proofs about the dichromatic invariant glue a link `F` in space, with framed loops `K` beside
it, onto a closed oriented 3-manifold with framed loops. This is surgery on `F` in the 3-sphere, in
the official sense, along a tube that keeps off `K`, by a map of the exterior that carries the
vectors along `K` to the given ones.

## Main results

* `Published3.Links.PairPresentation.isPairPresentation_iff`
-/

noncomputable section

open Set Function Metric Canon
open scoped Manifold ContDiff Topology Real

namespace Published3.Links.PairPresentation

variable {Y : ClosedOrientedManifold 3} {m : ℕ} {T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier}
  {F K : SpatialFramedLink} {e : Fin m ≃ Fin K.numComponents}

/-- The link of a framed link in space, with circles of length `2π`, in the 3-sphere with its
framing numbers. -/
abbrev sphereLink (F : SpatialFramedLink) :
    Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) F.numComponents :=
  ⟨(Knot.Link.ofPeriodOne F.toLink (Equiv.refl _)).toSphere, F.framingNumber⟩

/-- A gluing of the proofs is surgery in the official sense. -/
theorem exists_isSurgeryExterior (h : HandleCalculus.IsPairPresentation Y T F K e) :
    ∃ (S : Knot.Tube (sphereLink F).toLink) (g : SphereThree → Y.carrier),
      Kirby.IsSurgeryExterior (sphereLink F) S Y.carrier
          (Manifold.Orientation.ofOther Y.orientation) g ∧
        Disjoint (toSphereThree '' K.toFramedLink.image) (closure (⋃ i, range (S i))) ∧
          ∀ i t, tangentMap (𝓡 3) (𝓡 3) (g ∘ toSphereThree) (K.toFramedLink.band (e i) t) =
            T i t := by
  obtain ⟨hdisj, τ, ψ, σ, hτ, hg, hT⟩ := h
  have hK : IsCompact (toSphereThree '' K.toFramedLink.image) := by
    rw [K.toFramedLink_image_eq]
    exact K.toLink.isCompact_image.image contMDiff_toSphereThree.continuous
  have hKF : toSphereThree '' K.toFramedLink.image ⊆ F.toLink.sphereImageᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    rw [toSphereThree_injective hyx, ← F.toFramedLink_image_eq] at hy
    exact disjoint_left.1 hdisj hx hy
  obtain ⟨C, hC, hKC, hCF⟩ :=
    exists_compact_between hK F.toLink.isClosed_sphereImage.isOpen_compl hKF
  choose δ hδ0 hδ using fun i => hg.tubes.exists_thin i
    (hC.isClosed.preimage contMDiff_toSphereThree.continuous) fun t (h : toSphereThree _ ∈ C) =>
      hCF h ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩
  have hg' := hg.shrink hδ0
  have hτ' := hτ.shrink hδ0
  obtain ⟨h, h1, h2, h3⟩ := hg'.isSurgeryAlong (Equiv.refl _) (T :=
    (Knot.Tube.ofPeriodOne hg'.tubes (Equiv.refl _)).toSphere) fun _ => rfl
  refine ⟨(Knot.Tube.ofPeriodOne hg'.tubes (Equiv.refl _)).toSphere, ψ,
    ⟨Knot.Tube.sphereLinkingNumber_corePair_ofPeriodOne hτ' (Equiv.refl _), ⟨h, h1⟩, h2, h3⟩,
    ?_, hT⟩
  refine (disjoint_compl_right (a := interior C)).mono hKC ?_
  rw [← closure_compl]
  refine closure_mono (iUnion_subset fun i => ?_)
  rintro _ ⟨p, rfl⟩ hp
  refine hδ i ((2 * π)⁻¹ * p.1) (squeeze (δ i) p.2) (norm_squeeze_lt (hδ0 i) p.2) ?_
  rw [mem_preimage, Knot.toSphereThree_eq_stereoInv]
  exact hp

/-- Surgery in the official sense is a gluing of the proofs. -/
theorem isPairPresentation_of_isSurgeryExterior {S : Knot.Tube (sphereLink F).toLink}
    {g : SphereThree → Y.carrier}
    (h : Kirby.IsSurgeryExterior (sphereLink F) S Y.carrier
      (Manifold.Orientation.ofOther Y.orientation) g)
    (hdisj : Disjoint (toSphereThree '' K.toFramedLink.image) (closure (⋃ i, range (S i))))
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (g ∘ toSphereThree) (K.toFramedLink.band (e i) t) =
      T i t) :
    HandleCalculus.IsPairPresentation Y T F K e := by
  obtain ⟨hlk, ⟨h, hg⟩, hsm, hor⟩ := h
  have hb := Kirby.Trace.connectedSpace_boundary_attachingMap S
  have : ConnectedSpace Y.carrier := h.symm.surjective.connectedSpace h.symm.continuous
  have : SecondCountableTopology Y.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y.carrier
  have hal : WRT.IsSurgeryAlong S (Manifold.Orientation.ofOther Y.orientation) g :=
    ⟨h, hg, hsm, hor⟩
  obtain ⟨σ₀, ψ₀, g₀, hψ₀⟩ := hal.exists_isSurgeryExchange
  rw [Manifold.Orientation.toOther_ofOther] at g₀
  -- a thinner tube comes from space
  have hcore : ∀ i t, S i (2 * π * t, 0) = toSphereThree (F.curve i t) := fun i t => by
    rw [S.core, Knot.toSphereThree_eq_stereoInv]
    show Knot.stereoInv (F.curve i ((2 * π)⁻¹ * (2 * π * t))) = _
    rw [inv_mul_cancel_left₀ (by positivity)]
  have hsys := S.isTubeSystem_periodOne
  choose δ hδ0 hδ using fun i => exists_radius_notMem (C := {Knot.spherePole})
    (hsys.isLocalDiffeomorph i).contMDiff.continuous (hsys.periodic i) isClosed_singleton
    fun t (h : S i (2 * π * t, 0) = _) => Knot.stereoInv_ne_spherePole (F.curve i t)
      ((congrFun Knot.toSphereThree_eq_stereoInv _).symm.trans ((hcore i t).symm.trans h))
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ∀ i, ε ≤ δ i := by
    rcases isEmpty_or_nonempty (Fin F.numComponents) with hn | hn
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min δ
      exact ⟨δ j, hδ0 j, hj⟩
  have hsq : ∀ w : ℂ, Knot.radialShrink (ε ^ 2)⁻¹ ((ε : ℂ) * w) = squeeze ε w := fun w => by
    have hn : (ε ^ 2)⁻¹ * Complex.normSq ((ε : ℂ) * w) = ‖w‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le,
        mul_pow, inv_mul_cancel_left₀ (by positivity)]
    rw [Knot.radialShrink, hn, squeeze_eq hε, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  obtain ⟨R, hR⟩ := Knot.Tube.exists_toSphere_eq
    ((S.squeeze (fun _ => (ε ^ 2)⁻¹) fun _ => by positivity).scale ε hε.ne') fun i p he => by
      refine hδ i ((2 * π)⁻¹ * p.1) (squeeze ε p.2) ((norm_squeeze_lt hε _).trans_le (hεδ i)) ?_
      show S i (2 * π * ((2 * π)⁻¹ * p.1), squeeze ε p.2) = _
      rw [mul_inv_cancel_left₀ (by positivity), ← hsq]
      exact he
  have hRS : ∀ i t w, toSphereThree (R i (t, w)) = S i (t, squeeze ε w) := fun i t w => by
    rw [Knot.toSphereThree_eq_stereoInv, ← hsq]
    exact congrFun (congrArg (fun T => T.toFun i) hR) (t, w)
  have htub : F.toLink.IsOpenTubeFamily R.toPeriodOne :=
    { smooth := R.isOpenTubeFamily_toPeriodOne.smooth
      periodic := R.isOpenTubeFamily_toPeriodOne.periodic
      deriv_bijective := R.isOpenTubeFamily_toPeriodOne.deriv_bijective
      eq_imp := R.isOpenTubeFamily_toPeriodOne.eq_imp
      core := fun i t => toSphereThree_injective (by
        rw [R.toPeriodOne_apply, hRS, Canon.squeeze_zero, hcore]) }
  have hex : IsSurgeryExchange (ManifoldOrientation.sphere 3) Y.orientation
      (fun i p => toSphereThree (R.toPeriodOne i p)) (fun i p => σ₀ i (p.1, squeeze ε p.2)) ψ₀ := by
    convert g₀.shrink hε using 1
    exact funext fun i => funext fun p => hRS i _ _
  refine ⟨?_, R.toPeriodOne, ψ₀, _, ?_, htub.isSurgeryGluing_of_isSurgeryExchange hex,
    fun i t => ?_⟩
  · rw [F.toFramedLink_image_eq]
    refine disjoint_left.2 fun x hx hF => ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hF
    exact disjoint_left.1 hdisj (mem_image_of_mem _ hx)
      (subset_closure (mem_iUnion.2 ⟨i, _, hcore i t⟩))
  · refine (Knot.Tube.hasTubeFramings_iff htub (Equiv.refl _) _).2 fun i => ?_
    have hRe : Knot.Tube.ofPeriodOne htub (Equiv.refl _) = R := Knot.Tube.ext fun i p => by
      show R i (2 * π * ((2 * π)⁻¹ * p.1), p.2) = R i p
      rw [mul_inv_cancel_left₀ (by positivity)]
    rw [hRe, ← Knot.Tube.sphereLinkingNumber_corePair_toSphere, hR,
      ← ((S.squeeze _ _).corePair_scale_isotopicB hε i).sphereLinkingNumber_eq,
      ← (S.corePair_squeeze_isotopicB _ _ i).sphereLinkingNumber_eq]
    exact hlk i
  · rw [← hT]
    set x := K.toFramedLink.band (e i) t
    have hev : ψ₀ ∘ toSphereThree =ᶠ[𝓝 x.proj] g ∘ toSphereThree := by
      filter_upwards [contMDiff_toSphereThree.continuous.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds (disjoint_left.1 hdisj
          (mem_image_of_mem _ (K.toFramedLink.proj_band_mem_image (e i) t))))] with y hy
      exact hψ₀ _ fun i p he => hy (subset_closure (mem_iUnion.2 ⟨i, p, he⟩))
    exact Bundle.TotalSpace.ext hev.eq_of_nhds (heq_of_eq (congrArg
      (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => D x.2) hev.mfderiv_eq))

/-- **Surgery on a link with framed loops beside it.** The link `F` with the framed loops `K` is
glued onto the manifold `Y` with the framed loops `T` exactly when surgery on `F` along a tube that
keeps off `K` gives `Y`, and the map of the exterior carries the vectors along `K` to those of
`T`. -/
theorem isPairPresentation_iff :
    HandleCalculus.IsPairPresentation Y T F K e ↔
      ∃ (S : Knot.Tube (sphereLink F).toLink) (g : SphereThree → Y.carrier),
        Kirby.IsSurgeryExterior (sphereLink F) S Y.carrier
            (Manifold.Orientation.ofOther Y.orientation) g ∧
          Disjoint (toSphereThree '' K.toFramedLink.image) (closure (⋃ i, range (S i))) ∧
            ∀ i t, tangentMap (𝓡 3) (𝓡 3) (g ∘ toSphereThree) (K.toFramedLink.band (e i) t) =
              T i t :=
  ⟨exists_isSurgeryExterior, fun ⟨_, _, h, hd, hT⟩ =>
    isPairPresentation_of_isSurgeryExterior h hd hT⟩

end Published3.Links.PairPresentation
