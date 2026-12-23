/-
Uniformisations of one surface along a path of markings.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.MovingSurface

/-!
# Uniformisations with the same marking

Two markings of Fuchsian groups and maps of the half-plane onto one surface with these groups as
deck transformations give the same marking of the surface if the identity lifts to an equivariant
map of the half-plane.  A smooth path of markings carries a uniformisation of its first group to
uniformisations of the others which give the same marking.

## Main definitions

* `LaszloTransport.SameMarking`: the relation.

## Main results

* `LaszloTransport.exists_sameMarking`: the uniformisations along a path.
-/

noncomputable section

open FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection Filter Function
  LowDimensionalTopology.TwistedHodge LaszloRoute QuantumRep.SUn Set UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups Topology

namespace LaszloTransport

variable {g : ℕ}

/-- The maps `P` and `P'` of the half-plane onto one space, with the groups marked by `h` and `h'`,
give it the same marking: the identity lifts to an equivariant map of the half-plane. -/
def SameMarking {X : Type*} (h : SurfaceGroupExtension g →* SL(2, ℝ)) (P : ℂ → X)
    (h' : SurfaceGroupExtension g →* SL(2, ℝ)) (P' : ℂ → X) : Prop :=
  ∃ w : ℍ → ℍ, Continuous w ∧ (∀ z, P' (w z) = P z) ∧ ∀ y z, w (h y • z) = h' y • w z

namespace SameMarking

variable {X : Type*} {h h' h'' : SurfaceGroupExtension g →* SL(2, ℝ)} {P P' P'' : ℂ → X}

/-- A uniformisation gives the same marking as itself. -/
protected theorem refl (h : SurfaceGroupExtension g →* SL(2, ℝ)) (P : ℂ → X) :
    SameMarking h P h P :=
  ⟨id, continuous_id, fun _ => rfl, fun _ _ => rfl⟩

/-- Equivariant maps of the half-plane, as functions of a complex number, give the relation. -/
theorem of_moebius {w : ℂ → ℂ} (hw : ContinuousOn w upperHalfPlaneSet)
    (hwP : ∀ z ∈ upperHalfPlaneSet, w z ∈ upperHalfPlaneSet ∧ P' (w z) = P z)
    (heq : ∀ y, ∀ z ∈ upperHalfPlaneSet, w (moebius (h y) z) = moebius (h' y) (w z)) :
    SameMarking h P h' P' := by
  refine ⟨fun z => ⟨w z, (hwP z z.im_pos).1⟩, isEmbedding_coe.continuous_iff.2
    (hw.comp_continuous continuous_coe fun z => z.im_pos), fun z => (hwP z z.im_pos).2,
    fun y z => UpperHalfPlane.ext ?_⟩
  rw [← moebius_coe]
  exact (congrArg w (moebius_coe _ _).symm).trans (heq y z z.im_pos)

/-- The relation is transitive. -/
protected theorem trans (H : SameMarking h P h' P') (H' : SameMarking h' P' h'' P'') :
    SameMarking h P h'' P'' := by
  obtain ⟨w, hw, hP, he⟩ := H
  obtain ⟨w', hw', hP', he'⟩ := H'
  exact ⟨w' ∘ w, hw'.comp hw, fun z => (hP' _).trans (hP z), fun y z =>
    (congrArg w' (he y z)).trans (he' y _)⟩

/-- The relation is symmetric for uniformisations of a closed surface. -/
protected theorem symm {S : BordismB.ClosedOrientedManifold 2} {P P' : ℂ → S.carrier}
    (hP : IsSmoothUniformisation S h.range P) (hP' : IsSmoothUniformisation S h'.range P')
    (H : SameMarking h P h' P') : SameMarking h' P' h P := by
  obtain ⟨w, hw, hPw, he⟩ := H
  have hq := hP.isQuotientCoveringMap
  have hq' := hP'.isQuotientCoveringMap
  have hcomp : (fun z : ℍ => P' z) ∘ w = fun z : ℍ => P z := funext hPw
  have hloc : IsLocalHomeomorph w := by
    refine IsLocalHomeomorph.of_comp (g := fun z : ℍ => P' z) ?_
      hq'.isCoveringMap.isLocalHomeomorph hw
    rw [hcomp]
    exact hq.isCoveringMap.isLocalHomeomorph
  have hbij : Bijective w := bijective_of_covers hq.isCoveringMap hq.surjective
    hq'.isCoveringMap hloc (b := id) hcomp.symm
  let Φ : ℍ ≃ₜ ℍ := (Equiv.ofBijective w hbij).toHomeomorphOfContinuousOpen hw hloc.isOpenMap
  have hΦ : ∀ z, w (Φ.symm z) = z := Φ.apply_symm_apply
  exact ⟨Φ.symm, Φ.symm.continuous, fun z => by rw [← hPw, hΦ], fun y z => hbij.1 (by
    rw [hΦ, he, hΦ])⟩

end SameMarking

/-- A uniformisation after an equivariant diffeomorphism of the half-plane is a uniformisation by
the other group. -/
theorem isSmoothUniformisation_comp {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    {S : BordismB.ClosedOrientedManifold 2} {P : ℂ → S.carrier}
    (hP : IsSmoothUniformisation S h'.range P)
    (hfree : ∀ a ∈ h.range, ∀ z : ℍ, a • z = z → a = 1) {w v : ℂ → ℂ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet) (hv : ContinuousOn v upperHalfPlaneSet)
    (hdet : ∀ z ∈ upperHalfPlaneSet, 0 < (fderiv ℝ w z).det)
    (hwv : ∀ z ∈ upperHalfPlaneSet, w z ∈ upperHalfPlaneSet ∧ v z ∈ upperHalfPlaneSet ∧
      w (v z) = z ∧ v (w z) = z)
    (heq : ∀ y, ∀ z ∈ upperHalfPlaneSet, w (moebius (h y) z) = moebius (h' y) (w z)) :
    IsSmoothUniformisation S h.range fun z => P (w z) := by
  have hH := isOpen_upperHalfPlaneSet
  let Φ : ℍ ≃ₜ ℍ :=
    { toFun := fun z => ⟨w z, (hwv z z.im_pos).1⟩
      invFun := fun z => ⟨v z, (hwv z z.im_pos).2.1⟩
      left_inv := fun z => UpperHalfPlane.ext (hwv z z.im_pos).2.2.2
      right_inv := fun z => UpperHalfPlane.ext (hwv z z.im_pos).2.2.1
      continuous_toFun := isEmbedding_coe.continuous_iff.2
        (hw.continuousOn.comp_continuous continuous_coe fun z => z.im_pos)
      continuous_invFun := isEmbedding_coe.continuous_iff.2
        (hv.comp_continuous continuous_coe fun z => z.im_pos) }
  have hd : ∀ z : ℍ, DifferentiableAt ℝ w z := fun z =>
    (hw.contDiffAt (hH.mem_nhds z.im_pos)).differentiableAt (by simp)
  have hpres : ∀ z : ℍ, planeOrientation.PreservesAt S.orientation (fun z => P (w z)) z :=
    fun z => (hP.preservesAt (Φ z)).comp (f := w) (x := (z : ℂ))
      (preservesAt_plane_of_det_pos (hd z).hasFDerivAt (hdet z z.im_pos))
      ((hP.isLocalDiffeomorphAt (Φ z)).contMDiffAt.mdifferentiableAt (by simp))
      (hd z).mdifferentiableAt
  have hPw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => P (w z)) upperHalfPlaneSet := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ P upperHalfPlaneSet := fun z hz =>
      (hP.isLocalDiffeomorphAt ⟨z, hz⟩).contMDiffAt.contMDiffWithinAt
    exact h1.comp hw.contMDiffOn fun z hz => (hwv z hz).1
  have key : ∀ y (z : ℍ), Φ (h y • z) = h' y • Φ z := fun y z => by
    refine UpperHalfPlane.ext ?_
    rw [← moebius_coe]
    exact (congrArg w (moebius_coe _ _).symm).trans (heq y z z.im_pos)
  refine ⟨isQuotientCoveringMap_comp hP.isQuotientCoveringMap Φ hfree fun z z' => ⟨?_, ?_⟩,
    fun z => ?_, hpres⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, (key y z').symm⟩
  · rintro ⟨_, ⟨y, rfl⟩, h1⟩
    exact ⟨_, ⟨y, rfl⟩, Φ.injective ((key y z').trans h1)⟩
  · obtain ⟨A, hA, -⟩ := hpres z
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hH.mem_nhds z.im_pos] with x hx using hPw.contMDiffAt (hH.mem_nhds hx)
    · rw [show (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => P (w z)) z : _ → _) = A from
        funext fun v => (hA v).symm]
      exact A.bijective

/-- **Uniformisations along a path of markings.**  A uniformisation of a surface by the first group
of a smooth path of points of Teichmüller space is carried to uniformisations of the same surface
by the other groups, with the same marking. -/
theorem exists_sameMarking (hg : 2 ≤ g) {S : BordismB.ClosedOrientedManifold 2}
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    {P : ℂ → S.carrier} (hP : IsSmoothUniformisation S (mirrorMarking (c 0)).range P) (t : ℝ) :
    ∃ P' : ℂ → S.carrier, IsSmoothUniformisation S (mirrorMarking (c t)).range P' ∧
      SameMarking (mirrorMarking (c 0)) P (mirrorMarking (c t)) P' := by
  refine PreconnectedSpace.induction₂' (fun s t : ℝ => ∀ P : ℂ → S.carrier,
    IsSmoothUniformisation S (mirrorMarking (c s)).range P → ∃ P' : ℂ → S.carrier,
      IsSmoothUniformisation S (mirrorMarking (c t)).range P' ∧
        SameMarking (mirrorMarking (c s)) P (mirrorMarking (c t)) P') (fun s => ?_)
    ⟨fun a b d h1 h2 P hP => ?_⟩ 0 t P hP
  · obtain ⟨U, w₀, hw₀, -⟩ := exists_isHalfPlaneFamily hg (Eventually.of_forall hc.1)
      (Eventually.of_forall fun t x i j => (hc.2 x i j).contDiffAt) (t₀ := s)
    have hw := hw₀.mirror
    obtain ⟨v, hvs, hv⟩ := hw.exists_inverse
    filter_upwards [hw.isOpen.mem_nhds hw.mem] with t ht
    have hvt : ContDiffOn ℝ ∞ (v t) upperHalfPlaneSet :=
      hvs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨ht, hz⟩
    have hwt := hw.contDiffOn_slice ht
    have hmaps := (hw.bijOn t ht).mapsTo
    refine ⟨fun P hP => ⟨_, hw.isSmoothUniformisation hv ht hvt hP, .of_moebius hwt.continuousOn
      (fun z hz => ⟨hmaps hz, congrArg P (hv t ht z hz).2.2⟩) (hw.map_moebius t ht)⟩,
      fun P hP => ⟨_, isSmoothUniformisation_comp hP (hw.eq_one s hw.mem) hwt hvt.continuousOn
        (hw.det_pos t ht) (fun z hz => ⟨hmaps hz, hv t ht z hz⟩) (hw.map_moebius t ht),
        .of_moebius hvt.continuousOn (fun z hz => ⟨(hv t ht z hz).1, congrArg P (hv t ht z hz).2.1⟩)
        fun y z hz => ?_⟩⟩
    obtain ⟨h1, h2, -⟩ := hv t ht z hz
    have h3 := (hv t ht _ (moebius_mem (mirrorMarking (c s) y) h1)).2.2
    rwa [hw.map_moebius t ht y _ h1, h2] at h3
  · obtain ⟨P', hP', h3⟩ := h1 P hP
    obtain ⟨P'', hP'', h4⟩ := h2 P' hP'
    exact ⟨P'', hP'', h3.trans h4⟩

end LaszloTransport

end
