/-
Uniformisations moved by diffeomorphisms and by changes of the marking.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Image
import Canon.Lemmas.FurtherProofs.LaszloRoute.PointedCurves
import Canon.Lemmas.FurtherProofs.LaszloTransport.Markings

/-!
# Images of uniformised surfaces

A uniformisation of a surface followed by a diffeomorphism which preserves the orientation is one,
and a diffeomorphism of pointed curves carries the curve of one to that of the other.  A marking
moved by an automorphism, up to signs of the matrices, uniformises the same surface.

## Main results

* `LaszloRoute.IsSmoothUniformisation.comp_diffeomorph`
* `LaszloRoute.IsUniformisedBy.of_isImage`
* `LaszloRoute.IsSmoothUniformisation.congr_marking`
-/

open BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks Filter FlatConnection
  LaszloTransport QuantumRep.SUn UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups Topology

namespace LaszloRoute

variable {Γ : Subgroup SL(2, ℝ)}

/-- A uniformisation followed by a diffeomorphism which preserves the orientation. -/
theorem IsSmoothUniformisation.comp_diffeomorph {S S' : BordismB.ClosedOrientedManifold 2}
    {P : ℂ → S.carrier} (hP : IsSmoothUniformisation S Γ P)
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) (hf : S.orientation.Preserves S'.orientation f) :
    IsSmoothUniformisation S' Γ fun z => f (P z) where
  isQuotientCoveringMap := hP.isQuotientCoveringMap.homeomorph_comp f.toHomeomorph
  isLocalDiffeomorphAt z := (hP.isLocalDiffeomorphAt z).comp (𝓡 2) _ (f.isLocalDiffeomorph (P z))
  preservesAt z := (hf (P z)).comp (hP.preservesAt z) (f.mdifferentiable (by simp) _)
    ((hP.isLocalDiffeomorphAt z).contMDiffAt.mdifferentiableAt (by simp))

variable {M M' : MarkedSurface} {φ : Morphism.MarkedDiffeo M M'} {c : PointedCurve M 1}
  {c' : PointedCurve M' 1}

/-- A pointed curve whose image is uniformised by `P` is uniformised by `P` moved back. -/
theorem IsUniformisedBy.of_isImage {P : ℂ → M'.surface.carrier}
    (hP : IsSmoothUniformisation M'.surface Γ P) (h : PointedCurve.IsImage φ c c')
    (hc' : IsUniformisedBy c' P) : IsUniformisedBy c fun z => φ.1.symm (P z) := by
  have hI : c.point (Sum.inr 0) = φ.1.symm (P Complex.I) := by
    rw [← hc'.point_eq, h.2.1 0]
    exact (φ.1.symm_apply_apply _).symm
  refine ⟨fun V σ hσ y hy => ?_, hI, ?_⟩
  · have hb : IsBranch M'.surface P (φ.1.symm ⁻¹' V) fun x => σ (φ.1.symm x) :=
      ⟨hσ.isOpen.preimage φ.1.symm.continuous,
        hσ.contMDiffOn.comp φ.1.symm.contMDiff.contMDiffOn fun x hx => hx,
        fun x hx => hσ.mapsTo hx, fun x hx => φ.1.symm.injective (hσ.apply_eq _ hx)⟩
    have h1 := hc'.isStructureOf _ _ hb (φ.1 y) (by
      rwa [Set.mem_preimage, φ.1.symm_apply_apply])
    refine MDifferentiableAt.congr_of_eventuallyEq (M := c.complexStructure.Curve)
      (MDifferentiableAt.comp (M := c.complexStructure.Curve) (M' := c'.complexStructure.Curve) y
        h1 (h.1 y)) (.of_forall fun x => ?_)
    exact congrArg σ (φ.1.symm_apply_apply x).symm
  · have h1 : Tendsto (fun z => φ.1.symm (P z)) (𝓝 Complex.I) (𝓝 (c.point (Sum.inr 0))) :=
      hI ▸ (φ.1.symm.continuous.tendsto _).comp (hP.continuousAt UpperHalfPlane.I.im_pos)
    filter_upwards [h1.eventually (h.2.2.1 0), hc'.coord_eq] with z hz hz'
    rw [← hz, φ.1.apply_symm_apply, hz']

/-- **A marking moved by an automorphism**, up to signs of the matrices, uniformises the same
surface. -/
theorem IsSmoothUniformisation.congr_marking {g : ℕ} (hg : 2 ≤ g)
    {h h' : SurfaceGroupExtension g →* SL(2, ℝ)} (hh' : IsTeichmullerPoint h')
    {α : MulAut (SurfaceGroupExtension g)}
    (e : projectiveHom h' = (projectiveHom h).comp α.toMonoidHom)
    {S : BordismB.ClosedOrientedManifold 2} {P : ℂ → S.carrier}
    (hP : IsSmoothUniformisation S (mirrorMarking h).range P) :
    IsSmoothUniformisation S (mirrorMarking h').range P := by
  obtain ⟨S', P', hP'⟩ := exists_smoothUniformisation_range hg hh'
  have := hP'.mirror.isQuotientCoveringMap.isCancelSMul
  refine ⟨isQuotientCoveringMap_comp hP.isQuotientCoveringMap (Homeomorph.refl ℍ)
    (fun a ha z hz => congrArg Subtype.val (IsCancelSMul.right_cancel
      (⟨a, ha⟩ : (mirrorMarking h').range) 1 z (hz.trans (one_smul _ z).symm)))
    fun z z' => ⟨?_, ?_⟩, hP.isLocalDiffeomorphAt, hP.preservesAt⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨_, ⟨α y, rfl⟩, (mirrorMarking_smul_eq_smul e y z').symm⟩
  · rintro ⟨_, ⟨y, rfl⟩, hz⟩
    refine ⟨_, ⟨α.symm y, rfl⟩, (mirrorMarking_smul_eq_smul e _ z').trans (Eq.trans ?_ hz)⟩
    exact congrArg (fun x => mirrorMarking h x • z') (α.apply_symm_apply y)

end LaszloRoute
