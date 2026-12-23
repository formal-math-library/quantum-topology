import Canon.Bridge.Proofs.Hyperbolic.Developing
import Canon.Bridge.Proofs.Hyperbolic.FigureEightComplement
import Canon.Bridge.Proofs.Hyperbolic.Structures
import Canon.Knot.Complement
import Canon.Lemmas.Checks.Hyperbolic.MetricCompleteness
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.LocalHomeomorph

/-!
# The developing maps of the figure-eight knot complement

Two ideal tetrahedra, whose shapes are given by a Riley pair, develop to a map of hyperbolic
3-space that is equivariant for a homomorphism of the figure-eight group.  For a complete
hyperbolic structure whose group is the figure-eight group, such as that of the complement of the
figure-eight knot, the map and the homomorphism are the developing map and the holonomy of a
developing pair exactly when the map is a local homeomorphism, and so for all shapes in the upper
half plane.

* `exists_otherGroup_eq_figureEightGroup`: the structure of the knot complement.
* `isLocalHomeomorph_developing_iff`: the Riley pairs with a developing pair.
* `exists_developingPair`: the developing pair of shapes in the upper half plane.
-/

noncomputable section

open Hyperbolic Canon.UpperHalfSpace3.FigureEight
open scoped Manifold

namespace Published2.Links.Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The complement of the figure-eight knot has a complete hyperbolic structure with the
figure-eight group. -/
theorem exists_otherGroup_eq_figureEightGroup :
    ∃ S : CompleteStructure ↥Knot.figureEight.toSphere.complement,
      otherGroup S.Γ = figureEightGroup := by
  obtain ⟨e⟩ := _root_.Hyperbolic.nonempty_compl_carrier_homeomorph_orbitSpace
    (Knot.Link.IsotopicB.refl Knot.figureEight.toSphere)
  exact CompleteStructure.exists_otherGroup_eq
    (isUniformizingGroup_figureEightGroup.congr e.symm)

/-- The element of the figure-eight group with the same coordinates. -/
def toFigureEightGroup (hS : otherGroup S.Γ = figureEightGroup) : S.Γ ≃* figureEightGroup :=
  (otherGroupEquiv S.Γ).trans (MulEquiv.subgroupCongr hS)

/-- The developing map `Canon.UpperHalfSpace3.FigureEight.Parameters.developing` of a Riley pair
and its homomorphism `Canon.UpperHalfSpace3.FigureEight.Parameters.holonomy` are, in the same
coordinates, the developing map and the holonomy of a `Hyperbolic.DevelopingPair` exactly when the
developing map is a local homeomorphism.  This holds for every complete hyperbolic structure whose
group is the figure-eight group. -/
theorem isLocalHomeomorph_developing_iff (hS : otherGroup S.Γ = figureEightGroup) {P : Parameters}
    (hP : P.IsRiley) :
    IsLocalHomeomorph P.developing ↔ ∃ D : DevelopingPair S.universalCovering.homeomorph,
      (∀ p, UpperHalfSpace.toOther (D.dev p) = P.developing (UpperHalfSpace.toOther p)) ∧
        ∀ γ, isometryGroupEquiv (D.hol γ) = P.holonomy (toFigureEightGroup hS γ) := by
  refine ⟨fun h => ⟨DevelopingPair.ofOther S
    { developingMap := P.developing
      holonomy := P.holonomy.comp (MulEquiv.subgroupCongr hS).toMonoidHom
      isUniformizingGroup := S.isUniformizingGroup.congr S.otherHomeomorph
      isLocalHomeomorph := h
      map_smul := fun γ p => Parameters.developing_smul hP (MulEquiv.subgroupCongr hS γ) p },
    fun p => UpperHalfSpace.toOther.apply_symm_apply _,
    fun γ => isometryGroupEquiv.apply_symm_apply _⟩, fun ⟨D, hD, _⟩ => ?_⟩
  have h : P.developing = UpperHalfSpace.toOther ∘ D.dev ∘ UpperHalfSpace.toOther.symm :=
    funext fun p => by simp [hD]
  rw [h]
  exact UpperHalfSpace.toOther.toHomeomorph.isLocalHomeomorph.comp
    ((Checks.MetricCompleteness.isLocalHomeomorph_dev D).comp
      UpperHalfSpace.toOther.symm.toHomeomorph.isLocalHomeomorph)

/-- When both shapes lie in the upper half plane,
`Canon.UpperHalfSpace3.FigureEight.Parameters.developing` and
`Canon.UpperHalfSpace3.FigureEight.Parameters.holonomy` are the developing map and the holonomy of
a `Hyperbolic.DevelopingPair`. -/
theorem exists_developingPair (hS : otherGroup S.Γ = figureEightGroup) {P : Parameters}
    (hP : P.IsPositive) : ∃ D : DevelopingPair S.universalCovering.homeomorph,
      (∀ p, UpperHalfSpace.toOther (D.dev p) = P.developing (UpperHalfSpace.toOther p)) ∧
        ∀ γ, isometryGroupEquiv (D.hol γ) = P.holonomy (toFigureEightGroup hS γ) :=
  (isLocalHomeomorph_developing_iff hS hP.toIsRiley).1 hP.isLocalHomeomorph_developing

end Published2.Links.Hyperbolic

end
