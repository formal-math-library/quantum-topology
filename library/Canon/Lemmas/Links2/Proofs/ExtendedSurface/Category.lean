/-
The category of extended surfaces of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Category
import Canon.Lemmas.Links2.Proofs.Bordism.Lagrangian
import Canon.Lemmas.Links2.Proofs.ExtendedSurface.Surface
import Canon.Other.Proofs.TQFT.Weighted.MaslovExtension
import Canon.Published2.ExtendedSurface.Monoidal

/-!
# The category of extended surfaces

The surfaces with a Lagrangian subspace and the weighted classes of bordisms form a category in the
proofs, `Canon.ExtendedSurface`, and the official category of extended surfaces. The two are
equivalent, and the equivalence keeps the surfaces, the bordisms and the weights.

## Main definition

* `Published2.Links.ExtendedSurface.toOfficial`: the functor.

## Main results

* `Published2.Links.ExtendedSurface.gluingDefect_officialHom`: the corrections of the weights agree.
* `Published2.Links.ExtendedSurface.isIsomorphism_iff`: the same diffeomorphisms are isomorphisms.
* `Published2.Links.ExtendedSurface.isEquivalence_toOfficial`: the functor is an equivalence.
* `Published2.Links.ExtendedSurface.mapIso_isoOfDiffeomorph`: it respects the isomorphisms given by
  diffeomorphisms.
* `Published2.Links.ExtendedSurface.toOfficial_forget`: it respects the forgetful functors.
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.ExtendedSurface

attribute [local instance] Published2.ExtendedSurface.category

variable {S T U S' T' : Canon.ExtendedSurface}

/-- A morphism of the proofs as an official morphism: the same class of bordisms with the same
weight. -/
def officialHom (f : S ⟶ T) : equiv.symm S ⟶ equiv.symm T :=
  (⟨Bordism.officialHom f.bordism, f.weight⟩ :
    Published2.ExtendedSurface.Hom (equiv.symm S) (equiv.symm T))

/-- The Lagrangian of the official extended surface goes to that of the proofs. -/
theorem map_lagrangian (S : Canon.ExtendedSurface) :
    (equiv.symm S).lagrangian.map (otherRealCohomologyEquiv S.surface.carrier).toLinearMap =
      S.lagrangian :=
  Submodule.map_comap_eq_of_surjective (otherRealCohomologyEquiv S.surface.carrier).surjective _

/-- **The gluing defect** of two morphisms of the proofs is the official one. -/
theorem gluingDefect_officialHom (f : S ⟶ T) (g : T ⟶ U) :
    Published2.ExtendedSurface.gluingDefect (officialHom f) (officialHom g) =
      Canon.ExtendedSurface.gluingDefect f.bordism g.bordism := by
  obtain ⟨f, n⟩ := f
  obtain ⟨g, k⟩ := g
  obtain ⟨W, rfl⟩ := Canon.Bord.homMk_surjective f
  obtain ⟨W', rfl⟩ := Canon.Bord.homMk_surjective g
  refine ((equiv.symm T).surface.maslovIndex_other
    (equiv.symm T).isIntersectionForm_intersectionForm _ _ _).trans ?_
  have h₁ := (Bordism.map_pushLagrangian W _).trans
    (congrArg W.pushLagrangian (map_lagrangian S))
  have h₂ := (Bordism.map_pullLagrangian W' _).trans
    (congrArg W'.pullLagrangian (map_lagrangian U))
  exact congr (congrArg₂ (Canon.maslovIndex T.surface.cupForm) h₁ (map_lagrangian T)) h₂

/-- **Isomorphisms of extended surfaces.** A diffeomorphism preserves orientation and carries the
Lagrangian of one extended surface to that of the other in the sense of the proofs exactly when it
is an isomorphism officially. -/
theorem isIsomorphism_iff (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) :
    Published2.ExtendedSurface.IsIsomorphism (equiv.symm S) (equiv.symm T) φ.toHomeomorph ↔
      Canon.IsOrientationPreserving S.surface.orientation T.surface.orientation φ ∧
        Canon.ExtendedSurface.PreservesLagrangian φ := by
  have key : ∀ a : singularCohomologyB ℝ T.surface.carrier ℝ 1,
      a ∈ (equiv.symm S).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨φ, φ.continuous⟩) ↔
        Canon.RealFirstCohomology.map ⟨φ, φ.continuous⟩ (otherRealCohomologyEquiv _ a) ∈
          S.lagrangian := fun a =>
    iff_of_eq (congrArg (· ∈ S.lagrangian) (otherRealCohomologyEquiv_map ⟨φ, φ.continuous⟩ a))
  refine Iff.trans ⟨fun h => And.intro h.preserves_coe h.comap_lagrangian,
      fun h => Published2.ExtendedSurface.isIsomorphism_toHomeomorph h.1 h.2⟩
    (and_congr (Manifold.Orientation.preserves_ofOther_iff _ _ _)
      (SetLike.ext_iff.trans ⟨fun h v => ?_, fun h a => (key a).trans ?_⟩))
  · obtain ⟨a, ha⟩ := (otherRealCohomologyEquiv T.surface.carrier).surjective
      (Canon.RealFirstCohomology.map ⟨φ.symm, φ.symm.continuous⟩ v)
    have h' := (key a).symm.trans (h a)
    rw [ha] at h'
    have hv := Canon.ExtendedSurface.map_map_diffeomorph (S := T) (T := S) (φ := φ.symm) v
    exact (iff_of_eq (congrArg (· ∈ T.lagrangian) ha.symm)).trans
      (h'.symm.trans (iff_of_eq (congrArg (· ∈ S.lagrangian) hv)))
  · rw [← h, Canon.ExtendedSurface.map_map_diffeomorph]
    rfl

/-- The category of extended surfaces of the proofs into the official one. -/
def toOfficial : Canon.ExtendedSurface ⥤ BordismB.ExtendedSurface where
  obj S := equiv.symm S
  map f := officialHom f
  map_id S := Published2.ExtendedSurface.Hom.ext (Bordism.officialHom_id S.toBord) rfl
  map_comp f g := Published2.ExtendedSurface.Hom.ext
    (Bordism.officialHom_comp f.bordism g.bordism)
    (congrArg (f.weight + g.weight - ·) (gluingDefect_officialHom f g).symm)

instance faithful_toOfficial : toOfficial.Faithful where
  map_injective h := Canon.ExtendedSurface.hom_ext
    ((Bordism.toOfficial 2).map_injective (congrArg Published2.ExtendedSurface.Hom.bordism h))
    (congrArg Published2.ExtendedSurface.Hom.weight h)

instance full_toOfficial : toOfficial.Full where
  map_surjective {S T} f := by
    obtain ⟨g, hg⟩ := (Bordism.toOfficial 2).map_surjective (X := S.toBord) (Y := T.toBord)
      f.bordism
    exact ⟨⟨g, f.weight⟩, Published2.ExtendedSurface.Hom.ext hg rfl⟩

instance essSurj_toOfficial : toOfficial.EssSurj where
  mem_essImage M := ⟨equiv M, ⟨eqToIso (equiv.symm_apply_apply M)⟩⟩

/-- **The category of extended surfaces** of the proofs is equivalent to the official one. -/
instance isEquivalence_toOfficial : toOfficial.IsEquivalence where

/-- **The isomorphism of a diffeomorphism** is sent to the official one. -/
theorem mapIso_isoOfDiffeomorph (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : Canon.IsOrientationPreserving S.surface.orientation T.surface.orientation φ)
    (h : Canon.ExtendedSurface.PreservesLagrangian φ) :
    toOfficial.mapIso (Canon.ExtendedSurface.isoOfDiffeomorph φ hφ h) =
      Published2.ExtendedSurface.isoOfDiffeo (S := equiv.symm S) (T := equiv.symm T) φ
        ((isIsomorphism_iff φ).2 ⟨hφ, h⟩) := by
  refine Iso.ext (Eq.trans ?_ (Published2.ExtendedSurface.of_mappingCylinder (S := equiv.symm S)
    (T := equiv.symm T) φ ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hφ)).symm)
  exact Published2.ExtendedSurface.Hom.ext
    (Bordism.officialHom_ofDiffeomorph (X := S.toBord) (Y := T.toBord) φ hφ) rfl

/-- **Forgetting** the Lagrangian subspaces and the weights is the same functor. -/
theorem toOfficial_forget :
    toOfficial ⋙ Published2.ExtendedSurface.forget =
      Canon.ExtendedSurface.forget ⋙ Bordism.toOfficial 2 :=
  rfl

end Published2.Links.ExtendedSurface

end
