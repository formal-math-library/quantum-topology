import Canon.Lemmas.Links2.Proofs.BHMV.StateSpace
import Canon.Lemmas.Links2.Proofs.FramedLink.Image
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SymmetryOperator
import Canon.Published2.BHMV.HandlebodyAction

/-!
# The operator of a symmetry of the standard handlebody

A diffeomorphism of the plane that keeps the profile of the standard handlebody of genus `g`, times
the identity of the height, restricts to a diffeomorphism `φ` of the handlebody.  The operator on
the state space that `Canon.HandlebodyProfile.PlanarSymmetry.stateMap` gives is the one induced by
`φ` in the sense of `Published2.BHMV.IsHandlebodyOperator`.

## Main results

* `Published2.Links.BHMV.exists_diffeomorph_space`: the diffeomorphism `φ`.
* `Published2.Links.BHMV.isHandlebodyOperator_iff_stateMap`: the operator that it induces.
* `Published2.Links.BHMV.isHandlebodyOperator_iff_stateEquiv`: the same for the automorphism.
-/

open Canon Canon.HandlebodyProfile
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BHMV

variable {g : ℕ} (P : PlanarSymmetry g)

/-- A symmetry of the profile of genus `g`, times the identity of the height, restricts to a
diffeomorphism of the standard handlebody. -/
theorem exists_diffeomorph_space :
    ∃ φ : Export.standardHandlebodies [g] ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Export.standardHandlebodies [g],
      ∀ x, (φ x : EuclideanSpace ℝ (Fin 3)) = P.space x := by
  rw [← Export.standardHandlebodyUnion_eq]
  exact ⟨P.handlebodyDiffeo, fun _ => rfl⟩

variable {P}

/-- The restriction of a symmetry of the profile preserves the orientation of the handlebody. -/
private theorem preserves_of_space
    {φ : Export.standardHandlebodies [g] ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Export.standardHandlebodies [g]}
    (hφ : ∀ x, (φ x : EuclideanSpace ℝ (Fin 3)) = P.space x) :
    (Export.standardHandlebodiesOrientation [g]).Preserves
      (Export.standardHandlebodiesOrientation [g]) φ := by
  suffices ∀ U, standardHandlebodyUnion [g] = U → ∀ φ : U ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ U,
      (∀ x, (φ x : EuclideanSpace ℝ (Fin 3)) = P.space x) →
      ((Manifold.Orientation.euclidean 3).restrictOpens U).Preserves
        ((Manifold.Orientation.euclidean 3).restrictOpens U) φ from
    this _ (Export.standardHandlebodyUnion_eq [g]) φ hφ
  rintro _ rfl φ hφ
  obtain rfl : φ = P.handlebodyDiffeo := Diffeomorph.ext fun x => Subtype.ext (hφ x)
  rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_restrictOpens,
    Manifold.Orientation.toOther_euclidean]
  exact P.isOrientationPreserving_handlebodyDiffeo

/-- The links of the two descriptions of the standard handlebodies are the same sets of space. -/
private theorem exists_link_standardHandlebodyUnion {genera : List ℕ}
    (W : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies genera)) :
    ∃ V : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      Subtype.val '' (W : Set (Export.standardHandlebodies genera)) =
        Subtype.val '' (V : Set (standardHandlebodyUnion genera)) := by
  revert W
  rw [← Export.standardHandlebodyUnion_eq]
  exact fun W => ⟨W, rfl⟩

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The operator of a symmetry.**  Let the diffeomorphism `φ` of the standard handlebody of genus
`g` be the restriction of a symmetry of the profile, times the identity of the height.  Exactly one
endomorphism of the official state space is induced by `φ`: the operator of the symmetry. -/
theorem isHandlebodyOperator_iff_stateMap
    {φ : Export.standardHandlebodies [g] ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Export.standardHandlebodies [g]}
    (hφ : ∀ x, (φ x : EuclideanSpace ℝ (Fin 3)) = P.space x)
    {T : Module.End R (Export.StandardStateSpace [g] R A)} :
    Published2.BHMV.IsHandlebodyOperator φ T ↔
      T = (stateSpaceEquiv [g] R A).conj (P.stateMap R A) := by
  have key : ∀ L L' : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies [g]),
      (L' : Set (Export.standardHandlebodies [g])) =
        φ '' (L : Set (Export.standardHandlebodies [g])) →
      (stateSpaceEquiv [g] R A).conj (P.stateMap R A) (Export.StandardStateSpace.ofLink R A L) =
        Export.StandardStateSpace.ofLink R A L' := by
    intro L L' h
    obtain ⟨V, hV⟩ := exists_link_standardHandlebodyUnion L
    obtain ⟨K, hK⟩ := FramedLink.exists_thickened V
    rw [← stateSpaceEquiv_vector R A hK hV, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply, P.stateMap_vector]
    refine stateSpaceEquiv_vector R A (hK.map P.handlebodyDiffeo.contMDiff
      P.handlebodyDiffeo.injective P.isOrientationPreserving_handlebodyDiffeo.injective_mfderiv
      fun _ _ => BoundarylessManifold.isInteriorPoint) ?_
    change _ = Subtype.val '' (P.handlebodyDiffeo '' (V : Set (standardHandlebodyUnion [g])))
    rw [h, Set.image_image, Set.image_image]
    simp only [hφ]
    rw [← Set.image_image P.space Subtype.val, hV, Set.image_image]
    rfl
  refine ⟨fun hT => ?_, ?_⟩
  · refine Submodule.linearMap_qext _ (Skein.SkeinModule.hom_ext _ R A fun L => ?_)
    have hL := Skein.FramedLink.coe_map φ.contMDiff φ.injective (preserves_of_space hφ) L
    exact (hT.2 L _ hL).trans (key L _ hL).symm
  · rintro rfl
    exact ⟨preserves_of_space hφ, key⟩

/-- The automorphism of the state space given by a symmetry of the profile is, for the official
state space, the only endomorphism induced by the restriction `φ` of the symmetry. -/
theorem isHandlebodyOperator_iff_stateEquiv
    {φ : Export.standardHandlebodies [g] ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Export.standardHandlebodies [g]}
    (hφ : ∀ x, (φ x : EuclideanSpace ℝ (Fin 3)) = P.space x)
    {T : Module.End R (Export.StandardStateSpace [g] R A)} :
    Published2.BHMV.IsHandlebodyOperator φ T ↔
      T = (stateSpaceEquiv [g] R A).conj (P.stateEquiv R A).toLinearMap :=
  isHandlebodyOperator_iff_stateMap R A hφ

end Published2.Links.BHMV

end
