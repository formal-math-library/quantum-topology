/-
Mapping cylinders of isomorphisms, as morphisms of extended surfaces.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.Links2.ExtendedSurface.Composition

/-!
# Mapping cylinders as morphisms of extended surfaces

The mapping cylinder of an isomorphism of extended surfaces has no gluing defect with any other
morphism.

## Main results

* `Published2.ExtendedSurface.of_mappingCylinder`: the class of a mapping cylinder.
* `Published2.ExtendedSurface.comp_of_mappingCylinder`,
  `Published2.ExtendedSurface.of_mappingCylinder_comp`: composition with a mapping cylinder.
* `Published2.ExtendedSurface.of_mappingCylinder_comp_of_mappingCylinder`: mapping cylinders
  compose as diffeomorphisms do.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

noncomputable section

namespace Published2.ExtendedSurface

variable {S T U : ExtendedSurface}

/-- A diffeomorphism is an isomorphism of extended surfaces if its differential preserves
orientation and the Lagrangian subspaces correspond. -/
theorem isIsomorphism_toHomeomorph {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (h : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = T.lagrangian) :
    IsIsomorphism S T f.toHomeomorph :=
  ⟨(BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves f).1 hf, h⟩

/-- The differential of a diffeomorphism preserves orientation if the diffeomorphism is an
isomorphism of extended surfaces. -/
theorem IsIsomorphism.preserves_coe
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (h : IsIsomorphism S T f.toHomeomorph) :
    S.surface.orientation.Preserves T.surface.orientation f :=
  (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves f).2 h.preserves

/-- The class of the mapping cylinder of a diffeomorphism is the morphism which the
diffeomorphism has in the bordism category, with the weight zero. -/
theorem of_mappingCylinder (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    Hom.of (ExtendedBordismB.mappingCylinder f hf) = ⟨BordismB.Hom.ofDiffeo f hf, 0⟩ :=
  Hom.ext (BordismB.Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf)).symm rfl

/-- Composition with the mapping cylinder of an isomorphism of extended surfaces does not change the
weight. -/
theorem comp_of_mappingCylinder (g : Hom S T)
    (f : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier)
    (h : IsIsomorphism T U f.toHomeomorph) :
    g.comp (Hom.of (ExtendedBordismB.mappingCylinder f h.preserves_coe)) =
      ⟨g.bordism.comp (BordismB.Hom.ofDiffeo f h.preserves_coe), g.weight⟩ := by
  have h0 : gluingDefect g (Hom.of (ExtendedBordismB.mappingCylinder f h.preserves_coe)) = 0 := by
    refine gluingDefect_eq_zero_right g _ 0 ?_
    refine (map_comap_map_outEnd_relabelIn_cylinder f h.preserves_coe U.lagrangian).trans ?_
    rw [← h.comap_lagrangian]
    exact Submodule.map_comap_eq_of_surjective
      (CGP.surjective_map_of_leftInverse ⟨f, f.continuous⟩ ⟨f.symm, f.symm.continuous⟩
        f.symm_apply_apply) _
  refine Hom.ext
    (congrArg g.bordism.comp (congrArg Hom.bordism (of_mappingCylinder f h.preserves_coe))) ?_
  show g.weight + 0 - gluingDefect g _ = g.weight
  rw [h0, add_zero, sub_zero]

/-- Composition of the mapping cylinder of an isomorphism of extended surfaces with a morphism does
not change the weight. -/
theorem of_mappingCylinder_comp (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (h : IsIsomorphism S T f.toHomeomorph) (g : Hom T U) :
    (Hom.of (ExtendedBordismB.mappingCylinder f h.preserves_coe)).comp g =
      ⟨(BordismB.Hom.ofDiffeo f h.preserves_coe).comp g.bordism, g.weight⟩ := by
  have h0 : gluingDefect (Hom.of (ExtendedBordismB.mappingCylinder f h.preserves_coe)) g = 0 :=
    gluingDefect_eq_zero_left _ 0 g
      ((map_comap_map_inEnd_relabelIn_cylinder f h.preserves_coe S.lagrangian).trans
        h.comap_lagrangian)
  refine Hom.ext (congrArg (BordismB.Hom.comp · g.bordism)
    (congrArg Hom.bordism (of_mappingCylinder f h.preserves_coe))) ?_
  show 0 + g.weight - gluingDefect _ g = g.weight
  rw [h0, zero_add, sub_zero]

/-- The identity is an isomorphism. -/
theorem isIsomorphism_refl (S : ExtendedSurface) :
    IsIsomorphism S S (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).toHomeomorph := by
  have h : singularCohomologyB.map ℝ ℝ 1
      (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).continuous⟩ :
          C(S.surface.carrier, S.surface.carrier)) = LinearMap.id :=
    singularCohomologyB.map_id ℝ ℝ 1
  exact isIsomorphism_toHomeomorph S.surface.orientation.preserves_diffeomorph_refl
    (by rw [h, Submodule.comap_id])

/-- A composite of isomorphisms is an isomorphism. -/
theorem IsIsomorphism.trans {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier} (hf : IsIsomorphism S T f.toHomeomorph)
    (hg : IsIsomorphism T U g.toHomeomorph) : IsIsomorphism S U (f.trans g).toHomeomorph := by
  have h : singularCohomologyB.map ℝ ℝ 1
      (⟨f.trans g, (f.trans g).continuous⟩ : C(S.surface.carrier, U.surface.carrier)) =
      (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩).comp
        (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) :=
    singularCohomologyB.map_comp ℝ ℝ 1 (⟨g, g.continuous⟩ : C(T.surface.carrier, U.surface.carrier))
      (⟨f, f.continuous⟩ : C(S.surface.carrier, T.surface.carrier))
  exact isIsomorphism_toHomeomorph (hf.preserves_coe.diffeomorph_trans hg.preserves_coe)
    (by
      rw [h, Submodule.comap_comp]
      exact (congrArg _ hf.comap_lagrangian).trans hg.comap_lagrangian)

/-- The inverse of an isomorphism is an isomorphism. -/
theorem IsIsomorphism.symm {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : IsIsomorphism S T f.toHomeomorph) : IsIsomorphism T S f.symm.toHomeomorph := by
  have h : (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩).comp
      (singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩) = LinearMap.id := by
    rw [← singularCohomologyB.map_comp, ← singularCohomologyB.map_id ℝ ℝ 1]
    exact congrArg _ (ContinuousMap.ext f.symm_apply_apply)
  refine isIsomorphism_toHomeomorph hf.preserves_coe.diffeomorph_symm ?_
  refine (congrArg _ hf.comap_lagrangian.symm).trans ?_
  exact (Submodule.comap_comp _ _ _).symm.trans
    ((congrArg (S.lagrangian.comap ·) h).trans (Submodule.comap_id _))

/-- Mapping cylinders of isomorphisms compose as the isomorphisms do. -/
theorem of_mappingCylinder_comp_of_mappingCylinder
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : IsIsomorphism S T f.toHomeomorph)
    (g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier)
    (hg : IsIsomorphism T U g.toHomeomorph) :
    (Hom.of (ExtendedBordismB.mappingCylinder f hf.preserves_coe)).comp
        (Hom.of (ExtendedBordismB.mappingCylinder g hg.preserves_coe)) =
      Hom.of (ExtendedBordismB.mappingCylinder (S := S) (S' := U) (f.trans g)
        (hf.trans hg).preserves_coe) := by
  rw [of_mappingCylinder_comp f hf, of_mappingCylinder, of_mappingCylinder]
  exact Hom.ext (BordismB.Hom.ofDiffeo_comp_ofDiffeo f hf.preserves_coe g hg.preserves_coe) rfl

/-- The mapping cylinder of the identity is the unit. -/
theorem of_mappingCylinder_refl (S : ExtendedSurface) :
    Hom.of (ExtendedBordismB.mappingCylinder (S := S) (S' := S)
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (isIsomorphism_refl S).preserves_coe) =
      Hom.of (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) := by
  rw [of_mappingCylinder]
  exact Hom.ext (BordismB.Hom.ofDiffeo_refl S.surface) rfl

end Published2.ExtendedSurface

end
