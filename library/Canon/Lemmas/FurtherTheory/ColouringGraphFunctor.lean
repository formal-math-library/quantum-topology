/-
The colouring theory as a symmetric monoidal functor on decorated cobordisms.
-/
import Canon.DGGPR.GraphFunctor
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.CylinderUnique

/-!
# The colouring theory on decorated cobordisms

A surface goes to the functions on its locally constant colourings and a decorated cobordism to
the colouring map of its underlying bordism: graphs, Lagrangian subspaces and weights are
forgotten.  This is a symmetric monoidal functor in which mapping cylinders permute colourings.

## Main results

* `FurtherTheory.ColouringGraphFunctor.isGraphFunctor`: the functor.
* `FurtherTheory.ColouringGraphFunctor.map_eq_pushforward`: mapping cylinders permute.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace FurtherTheory.ColouringGraphFunctor

variable (k : Type) [Field k] (κ : Type) [Finite κ]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The functions on the colourings of a surface. -/
abbrev obj (S : DecoratedSurface C) : ModuleCat.{0} k :=
  (Colouring.functor k κ 2).obj S.surface

/-- The colouring map of the underlying bordism. -/
def map {S T : DecoratedSurface C} (M : DecoratedCobordism S T) : obj k κ S ⟶ obj k κ T :=
  (Colouring.functor k κ 2).map (Hom.mk M.toBordismB)

/-- Functions on the colourings of a disjoint union. -/
def mul (S T : DecoratedSurface C) : obj k κ S ⊗ obj k κ T ≅ obj k κ (S.sum T) :=
  Colouring.μIso k κ S.surface T.surface

/-- The one colouring of the empty surface. -/
def unit : 𝟙_ (ModuleCat.{0} k) ≅ obj k κ (DecoratedSurface.empty : DecoratedSurface C) :=
  Colouring.εIso k κ 2

/-- The underlying bordism of a mapping cylinder is that of the diffeomorphism. -/
theorem mk_eq_ofDiffeo {S T : DecoratedSurface C}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    {M : DecoratedCobordism S T} (hM : M.IsMappingCylinder f) :
    Hom.mk M.toBordismB = Hom.ofDiffeo f hf := by
  obtain ⟨ψ, hψ, -, -⟩ := hM
  exact (Hom.mk_eq_mk ⟨_, hψ.isBordismEquiv (CGP.isCylinderMap_relabelIn_cylinder f hf)⟩).trans
    (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf)).symm

/-- **Mapping cylinders permute the colourings.** -/
theorem map_eq_pushforward {S T : DecoratedSurface C}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    {M : DecoratedCobordism S T} (hM : M.IsMappingCylinder f) :
    map k κ M = ModuleCat.ofHom (Colouring.pushforward k κ ⟨f, f.continuous⟩) := by
  rw [map, mk_eq_ofDiffeo hf hM]
  exact congrArg ModuleCat.ofHom (Colouring.colourMap_ofDiffeo f hf)

/-- **The functor.** -/
theorem isGraphFunctor : IsGraphFunctor (C := C) (obj k κ) (map k κ) (mul k κ) (unit k κ) where
  map_congr := by
    rintro S T M M' ⟨ψ, hψ, -, -⟩
    exact congrArg (Colouring.functor k κ 2).map (Hom.mk_eq_mk ⟨ψ, hψ⟩)
  map_id S I hI := by
    rw [map_eq_pushforward k κ S.surface.orientation.preserves_diffeomorph_refl hI]
    exact congrArg ModuleCat.ofHom (Colouring.pushforward_id (k := k) (κ := κ) (M := S.surface))
  map_comp := by
    rintro S T U M₁ M₂ X ⟨j₁, j₂, hj, -⟩
    refine Eq.trans (congrArg (Colouring.functor k κ 2).map
      (Hom.mk_comp_mk_eq_of_isGluing hj).symm) ?_
    exact (Colouring.functor k κ 2).map_comp _ _
  μ_natural := by
    rintro S T S' T' M M' X ⟨ψ, hψ, -⟩
    have hX : map k κ X = (Colouring.functor k κ 2).map
        (Hom.mk (M.toBordismB.sum M'.toBordismB)) :=
      congrArg (Colouring.functor k κ 2).map (Hom.mk_eq_mk ⟨ψ, hψ⟩).symm
    rw [hX]
    refine ModuleCat.hom_ext ?_
    exact (Colouring.colourMap_sum (k := k) (κ := κ) M.toBordismB M'.toBordismB).symm
  associativity S T U A hA := by
    rw [map_eq_pushforward k κ (ClosedOrientedManifold.preserves_sumAssoc _ _ _) hA]
    refine ModuleCat.hom_ext ?_
    exact Colouring.pushforward_sumAssoc_comp_tensorMap S.surface T.surface U.surface
  left_unitality S L hL := by
    rw [map_eq_pushforward k κ (ClosedOrientedManifold.preserves_emptySum _) hL]
    refine ModuleCat.hom_ext ?_
    exact (Colouring.pushforward_emptySum_comp_tensorMap S.surface).symm
  right_unitality S R hR := by
    rw [map_eq_pushforward k κ (ClosedOrientedManifold.preserves_sumEmpty _) hR]
    refine ModuleCat.hom_ext ?_
    exact (Colouring.pushforward_sumEmpty_comp_tensorMap S.surface).symm
  braided S T B hB := by
    rw [map_eq_pushforward k κ (ClosedOrientedManifold.preserves_sumComm _ _) hB]
    refine ModuleCat.hom_ext ?_
    exact Colouring.pushforward_sumComm_comp_tensorMap S.surface T.surface

end FurtherTheory.ColouringGraphFunctor

end
