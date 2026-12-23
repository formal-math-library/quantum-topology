/-
The extended data on families of surfaces are factorization homology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Module
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Underlying
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.SurfaceExtension

/-!
# The extended data on families of surfaces are factorization homology

The proofs extend the coherent data `V` of a disk algebra in presentable `k`-linear categories to
all morphisms of families of oriented surfaces (`FactorizationHomology.Bridge.FamPseudo`,
`extendedData`), and write `moduleValue` for the category that the extended data have at a surface.

## Main results

* `isSurfaceFactorizationHomologyFunctor_extendedData`: the functor of the extended data is the
  official symmetric monoidal functor of factorization homology with coefficients in `V`.
* `isSurfaceFactorizationHomology_moduleValue`: on single surfaces it is the official factorization
  homology `S ↦ ∫_S V`, and its value at `S` is the category `moduleValue` at `S`.
-/

universe w

open CategoryTheory Simplicial InfinityCat FactorizationHomology FactorizationHomology.Bridge
  FactorizationHomology.Bridge.FamPseudo PrTensor

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} (hV : V.HasProjections)

/-- The functor from families of oriented surfaces to families of presentable categories that the
extended data give. -/
abbrev extendedMap : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k :=
  (extendedData hV).toMap (𝟙 (Mfld2Op.{w + 1} false).1) fun _ _ => trivial

/-- The functor of the extended data lies over the pointed finite sets. -/
theorem extendedMap_proj : extendedMap hV ≫ PrOp.proj k = (Mfld2Op.{w + 1} false).2 :=
  (toMap_proj _ _ _).trans (Category.id_comp _)

/-- On the unions of planes the functor of the extended data is the one of the given data. -/
theorem ι_extendedMap : (Disk2Op.{w + 1} false false).ι ≫ extendedMap hV =
    V.toMap (Disk2Op.{w + 1} false false).ι isDiskUnion_disks :=
  (congrArg ((Disk2Op.{w + 1} false false).ι ≫ ·)
    (FamPseudoOn.toFamPseudo_toMap (extension hV) _ _)).trans
    (extension_toMap hV _ isDiskUnion_disks)

/-- **The extended data are factorization homology.**  When the coherent data `V` on the unions of
planes are a disk algebra, the functor of the extended data is the symmetric monoidal functor of
factorization homology with coefficients in `V`. -/
theorem isSurfaceFactorizationHomologyFunctor_extendedData (hF : V.IsFusing) :
    have := isSymmetricMonoidal_proj k
    IsSurfaceFactorizationHomologyFunctor.{w + 1, w} false false (PrOp.proj.{w} k)
      (V.toMap (Disk2Op.{w + 1} false false).ι isDiskUnion_disks) (extendedMap hV) := by
  have h : extendedMap hV = _ := FamPseudoOn.toFamPseudo_toMap (extension hV) _ _
  rw [h]
  exact isSurfaceFactorizationHomologyFunctor_extension hV hF

/-- **The category at a surface is its factorization homology.**  When the coherent data `V` on the
unions of planes are a disk algebra, the functor of the extended data on single surfaces is
factorization homology with coefficients in `V`, and its value at a surface `S` is the category
`moduleValue` of the extended data at `S`. -/
theorem isSurfaceFactorizationHomology_moduleValue (hF : V.IsFusing) :
    IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj.{w} k)
        (V.toMap (Disk2Op.{w + 1} false false).ι isDiskUnion_disks)
        (underlyingMap (extendedMap hV) (extendedMap_proj hV)) ∧
      ∀ S : Surface.{w + 1} false,
        ((underlyingMap (extendedMap hV) (extendedMap_proj hV)).app _ (Mfld2Op.vertex S)).1 =
          PrOp.pt (moduleValue hV S) := by
  have := isSymmetricMonoidal_proj k
  obtain ⟨h₁, h₂, -⟩ := isSurfaceFactorizationHomologyFunctor_extendedData hV hF
  refine ⟨?_, fun S => (PrOp.vertex_family _).symm.trans (congrArg PrOp.vertex rfl)⟩
  rw [← ι_extendedMap hV]
  exact isSurfaceFactorizationHomology_underlyingMap (extendedMap_proj hV)
    (isDiskAlgebra_restrict h₁) h₂

end Published2.Links.FactorizationHomology
