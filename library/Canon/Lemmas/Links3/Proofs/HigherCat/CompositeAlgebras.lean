/-
Composite algebras of an `E_n`-monoidal quasicategory, and their space: the proofs' notions and the
official ones.
-/
import Canon.Lemmas.Links3.Proofs.HigherCat.MoritaSpace
import Canon.Other.Proofs.HigherCategory.Morita.Category

/-!
# Composite algebras and their space

The proofs describe the composite algebras of an `E_n`-monoidal quasicategory as sections of a
diagram of quasicategories on `(Δᵒᵖ)ⁿ` with values given by bar constructions.  The official
composite algebras are maps to the relative nerve of this diagram.  If relative tensor products are
good, the two notions agree, and so do the spaces that they form.

## Main results

* `Published3.Links.CompositeAlgebras.isComposite_iff_isCompositeAlgebra`
* `Published3.Links.CompositeAlgebras.isAlgUple_iff_iso_moritaUple`
-/

universe u

open HigherCat HigherCat.Bridge InfinityCat
open Canon (MultiSimplex NerveSection)

namespace Published3.Links.CompositeAlgebras

variable {n : ℕ} (E : Canon.EnMonoidalQuasicategory.{u} n)
  (hE : Canon.HasGoodEnRelativeTensorProducts E)
include hE

/-- **Composite algebras.** Let `E` be an `E_n`-monoidal quasicategory with good relative tensor
products.  A section over the maps into `I` is, as a map to the relative nerve, a composite algebra
exactly when it is an algebra and the bar constructions have its values as their colimits. -/
theorem isComposite_iff_isCompositeAlgebra {I : Fin n → SimplexCategory}
    (s : NerveSection (CategoryTheory.nerveMap (CategoryTheory.Over.forget (I : MultiSimplex n)).op)
      E.diagram) :
    DeltaAlg.IsComposite (diagramBase E.diagram) I (sectionAlg s) ↔
      s.PreservesCocartesian (MultiSimplex.inert n) ∧ Canon.IsCompositeAlgebra s :=
  have := E.isQuasicategory
  have := isDeltaMonoidal_diagramBase E
  DeltaAlg.isComposite_sectionAlg_iff s
    fun k _ _ hr => (hasGoodRelativeTensorProducts_iff_hasBarColimits E k hr).2 (hE k)

/-- **The space of composite algebras.** Let `E` be an `E_n`-monoidal quasicategory with good
relative tensor products.  The uple spaces of composite algebras of its relative nerve are the
simplicial spaces isomorphic to the space of composite algebras of `E`. -/
theorem isAlgUple_iff_iso_moritaUple (Y : NUpleSimplicialSpace.{u} (n + 1)) :
    IsAlgUple (diagramBase E.diagram) Y ↔ Nonempty (Y ≅ E.moritaUple) :=
  MoritaSpace.isAlgUple_iff_nonempty_iso E hE Y

end Published3.Links.CompositeAlgebras
