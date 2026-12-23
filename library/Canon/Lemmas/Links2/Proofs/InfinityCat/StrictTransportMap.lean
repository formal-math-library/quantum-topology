/-
The map of rectified diagrams and the map of strict transports given by a map of fibrations.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.Functoriality
import Canon.Lemmas.Links2.Proofs.InfinityCat.StrictTransport
import Canon.Published2.InfinityCat.StrictTransport.Map

/-!
# Maps of fibrations on rectified diagrams and strict transports

A map of simplicial sets over the nerve of a category that keeps coCartesian edges acts on the
rectified diagrams of the proofs, and on the official strict transports.  The isomorphism of the two
diagrams carries the one action to the other.

## Main results

* `Published2.Links.StrictTransport.straightenMap_comp_straightenIso`
-/

open CategoryTheory SSet Simplicial InfinityCat InfinityCat.Rectification
open Published2.Links.HigherCategory (nerveLiftIso)

universe u

noncomputable section

namespace Published2.Links.StrictTransport

variable {I : Type u} [Category.{0} I] {C C' : SSet.{u}} {p : C ⟶ nerve I} {p' : C' ⟶ nerve I}

/-- **The actions agree.**  Let `φ` be a map over the nerve of a category `I` from `p` to `p'` that
sends coCartesian edges to coCartesian edges.  The isomorphisms of the rectified diagrams of `p` and
`p'` with their strict transports carry the map `straightenMap φ` of the proofs to the official map
`strictTransportMap φ`. -/
theorem straightenMap_comp_straightenIso (φ : C ⟶ C') (hw : φ ≫ p' = p)
    (hφ : ∀ e : C _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge p' (φ.app _ e)) :
    straightenMap φ hw hφ ≫ (straightenIso p').hom =
      (straightenIso p).hom ≫ Functor.whiskerLeft ULiftHom.up (strictTransportMap φ
        (p := lifted p) (q := lifted p')
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hw))
        fun e he => (isCoCartesianEdge_lifted p' _).2
          (hφ e ((isCoCartesianEdge_lifted p e).1 he))) :=
  rfl

end Published2.Links.StrictTransport
