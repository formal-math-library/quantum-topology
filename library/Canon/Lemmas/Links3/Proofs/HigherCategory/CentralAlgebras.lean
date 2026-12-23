import Canon.BraidedDualizability.CentralAdjunction.Proofs.Pairing
import Canon.Lemmas.PrTensor.ProdSectMonoidal

/-!
# Central algebras

An official central algebra `PrTensor.CentralAlg A B` has one functor from the pairs of objects of
`A` and `B` to the centre of its tensor category.  In the proofs a central algebra has two functors
to the centre, one from `A` and one from `B`.  The two restrictions of a functor on pairs and the
product of two functors translate the notions into each other, on the same tensor category.

## Main result

* `Published3.Links.CentralAlgebras.centralAlg_correspondence`: the two translations are inverse to
  each other up to monoidal isomorphisms of the functors to the centre.
-/

universe u

open CategoryTheory Canon.Bridge.PrTensorCells BraidedDualizability

namespace Published3.Links.CentralAlgebras

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided

/-- **Central algebras.**  The official central algebras are those of the proofs: a central algebra
goes to the restrictions of its functor and comes back from two functors as their product.  Either
way round, the functors to the centre change only by monoidal isomorphisms. -/
theorem centralAlg_correspondence {k : Type u} [Field k] (A B : PrTensor.BrTensCat k) :
    (∀ C : PrTensor.CentralAlg A B,
      ∃ e : (algBack (alg C)).functor ≅ C.functor, NatTrans.IsMonoidal e.hom) ∧
    ∀ Z : Canon.CentralAlgebra (br A) (br B),
      Nonempty (CentralStructureIso (alg (algBack Z)).central Z.central) :=
  ⟨fun C => ⟨PrTensorLemmas.prodSectIso C.functor, PrTensorLemmas.isMonoidal_prodSectIso C.functor
    rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) C.isProdBraided⟩, fun Z => ⟨algBackIso Z⟩⟩

end Published3.Links.CentralAlgebras
