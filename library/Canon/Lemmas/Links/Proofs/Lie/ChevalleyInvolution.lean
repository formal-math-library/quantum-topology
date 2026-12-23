import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.RootSpaces
import Canon.Published.Lie.ChevalleyInvolution

/-!
# The Chevalley involution of a Cartan datum

The Lie algebra with Serre's relations for a Cartan matrix has the Chevalley involution, with the
values `-H i`, `-F i` and `-E i` on the generators `H i`, `E i` and `F i`. It is defined from the
universal property of the relations in `Canon.SerreAlgebra.chevalley`, for the matrix of a Cartan
datum, and from a substitution in the free Lie algebra in `Published.Lie.chevalleyInvolution`, for
any matrix.

## Main results

* `Published.Links.ChevalleyInvolution.chevalley_eq`: the two maps are equal.
-/

open Canon.SerreAlgebra

namespace Published.Links.ChevalleyInvolution

/-- **The Chevalley involutions agree**: `Canon.SerreAlgebra.chevalley` of a Cartan datum over a
field is `Published.Lie.chevalleyInvolution` of its Cartan matrix. -/
theorem chevalley_eq {I : Type*} [DecidableEq I] (D : Canon.CartanDatum I) (k : Type*) [Field k] :
    chevalley D k = (Published.Lie.chevalleyInvolution k D.cartanMatrix).toLieHom := by
  have h : (chevalley D k).comp (mkHom k _) =
      (mkHom k D.cartanMatrix).comp (Published.Lie.chevalleySubst k) := by
    ext x
    rw [LieHom.comp_apply, LieHom.comp_apply, Published.Lie.chevalleySubst,
      FreeLieAlgebra.lift_of_apply]
    cases x
    exacts [(chevalley_gen _).1, (chevalley_gen _).2.1, (chevalley_gen _).2.2]
  ext x
  obtain ⟨x, rfl⟩ := mkHom_surjective k D.cartanMatrix x
  exact LieHom.congr_fun h x

end Published.Links.ChevalleyInvolution
