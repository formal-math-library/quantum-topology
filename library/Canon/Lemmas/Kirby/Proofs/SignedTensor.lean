/-
Boundary connected sums of cobordisms with signatures, as pairs.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Factorisation
import Canon.Lemmas.Kirby.SignatureTensor

/-!
# Boundary connected sums of cobordisms with signatures

A relative cobordism with a signature is a pair `(∂W, σ(W))`, for a 2-handlebody `W`.  The boundary
connected sum of two of them is the pair of the boundary connected sum of the cobordisms and of the
sum of the signatures.

## Main results

* `Kirby.signedCobordismMonoidal_tensorHom_eq_iff`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Kirby

/-- **The boundary connected sum of cobordisms with signatures is that of the pairs** `(∂W, σ(W))`:
the cobordism with signature of a 2-handlebody `V` is the sum of those of `W` and `W'` exactly when
`∂V` is the boundary connected sum of `∂W` and `∂W'`, and `σ(V) = σ(W) + σ(W')`. -/
theorem signedCobordismMonoidal_tensorHom_eq_iff {X Y X' Y' : HandlebodyCat} (W : X ⟶ Y)
    (W' : X' ⟶ Y') (V : X ⊗ X' ⟶ Y ⊗ Y') :
    signedBoundaryFunctor.map V = signedCobordismMonoidal.tensorHom (signedBoundaryFunctor.map W)
      (signedBoundaryFunctor.map W') ↔
      boundaryFunctor.map V = boundaryFunctor.map W ⊗ₘ boundaryFunctor.map W' ∧
        HandlebodyCat.signature V = HandlebodyCat.signature W + HandlebodyCat.signature W' := by
  have h1 : signedCobordismMonoidal.tensorHom (signedBoundaryFunctor.map W)
      (signedBoundaryFunctor.map W') = signedBoundaryFunctor.map (W ⊗ₘ W') :=
    ((Functor.Monoidal.map_tensor signedBoundaryFunctor W W').trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  have h2 : boundaryFunctor.map W ⊗ₘ boundaryFunctor.map W' = boundaryFunctor.map (W ⊗ₘ W') :=
    ((Functor.Monoidal.map_tensor boundaryFunctor.toFunctor W W').trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  rw [h1, h2, ← HandlebodyCat.signature_tensorHom]
  exact signedBoundaryFunctor_map_eq_iff_boundarySignatureRel V (W ⊗ₘ W')

end Kirby
