/-
Multiples of the 3-morphisms of the fully dualizable part are multiples of transformations.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.LabelTransport
import Canon.Lemmas.FurtherProofs.TVRT.Proofs.CircleMultifusion

/-!
# Scalar multiples as multiples of transformations

The 2-morphisms between a 1-morphism out of the unit and itself, with their 3-morphisms, are the
bimodule functors of a bimodule category over vector spaces, with their transformations. Under this
equivalence one 3-morphism is `z` times another exactly when its transformation is.

* `HigherFusion.FusEmbedding.exists_isScalarMultiple_iff_smul`
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory (threeFunctor isEquivalence_threeFunctor)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **Scalar multiples are multiples of transformations.** For a 1-morphism `W` of the fully
dualizable part from the unit to the value `s` of a fusion category the 2-morphisms from `W` to `W`
are the bimodule functors of a bimodule category `N` over vector spaces, their 3-morphisms are the
transformations of these, and `θ` is `z` times `η` exactly when the transformation of `θ` is `z`
times that of `η`. -/
theorem exists_isScalarMultiple_iff_smul {u s : (E.part.obj (1 : ℕ)).Obj}
    (hu : IsUnitObj E.part u) {m : (E.model.obj (1 : ℕ)).Obj}
    (hm : Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) m) ≅ hoCat.mk s))
    (W : ((E.part.obj (1 : ℕ)).homSpace u s).Obj) :
    ∃ (Ξ : FinTensorCat.{0, 0, 1} ℂ) (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) Ξ)
      (G : hoCat (((E.part.obj (1 : ℕ)).homSpace u s).homSpace W W) ⥤ (N ⟶ N)),
      G.IsEquivalence ∧ ∀ (z : ℂ) {g h} (η θ : g ⟶ h),
        E.IsScalarMultiple z η θ ↔ G.map θ = z • G.map η := by
  obtain ⟨Ξ, N, T, -, -, _, -, hT, -⟩ := E.exists_label_transport hu hm W
  have := isEquivalence_threeFunctor E.pres N N
  refine ⟨Ξ, N, T ⋙ (threeFunctor E.pres N N).inv, inferInstance,
    fun z _ _ η θ => ⟨hT z η θ, fun h => ?_⟩⟩
  obtain ⟨θ', hθ'⟩ := FurtherProofs.TVRT.exists_isScalarMultiple E z η
  have e := (T ⋙ (threeFunctor E.pres N N).inv).map_injective ((hT z η θ' hθ').trans h.symm)
  exact e ▸ hθ'

end HigherFusion.FusEmbedding

end
