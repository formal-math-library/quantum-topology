import Canon.Lemmas.TensorCat.OrthogonalLevel.ThreeRules
import Canon.Lemmas.TensorCat.VecG.SVecBridge
import Canon.Published2.SimpleSuperSpace

/-!
# The two simple super vector spaces

Two models of the complex super vector spaces are in use: graded spaces with a homogeneous basis,
and representations of the group with two elements.  The proofs name the two simple objects in the
first model, the official version in the second.

## Main result

* `exists_braided_equivalence_line`: a braided equivalence of the models carries the simple objects
  to each other.
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology

namespace Published2.Links.SuperLine

/-- There is a braided `ℂ`-linear equivalence between the two models of the category of complex
super vector spaces that carries the two simple objects of the proofs, the unit and the odd line, to
the official simple objects of the same parity. -/
theorem exists_braided_equivalence_line :
    ∃ (F : (SuperVec ℂ).1 ⥤ SVec.1) (_ : F.Braided), IsTensorFunctor ℂ F ∧ F.IsEquivalence ∧
      ∀ e, Nonempty (F.obj (OrthogonalLevel.line e) ≅ SimpleSuperSpace.line e) := by
  have h : ∃ (F : VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)) ⥤ SVec.1)
      (_ : F.Braided), IsTensorFunctor ℂ F ∧ F.IsEquivalence ∧
        Nonempty (F.obj (VecG.single ℂ _ (Multiplicative.ofAdd 1)) ≅ SVec.fermion) :=
    ⟨VecG.toSVec _, VecG.toSVecBraidedSVecCocycle, IsTensorFunctor.of_isEquivalence _,
      inferInstance, VecG.nonempty_toSVec_single_iso_fermion⟩
  obtain ⟨F, hF, hl, he, hf⟩ := h
  refine ⟨F, hF, hl, he, fun e => ?_⟩
  cases e
  · exact ⟨(Functor.Monoidal.εIso F).symm⟩
  · exact hf

end Published2.Links.SuperLine
