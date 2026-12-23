/-
The holonomy of the proofs on the completed group algebra of loops is the official one.
-/
import Canon.Lemmas.Links2.KZ.CompletedHolonomy

/-!
# The holonomy on the completed group algebra of loops

The proofs extend the holonomy of the Knizhnik–Zamolodchikov form to the completed group algebra of
loops of configurations as `KZ.completionHolonomy`, with values in the completed algebra of
horizontal chord diagrams.  The official extension `Published2.KZ.IsCompletedHolonomy` has values in
the completed enveloping algebra of the Drinfeld–Kohno Lie algebra.  The two agree under the
isomorphism of these algebras.

## Main results

* `Published2.Links.KZ.isCompletedHolonomy_iff`
-/

open ChordDiagram.DrinfeldKohnoLieAlgebra

namespace Published2.Links.KZ

variable {n : ℕ} {p : TopCat.configurationSpace (Fin n) ℂ}

/-- **The completed holonomy.**  A homomorphism is the extension of the holonomy to the completed
group algebra of loops exactly when it becomes the extension of the proofs, as the enveloping
algebra of the Drinfeld–Kohno Lie algebra is identified with the algebra of horizontal chord
diagrams. -/
theorem isCompletedHolonomy_iff {φ : Group.GroupAlgebraCompletion ℂ
      (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →ₐ[ℂ]
    GradedCompletion (envelopingPart ℂ n)} : Published2.KZ.IsCompletedHolonomy φ ↔
      (envelopingEquiv ℂ n).toAlgHom.comp φ = _root_.KZ.completionHolonomy p := by
  have key : Published2.KZ.IsCompletedHolonomy
      ((envelopingEquiv ℂ n).symm.toAlgHom.comp (_root_.KZ.completionHolonomy p)) := by
    refine Published2.KZ.isCompletedHolonomy_iff.2 ⟨fun m x hx => ?_, fun γ hγ => ?_⟩
    · refine (envelopingEquiv_mem_degreeGE_iff _ _).1 ?_
      exact ((envelopingEquiv ℂ n).apply_symm_apply _).symm ▸
        (_root_.KZ.completionHolonomy_mem_degreeGE_iff x m).2 hx
    · refine (congrArg (envelopingEquiv ℂ n).symm (_root_.KZ.completionHolonomy_of _)).trans ?_
      rw [GroupAlgebra.lin_single, one_smul]
      exact (_root_.KZ.holonomySeries_eq_envelopingHolonomy γ hγ).symm
  constructor
  · intro h
    rw [(Published2.KZ.existsUnique_isCompletedHolonomy p).unique h key]
    exact AlgHom.ext fun z => (envelopingEquiv ℂ n).apply_symm_apply _
  · intro h
    convert key
    rw [← h]
    exact AlgHom.ext fun z => ((envelopingEquiv ℂ n).symm_apply_apply _).symm

end Published2.Links.KZ
