import Canon.Lemmas.Links2.Proofs.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Colinear

/-!
# The functor by which objects act at a marked interval

On a universal cocone of values at families of discs the proofs let an object `a` act by the functor
that puts the marked disc, labelled by `a`, next to a family pushed away from it. Factorization
homology of the surface, with the official action of the coefficients at the marked interval, has
the same action.

## Main statements

* `Published2.Links.FactorizationHomology.IsJoining.exists_equivalence_shiftAct`
-/

universe w uS

open CategoryTheory MonoidalCategory MonoidalRightAction PrTensor FactorizationHomology.Bridge
open Canon (DiscCocone MarkedInterval PresentableLinearCategory SurfaceOrientation)

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [Field k] {A : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  {M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier M.carrier]

/-- **The functor of the acting object is the official one.** Let `M` be a module category that is
the factorization homology of a surface with the action of the coefficients at the marked interval
`I`; by `isJoining_gluingPattern` and `isJoining_puncture` these are the official module categories
of a gluing pattern and of a punctured surface. For every universal cocone there is a linear and
cocontinuous equivalence of its category with `M` that carries the functor `shiftAct` of the proofs
to `a ↦ (m ↦ m ⊙ᵣ a)`, naturally in the acting object `a`. -/
theorem IsJoining.exists_equivalence_shiftAct {hθ : TensorCat.IsTwist θ} {S : Type uS}
    [TopologicalSpace S] {o : SurfaceOrientation S} {I : MarkedInterval o}
    (hM : IsJoining hθ I M) :
    letI := balancedBraided hθ
    ∀ {D : PresentableLinearCategory.{w, w, w + 1} k} {τ : DiscCocone k A.carrier D.carrier o}
      (hτ : τ.IsUniversal),
      ∃ Φ : D ⟶ ofPr M, Φ.functor.IsEquivalence ∧
        Nonempty (MarkedInterval.shiftAct I hτ ⋙ (Functor.whiskeringRight _ _ _).obj Φ.functor ≅
          curriedAction A.carrier M.carrier ⋙ (Functor.whiskeringLeft _ _ _).obj Φ.functor) := by
  let := balancedBraided hθ
  intro D τ hτ
  obtain ⟨hc, σ, hσ, ⟨T'⟩⟩ := hM
  obtain ⟨Φ, -, ψ, hΦ, -⟩ :=
    exists_equivalence_of_joinCoconeIso T' (MarkedInterval.shiftInsertion I hτ) hτ hσ hc
      (MarkedInterval.shiftAct_colinear I hτ)
  exact ⟨Φ, hΦ, ⟨ψ⟩⟩

end Published2.Links.FactorizationHomology
