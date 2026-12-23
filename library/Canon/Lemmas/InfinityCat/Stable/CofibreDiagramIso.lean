import Canon.Lemmas.InfinityCat.Stable.CofibreMaps

/-!
# Cofibre diagrams with isomorphic first arrows

Restriction of cofibre diagrams to their first arrows is a trivial fibration, so cofibre diagrams
with isomorphic first arrows are isomorphic in the homotopy category of cofibre diagrams, and in
particular their sequences of corners are isomorphic.

## Main results

* `InfinityCat.exists_cornerIso_of_firstArrow_iso`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- Cofibre diagrams whose first arrows are joined by an invertible edge have isomorphic
sequences of corners. -/
theorem exists_cornerIso_of_firstArrow_iso [Quasicategory C] (hC : IsStableCategory C)
    (F F' : (cofibreDiagrams C : SSet.{u}) _⦋0⦌)
    (b : Edge ((firstArrow C).app _ F) ((firstArrow C).app _ F'))
    (hb : ((ihom (Δ[1] : SSet.{u})).obj C).IsInvertibleEdge b.edge) :
    ∃ (e₀ : (cornerFunctor C 0 0).obj (hoObj F) ≅ (cornerFunctor C 0 0).obj (hoObj F'))
      (e₁ : (cornerFunctor C 1 0).obj (hoObj F) ≅ (cornerFunctor C 1 0).obj (hoObj F'))
      (e₂ : (cornerFunctor C 1 1).obj (hoObj F) ≅ (cornerFunctor C 1 1).obj (hoObj F')),
      (cornerHom C 0 0 1 0).app (hoObj F) ≫ e₁.hom =
          e₀.hom ≫ (cornerHom C 0 0 1 0).app (hoObj F') ∧
        (cornerHom C 1 0 1 1).app (hoObj F) ≫ e₂.hom =
          e₁.hom ≫ (cornerHom C 1 0 1 1).app (hoObj F') := by
  have := isEquivalence_hoFunctor_firstArrow hC
  have : IsIso (Truncated.HomotopyCategory.homMk b.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk b).1 hb
  let i : (hoFunctor.map (firstArrow C)).toFunctor.obj (hoObj F) ≅
      (hoFunctor.map (firstArrow C)).toFunctor.obj (hoObj F') :=
    @asIso _ _ _ _ (Truncated.HomotopyCategory.homMk b.toTruncated) this
  let j := (hoFunctor.map (firstArrow C)).toFunctor.preimageIso i
  exact ⟨(cornerFunctor C 0 0).mapIso j, (cornerFunctor C 1 0).mapIso j,
    (cornerFunctor C 1 1).mapIso j, ((cornerHom C 0 0 1 0).naturality j.hom).symm,
    ((cornerHom C 1 0 1 1).naturality j.hom).symm⟩

end InfinityCat

end
