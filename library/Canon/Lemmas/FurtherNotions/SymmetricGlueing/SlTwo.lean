/-
The modular functors of the vacua of `sl(2)` have symmetric glueing with a sign.
-/
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Criterion
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.FundamentalSign

/-!
# Symmetric glueing for `sl(2)`

The labels of `sl(2)` are their own duals, so every modular functor of its vacua has symmetric
glueing.  The sign which symmetric glueing allows for a label that is its own dual does occur: at
the label of weight one the two orders of the points give opposite components, whichever glueing
isomorphisms are chosen (`FurtherNotions.glueIso_eq_neg`).
-/

noncomputable section

open BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped Manifold

namespace FurtherNotions

/-- **The sign in symmetric glueing cannot be avoided.**  Every modular functor `W` of the vacua of
`sl(2)` has symmetric glueing, and for the label `μ` of weight one the components of a vector for the
glueings at `(p, q)` and at `(q, p)` have opposite signs. -/
theorem glueIso_eq_neg {K : ℕ} {W : BordismB.ModularFunctor (LevelLabel (le_refl 2) K)}
    (hW : IsVacuaModularFunctor W) {μ : LevelLabel (le_refl 2) K} (hμ : μ.weight.1 0 = 1) :
    HasSymmetricGlueing W ∧ ∀ {S S' : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      {c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))}
      (G : S.Glueing p q c S') (G' : S.Glueing q p c' S'), IsExchangedGlueing G G' →
      ∀ (l : S'.points → LevelLabel (le_refl 2) K)
        (ι : Labeled.mk S (G.label l μ) ⟶ Labeled.mk S (G'.label l (LabelSet.dual μ))),
        ι.toMorphism = Morphism.id S → ∀ x : W.obj (Labeled.mk S' l),
          W.map ι (W.glueIso G l x μ) = -W.glueIso G' l x (LabelSet.dual μ) := by
  obtain ⟨r, -, hr', hr⟩ := exists_hasExchangeScalars hW
  have hd (a : LevelLabel (le_refl 2) K) : LabelSet.dual a = a :=
    Subtype.ext (funext fun i => congrArg a.weight.1 (@Subsingleton.elim (Fin 1) _ i.rev i))
  refine ⟨hasSymmetricGlueing_iff.2 ⟨r, hr, fun a => ⟨hr' a, fun h => absurd (hd a) h⟩⟩,
    fun G G' hG l ι hι x => ?_⟩
  rw [hr G G' hG l μ ι hι x, exchangeScalar_eq_neg_one hW hr hμ, neg_one_smul]

end FurtherNotions

end
