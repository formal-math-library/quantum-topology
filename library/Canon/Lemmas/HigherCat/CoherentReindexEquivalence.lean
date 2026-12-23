import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.WeakEquivalence
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance

/-!
# Reindexing coherent transformations along an isomorphism of shapes

Restriction of homotopy coherent natural transformations along an isomorphism of shapes is an
isomorphism.  So a levelwise weak equivalence of sources over it induces weak equivalences of the
spaces of coherent transformations into a diagram of Kan complexes.

## Main results

* `HigherCat.isIso_reindex_of_inverse`, `HigherCat.coherentHom.isWeakEquivalence_map_app`.
-/

open CategoryTheory Simplicial MonoidalCategory

universe u

namespace HigherCat

variable {D D' : Type} [SmallCategory D] [SmallCategory D']

/-- Restriction along a functor equal to the identity is an isomorphism. -/
theorem isIso_reindex_of_eq_id {Θ : D ⥤ D} (h : Θ = 𝟭 D) (F G : D ⥤ SSet.{u}) :
    IsIso (coherentNat.reindex Θ F G) := by
  subst h
  change IsIso (𝟙 (coherentNat F G))
  infer_instance

/-- Restriction along an isomorphism of shapes is an isomorphism. -/
theorem isIso_reindex_of_inverse (Φ : D' ⥤ D) (Ψ : D ⥤ D') (h : Ψ ⋙ Φ = 𝟭 D) (h' : Φ ⋙ Ψ = 𝟭 D')
    (F G : D ⥤ SSet.{u}) : IsIso (coherentNat.reindex Φ F G) := by
  set a := coherentNat.reindex Φ F G
  set b := coherentNat.reindex Ψ (Φ ⋙ F) (Φ ⋙ G)
  have hab : IsIso (a ≫ b) := isIso_reindex_of_eq_id h F G
  have hbc : IsIso (b ≫ coherentNat.reindex Φ (Ψ ⋙ Φ ⋙ F) (Ψ ⋙ Φ ⋙ G)) :=
    isIso_reindex_of_eq_id h' (Φ ⋙ F) (Φ ⋙ G)
  have hm : Mono b := mono_of_mono b (coherentNat.reindex Φ (Ψ ⋙ Φ ⋙ F) (Ψ ⋙ Φ ⋙ G))
  have he : Epi b := epi_of_epi a b
  have hb : IsIso b := isIso_of_mono_of_epi b
  exact IsIso.of_isIso_comp_right a b

/-- Along an isomorphism of shapes and a levelwise weak equivalence of sources, the spaces of
coherent transformations into a diagram of Kan complexes are weakly equivalent. -/
theorem coherentHom.isWeakEquivalence_map_app {n : ℕ} {P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ}
    {P' : D' ⥤ (Fin n → SimplexCategory)ᵒᵖ} {F G : D ⥤ SSet.{u}} {F' : D' ⥤ SSet.{u}} (Φ : D' ⥤ D)
    (Ψ : D ⥤ D') (h : Ψ ⋙ Φ = 𝟭 D) (h' : Φ ⋙ Ψ = 𝟭 D') (hP : Φ ⋙ P = P') (α : F' ⟶ Φ ⋙ F)
    (hα : ∀ d, IsWeakEquivalence (α.app d)) (hG : ∀ d, SSet.KanComplex (G.obj d))
    (κ : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((coherentHom.map Φ hP α (𝟙 (Φ ⋙ G))).app κ) := by
  have := isIso_reindex_of_inverse Φ Ψ h h'
    (F ⊗ (P ⋙ (NUpleSimplicialSpace.cell n).obj κ.unop)) G
  refine (isWeakEquivalence_of_isIso (coherentNat.reindex Φ _ G)).comp (.comp ?_ ?_)
  · refine HigherFusion.coherentNat.isWeakEquivalence_precomp _ (fun d => ?_) fun d => hG _
    exact FurtherTheory.FusionLoops.HigherCat.isWeakEquivalence_tensorHom (hα d)
      (isWeakEquivalence_of_isIso _)
  · rw [coherentNat.postcomp_id]
    exact isWeakEquivalence_id _

end HigherCat
