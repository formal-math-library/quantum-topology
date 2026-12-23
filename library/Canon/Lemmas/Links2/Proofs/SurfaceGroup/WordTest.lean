import Canon.Published2.WordProblem
import Canon.Surface.ConjugacyProblem.Proofs.Decider.Correct

/-!
# Solutions of the word problem of surface groups

`NormalSurfaces.Conjugacy.IsWordTest` says that a function decides, for every genus, which words are
trivial in the orientable surface group.  The official solutions of the word problem are such
functions for any class of groups, and they are computable.  For the class of the surface groups
there is no other difference.

* `solvesWordProblem_iff`
-/

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open NormalSurfaces.Conjugacy

namespace Published2.Links.SurfaceGroup

/-- **The solutions of the word problem agree**: a function `A` solves the word problem officially
for the class of the orientable surface groups of all genera, with their standard generators, if and
only if it is computable and a word test `NormalSurfaces.Conjugacy.IsWordTest`.  This holds for all
functions `A`. -/
theorem solvesWordProblem_iff (A : ℕ → List (ℕ × Bool) → Bool) :
    SolvesWordProblem (n := fun G => G * 2)
        (fun G i => (PresentedGroup.of (finProdFinEquiv.symm i) : SurfaceGroup G)) A ↔
      Computable₂ A ∧ IsWordTest A := by
  have h1 : ∀ (G : ℕ) (w : List ((Fin G × Fin 2) × Bool)),
      ((w.map fun p => (finProdFinEquiv p.1, p.2)).map fun p => ((p.1 : ℕ), p.2)) = genWord w :=
    fun G w => by
      rw [List.map_map, genWord]
      refine List.map_congr_left fun p _ => Prod.ext ?_ rfl
      simp [letterIndex, add_comm]
  have h2 : ∀ (G : ℕ) (w : List ((Fin G × Fin 2) × Bool)),
      FreeGroup.lift (fun i => (PresentedGroup.of (finProdFinEquiv.symm i) : SurfaceGroup G))
        (FreeGroup.mk (w.map fun p => (finProdFinEquiv p.1, p.2))) =
      PresentedGroup.mk {Canon.SurfaceWord.orientableWord G} (FreeGroup.mk w) := fun G w => by
    rw [← FreeGroup.map.mk, ← MonoidHom.comp_apply]
    exact DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun x => by
      simp [PresentedGroup.of, -finProdFinEquiv_symm_apply]) _
  constructor
  · intro h
    exact ⟨h.computable, fun G w => by rw [← h1, ← h2]; exact h.eq_true_iff G _⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun G w => ?_⟩
    have h3 : w = (w.map fun p => (finProdFinEquiv.symm p.1, p.2)).map
        fun p => (finProdFinEquiv p.1, p.2) := by
      simp [Function.comp_def, -finProdFinEquiv_symm_apply]
    rw [h3, h1, h2]
    exact h G _

end Published2.Links.SurfaceGroup
