import Canon.HigherCat.Adjoints
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# The space of arrows is the homotopy fibre in every model

The space of arrows from `x` to `y` in a simplicial space `X` is the homotopy fibre of
`X_1 ⟶ X_0 × X_0` over `(x, y)`, formed with paths. When `X_0` and `X_1` are Kan complexes, as
for the Segal spaces of the source, every other model gives the same space: replace the map by a
Kan fibration and take the fibre over `(x, y)`.

All levels of a complete n-fold Segal space are Kan complexes, so this holds wherever completeness
and adjoints of a complete n-fold Segal space are read off from spaces of arrows.

## Main results

* `HigherCat.exists_isWeakEquivalence_mapSpace_fibre`
* `HigherCat.IsCompleteNFoldSegal.kanComplex_slice`
* `HigherCat.IsCompleteNFoldSegal.kanComplex_cells`

See more: Calaque–Scheimbauer, *A note on the (∞, n)-category of cobordisms*, p. 5.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

/-- **The space of arrows in every model.** Let `X_0` and `X_1` be Kan complexes and let the map
`X_1 ⟶ X_0 × X_0` of sources and targets factor as a weak homotopy equivalence `j` and a Kan
fibration `p`. Then the fibre of `p` over `(x, y)` is weakly homotopy equivalent to the space of
arrows from `x` to `y`, compatibly with `j` up to homotopy. -/
theorem exists_isWeakEquivalence_mapSpace_fibre {X : SimplicialObject SSet.{u}}
    [SSet.KanComplex (X _⦋0⦌)] [SSet.KanComplex (X _⦋1⦌)] {E F : SSet.{u}} {j : X _⦋1⦌ ⟶ E}
    {p : E ⟶ X _⦋0⦌ ⊗ X _⦋0⦌} [Fibration p] (hj : IsWeakEquivalence j)
    (h : j ≫ p = lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) {x y : (X _⦋0⦌) _⦋0⦌} {i : F ⟶ E}
    {q : F ⟶ Δ[0]} (hF : IsPullback i q p (lift (SSet.const x) (SSet.const y))) :
    ∃ e : mapSpace X x y ⟶ F, IsWeakEquivalence e ∧
      HomotopyClass.mk (e ≫ i) = HomotopyClass.mk (hoPullback.fst _ _ ≫ j) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have : SSet.KanComplex E := isFibrant_of_fibration p
  have : Fibration q := fibration_of_isPullback hF
  have : SSet.KanComplex F := isFibrant_of_fibration q
  have := kanComplex_hoPullback p (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ _)
  have ha := isWeakEquivalence_hoPullback_lift_of_fibration_fst hF
  have hb := isWeakEquivalence_hoPullback_map hj (isWeakEquivalence_of_isIso (𝟙 (Δ[0] : SSet.{u})))
    (f' := lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) (f := p)
    (g' := lift (SSet.const x) (SSet.const y)) (g := lift (SSet.const x) (SSet.const y))
    ((Category.comp_id _).trans h.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨r, hr, hr'⟩ := ha.exists_homotopyInverse
  refine ⟨_ ≫ r, hb.comp (isWeakEquivalence_of_homotopyInverse r _ hr' hr), ?_⟩
  have hi : i = hoPullback.lift hF.w ≫ hoPullback.fst _ _ := (hoPullback.lift_fst _).symm
  have e := HomotopyClass.mk_comp_congr_left hr' (hoPullback.fst _ _)
  rw [Category.assoc, ← hi, Category.id_comp] at e
  have e' := HomotopyClass.mk_comp_congr_right (hoPullback.map j (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans h.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)) e
  rw [hoPullback.map_fst] at e'
  exact (congrArg HomotopyClass.mk (Category.assoc _ _ _)).trans e'

namespace IsCompleteNFoldSegal

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} n}

/-- The levels of the simplicial spaces in which completeness of a complete n-fold Segal space is
read off from spaces of arrows are Kan complexes. -/
theorem kanComplex_slice (h : IsCompleteNFoldSegal X) (i : Fin n) (k : Fin n → SimplexCategory)
    (m : ℕ) : SSet.KanComplex ((X.slice i k) _⦋m⦌) :=
  h.2.1 _

/-- The levels of the simplicial spaces in which adjoints in a complete n-fold Segal space are read
off from spaces of arrows are Kan complexes. -/
theorem kanComplex_cells (h : IsCompleteNFoldSegal X) (j l m : ℕ) :
    SSet.KanComplex (((X.cells j) _⦋l⦌) _⦋m⦌) :=
  h.2.1 _

end IsCompleteNFoldSegal

end HigherCat
