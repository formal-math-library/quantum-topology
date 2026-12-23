/-
The braided diagrams present the trefoils and the figure-eight knot.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Grid.ClosedBraid
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.KnotFloer.GenusOneTop.Diagrams
import Canon.Lemmas.Knot.Isotopy

/-!
# The knots of the braided diagrams

A knot diagram whose braid letters spell a word presents the closure of the braid of that word.
So the three diagrams of `Canon.Lemmas.KnotFloer.GenusOneTop.Diagrams` present the trefoils and
the figure-eight knot.

## Main results

* `Grid.Diagram.presents_of_isClosure`: the criterion;
* `Grid.Diagram.presents_rightTrefoilBraided`, `Grid.Diagram.presents_leftTrefoilBraided`,
  `Grid.Diagram.presents_figureEightBraided`: the three knots.
-/

open scoped Manifold

namespace Grid.Diagram

/-- A knot diagram presents the closure of the braid that its braid letters spell. -/
theorem presents_of_isClosure {n N : ℕ} (G : Diagram n) (i : Fin n)
    (hG : ∀ j k, G.comp j = G.comp k) {w : List (Fin (N - 1) × Bool)} (hs : G.braidStrands = N)
    (hw : G.braidLetters = w.map fun x => ((x.1 : ℕ), x.2))
    {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hk : Braid.IsClosure (Braid.BraidGroup.mk N (FreeGroup.mk w)) k) : G.Presents k.toSphere := by
  subst hs
  have hword : G.braidWord = w := by
    rw [braidWord, hw, List.filterMap_map]
    refine (List.filterMap_congr fun x _ => ?_).trans List.filterMap_some
    simp [x.1.isLt]
  have hbij : Function.Bijective (G.comp ∘ fun _ : Fin 1 => i) :=
    ⟨Function.injective_of_subsingleton _, fun c => by
      obtain ⟨j, rfl⟩ := G.comp_surjective c
      exact ⟨0, hG i j⟩⟩
  have hL : G.IsGridLink (G.gridLink (fun _ => i) hbij.1) fun _ => i :=
    ⟨hbij, isGridCurve_gridLink G _ hbij.1⟩
  obtain ⟨C, hC, hiso⟩ := G.exists_isClosedBraid_isotopic _ _ hL
  rw [hword] at hC
  have hCk : C.Equivalent k :=
    Braid.IsClosure.equivalent ⟨w, C, rfl, hC, Knot.Link.IsotopicB.refl C⟩ hk
  exact ⟨_, _, hL, (hiso.trans (Knot.Link.equivalent_iff_isotopic.1 hCk)).toSphere⟩

/-- `Grid.Diagram.rightTrefoilBraided` presents the right-handed trefoil. -/
theorem presents_rightTrefoilBraided :
    rightTrefoilBraided.Presents Knot.rightTrefoil.toSphere := by
  refine presents_of_isClosure (N := 2) (w := [(0, true), (0, true), (0, true)]) _ 0
    rightTrefoilBraided_comp rightTrefoilBraided_braidLetters.1
    rightTrefoilBraided_braidLetters.2 ?_
  have h : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
      FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
  rw [h, map_pow, Braid.BraidGroup.mk_of]
  exact Braid.ClosedBraid.isClosure_rightTrefoil

/-- `Grid.Diagram.leftTrefoilBraided` presents the left-handed trefoil. -/
theorem presents_leftTrefoilBraided :
    leftTrefoilBraided.Presents Knot.leftTrefoil.toSphere := by
  refine presents_of_isClosure (N := 2) (w := [(0, false), (0, false), (0, false)]) _ 0
    leftTrefoilBraided_comp leftTrefoilBraided_braidLetters.1
    leftTrefoilBraided_braidLetters.2 ?_
  have h : (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)] :
      FreeGroup (Fin (2 - 1))) = (FreeGroup.of 0)⁻¹ ^ 3 := rfl
  rw [h, map_pow, map_inv, Braid.BraidGroup.mk_of]
  exact Braid.ClosedBraid.isClosure_leftTrefoil

/-- `Grid.Diagram.figureEightBraided` presents the figure-eight knot. -/
theorem presents_figureEightBraided :
    figureEightBraided.Presents Knot.figureEight.toSphere := by
  refine presents_of_isClosure (N := 3) (w := [(0, true), (1, false), (0, true), (1, false)]) _ 0
    figureEightBraided_comp figureEightBraided_braidLetters.1
    figureEightBraided_braidLetters.2 ?_
  have h : (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, false), (0, true), (1, false)] :
      FreeGroup (Fin (3 - 1))) =
        FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ := rfl
  simp only [h, map_mul, map_inv, Braid.BraidGroup.mk_of]
  exact Braid.ClosedBraid.isClosure_figureEight

end Grid.Diagram
