/-
Every diagram of a knot is plane isotopic to the diagram of a layout.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutScale
import Canon.Lemmas.Diagram.StraightenAll
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Lemmas.Diagram.PresentsComponents

/-!
# Existence of layouts

A plane diagram of a knot is carried by an isotopy of the plane to the diagram of a layout
(`Knot.SeifertAlgorithm.IsLayout`): the crossings are made straight, and the scale of the windows
is chosen so small that the window squares are pairwise disjoint and meet the curve only in the
straight branches through their crossings.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

open Diagram

/-- **Existence of layouts.**  A plane diagram of a knot with the oriented code `(P, o)` is plane
isotopic, with the numbering of its curves kept, to the diagram of a layout of `(P, o)`. -/
theorem exists_isLayout {P : PD} {o : P.Orientation} {D₀ : PlaneDiagram 1} (hP : P.Presents o D₀) :
    ∃ (D : PlaneDiagram 1) (par step : P.Dart → ℝ) (l : ℝ),
      D₀.NumberedIsotopic D ∧ IsLayout o D par step l := by
  obtain ⟨comp, par₀, hm₀⟩ := hP
  obtain ⟨D, hiso, ρ, hρ, hstraight⟩ := D₀.exists_numberedIsotopic_straight
  obtain ⟨par, hm'⟩ := hm₀.of_numberedIsotopic hiso
  obtain rfl : comp = fun _ => 0 := funext fun d => Subsingleton.elim _ _
  obtain ⟨ε, hε, hstep⟩ := hm'.exists_step
  choose! step hstep1 hstep2 hstep3 using hstep
  have hst : ∀ (d : P.Dart) (ϑ : ℝ), |ϑ| ≤ ρ →
      D 0 (par d + ϑ) = D 0 (par d) + ϑ • deriv (D 0) (par d) :=
    fun d ϑ hϑ => hstraight 0 (par d) (hm'.mem_crossings d) ϑ hϑ
  obtain ⟨l₀, hl₀, hscale⟩ := exists_scale hm' hρ hst
  set l : ℝ := min (min l₀ ρ) (min (ε / 2) (1 / 2)) with hl
  have hl_pos : 0 < l := lt_min (lt_min hl₀ hρ) (lt_min (half_pos hε) (by norm_num))
  have hl_l₀ : l ≤ l₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hl_ρ : l ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hl_ε : l ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hl_half : l ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨D, par, step, l, hiso, ?_⟩
  exact
    { isMarking := hm'
      l_pos := hl_pos
      l_lt_one := by linarith
      two_mul_le_step := fun d hd => by linarith [hstep1 d hd]
      par_edge := fun d hd => by
        obtain ⟨-, k, hk⟩ := hstep2 d hd
        exact ⟨k, by linarith⟩
      notMem_crossings := fun d hd => hstep3 d hd
      straight := fun d ϑ hϑ => hst d ϑ (hϑ.trans hl_ρ)
      exists_of_mem_square := (hscale l hl_pos hl_l₀).1
      win_disjoint := (hscale l hl_pos hl_l₀).2 }

end Knot.SeifertAlgorithm
