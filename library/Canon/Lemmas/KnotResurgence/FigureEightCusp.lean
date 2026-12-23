/-
The cusp of the figure-eight triangulation.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.TuraevViro.IdealExamples
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Loops, shapes and flattening on the cusp of the figure-eight triangulation

* `shortLoop`: a loop of two steps, with its corner counts; `linkingLoop`: the circles around
  the ends of the two edges.
* `holonomy_figureEight`: every loop has holonomy `1` at two regular shapes.
* `isCompleteShape_iff_figureEight`: the complete shapes are the two regular ones.
* `isCombinatorialFlattening_iff_figureEight`: all flattenings along the short loop.
-/

noncomputable section

open Finset UpperHalfSpace

namespace TuraevViro.GluedTetrahedra.FigureEightCusp

open IdealExamples

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The permutation with the given list of values. -/
@[reducible] def ofValues (v w : Fin 4 → Fin 4) (h : ∀ i, w (v i) = i) (h' : ∀ i, v (w i) = i) :
    Equiv.Perm (Fin 4) :=
  ⟨v, w, h, h'⟩

/-- A sum over the corners is a sum over the steps. -/
theorem sum_cornerCount_mul (L : T.CuspLoop) (f : T.Tet → Fin 3 → ℤ) :
    ∑ t, ∑ j, L.cornerCount t j * f t j =
      ∑ i, -(Equiv.Perm.sign (L.step i).2 : ℤ) *
        f (L.step i).1 (leadingEdge (L.step i).2).parameterIndex := by
  classical
  simp only [CuspLoop.cornerCount, Finset.sum_mul]
  calc ∑ t, ∑ j, ∑ i, (if (L.step i).1 = t ∧ (leadingEdge (L.step i).2).parameterIndex = j
        then -(Equiv.Perm.sign (L.step i).2 : ℤ) else 0) * f t j
      = ∑ i, ∑ t, ∑ j, (if (L.step i).1 = t ∧ (leadingEdge (L.step i).2).parameterIndex = j
          then -(Equiv.Perm.sign (L.step i).2 : ℤ) else 0) * f t j := by
        rw [Finset.sum_comm (s := (univ : Finset (Fin (L.n + 1))))]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => by
        simp [ite_and, Finset.sum_ite_eq, ite_mul]

/-- A loop that crosses two truncation triangles, one of each tetrahedron. -/
@[reducible] def shortLoop : figureEight.CuspLoop where
  n := 1
  step := ![(false, 1), (true, ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The corner counts of the short loop. -/
theorem cornerCount_shortLoop (t : Bool) (j : Fin 3) :
    shortLoop.cornerCount t j = if t then ![0, 1, 0] j else ![-1, 0, 0] j := by
  revert t j
  simp only [CuspLoop.cornerCount]
  intro t j
  fin_cases t <;> fin_cases j <;>
    simp +decide

/-- The circle around the end at the vertex `0` of the edge `{0, 1}` (`true`) or `{0, 2}`
(`false`) of the first tetrahedron, counterclockwise as viewed from the cusp. -/
@[reducible] def linkingLoop (first : Bool) : figureEight.CuspLoop where
  n := 5
  step := if first then
      ![(false, ofValues ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide)),
        (true, ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide)),
        (false, ofValues ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)),
        (true, ofValues ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide)),
        (false, ofValues ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide)),
        (true, ofValues ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide))]
    else
      ![(false, ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)),
        (true, ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide)),
        (false, ofValues ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide)),
        (true, ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)),
        (false, ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide)),
        (true, ofValues ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by cases first <;> decide +kernel
  vertex_step_succ := by cases first <;> decide +kernel

/-- The incidence numbers of the two edges of the figure-eight triangulation. -/
theorem edgeCount_figureEight (t : Bool) (j : Fin 3) :
    figureEight.edgeCount (figureEight.edge false ⟨{0, 1}, rfl⟩) t j =
        (if t then ![1, 0, 2] j else ![2, 1, 0] j) ∧
      figureEight.edgeCount (figureEight.edge false ⟨{0, 2}, rfl⟩) t j =
        (if t then ![1, 2, 0] j else ![0, 1, 2] j) := by
  simp only [edgeCount, edge_figureEight_eq_iff]
  revert t j
  decide +kernel

/-- The direction, in sixths of a turn, of the side through which a step enters, in the picture
of the cusp by equilateral triangles. -/
@[reducible] def direction (e : Bool × Fin 4 × Fin 4) : ZMod 6 :=
  if e.1 then ![![0, 3, 5, 1], ![3, 0, 1, 5], ![1, 3, 0, 5], ![3, 1, 5, 0]] e.2.1 e.2.2
  else ![![0, 4, 0, 2], ![0, 0, 4, 2], ![0, 2, 0, 4], ![4, 2, 0, 0]] e.2.1 e.2.2

/-- Each step turns the direction by a sixth of a turn, counterclockwise for an odd ordering. -/
theorem direction_next (s : Bool × Equiv.Perm (Fin 4)) :
    direction ((figureEight.neighbourSide s.1 (s.2 3)).1,
        figureEight.gluingPerm s.1 (s.2 3) (s.2 0),
        (figureEight.neighbourSide s.1 (s.2 3)).2) =
      direction (s.1, s.2 0, s.2 2) + ((-(Equiv.Perm.sign s.2 : ℤ) : ℤ) : ZMod 6) := by
  revert s
  decide +kernel

/-- The corners of a loop have signs with sum a multiple of six: it makes no fraction of a
turn. -/
theorem six_dvd_sum_cornerCount (L : figureEight.CuspLoop) :
    (6 : ℤ) ∣ ∑ t, ∑ j, L.cornerCount t j := by
  have h : ∀ i, direction ((L.step (i + 1)).1, (L.step (i + 1)).2 0, (L.step (i + 1)).2 2) =
      direction ((L.step i).1, (L.step i).2 0, (L.step i).2 2) +
        ((-(Equiv.Perm.sign (L.step i).2 : ℤ) : ℤ) : ZMod 6) := fun i => by
    rw [← direction_next, L.vertex_step_succ i, ← L.tet_step_succ i]
  have e : ((∑ i, -(Equiv.Perm.sign (L.step i).2 : ℤ) : ℤ) : ZMod 6) = 0 := by
    have := Finset.sum_congr (rfl : (univ : Finset (Fin (L.n + 1))) = univ) fun i _ => h i
    rw [Finset.sum_add_distrib, Fintype.sum_equiv (Equiv.addRight (1 : Fin (L.n + 1)))
      (fun i => direction ((L.step (i + 1)).1, (L.step (i + 1)).2 0, (L.step (i + 1)).2 2))
      (fun i => direction ((L.step i).1, (L.step i).2 0, (L.step i).2 2)) fun _ => rfl] at this
    push_cast at this ⊢
    exact left_eq_add.1 this
  have h' := sum_cornerCount_mul figureEight L fun _ _ => 1
  simp only [mul_one] at h'
  rw [h']
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 e

/-- The regular shape `exp (π i / 3)`. -/
def ω : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

/-- The regular shape solves `ω ^ 2 = ω - 1`. -/
theorem ω_sq : ω ^ 2 = ω - 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [pow_two]
  apply Complex.ext <;> simp [ω] <;> nlinarith

/-- The regular shape and its partner avoid zero and one and differ. -/
theorem ω_ne : ω ≠ 0 ∧ ω ≠ 1 ∧ ω ≠ 1 - ω ∧ 1 - ω ≠ 0 :=
  ⟨fun h => by simpa [ω] using congrArg Complex.re h,
    fun h => by simpa [ω] using congrArg Complex.re h,
    fun h => by
      have := congrArg Complex.im h
      simp [ω] at this
      linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)],
    fun h => by
      have := congrArg Complex.re h
      norm_num [ω] at this⟩

/-- All edge parameters of a regular tetrahedron equal its shape. -/
theorem edgeParameters_ω (j : Fin 3) :
    edgeParameters ω j = ω ∧ edgeParameters (1 - ω) j = 1 - ω := by
  obtain ⟨h0, h1, -, h3⟩ := ω_ne
  have h2 : (1 : ℂ) - (1 - ω) ≠ 0 := by simpa using h0
  fin_cases j <;> simp [edgeParameters] <;> constructor <;> field_simp <;>
    first | linear_combination ω_sq | linear_combination -ω_sq

/-- Every loop has holonomy `1` at two regular shapes. -/
theorem holonomy_figureEight (L : figureEight.CuspLoop) : L.holonomy (fun _ => ω) = 1 := by
  have h6 : ω ^ (6 : ℤ) = 1 := by
    rw [show (6 : ℤ) = (6 : ℕ) by norm_num, zpow_natCast]
    linear_combination (ω ^ 4 + ω ^ 3 - ω - 1) * ω_sq
  obtain ⟨c, hc⟩ := six_dvd_sum_cornerCount L
  simp only [CuspLoop.holonomy, (edgeParameters_ω _).1]
  rw [show (∏ t, ∏ j, ω ^ L.cornerCount t j) = ω ^ (∑ t, ∑ j, L.cornerCount t j) by
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, Fintype.sum_bool, Fintype.prod_bool,
      zpow_add₀ ω_ne.1], hc, zpow_mul, h6, one_zpow]

/-- The figure-eight triangulation is oriented ideal. -/
theorem isOrientedIdeal_figureEight : figureEight.IsOrientedIdeal :=
  ⟨fun _ _ => trivial, by
    show ∀ f : Fin 4, Equiv.Perm.sign (figureEightPerm f) = -1
    decide⟩

/-- Two regular tetrahedra solve the gluing and completeness equations of the figure-eight
knot. -/
theorem isCompleteShape_figureEight : figureEight.IsCompleteShape fun _ => ω := by
  refine ⟨isOrientedIdeal_figureEight, fun _ => ⟨ω_ne.1, ω_ne.2.1⟩, fun e => ?_,
    holonomy_figureEight⟩
  have h6 : ω ^ 6 = 1 := by linear_combination (ω ^ 4 + ω ^ 3 - ω - 1) * ω_sq
  rcases edge_cases e with rfl | rfl <;>
    simp [edgeParameters_ω, edgeCount_figureEight, Fin.prod_univ_three] <;>
    first
      | linear_combination h6
      | exact Or.inr (by linear_combination (ω + 1) * ω_sq)

/-- Conjugate shapes are complete together. -/
theorem isCompleteShape_conj (z : T.Tet → ℂ) (h : T.IsCompleteShape z) :
    T.IsCompleteShape fun t => starRingEnd ℂ (z t) := by
  have hp : ∀ (x : ℂ) (j : Fin 3),
      edgeParameters (starRingEnd ℂ x) j = starRingEnd ℂ (edgeParameters x j) := fun x j => by
    fin_cases j <;> simp [edgeParameters]
  refine ⟨h.1, fun t => ⟨by simpa using (h.2.1 t).1,
    fun e => (h.2.1 t).2 (by simpa using congrArg (starRingEnd ℂ) e)⟩, fun e => ?_, fun L => ?_⟩
  · simpa [hp] using congrArg (starRingEnd ℂ) (h.2.2.1 e)
  · simpa [hp, CuspLoop.holonomy, map_zpow₀] using congrArg (starRingEnd ℂ) (h.2.2.2 L)

/-- One edge equation and the holonomy of the short loop leave only the regular shapes. -/
theorem eq_ω_of_equations {z : Bool → ℂ} (h0 : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (he : ∏ t : Bool, ∏ j, edgeParameters (z t) j ^
      figureEight.edgeCount (figureEight.edge false ⟨{0, 1}, rfl⟩) t j = 1)
    (hL : shortLoop.holonomy z = 1) :
    z = (fun _ => ω) ∨ z = fun _ => starRingEnd ℂ ω := by
  obtain ⟨a, a'⟩ := h0 false
  obtain ⟨b, b'⟩ := h0 true
  set x := z false with hx
  set y := z true with hy
  have ha : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 a'.symm
  have hb : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 b'.symm
  simp [CuspLoop.holonomy, cornerCount_shortLoop, Fin.prod_univ_three, edgeParameters, ← hx,
    ← hy] at hL
  field_simp at hL
  simp [edgeCount_figureEight, Fin.prod_univ_three, edgeParameters, ← hx, ← hy] at he
  field_simp at he
  have hyx : y = 1 - 1 / x := by field_simp; linear_combination hL
  have sq : x ^ 2 = x - 1 := by
    rw [hyx] at he
    field_simp at he
    grind
  have yx : y = x := by rw [hyx]; field_simp; linear_combination -sq
  have hroot : x = ω ∨ x = starRingEnd ℂ ω := by
    have hc : starRingEnd ℂ ω = 1 - ω := by apply Complex.ext <;> norm_num [ω]
    have : (x - ω) * (x - (1 - ω)) = 0 := by linear_combination sq - ω_sq
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (by rw [hc]; exact sub_eq_zero.1 h)
  rcases hroot with h | h
  · exact Or.inl (funext fun t => by cases t; exacts [hx.symm.trans h, hy.symm.trans (yx.trans h)])
  · exact Or.inr (funext fun t => by cases t; exacts [hx.symm.trans h, hy.symm.trans (yx.trans h)])

/-- The complete shapes of the figure-eight knot are the regular one and its conjugate. -/
theorem isCompleteShape_iff_figureEight (z : Bool → ℂ) :
    figureEight.IsCompleteShape z ↔ z = (fun _ => ω) ∨ z = fun _ => starRingEnd ℂ ω := by
  refine ⟨fun h => eq_ω_of_equations h.2.1 (h.2.2.1 _) (h.2.2.2 _), ?_⟩
  rintro (rfl | rfl)
  · exact isCompleteShape_figureEight
  · exact isCompleteShape_conj _ _ isCompleteShape_figureEight

/-- The flattenings along the short loop are `(b, 1 - a - b, a)` and `(1 - a - b, b, a)`. -/
theorem isCombinatorialFlattening_iff_figureEight (f : Bool → Fin 3 → ℤ) :
    figureEight.IsCombinatorialFlattening shortLoop f ↔
      ∃ a b : ℤ, f = fun t => if t then ![1 - a - b, b, a] else ![b, 1 - a - b, a] := by
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    have p := h1 false
    have q := h1 true
    have r := h2 (figureEight.edge false ⟨{0, 1}, rfl⟩)
    simp [edgeCount_figureEight, cornerCount_shortLoop, Fin.sum_univ_three] at p q r h3
    refine ⟨f false 2, f false 0, funext fun t => funext fun j => ?_⟩
    cases t <;> fin_cases j <;> simp <;> omega
  · rintro ⟨a, b, rfl⟩
    refine ⟨isOrientedIdeal_figureEight, fun t => ?_, fun e => ?_, ?_⟩
    · cases t <;> simp [Fin.sum_univ_three]
    · rcases edge_cases e with rfl | rfl <;>
        simp [edgeCount_figureEight, Fin.sum_univ_three] <;> ring
    · simp [cornerCount_shortLoop, Fin.sum_univ_three]

end TuraevViro.GluedTetrahedra.FigureEightCusp

end
