import Canon.Lemmas.KnotResurgence.FigureEightQuads
import Canon.Lemmas.SpineCalculus.SimpleLoop.Examples
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A meridian and a longitude of the figure-eight knot

The short loop and the loop through all eight truncation triangles are peripheral simple closed
curves that generate the first homology of the cusp of the figure-eight knot.  A loop that crosses
itself can have the class of the short one and be no simple curve.

## Main results

* `generates_shortLoop_longLoop`: every cycle is a combination of the two curves up to boundaries.
* `generates_curlLoop_longLoop`, `not_isPeripheralCurve_curlLoop`: the crossing loop generates
  with the long one as well, and is no peripheral simple closed curve.
* `log_ω`: the principal logarithm of the regular shape.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra.FigureEightBasis

open Finset IdealExamples FigureEightCusp
open SpineCalculus.LoopExamples (longLoop)
open IndexExamples (periods mem_peripheralBoundaries_iff)
open FigureEightQuads (isPeripheralCurve_of_periods)

/-- The flux with decidable equality of the tetrahedra. -/
theorem flux_eq (L : figureEight.CuspLoop) :
    L.flux = fun t a b => ∑ i,
      ((if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 3 = b then (1 : ℤ) else 0) -
        if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 2 = b then 1 else 0) := by
  funext t a b
  simp only [CuspLoop.flux]
  congr!

/-- A loop of eight steps in the class of the short loop that crosses itself. -/
@[reducible] def curlLoop : figureEight.CuspLoop where
  n := 7
  step := ![(false, ofValues ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)),
    (true, ofValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)),
    (false, ofValues ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)),
    (true, ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)),
    (false, ofValues ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide)),
    (true, ofValues ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)),
    (false, ofValues ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)),
    (true, ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The periods of the three curves. -/
theorem periods_curves :
    periods shortLoop.flux = (1, 0) ∧ periods longLoop.flux = (0, 1) ∧
      periods curlLoop.flux = (1, 0) := by
  simp only [flux_eq]
  decide +kernel

/-- Their fluxes are cycles on the cusp. -/
theorem flux_mem_peripheralCycles :
    shortLoop.flux ∈ figureEight.peripheralCycles ∧
      longLoop.flux ∈ figureEight.peripheralCycles ∧
        curlLoop.flux ∈ figureEight.peripheralCycles := by
  simp only [flux_eq]
  exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- The long loop is a peripheral simple closed curve. -/
theorem isPeripheralCurve_longLoop : longLoop.IsPeripheralCurve :=
  isPeripheralCurve_of_periods (by decide +kernel) (by rw [periods_curves.2.1]; decide)

/-- The corner counts of the long loop. -/
theorem cornerCount_longLoop (t : Bool) (j : Fin 3) :
    longLoop.cornerCount t j = if t then ![-2, 0, -2] j else ![2, 2, 0] j := by
  revert t j
  simp only [CuspLoop.cornerCount]
  intro t j
  fin_cases t <;> fin_cases j <;> simp +decide

/-- Periods are additive. -/
theorem periods_combination (φ μ lam : Bool → Fin 4 → Fin 4 → ℤ) (m n : ℤ) :
    periods (φ - (m • μ + n • lam)) = periods φ - (m • periods μ + n • periods lam) := by
  simp only [periods, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.smul_mk,
    Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> ring

/-- Cycles with the periods `(1, 0)` and `(0, 1)` generate the homology of the cusp. -/
theorem generates_of_periods {μ lam : Bool → Fin 4 → Fin 4 → ℤ}
    (hμ : μ ∈ figureEight.peripheralCycles) (hl : lam ∈ figureEight.peripheralCycles)
    (pμ : periods μ = (1, 0)) (pl : periods lam = (0, 1)) :
    ∀ φ ∈ figureEight.peripheralCycles, ∃ m n : ℤ,
      φ - (m • μ + n • lam) ∈ figureEight.peripheralBoundaries := fun φ hφ => by
  refine ⟨(periods φ).1, (periods φ).2, (mem_peripheralBoundaries_iff _
    (sub_mem hφ (add_mem (zsmul_mem hμ _) (zsmul_mem hl _)))).2 ?_⟩
  rw [periods_combination, pμ, pl]
  simp

/-- The short and the long loop generate the homology of the cusp. -/
theorem generates_shortLoop_longLoop : ∀ φ ∈ figureEight.peripheralCycles, ∃ m n : ℤ,
    φ - (m • shortLoop.flux + n • longLoop.flux) ∈ figureEight.peripheralBoundaries :=
  generates_of_periods flux_mem_peripheralCycles.1 flux_mem_peripheralCycles.2.1 periods_curves.1
    periods_curves.2.1

/-- So do the crossing and the long loop. -/
theorem generates_curlLoop_longLoop : ∀ φ ∈ figureEight.peripheralCycles, ∃ m n : ℤ,
    φ - (m • curlLoop.flux + n • longLoop.flux) ∈ figureEight.peripheralBoundaries :=
  generates_of_periods flux_mem_peripheralCycles.2.2 flux_mem_peripheralCycles.2.1
    periods_curves.2.2 periods_curves.2.1

open CuspLoop in
/-- The crossing loop is that of no simple closed curve: two steps through one triangle would
have to exchange their places. -/
theorem not_isPeripheralCurve_curlLoop : ¬curlLoop.IsPeripheralCurve := fun ⟨⟨_, _, h⟩, _⟩ => by
  obtain ⟨C⟩ := h.nonempty_simpleCurve
  have e0 := C.entry_succ 0
  have e4 := C.entry_succ 4
  have e5 := C.entry_succ 5
  have e6 := C.entry_succ 6
  have e7 := C.entry_succ 7
  rw [show (0 + 1 : Fin (curlLoop.n + 1)) = 1 from rfl] at e0
  rw [show (4 + 1 : Fin (curlLoop.n + 1)) = 5 from rfl] at e4
  rw [show (5 + 1 : Fin (curlLoop.n + 1)) = 6 from rfl] at e5
  rw [show (6 + 1 : Fin (curlLoop.n + 1)) = 7 from rfl] at e6
  rw [show (7 + 1 : Fin (curlLoop.n + 1)) = 0 from rfl] at e7
  simp +decide at e0 e4 e5 e6 e7
  have h17 := C.entry_add_entry_lt (i := 1) (j := 7) rfl (by decide)
  have h57 := C.exit_add_exit_lt (i := 5) (j := 7) rfl (by decide)
  obtain ⟨hlt, hne⟩ := C.entry_lt_iff (i := 0) (j := 6) (by decide) rfl
  rcases lt_or_gt_of_ne hne with h' | h'
  · have := hlt.1 h'
    linarith
  · have : ¬((C.exit 0 : ℝ) < C.exit 6) := fun h'' => absurd (hlt.2 h'') (not_lt.2 h'.le)
    linarith

/-- The principal logarithm of the regular shape is `π i / 3`. -/
theorem log_ω : Complex.log ω = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
  have e : ω = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]; rfl
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]; rfl
  rw [e]
  apply Complex.log_exp <;> simp <;> linarith [Real.pi_pos]

end TuraevViro.GluedTetrahedra.FigureEightBasis

end
