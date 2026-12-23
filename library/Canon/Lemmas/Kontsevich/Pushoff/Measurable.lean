/-
The chord diagram of a word of chords between a knot and a copy of it, as a function of the heights.
-/
import Canon.Lemmas.Kontsevich.Pushoff.Defs
import Canon.Lemmas.Kontsevich.Invariance.EdgeSmooth
import Canon.Lemmas.ChordDiagram.EndpointsOrder
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The diagram of a word of chords is a measurable function of the heights

The feet of a word of chords between a knot and a copy of it move along the two knots with the
heights of the chords. The chord diagram depends only on the order of the feet along the circle, so
every function of the diagram is a measurable function of the heights
(`Kontsevich.Pushoff.measurable_mixedDiagram`).
-/

open ChordDiagram Set

noncomputable section

namespace Kontsevich

open Invariance

/-- The parameter of the point of an edge is a measurable function of the height. -/
theorem Invariance.Picture.PresentsBy.measurable_edgeParam {K : Knot3} {M : Picture}
    {s : Fin (M.c + 1) → ℝ} (hP : M.PresentsBy K s) (e : Fin M.c) :
    Measurable (edgeParam K s e) := by
  classical
  have h : edgeParam K s e = (Ioo (M.lo e) (M.hi e)).piecewise (edgeParam K s e)
      fun _ => Classical.choice inferInstance := by
    funext t
    by_cases ht : t ∈ Ioo (M.lo e) (M.hi e)
    · rw [piecewise_eq_of_mem _ _ _ ht]
    · rw [piecewise_eq_of_notMem _ _ _ ht]
      refine Function.invFunOn_neg fun ⟨x, hx, hxt⟩ => ht ?_
      rw [← hxt]
      exact hP.alive_height hx
  rw [h]
  exact (hP.contDiffOn_edgeParam e).continuousOn.measurable_piecewise continuousOn_const
    measurableSet_Ioo

namespace Pushoff

variable {m : ℕ} {K K' : Knot3} {M : Picture} {ζ : Fin M.c → ℝ → ℂ} {s : Fin (M.c + 1) → ℝ}

/-- **Every function of the diagram of a word of chords is a measurable function of the
heights.** -/
theorem measurable_mixedDiagram (hP : M.PresentsBy K s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) (w : Fin m → Fin M.c × Fin M.c)
    {α : Type*} [MeasurableSpace α] (g : OnCircles 1 → α) :
    Measurable fun τ : Fin m → ℝ => g (mixedDiagram K K' s w τ) := by
  classical
  have hx : ∀ (j : Fin m) (b : Bool), Measurable fun τ : Fin m → ℝ =>
      bif b then edgeParam K' s (w j).2 (τ j) else edgeParam K s (w j).1 (τ j) := by
    intro j b
    cases b
    · exact (hP.measurable_edgeParam (w j).1).comp (measurable_pi_apply j)
    · exact (hP'.measurable_edgeParam (w j).2).comp (measurable_pi_apply j)
  have hp : Measurable fun (τ : Fin m → ℝ) (p : (Fin m × Bool) × Fin m × Bool) =>
      decide ((bif p.1.2 then edgeParam K' s (w p.1.1).2 (τ p.1.1)
        else edgeParam K s (w p.1.1).1 (τ p.1.1)) ≤
          bif p.2.2 then edgeParam K' s (w p.2.1).2 (τ p.2.1)
        else edgeParam K s (w p.2.1).1 (τ p.2.1)) := by
    refine measurable_pi_iff.2 fun p => measurable_to_bool ?_
    have h := measurableSet_le (hx p.1.1 p.1.2) (hx p.2.1 p.2.2)
    convert h using 1
    ext τ
    simp
  have hf : Function.FactorsThrough (fun τ => g (mixedDiagram K K' s w τ))
      fun (τ : Fin m → ℝ) (p : (Fin m × Bool) × Fin m × Bool) =>
      decide ((bif p.1.2 then edgeParam K' s (w p.1.1).2 (τ p.1.1)
        else edgeParam K s (w p.1.1).1 (τ p.1.1)) ≤
          bif p.2.2 then edgeParam K' s (w p.2.1).2 (τ p.2.1)
        else edgeParam K s (w p.2.1).1 (τ p.2.1)) := by
    intro τ τ' h
    refine congrArg g (ofEndpoints_congr (fun _ _ => rfl) fun j b j' b' _ => ?_)
    simpa using congrFun h ((j, b), (j', b'))
  rw [← hf.extend_comp fun _ => g (mixedDiagram K K' s w 0)]
  exact (Measurable.of_discrete).comp hp

end Pushoff

end Kontsevich

end
