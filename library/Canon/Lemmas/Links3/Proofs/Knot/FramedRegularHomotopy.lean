/-
The proofs' deformations of framed closed curves are the regular homotopies of framed curves.
-/
import Canon.Lemmas.Knot.AlexanderOne.FramedCurve
import Canon.Published3.Knot.FramedRegularHomotopy

/-!
# Deformations of framed closed curves

The proofs say by a cross product that a field along a curve is nowhere parallel to its velocity,
and ask that a deformation is constant near its ends.  Their notions agree with regular homotopy of
framed closed curves.

## Main results

* `Published3.Links.FramedRegularHomotopy.isFramedFamily_iff`
* `Published3.Links.FramedRegularHomotopy.isFramedHomotopic_iff`
-/

open Knot Knot.AlexanderOne

namespace Published3.Links.FramedRegularHomotopy

/-- The cross product of two vectors is not zero exactly when they are linearly independent. -/
theorem cross_ne_zero_iff (x y : EuclideanSpace ℝ (Fin 3)) :
    cross x y ≠ 0 ↔ LinearIndependent ℝ ![x, y] := by
  have h : ![WithLp.ofLp x, WithLp.ofLp y] =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ ![x, y] := funext fun i => by
    fin_cases i <;> rfl
  rw [cross_eq_crossProduct, (WithLp.toLp_eq_zero 2).ne,
    crossProduct_ne_zero_iff_linearIndependent, h]
  exact LinearMap.linearIndependent_iff _
    (LinearMap.ker_eq_bot.2 (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective)

/-- The proofs' families of framed closed curves are the regular homotopies. -/
theorem isFramedFamily_iff (Γ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsFramedFamily Γ W ↔ FramedCurve.IsRegularHomotopy Γ W :=
  ⟨fun h => ⟨h.contDiff_curve, h.contDiff_field, h.periodic_curve, h.periodic_field,
    fun s t => (cross_ne_zero_iff _ _).1 (h.cross_ne_zero s t)⟩,
  fun h => ⟨h.contDiff_curve, h.contDiff_field, h.periodic_curve, h.periodic_field,
    fun s t => (cross_ne_zero_iff _ _).2 (h.linearIndependent s t)⟩⟩

/-- Two framed closed curves are deformed into each other in the proofs exactly when they are
regularly homotopic as framed curves. -/
theorem isFramedHomotopic_iff (c w c' w' : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsFramedHomotopic c w c' w' ↔ FramedCurve.IsRegularlyHomotopic c w c' w' := by
  constructor
  · rintro ⟨Γ, W, h, h0, h1⟩
    exact ⟨Γ, W, (isFramedFamily_iff Γ W).1 h, h0 0 le_rfl, h1 1 le_rfl⟩
  · rintro ⟨Γ, W, h, h0, h1⟩
    have h' := (isFramedFamily_iff Γ W).2 h
    exact isFramedHomotopic_of_family h'.contDiff_curve h'.contDiff_field h'.periodic_curve
      h'.periodic_field (fun s _ t => h'.cross_ne_zero s t) h0 h1

end Published3.Links.FramedRegularHomotopy
