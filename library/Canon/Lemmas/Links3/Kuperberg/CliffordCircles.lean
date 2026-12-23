/-
Circles on the Clifford torus of the 3-sphere, with arbitrary base points.
-/
import Canon.Lemmas.Manifold3.CliffordTorusChart
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.HeegaardFinger

/-!
# Circles on the Clifford torus

The lower circle `u ↦ (u, a) / √2` and the upper circle `w ↦ (b, c w) / √2` on the Clifford torus of
the 3-sphere. The upper circle starts at `(b, c) / √2`, so that the base points need not be
crossings.

## Main results

* `Manifold3.IsHeegaardCrossing.comp_mul`: a crossing of circles with other base points.
* `Manifold3.isHeegaardDiagram_cliffordTorusMap`, `Manifold3.isHeegaardCrossing_cliffordTorusMap`:
  the two circles form a Heegaard diagram, and they cross with sign `1`.
* `Manifold3.cliffordTorusMap_eq_iff`: the parameters of the crossing.
-/

open scoped Manifold Real ContDiff
open Metric Set

namespace Manifold3

/-- **Circles with other base points** cross at the corresponding parameters, with the same sign. -/
theorem IsHeegaardCrossing.comp_mul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {H₁ H₂ : Set M}
    {a b : Circle → M} {s t : Circle} {ε : ℤˣ} (h : IsHeegaardCrossing o H₁ H₂ a b s t ε)
    (c d : Circle) :
    IsHeegaardCrossing o H₁ H₂ (fun u => a (c * u)) (fun u => b (d * u)) (c⁻¹ * s) (d⁻¹ * t) ε := by
  obtain ⟨hs, ha, hb, har, hbr, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨hs, ha.comp (Homeomorph.mulLeft c).isEmbedding, hb.comp (Homeomorph.mulLeft d).isEmbedding,
    (range_comp_subset_range (c * ·) a).trans har, (range_comp_subset_range (d * ·) b).trans hbr, ψ,
    h1, h2, h3, ?_, ?_, h6, h7, fun x => ?_, fun y => ?_⟩
  · simpa using h4
  · simpa using h5
  · simpa only [mul_assoc, mul_inv_cancel_left] using h8 x
  · simpa only [mul_assoc, mul_inv_cancel_left] using h9 y

/-- A lower and an upper circle on the Clifford torus form a Heegaard diagram of the 3-sphere. -/
theorem isHeegaardDiagram_cliffordTorusMap (a b c : Circle) :
    IsHeegaardDiagram 1 cliffordLowerSide cliffordUpperSide (fun _ u => cliffordTorusMap (u, a))
      (fun _ w => cliffordTorusMap (b, c * w)) := by
  have h := isHeegaardDiagram_iff.1 (isHeegaardDiagram_clifford_sphere a b
    (α := fun _ => cliffordLower a) (β := fun _ => cliffordUpper b) (fun _ => coe_cliffordLower a)
    (fun _ => coe_cliffordUpper b))
  exact isHeegaardDiagram_iff.2 ⟨h.1, h.2.1, h.2.2.comp_mul c⟩

/-- The parameters at which a lower and an upper circle on the Clifford torus meet. -/
theorem cliffordTorusMap_eq_iff {a b c u w : Circle} :
    cliffordTorusMap (u, a) = cliffordTorusMap (b, c * w) ↔ u = b ∧ w = c⁻¹ * a := by
  rw [cliffordTorusMap_injective.eq_iff, Prod.mk.injEq, eq_inv_mul_iff_mul_eq, eq_comm (a := a)]

/-- A lower and an upper circle on the Clifford torus through real points cross with sign `1`. -/
theorem isHeegaardCrossing_cliffordTorusMap {a b : Circle} (c : Circle) (ha : (a : ℂ).im = 0)
    (hb : (b : ℂ).im = 0) :
    IsHeegaardCrossing (Manifold.sphereOrientation 3) cliffordLowerSide cliffordUpperSide
      (fun u => cliffordTorusMap (u, a)) (fun w => cliffordTorusMap (b, c * w)) b (c⁻¹ * a) 1 := by
  have h := (isHeegaardCrossing_clifford_of_im_eq_zero a b ha hb (coe_cliffordLower a)
    (coe_cliffordUpper b)).comp_mul 1 c
  simp only [one_mul, inv_one] at h
  exact h

end Manifold3
