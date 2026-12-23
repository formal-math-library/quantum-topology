/-
The parity with which a closed curve crosses the fibres of a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.GenericLevel

/-!
# Crossings with all fibres of a map to the circle

A closed curve is transverse to some fibre of each map to the circle, and it crosses all fibres to
which it is transverse with the same parity: that of the degree of the map on the curve.

## Main results

* `Supplements.exists_isTransverseCurve_turn`: there is a transverse fibre.
* `Supplements.odd_ncard_turn_iff`: the parity is the same for all transverse fibres.
-/

noncomputable section

open Set Complex
open scoped Manifold ContDiff

namespace Supplements

open InstantonFloer.Admissible FurtherProofs.InstantonKnot FurtherProofs.PropertyP

/-- A turn of the circle does not change the degree. -/
theorem hasDegree_turn {X : Type*} {f : X → ℂ} {c : ℝ → X} {m : ℤ} (h : HasDegree f c m)
    (z : Circle) : HasDegree (fun x => z * f x) c m := by
  obtain ⟨φ, hφ, h1, h2⟩ := h
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  refine ⟨fun t => φ t + (2 * Real.pi)⁻¹ * a, by fun_prop, fun t => by simp only [h1]; ring,
    fun t => ?_⟩
  simp only [h2, Circle.coe_exp, ← Complex.exp_add]
  push_cast
  congr 1
  field_simp
  ring

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {w : Set N} {θ : N → ℂ}

/-- A turned map to the circle. -/
theorem isCircleMap_turn (h : IsCircleMap θ) (z : Circle) : IsCircleMap fun y => z * θ y :=
  IsCircleMap.mul ⟨contMDiff_const, fun _ => z.norm_coe⟩ h

/-- The circles of a curve that is transverse to some fibre. -/
theorem exists_isCircles {E : N → ℂ} (h : IsTransverseCurve (𝓡 3) E w) :
    ∃ (n : ℕ) (c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯), IsCircles w c :=
  let ⟨n, c, h1, h2, h3, h4⟩ := h
  ⟨n, c, h1, h2, h3, fun k t => (h4 k t).1⟩

/-- **Transverse fibres exist**: a closed curve is transverse to some fibre of each map to the
circle.  That `w` is a closed curve is said by its being transverse to a fibre of some map `E`. -/
theorem exists_isTransverseCurve_turn {E : N → ℂ} (hw : IsTransverseCurve (𝓡 3) E w)
    (hθ : IsCircleMap θ) : ∃ z : Circle, IsTransverseCurve (𝓡 3) (fun y => z * θ y) w := by
  obtain ⟨n, c, hc⟩ := exists_isCircles hw
  obtain ⟨α, -, h⟩ := hc.exists_isTransverseCurve hθ one_pos
  refine ⟨Circle.exp (-α), ?_⟩
  simpa only [Circle.coe_exp, ofReal_neg] using h

variable [T2Space N]

/-- **The parity of the crossings** of a closed curve is the same for all fibres of a map to the
circle to which the curve is transverse. -/
theorem odd_ncard_turn_iff (hθ : IsCircleMap θ) {z z' : Circle}
    (h : IsTransverseCurve (𝓡 3) (fun y => z * θ y) w)
    (h' : IsTransverseCurve (𝓡 3) (fun y => z' * θ y) w) :
    Odd (w ∩ {y | z * θ y = 1}).ncard ↔ Odd (w ∩ {y | z' * θ y = 1}).ncard := by
  obtain ⟨n, c, hc⟩ := exists_isCircles h
  choose m hm using fun k => exists_hasDegree_circle hθ (c k)
  exact (hc.odd_ncard_iff (isCircleMap_turn hθ z) h fun k => hasDegree_turn (hm k) z).trans
    (hc.odd_ncard_iff (isCircleMap_turn hθ z') h' fun k => hasDegree_turn (hm k) z').symm

end Supplements
