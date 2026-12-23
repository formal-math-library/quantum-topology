/-
The Alexander–Conway function of an unknot.
-/
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Homfly.Examples
import Canon.Published3.Knot.ConwayFunction

/-!
# The Alexander–Conway function of an unknot

A knot that is drawn as a circle without crossings has the Alexander–Conway function
`1 / (t - t⁻¹)`, where `t` is neither `1` nor `-1`.

## Main results

* `LinkPoly.conwayPotential_loops_one`
* `Published3.exists_isConwayFunction_unknot`
-/

namespace LinkPoly

open Diagram

/-- The Conway potential function of the circle without crossings is `1 / (t - t⁻¹)`. -/
theorem conwayPotential_loops_one {K : Type*} [Field K]
    (o : (HomflyExample.loops 1).Orientation) (x : (HomflyExample.loops 1).Component → Kˣ)
    (h : ∀ a, (x a : K) - ((x a)⁻¹ : Kˣ) ≠ 0) (a : (HomflyExample.loops 1).Component) :
    conwayPotential (HomflyExample.loops 1) o x * ((x a : K) - ((x a)⁻¹ : Kˣ)) = 1 := by
  have ha : ∀ b, b = a := fun b => by
    have := Fintype.card_le_one_iff_subsingleton.1
      (show Fintype.card (HomflyExample.loops 1).Component ≤ 1 by decide)
    exact Subsingleton.elim _ _
  have hsum : ∀ b, potentialSum (HomflyExample.loops 1) o
      (fun d => x ((HomflyExample.loops 1).componentOf d)) b = 1 := by
    rintro (d | k)
    · exact d.1.elim0
    · rw [potentialSum]
      exact if_pos ⟨rfl, rfl⟩
  have hu : ∃! v : K, ∀ b : (HomflyExample.loops 1).Dart ⊕ Fin (HomflyExample.loops 1).loops,
      potentialSum (HomflyExample.loops 1) o
        (fun d => x ((HomflyExample.loops 1).componentOf d)) b =
      v * ((x (Sum.elim (HomflyExample.loops 1).componentOf
          (HomflyExample.loops 1).loopComponent b) : K) -
        ((x (Sum.elim (HomflyExample.loops 1).componentOf
          (HomflyExample.loops 1).loopComponent b))⁻¹ : Kˣ)) :=
    ⟨((x a : K) - ((x a)⁻¹ : Kˣ))⁻¹, fun b => by rw [hsum, ha (Sum.elim _ _ b),
      inv_mul_cancel₀ (h a)], fun v hv => eq_inv_of_mul_eq_one_left (by
        rw [← hsum (Sum.inr ⟨0, Nat.one_pos⟩), hv, ha (Sum.elim _ _ _)])⟩
  unfold conwayPotential
  rw [dif_pos hu]
  have h1 := hu.choose_spec.1 (Sum.inr ⟨0, Nat.one_pos⟩)
  rw [hsum, ha (Sum.elim _ _ _)] at h1
  exact h1.symm

end LinkPoly

namespace Published3

open Complex Metric Diagram Diagram.PD LinkPoly
open scoped Manifold

/-- A knot drawn without crossings has an Alexander–Conway function whose product with `t - t⁻¹` is
`1`. -/
theorem exists_isConwayFunction_unknot
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : (HomflyExample.loops 1).Orientation}
    (h : (HomflyExample.loops 1).IsDiagramOfSphere o K) :
    ∃ F, IsConwayFunction K F ∧ ∀ w : Fin 1 → ℂ, exp (w 0) ≠ exp (-w 0) →
      F w * (exp (w 0) - exp (-w 0)) = 1 := by
  obtain ⟨L, hK, D, ⟨comp, par, hm⟩, hD⟩ := h
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  refine ⟨_, ⟨one_ne_zero, _, o, e, ⟨L, D, comp, par, hK, hD, hm, he⟩, fun _ => rfl⟩,
    fun w hw => ?_⟩
  have hx : ∀ a, ((Units.mk0 (exp (w (e a))) (exp_ne_zero _) : ℂˣ) : ℂ) -
      ((Units.mk0 (exp (w (e a))) (exp_ne_zero _))⁻¹ : ℂˣ) = exp (w 0) - exp (-w 0) := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← exp_neg, Subsingleton.elim (e a) 0]
  have h1 := conwayPotential_loops_one o (fun a => Units.mk0 (exp (w (e a))) (exp_ne_zero _))
    (fun a => (hx a).trans_ne (sub_ne_zero.2 hw)) (e.symm 0)
  rwa [hx] at h1

end Published3
