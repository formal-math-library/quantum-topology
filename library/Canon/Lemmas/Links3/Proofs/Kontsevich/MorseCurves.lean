import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Curves
import Canon.Topology.Knot.Kontsevich.Tangle

/-!
# Curves of Morse links: two versions that agree

A proof in the library works with families of curves of period `1` that are the curves of a Morse
link (`Canon.Kontsevich.IsMorseCurves`).  The condition on the height is the official one
(`IsMorseCurveFamily`), at all parameters; and the curves of an official link, run once for every
unit of the parameter, are such a family exactly when the link is Morse.

## Main results

* `isMorseCurves_iff`: the condition on the height.
* `isMorseCurves_parametrizedLink_iff`: the curves of official Morse links.
-/

open Function Real
open scoped ContDiff

namespace Published3.Links.MorseCurves

/-- Curves are those of a Morse link in the sense of the proof if and only if they are the curves of
a link and their heights satisfy the official Morse condition at every parameter. -/
theorem isMorseCurves_iff {n : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Canon.Kontsevich.IsMorseCurves γ ↔
      Canon.Kontsevich.IsLinkCurves γ ∧ IsMorseCurveFamily (fun _ => Set.univ) γ :=
  ⟨fun h => ⟨h.toIsLinkCurves, fun i s _ => h.morse i s⟩,
    fun h => ⟨h.1, fun i s => h.2 i s (Set.mem_univ s)⟩⟩

/-- The curves of an official link, with the parameter scaled to period `1`, are the curves of a
link in the sense of the proof. -/
theorem isLinkCurves_parametrizedLink {n : ℕ} (L : ParametrizedLink n) :
    Canon.Kontsevich.IsLinkCurves fun i t => L.toFun (i, Circle.exp (2 * π * t)) where
  smooth i := (L.contDiff' i).comp (contDiff_const.mul contDiff_id)
  periodic i t := by
    show L.toFun (i, _) = L.toFun (i, _)
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  deriv_ne_zero i t := by
    rw [deriv_comp_mul_left (2 * π) (fun t => L.toFun (i, Circle.exp t))]
    exact smul_ne_zero two_pi_pos.ne' (L.deriv_ne_zero' i _)
  eq_imp i j s t h := by
    obtain ⟨rfl, he⟩ := Prod.mk.inj (L.injective' h)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he.symm
    exact ⟨rfl, k, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩

/-- The curves of an official link, with the parameter scaled to period `1`, are the curves of a
Morse link in the sense of the proof if and only if the link is Morse. -/
theorem isMorseCurves_parametrizedLink_iff {n : ℕ} (L : ParametrizedLink n) :
    (Canon.Kontsevich.IsMorseCurves fun i t => L.toFun (i, Circle.exp (2 * π * t))) ↔
      L.IsMorse := by
  have h (i : Fin n) : deriv (fun t => L.toFun (i, Circle.exp (2 * π * t)) 2) =
      fun t => 2 * π * deriv (fun t => L.toFun (i, Circle.exp t) 2) (2 * π * t) :=
    funext fun t => deriv_comp_mul_left (2 * π) (fun t => L.toFun (i, Circle.exp t) 2) t
  rw [isMorseCurves_iff, and_iff_right (isLinkCurves_parametrizedLink L)]
  refine forall_congr' fun i => ?_
  simp only [h, Set.mem_univ, true_implies]
  have h2 (t : ℝ) : deriv (fun t => 2 * π * deriv (fun t => L.toFun (i, Circle.exp t) 2)
      (2 * π * t)) t = 2 * π * (2 * π * deriv (deriv fun t => L.toFun (i, Circle.exp t) 2)
        (2 * π * t)) := by
    rw [deriv_const_mul_field, deriv_comp_mul_left (2 * π), smul_eq_mul]
  simp only [h2, mul_eq_zero, two_pi_pos.ne', false_or, ne_eq]
  exact ((mul_left_surjective₀ two_pi_pos.ne').forall (p := fun θ =>
    deriv (fun t => L.toFun (i, Circle.exp t) 2) θ = 0 →
      ¬deriv (deriv fun t => L.toFun (i, Circle.exp t) 2) θ = 0)).symm

end Published3.Links.MorseCurves
