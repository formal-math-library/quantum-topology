import Canon.Knot.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Box

/-!
# Links of period `2π` and links of period one

A link `Knot.Link` of `ℝ³`, with components of period `2π`, is the same as a link `Canon.Link`,
with components of period one, after the change of parameter `t ↦ 2πt`. Under it isotopy of
parametrized links with numbered components and ambient isotopy with unnumbered components
correspond: `FurtherProofs.DInvariant.Knot.Link.isIsotopic_toPeriodOne` and
`FurtherProofs.DInvariant.Knot.Link.equivalent_of_isIsotopic_toPeriodOne`.
-/

noncomputable section

open scoped Manifold ContDiff

open Real Set Function

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

open FurtherProofs.DInvariant

namespace Link

open _root_.Knot.Link

variable {n : ℕ}

/-- The velocity of a curve after the change of parameter `t ↦ c t`. -/
theorem deriv_curve_comp_const_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : ℝ → F) (c t : ℝ) :
    deriv (fun s => γ (c * s)) t = c • deriv γ (c * t) :=
  deriv_comp_mul_left c γ t

/-- A link of period `2π` as a link of period one, by the change of parameter `t ↦ 2πt`. -/
def toPeriodOne (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Canon.Link where
  numComponents := n
  curve i t := L i (2 * π * t)
  smooth i := (L.contDiff i).comp (contDiff_const.mul contDiff_id)
  periodic i t := by
    simp only [mul_add, mul_one]
    exact L.periodic i _
  deriv_ne_zero i t := by
    rw [deriv_curve_comp_const_mul]
    exact smul_ne_zero (by positivity) (L.deriv_ne_zero i _)
  eq_imp i j s t h := by
    obtain ⟨hij, k, hk⟩ := L.injective h
    refine ⟨hij, -k, ?_⟩
    have hp : (2 * π) ≠ 0 := by positivity
    apply mul_left_cancel₀ hp
    push_cast
    linear_combination -hk

/-- The curves of a link of period one. -/
@[simp] theorem toPeriodOne_curve (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t
    : ℝ) :
    L.toPeriodOne.curve i t = L i (2 * π * t) := rfl

/-- The components are kept. -/
@[simp] theorem toPeriodOne_numComponents (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toPeriodOne.numComponents = n := rfl

/-- A link of period one with `n` components as a link of period `2π`, by the change of parameter
`t ↦ t / 2π`, its components numbered by an equivalence. -/
def ofPeriodOne (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  ofContDiff (fun i t => M.curve (e i) ((2 * π)⁻¹ * t))
    (fun i => (M.smooth (e i)).comp (contDiff_const.mul contDiff_id))
    (fun i t => by
      simp only [mul_add]
      rw [inv_mul_cancel₀ (by positivity : (2 * π) ≠ 0)]
      exact M.periodic (e i) _)
    (fun i t => by
      rw [deriv_curve_comp_const_mul]
      exact smul_ne_zero (by positivity) (M.deriv_ne_zero (e i) _))
    fun i j s t h => by
      obtain ⟨hij, k, hk⟩ := M.eq_imp _ _ _ _ h
      refine ⟨e.injective hij, -k, ?_⟩
      field_simp at hk
      push_cast
      linear_combination -hk

/-- The curves of a link read off one of period one. -/
@[simp] theorem ofPeriodOne_apply (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents) (i : Fin n)
    (t : ℝ) : ofPeriodOne M e i t = M.curve (e i) ((2 * π)⁻¹ * t) := rfl

end Link

end FurtherProofs.DInvariant.Knot
