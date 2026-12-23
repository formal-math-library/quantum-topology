/-
The operators of a connection in the Verlinde bundle are sums of products of covariant derivatives.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Twists
import Canon.Lemmas.FurtherNotions.OperatorForm.Order

/-!
# One-forms with values in the operators of order two

Over the irreducible locus of the moduli space the one-forms on Teichmüller space with values in the
differential operators of order at most two are those whose values are sums `∑ ∇_X ∇_Y + ∇_Z + f`
for complex vector fields `X`, `Y`, `Z` and complex functions `f`.

## Main results

* `QuantumRep.SUn.QuantumModuli.hasOrderAtMostTwo_iff_exists_fields`
* `QuantumRep.SUn.QuantumModuli.isOperatorForm_iff_exists_fields`
-/

open FurtherTheory.Faithful FlatConnection FurtherNotions.ExplicitFormula FurtherNotions.OperatorForm
open FurtherNotions.HitchinFormula
open scoped ContDiff Manifold MatrixGroups

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}

/-- **The operators of order at most two** on the smooth sections are the sums
`∑ ∇_X ∇_Y + ∇_Z + f`. -/
theorem hasOrderAtMostTwo_iff_exists_fields
    {D : (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}
    (hD : ∀ s ∈ Q.smoothSections k, D s ∈ Q.smoothSections k) :
    HasOrderAtMostTwo Q.projIrr Q.IsSmoothFunction (Q.smoothSections k) D ↔
      ∃ (R : ℕ) (X Y : Fin R → Q.ComplexField) (Z : Q.ComplexField)
        (f : irreducibleModuli g n d → ℂ), (Q.IsSmoothFunction (fun m => (f m).re) ∧
          Q.IsSmoothFunction fun m => (f m).im) ∧ ∀ s ∈ Q.smoothSections k, ∀ p,
            D s p = ∑ r, Q.covField k (X r) (Q.covField k (Y r) s) p + Q.covField k Z s p +
              f (Q.projIrr p) * s p := by
  obtain ⟨r, H, hH, h0, -⟩ := exists_functions_twistModuli Q
  obtain ⟨V, Y, W, hF⟩ := exists_isHamiltonianFrame Q hH h0
  let := Q.charted
  constructor
  · intro h
    obtain ⟨X, X', Z, f, hf, hs⟩ := exists_fields hF hD h
    exact ⟨r, X, X', Z, f, ⟨Complex.reCLM.contMDiff.comp hf, Complex.imCLM.contMDiff.comp hf⟩, hs⟩
  · rintro ⟨R, X, X', Z, f, -, hs⟩
    exact hasOrderAtMostTwo_of_fields hF hs

/-- **The one-forms with values in the operators of order at most two** are those with values in
the sums `∑ ∇_X ∇_Y + ∇_Z + f`. -/
theorem isOperatorForm_iff_exists_fields
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)} :
    Q.IsOperatorForm k u ↔ Q.IsOperatorFamily k u ∧ ∀ c, IsSmoothMarkingCurve c → ∀ t : ℝ,
      ∃ (R : ℕ) (X Y : Fin R → Q.ComplexField) (Z : Q.ComplexField)
        (f : irreducibleModuli g n d → ℂ), (Q.IsSmoothFunction (fun m => (f m).re) ∧
          Q.IsSmoothFunction fun m => (f m).im) ∧ ∀ s ∈ Q.smoothSections k, ∀ p,
            u (c t) (markingVelocity c t) s p =
              ∑ r, Q.covField k (X r) (Q.covField k (Y r) s) p + Q.covField k Z s p +
                f (Q.projIrr p) * s p :=
  ⟨fun h => ⟨⟨h.mem_smoothSections, h.congr_marking, h.linear_velocity, h.smooth_velocity⟩,
    fun c hc t => (hasOrderAtMostTwo_iff_exists_fields (h.mem_smoothSections c hc t)).1
      (h.order_le_two c hc t)⟩,
    fun ⟨h, h'⟩ => ⟨h.mem_smoothSections, h.congr_marking, h.linear_velocity, h.smooth_velocity,
      fun c hc t => (hasOrderAtMostTwo_iff_exists_fields (h.mem_smoothSections c hc t)).2
        (h' c hc t)⟩⟩

end QuantumRep.SUn.QuantumModuli
