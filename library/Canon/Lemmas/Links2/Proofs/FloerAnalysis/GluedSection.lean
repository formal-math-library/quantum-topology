/-
The glued section of two pieces on punctured strips and pregluing.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueDefect
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedValues
import Canon.Published2.Pregluing

/-!
# The glued section is the pregluing

The proofs glue the zeros of two equations on punctured strips to a section of the glued strip,
`FloerAnalysis.Punctured.gluedSection`.  A section is a class of jets; its values are those of the
official pregluing `Published2.Pregluing.preglue` of the values of the two zeros, the first in its
place and the second moved up by twice the length of the neck, with the cutoff functions that switch
in the middle of the neck.

## Main results

* `Published2.Links.GluedSection.coeFn_gluedSection`: the values of the glued section.
* `Published2.Links.GluedSection.eq_gluedSection_iff`: it is the only section with these values.
-/

open FloerAnalysis FloerAnalysis.Punctured MeasureTheory
open scoped ENNReal

namespace Published2.Links.GluedSection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {R : Submodule ℝ V} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)] {T : ℝ}

/-- **The values of the glued section** are the official pregluing of the values of the two zeros.
The first cutoff function is one up to the time `T - 2` and the second from the time `T + 2` on. -/
theorem coeFn_gluedSection (P : ∀ k, PuncturedPiece R (hC k) p (G k)) (hN : IsLongNeck C T) :
    (fun x => ((gluedSection P hN : Lp (V × V × V) p (puncturedMeasure (gluePunctures C T))) x).1)
      =ᵐ[puncturedMeasure (gluePunctures C T)]
        Pregluing.preglue (spliceCut T false) (spliceCut T true) 0 (2 * T)
          (fun x => (((P false).sol : Lp (V × V × V) p (puncturedMeasure (C false))) x).1)
          fun x => (((P true).sol : Lp (V × V × V) p (puncturedMeasure (C true))) x).1 := by
  have hs : (gluedSection P hN : Lp (V × V × V) p (puncturedMeasure (gluePunctures C T))) =
      shiftJets (hN.isShiftCut_splice true) (P true).sol +
        shiftJets (hN.isShiftCut_splice false) (P false).sol := by
    rw [gluedSection, Fintype.sum_bool, Submodule.coe_add, coe_shiftSections, coe_shiftSections]
  rw [hs]
  filter_upwards [Lp.coeFn_add (shiftJets (hN.isShiftCut_splice true)
      ((P true).sol : Lp (V × V × V) p (puncturedMeasure (C true))))
      (shiftJets (hN.isShiftCut_splice false)
        ((P false).sol : Lp (V × V × V) p (puncturedMeasure (C false)))),
    coeFn_shiftJets (hN.isShiftCut_splice true)
      ((P true).sol : Lp (V × V × V) p (puncturedMeasure (C true))),
    coeFn_shiftJets (hN.isShiftCut_splice false)
      ((P false).sol : Lp (V × V × V) p (puncturedMeasure (C false)))] with x h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃, add_comm]
  simp [shiftField, jetPull_apply, Pregluing.preglue, moveTime, glueShift]

variable {d : ℕ}

/-- The glued section is the only section whose values are the official pregluing. -/
theorem eq_gluedSection_iff (hp : 2 < p) (hp' : p ≠ ⊤)
    (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)) (hN : IsLongNeck C T)
    (ξ : PuncturedSections d (hN.isSpaced hC) p) : ξ = gluedSection P hN ↔
      rep ξ =ᵐ[puncturedMeasure (gluePunctures C T)]
        Pregluing.preglue (spliceCut T false) (spliceCut T true) 0 (2 * T)
          (rep (P false).sol) (rep (P true).sol) := by
  have h : rep (gluedSection P hN) =ᵐ[puncturedMeasure (gluePunctures C T)]
      Pregluing.preglue (spliceCut T false) (spliceCut T true) 0 (2 * T)
        (rep (P false).sol) (rep (P true).sol) := by
    filter_upwards [coeFn_gluedSection P hN, rep_ae_eq (gluedSection P hN),
      ae_moveTime (rep_ae_eq (P false).sol) (gluePunctures C T) 0,
      ae_moveTime (rep_ae_eq (P true).sol) (gluePunctures C T) (2 * T)] with x h₁ h₂ h₃ h₄
    rw [← h₂, h₁, Pregluing.preglue, Pregluing.preglue]
    exact congrArg₂ (· + ·) (congrArg _ h₃) (congrArg _ h₄)
  refine ⟨fun e => e ▸ h, fun hξ => sub_eq_zero.1 (eq_zero_of_rep_ae hp hp' ?_)⟩
  rw [map_sub]
  exact (hξ.sub h).trans (.of_eq (sub_self _))

end Published2.Links.GluedSection
