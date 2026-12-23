import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Trivialisation
import Canon.Lemmas.StatementNotions.Supercohomology.GroupLaw

/-!
# Changes of supercohomology cocycles that keep the class

A cochain of degree one bounds a cocycle; cochains of the degrees one, two and three change a
cocycle within its class.
-/

namespace FurtherProofs.EmergentFermions

open StatementNotions StatementNotions.BitExpr Supercocycle Supersimplex

variable {ι : Type}

/-- The cocycle that a cochain `s` of degree one bounds: its Majorana layer is the coboundary of
`s`. -/
noncomputable def boundary (γ s : ι → ι → ZMod 2) : Supersimplex ι where
  parity := γ
  twistCocycle := _
  twist_coboundary := twist_closed _
  twistCocycle_eq := rfl
  majorana := twist s
  fermion a b c d := (twist γ a b c + twist s a b c) * s c d
  phase a b c d e := root (-trivialisationRoot s (twist γ) (twist s)
    (fun a b c d => (twist γ a b c + twist s a b c) * s c d) a b c d e)
  majorana_coboundary := twist_closed s
  fermion_coboundary a b c d e := by
    have h := twist_closed γ a b c d
    have h' := twist_closed s a b c d
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [fermionCoboundary, twist] at *
    linear_combination (s d e) * (h + h') - (γ b c + s b c + γ a c + s a c + γ a b + s a b) *
      s d e * h2
  phase_coboundary a b c d e f := by
    let β a b c d := (twist γ a b c + twist s a b c) * s c d
    have hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
        fermionCoboundary (twist γ) (twist s) a b c d e := by
      intro a b c d e
      have h := twist_closed γ a b c d
      have h' := twist_closed s a b c d
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp only [β, fermionCoboundary, twist] at *
      linear_combination (s d e) * (h + h') - (γ b c + s b c + γ a c + s a c + γ a b + s a b) *
        s d e * h2
    have h := trivialisationRoot_coboundary (n := twist s) (i := s) (twist_closed γ)
      (fun _ _ _ => rfl) hβ ![a, b, c, d, e, f, f]
    have h0 : closedFermion s (twist γ) (twist s) β = 0 := by
      funext a b c d
      exact CharTwo.add_self_eq_zero _
    let N := trivialisationRoot s (twist γ) (twist s) β
    let E := exponent (twist γ) β (fermionCoboundary (twist γ) (twist s))
    have h' : E a b c d e f + (N b c d e f - N a c d e f + N a b d e f - N a b c e f + N a b c d f -
        N a b c d e) = 0 := by
      refine h.trans ?_
      simp only [h0, cupOneSelf, Pi.zero_apply, mul_zero, add_zero]
      rfl
    rw [phaseCoboundary_eq_root]
    simp only [← root_sub, ← root_add]
    refine congrArg root ?_
    change -N b c d e f - -N a c d e f + -N a b d e f - -N a b c e f + -N a b c d f -
      -N a b c d e = E a b c d e f
    linear_combination -h'

/-- The cocycle with the phases multiplied by the coboundary of a cochain of degree three. -/
noncomputable def rephase (F : ι → ι → ι → ι → ℂˣ) (x : Supersimplex ι) : Supersimplex ι :=
  { x with
    phase := fun a b c d e => x.phase a b c d e *
      (F b c d e / F a c d e * F a b d e / F a b c e * F a b c d)
    phase_coboundary := fun a b c d e f => by
      refine (coboundary_mul x.phase (fun a b c d e =>
        F b c d e / F a c d e * F a b d e / F a b c e * F a b c d) a b c d e f).trans ?_
      rw [x.phase_coboundary]
      refine mul_eq_left.2 (Additive.ofMul.injective ?_)
      simp only [ofMul_mul, ofMul_div, ofMul_one]
      abel }

end FurtherProofs.EmergentFermions
