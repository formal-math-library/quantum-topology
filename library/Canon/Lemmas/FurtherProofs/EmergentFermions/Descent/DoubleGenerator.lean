import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.NaturalCocycle
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Universal

/-!
# Twice the class of the point over a supergroup

Let `b` be a function of bits on a group with a central involution that changes the bits.  Then
twice the generator of the natural supercohomology classes is trivial on the group, by cochains made
of `b` that the involution passes.
-/

namespace FurtherProofs.EmergentFermions

open StatementNotions Supercocycle Supersimplex

variable {G : Type} [Group G] (b : G → ZMod 2)

/-- The exponents of a cochain of degree three made of bits. -/
def doubleExponent (g h k : G) : ℤ :=
  (b g).val * (4 * bitHalf b h k - (bitTwist b h k).val) -
    2 * (bitHalf b g h * (b k).val + (b (g * h * k)).val * bitBockstein b g h k)

/-- The involution passes the cochain. -/
theorem isCentralTriple_doubleExponent {c : CentralInvolution G} {b : G → ZMod 2}
    (hb : ∀ e g, b (c.shift e g) = b g + e) (hb' : b 1 = 0) :
    IsCentralTriple c (fun g h k => (doubleExponent b g h k : ZMod 8)) fun g => -lift (b g) := by
  intro g h
  obtain ⟨h1, h2, h3, h4⟩ := bit_involution hb
  have h5 : b c.elt = 1 := by simpa [hb'] using h1 1
  simp only [doubleExponent, bitBockstein, bitHalf, bitTwist, mul_assoc, h1, h2, h3, h4, h5]
  generalize b (g * h) = x1
  generalize b g = x2
  generalize b h = x3
  revert x1 x2 x3
  decide +kernel

/-- The coboundary of the cochain is the phase of the stack. -/
theorem doubleExponent_coboundary (g₀ g₁ g₂ g₃ g₄ : G) :
    let γ (g h : G) : ZMod 2 := b (g * h⁻¹)
    let t := twist γ
    let F (p q r s : G) : ZMod 8 := doubleExponent b (p * q⁻¹) (q * r⁻¹) (r * s⁻¹)
    stackRoot t t t 0 0 g₀ g₁ g₂ g₃ g₄ =
      2 * (2 * lift (gaugeSign (fun p q r => γ p q * γ q r + t p q r * γ p r) t 0 0
          g₀ g₁ g₂ g₃ g₄)) +
        (F g₁ g₂ g₃ g₄ - F g₀ g₂ g₃ g₄ + F g₀ g₁ g₃ g₄ - F g₀ g₁ g₂ g₄ + F g₀ g₁ g₂ g₃) := by
  simp only [stackRoot, intCast_stackExponent, stackSign, cross, cupOne, coboundaryTwo, gaugeSign,
    fermionCoboundary, twist, doubleExponent, bitBockstein, bitHalf, bitTwist, mul_assoc,
    inv_mul_cancel_left, Pi.zero_apply]
  generalize b (g₀ * g₁⁻¹) = x1
  generalize b (g₀ * g₂⁻¹) = x2
  generalize b (g₀ * g₃⁻¹) = x3
  generalize b (g₀ * g₄⁻¹) = x4
  generalize b (g₁ * g₂⁻¹) = x5
  generalize b (g₁ * g₃⁻¹) = x6
  generalize b (g₁ * g₄⁻¹) = x7
  generalize b (g₂ * g₃⁻¹) = x8
  generalize b (g₂ * g₄⁻¹) = x9
  generalize b (g₃ * g₄⁻¹) = x0
  revert x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  decide +kernel

/-- **Twice the class of the point is trivial over a supergroup, by cochains that fermion parity
passes.** -/
theorem exists_double_generator {c : CentralInvolution G} {b : G → ZMod 2}
    (hb : ∀ e g, b (c.shift e g) = b g + e) (hb' : b 1 = 0) :
    ∃ (f : G → G → G → Additive ℂˣ) (κ : G → Additive ℂˣ), IsCentralTriple c f κ ∧
      let γ (g h : G) : ZMod 2 := b (g * h⁻¹)
      let Φ := NaturalCocycle.generator.add NaturalCocycle.generator
      Φ.val γ = rephase (fun g₀ g₁ g₂ g₃ => (f (g₀ * g₁⁻¹) (g₁ * g₂⁻¹) (g₂ * g₃⁻¹)).toMul)
        (gauge (fun g₀ g₁ g₂ => γ g₀ g₁ * γ g₁ g₂ + twist γ g₀ g₁ g₂ * γ g₀ g₂) 0
          (zeroWith γ)) := by
  refine ⟨fun g h k => .ofMul (root (doubleExponent b g h k)), fun g => .ofMul (root (-lift (b g))),
    fun g h => ?_, ?_⟩
  · simpa only [root_add, root_sub, ofMul_mul, ofMul_div] using
      congrArg (fun k => Additive.ofMul (root k)) (isCentralTriple_doubleExponent hb hb' g h)
  · intro γ Φ
    refine Supersimplex.ext rfl ?_ ?_ ?_
    · funext p q r
      exact CharTwo.add_self_eq_zero _
    · funext p q r s
      change 0 + 0 + cupOne (twist γ) (twist γ) p q r s = 0 + coboundaryTwo _ p q r s
      simp only [cupOne, coboundaryTwo, twist]
      generalize γ p q = x1
      generalize γ p r = x2
      generalize γ p s = x3
      generalize γ q r = x4
      generalize γ q s = x5
      generalize γ r s = x6
      revert x1 x2 x3 x4 x5 x6
      decide +kernel
    · funext p q r s t
      have h := congrArg root (doubleExponent_coboundary b p q r s t)
      simp only [root_add, root_sub] at h
      change 1 * 1 * root _ = 1 * root (_ + (0 - 0 + 0 - 0 + 0)) * _
      simp only [one_mul, sub_zero, add_zero]
      exact h

end FurtherProofs.EmergentFermions
