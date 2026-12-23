/-
The vacuum expectation of a knot operator as a matrix coefficient of a bilinear form.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Level

/-!
# The vacuum expectation as a matrix coefficient

The invariant `⟨1| S W |1⟩` of a torus knot is a matrix coefficient for a bilinear form on the space
of the torus in which different Macdonald polynomials are orthogonal.  All these forms give the same
number, the coefficient of `1`.

## Main results

* `FurtherTheorems.RefinedTorusKnots.vacuumExpectation_eq_form`: the matrix coefficient.
-/

noncomputable section

open DAHA.TypeA

namespace FurtherTheorems.RefinedTorusKnots

variable {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
  {b : Module.Basis B ℂ (TorusSpace n r v)} {hL : IsRefinedLevel n k β r v}
  {hb : IsTorusBasis k r v B P b} {μ : YoungDiagram} {m l : ℤ}
  {W : Module.End ℂ (TorusSpace n r v)}

/-- **The vacuum expectation is the matrix coefficient `⟨1| S W |1⟩`**, divided by `⟨1| S |1⟩`, of
every bilinear form in which the Macdonald polynomials of the basis are orthogonal. -/
theorem vacuumExpectation_eq_form (hW : FurtherNotions.RefinedTorusKnots.IsKnotOperator hL hb μ m l W)
    (g : LinearMap.BilinForm ℂ (TorusSpace n r v)) (hg : ∀ κ ν : B, κ ≠ ν → g (b κ) (b ν) = 0)
    (h1 : g (Submodule.Quotient.mk 1) (Submodule.Quotient.mk 1) ≠ 0) :
    vacuumExpectation hW =
      g (Submodule.Quotient.mk 1) (refinedS hL hb (W (Submodule.Quotient.mk 1))) /
        g (Submodule.Quotient.mk 1) (refinedS hL hb (Submodule.Quotient.mk 1)) := by
  have hbot : b ⟨⊥, hb.bot_mem⟩ = Submodule.Quotient.mk 1 := by
    obtain ⟨f, hf, hbf⟩ := hb.class_eq ⟨⊥, hb.bot_mem⟩
    obtain rfl : f = 1 := Subtype.ext (hf.trans (hb.apply_bot hL))
    exact hbf
  have h : g (b ⟨⊥, hb.bot_mem⟩) =
      g (b ⟨⊥, hb.bot_mem⟩) (b ⟨⊥, hb.bot_mem⟩) • b.coord ⟨⊥, hb.bot_mem⟩ := b.ext fun ν => by
    by_cases hν : ν = ⟨⊥, hb.bot_mem⟩
    · simp [hν]
    · rw [hg _ _ (Ne.symm hν)]
      simp [hν]
  rw [hbot] at h
  rw [h]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ h1]
  rfl

end FurtherTheorems.RefinedTorusKnots

end
