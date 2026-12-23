/-
Wall's triple index of three lines.
-/
import Canon.LinearAlgebra.WallTripleIndex
import Canon.Lemmas.Goeritz.Signature
import Canon.Lemmas.LinearAlgebra.SymplecticPlane
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Wall's triple index of three lines

For three vectors with `x + y + z = 0` in a real vector space with a bilinear form `ω` that
vanishes on the lines they span, Wall's triple index of the three lines is the sign of
`ω(x, y)`.

* `LinearMap.BilinForm.wallForm_mk_of_add_eq_zero`: the value `ψ([a], [a']) = ω(a, b')` of the
  form of the triple index, for any `b'` and `c'` with `a' + b' + c' = 0`.
* `LinearMap.BilinForm.wallTripleIndex_lines`: the triple index of three lines.
-/

namespace LinearMap.BilinForm

open Module

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {ω : LinearMap.BilinForm ℝ W}
  {A B C : Submodule ℝ W}

/-- For `a`, `a'` in `A ∩ (B + C)` and any `b'` in `B` and `c'` in `C` with `a' + b' + c' = 0`,
the form of Wall's triple index has the value `ψ([a], [a']) = ω(a, b')`. -/
theorem wallForm_mk_of_add_eq_zero (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) (a a' : ↥(A ⊓ (B ⊔ C))) {b' c' : W} (hb' : b' ∈ B)
    (hc' : c' ∈ C) (h : (a' : W) + b' + c' = 0) :
    wallForm ω hA hB hC (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω (a : W) b' := by
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 a.2.2
  have hp : ((a : W), -b) ∈ wallSolutions A B C := by
    refine mem_wallSolutions.2 ⟨a.2.1, B.neg_mem hb, ?_⟩
    rw [← hbc]
    simpa using hc
  have hq : ((a' : W), b') ∈ wallSolutions A B C := by
    refine mem_wallSolutions.2 ⟨a'.2.1, hb', ?_⟩
    have e : (a' : W) + b' = -c' := eq_neg_of_add_eq_zero_left h
    rw [e]
    exact C.neg_mem hc'
  exact wallForm_wallClass hA hB hC ⟨_, hp⟩ ⟨_, hq⟩

/-- For vectors with `x + y + z = 0`, Wall's triple index of the lines they span is the sign of
`ω(x, y)`: it is `1`, `-1` or `0` as `ω(x, y)` is positive, negative or zero. -/
theorem wallTripleIndex_lines {x y z : W} (hz : x + y + z = 0)
    (hA : ∀ v ∈ ℝ ∙ x, ∀ w ∈ ℝ ∙ x, ω v w = 0) (hB : ∀ v ∈ ℝ ∙ y, ∀ w ∈ ℝ ∙ y, ω v w = 0)
    (hC : ∀ v ∈ ℝ ∙ z, ∀ w ∈ ℝ ∙ z, ω v w = 0) :
    wallTripleIndex ω hA hB hC = SignType.sign (ω x y) := by
  have hx : x ∈ (ℝ ∙ x) ⊓ ((ℝ ∙ y) ⊔ (ℝ ∙ z)) := by
    refine ⟨Submodule.mem_span_singleton_self x, ?_⟩
    have e : x = -y + -z := by
      calc x = (x + y + z) + (-y + -z) := by abel
        _ = -y + -z := by rw [hz, zero_add]
    rw [e]
    exact Submodule.add_mem_sup (Submodule.neg_mem _ (Submodule.mem_span_singleton_self y))
      (Submodule.neg_mem _ (Submodule.mem_span_singleton_self z))
  have hu : (wallForm ω hA hB hC).toQuadraticMap (Submodule.Quotient.mk ⟨x, hx⟩) = ω x y :=
    wallForm_mk_of_add_eq_zero hA hB hC ⟨x, hx⟩ ⟨x, hx⟩ (Submodule.mem_span_singleton_self y)
      (Submodule.mem_span_singleton_self z) hz
  have hline : finrank ℝ ↥(ℝ ∙ x) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({x} : Set W)
  have hdim : finrank ℝ (WallQuotient (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ z)) ≤ 1 :=
    (Submodule.finrank_quotient_le _).trans ((Submodule.finrank_mono inf_le_left).trans hline)
  rcases lt_trichotomy (ω x y) 0 with h | h | h
  · have hu' : 0 < (-(wallForm ω hA hB hC).toQuadraticMap) (Submodule.Quotient.mk ⟨x, hx⟩) := by
      change 0 < -((wallForm ω hA hB hC).toQuadraticMap (Submodule.Quotient.mk ⟨x, hx⟩))
      rw [hu]
      linarith
    have h₁ := QuadraticForm.sigPos_eq_one_of_finrank_le_one _ hdim hu'
    have h₂ := QuadraticForm.sigNeg_eq_zero_of_finrank_le_one _ hdim hu'
    rw [sigPos_neg] at h₁
    rw [sigNeg_neg] at h₂
    rw [wallTripleIndex, h₁, h₂, sign_neg h]
    simp
  · have h0 : ∀ u, (wallForm ω hA hB hC).toQuadraticMap u = 0 := by
      intro u
      obtain ⟨p, rfl⟩ := wallClass_surjective _ _ _ u
      obtain ⟨ha, hb, -⟩ := mem_wallSolutions.1 p.2
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hb
      rw [LinearMap.BilinMap.toQuadraticMap_apply, wallForm_wallClass, ← hs, ← ht]
      simp [h]
    rw [wallTripleIndex, Goeritz.sigPos_eq_zero_of_nonpos _ fun u => (h0 u).le,
      Goeritz.sigNeg_eq_zero_of_nonneg _ fun u => (h0 u).ge, h]
    simp
  · have hu' : 0 < (wallForm ω hA hB hC).toQuadraticMap (Submodule.Quotient.mk ⟨x, hx⟩) := by
      rw [hu]
      exact h
    rw [wallTripleIndex, QuadraticForm.sigPos_eq_one_of_finrank_le_one _ hdim hu',
      QuadraticForm.sigNeg_eq_zero_of_finrank_le_one _ hdim hu', sign_pos h]
    simp

end LinearMap.BilinForm
