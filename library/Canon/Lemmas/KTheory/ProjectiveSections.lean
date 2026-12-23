/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ProjectiveTwisting
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Sections of the twisting of a projective representation

The twisting of a projective unitary representation `s` of `G` on `H` has the trivial bundle
`X × K(H)` as its bundle of algebras.  Its sections vanishing at infinity are the functions
`(x, ψ) ↦ ψ (f₀ x)` on the frames, for the continuous functions `f₀` from `X` to the compact
operators that vanish at infinity; the function `f₀` is the restriction of the section to the
frames `(x, 1)`.  In these terms an element `g` of the group takes `f₀` to the function
`x ↦ s(g⁻¹)⁻¹ f₀(g⁻¹ x) s(g⁻¹)`.
-/

noncomputable section

namespace KTheory

variable {G X H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

namespace ProjectiveRep

variable [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (s : ProjectiveRep G H)
  (hs : Continuous fun q : G × Frame H => q.2.conj (s.1 q.1))

/-- A continuous function from `X` to the compact operators that vanishes at infinity gives a
section of the twisting of a projective representation. -/
theorem function_mem_sectionAlgebra {f₀ : X → H →L[ℂ] H} (hf₀ : Continuous f₀)
    (hc : ∀ x, IsCompactOperator (f₀ x))
    (hv : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x, x ∉ K → ‖f₀ x‖ < ε) :
    (fun p : s.Frames X => p.2.1 (f₀ p.1)) ∈ (s.twisting hs).sectionAlgebra := by
  refine ⟨Frame.continuous_apply_comp continuous_snd (hf₀.comp continuous_fst)
    (fun p => hc p.1),
    fun p => p.2.isCompactOperator (hc p.1), fun p u => rfl, fun ε hε => ?_⟩
  obtain ⟨K, hK, h⟩ := hv ε hε
  exact ⟨K, hK, fun p hp => by rw [Frame.norm_apply]; exact h p.1 hp⟩

/-- A section of the twisting of a projective representation is given by its restriction to
the identity frames. -/
theorem apply_eq_of_mem_sectionAlgebra {f : s.Frames X → H →L[ℂ] H}
    (hf : f ∈ (s.twisting hs).sectionAlgebra) (p : s.Frames X) :
    f p = p.2.1 (f (p.1, Frame.one)) := by
  obtain ⟨u, hu⟩ := Frame.exists_act_eq Frame.one p.2
  have h := hf.2.2.1 (p.1, Frame.one) u
  have hp : (s.twisting hs).act (p.1, Frame.one) u = p := Prod.ext rfl hu
  rw [hp] at h
  rw [h, ← hu]
  rfl

/-- The sections vanishing at infinity of the twisting of a projective representation are the
functions `(x, ψ) ↦ ψ (f₀ x)` for the continuous functions `f₀` from `X` to the compact
operators that vanish at infinity: the algebra `C₀(X, K(H))`. -/
theorem mem_sectionAlgebra_iff (f : s.Frames X → H →L[ℂ] H) :
    f ∈ (s.twisting hs).sectionAlgebra ↔ ∃ f₀ : X → H →L[ℂ] H, Continuous f₀ ∧
      (∀ x, IsCompactOperator (f₀ x)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x, x ∉ K → ‖f₀ x‖ < ε) ∧
      f = fun p => p.2.1 (f₀ p.1) := by
  constructor
  · intro hf
    refine ⟨fun x => f (x, Frame.one), ?_, fun x => hf.2.1 _, fun ε hε => ?_,
      funext fun p => apply_eq_of_mem_sectionAlgebra s hs hf p⟩
    · exact hf.1.comp (Continuous.prodMk continuous_id continuous_const)
    · obtain ⟨K, hK, h⟩ := hf.2.2.2 ε hε
      exact ⟨K, hK, fun x hx => h (x, Frame.one) hx⟩
  · rintro ⟨f₀, hf₀, hc, hv, rfl⟩
    exact function_mem_sectionAlgebra s hs hf₀ hc hv

/-- The action of the group on the sections of the twisting of a projective representation, on
the identity frames: `(g f) (x, 1) = s(g⁻¹)⁻¹ f (g⁻¹ x, 1) s(g⁻¹)`. -/
theorem translate_apply_one (g : G) (f : (s.twisting hs).sectionAlgebra) (x : X) :
    ((s.twisting hs).translate g f).1 (x, Frame.one) =
      star (s.1 g⁻¹ : H →L[ℂ] H) * f.1 (g⁻¹ • x, Frame.one) * (s.1 g⁻¹ : H →L[ℂ] H) :=
  f.2.2.2.1 (g⁻¹ • x, Frame.one) (s.1 g⁻¹)

/-- If the algebra of sections of the twisting of a projective representation over a compact
space that is not empty has a unit, then the Hilbert space has finite dimension. -/
theorem finiteDimensional_of_exists_unit [CompactSpace X] [Nonempty X]
    (h : ∃ e : (s.twisting hs (X := X)).sectionAlgebra, ∀ f, e * f = f) :
    FiniteDimensional ℂ H := by
  obtain ⟨e, he⟩ := h
  have hid : e.1 ((Classical.arbitrary X, Frame.one) : s.Frames X) = 1 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hT : IsCompactOperator ((innerSL ℂ v).smulRight v : H →L[ℂ] H) :=
      (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)).clm_comp
        ((1 : ℂ →L[ℂ] ℂ).smulRight v)
    have hmem := function_mem_sectionAlgebra s hs (X := X)
      (f₀ := fun _ => (innerSL ℂ v).smulRight v) continuous_const (fun _ => hT)
      (fun _ _ => ⟨Set.univ, isCompact_univ, fun x hx => absurd (Set.mem_univ x) hx⟩)
    have h2 : e.1 ((Classical.arbitrary X, Frame.one) : s.Frames X) *
        ((innerSL ℂ v).smulRight v : H →L[ℂ] H) = (innerSL ℂ v).smulRight v :=
      congrFun (congrArg Subtype.val (he ⟨_, hmem⟩))
        ((Classical.arbitrary X, Frame.one) : s.Frames X)
    have h3 := congrArg (fun T : H →L[ℂ] H => T v) h2
    simp only [mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      map_smul] at h3
    by_cases hv : v = 0
    · rw [hv, map_zero, map_zero]
    · have hvv : inner ℂ v v ≠ 0 := inner_self_ne_zero.2 hv
      exact smul_right_injective H hvv h3
  have hc := e.2.2.1 ((Classical.arbitrary X, Frame.one) : s.Frames X)
  rw [hid] at hc
  exact FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) hc

end ProjectiveRep

omit [Nontrivial H] in
/-- On the frames of the trivial twisting the group acts through the base alone. -/
theorem smul_trivialTwisting [MulAction G X] (g : G) (p : (trivialProjectiveRep G H).Frames X) :
    g • p = (g • p.1, p.2) := by
  refine Prod.ext rfl (Subtype.ext (funext fun T => ?_))
  change p.2.1 (star ((1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T *
    ((1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) = p.2.1 T
  rw [OneMemClass.coe_one, star_one, one_mul, mul_one]

end KTheory

end
