/-
Cobordisms that raise or attain the correction terms of a given kind.
-/
import Canon.Lemmas.NegativeDefiniteFilling.OneTwo

/-!
# Inequalities of correction terms along cobordisms

The bound for negative definite fillings is wanted for the correction term with integer
coefficients and for the one over the field with two elements, and its proof uses of either only
that it exists on rational homology spheres, vanishes on the sphere and changes sign with the
orientation.  So the two inequalities of a cobordism are stated here for any family of numbers
attached to `Spin^c` structures.

## Main definitions

* `FloerTheory.NegativeDefinite.CorrectionTermFamily`: such a family, with the two instances
  `integralCorrectionTerms` and `modTwoCorrectionTerms`.
* `FloerTheory.NegativeDefinite.Raises δ W`, `FloerTheory.NegativeDefinite.Attains δ W`: the two
  inequalities of a cobordism `W`.

## Main results

* `FloerTheory.NegativeDefinite.Raises.trans`, `Raises.of_trans`, `Attains.trans`: composites.
* `FloerTheory.NegativeDefinite.Raises.of_upsideDown`: turning upside down.
-/

open scoped Manifold ContDiff
open AlgebraicTopology FloerAnalysis

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- A relation between the `Spin^c` structures of closed oriented three-manifolds and rationals,
as a kind of correction term gives. -/
abbrev CorrectionTermFamily : Type 1 :=
  ∀ M : BordismB.ClosedOrientedManifold 3, Manifold.VectorFieldClass (𝓡 3) M.carrier → ℚ → Prop

/-- The correction term with integer coefficients. -/
abbrev integralCorrectionTerms : CorrectionTermFamily :=
  fun M t d => IsCorrectionTerm M.orientation t d

/-- The correction term over the field with two elements. -/
abbrev modTwoCorrectionTerms : CorrectionTermFamily :=
  fun M t d => IsCorrectionTermModTwo M.orientation t d

variable {δ : CorrectionTermFamily} {A B C : BordismB.ClosedOrientedManifold 3}

/-- For every `Spin^c` structure of `W` the number of its restriction to the outgoing end is at
least that of its restriction to the incoming one plus `(c₁² + b₂) / 4`. -/
def Raises (δ : CorrectionTermFamily) (W : BordismB A B) : Prop :=
  ∀ (s : SpinCStructure W.orientation) (t : Manifold.VectorFieldClass (𝓡 3) A.carrier)
    (t' : Manifold.VectorFieldClass (𝓡 3) B.carrier),
    RestrictsTo A.orientation (fun x => W.inCollar (0, x)) s t →
    RestrictsTo B.orientation (fun x => W.outCollar (0, x)) s t' →
      ∀ d d' q, δ A t d → δ B t' d' → IsChernSquare W.orientation s q →
        4 * d + q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) ≤ 4 * d'

/-- Over every `Spin^c` structure of the incoming end some structure of `W` has the number of
the outgoing end at most that of the incoming one plus `(c₁² + b₂) / 4`. -/
def Attains (δ : CorrectionTermFamily) (W : BordismB A B) : Prop :=
  ∀ t : Manifold.VectorFieldClass (𝓡 3) A.carrier,
    ∃ (s : SpinCStructure W.orientation) (t' : Manifold.VectorFieldClass (𝓡 3) B.carrier) (q : ℚ),
      RestrictsTo A.orientation (fun x => W.inCollar (0, x)) s t ∧
      RestrictsTo B.orientation (fun x => W.outCollar (0, x)) s t' ∧
      IsChernSquare W.orientation s q ∧
      ∀ d d', δ A t d → δ B t' d' →
        4 * d' ≤ 4 * d + q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2)

/-- Over the field with two elements `Raises` is `FloerAnalysis.RaisesCorrectionTerm`. -/
theorem raises_modTwo_iff (W : BordismB A B) :
    Raises modTwoCorrectionTerms W ↔ RaisesCorrectionTerm W :=
  Iff.rfl

/-- Over the field with two elements `Attains` is `FloerAnalysis.AttainsCorrectionTerm`. -/
theorem attains_modTwo_iff (W : BordismB A B) :
    Attains modTwoCorrectionTerms W ↔ AttainsCorrectionTerm W :=
  Iff.rfl

/-- The inequality passes to composites. -/
theorem Raises.trans {W₁ : BordismB A B} {W₂ : BordismB B C} {W : BordismB A C}
    (h₁ : Raises δ W₁) (h₂ : Raises δ W₂) (hcut : HasSpinCuts W₁ W₂ W)
    (hB : ∀ t, ∃ d, δ B t d) : Raises δ W := by
  intro s t t'' hin hout d d'' q hd hd'' hq
  obtain ⟨s₁, s₂, t', q₁, q₂, ha, hb₁, hb₂, hc, hq₁, hq₂, rfl⟩ := hcut.2 s t t'' q hin hout hq
  obtain ⟨d', hd'⟩ := hB t'
  have e₁ := h₁ s₁ t t' ha hb₁ d d' q₁ hd hd' hq₁
  have e₂ := h₂ s₂ t' t'' hb₂ hc d' d'' q₂ hd' hd'' hq₂
  rw [hcut.1]
  push_cast
  linarith

/-- The inequality passes back to the first factor when the second attains it. -/
theorem Raises.of_trans {W₁ : BordismB A B} {W₂ : BordismB B C} {W : BordismB A C}
    (h : Raises δ W) (h₂ : Attains δ W₂) (hglue : HasSpinGluings W₁ W₂ W)
    (hC : ∀ t, ∃ d, δ C t d) : Raises δ W₁ := by
  intro s₁ t t' hin hout d d' q₁ hd hd' hq₁
  obtain ⟨s₂, t'', q₂, hb₂, hc, hq₂, hle⟩ := h₂ t'
  obtain ⟨d'', hd''⟩ := hC t''
  obtain ⟨s, hs, hs', hq⟩ := hglue.2 s₁ s₂ t t' t'' q₁ q₂ hin hout hb₂ hc hq₁ hq₂
  have e := h s t t'' hs hs' d d'' (q₁ + q₂) hd hd'' hq
  have e₂ := hle d' d'' hd' hd''
  rw [hglue.1] at e
  push_cast at e
  linarith

/-- Composites of cobordisms that attain attain. -/
theorem Attains.trans {W₁ : BordismB A B} {W₂ : BordismB B C} {W : BordismB A C}
    (h₁ : Attains δ W₁) (h₂ : Attains δ W₂) (hglue : HasSpinGluings W₁ W₂ W)
    (hB : ∀ t, ∃ d, δ B t d) : Attains δ W := by
  intro t
  obtain ⟨s₁, t', q₁, ha, hb₁, hq₁, hle₁⟩ := h₁ t
  obtain ⟨s₂, t'', q₂, hb₂, hc, hq₂, hle₂⟩ := h₂ t'
  obtain ⟨s, hs, hs', hq⟩ := hglue.2 s₁ s₂ t t' t'' q₁ q₂ ha hb₁ hb₂ hc hq₁ hq₂
  refine ⟨s, t'', q₁ + q₂, hs, hs', hq, fun d d'' hd hd'' => ?_⟩
  obtain ⟨d', hd'⟩ := hB t'
  have e₁ := hle₁ d d' hd hd'
  have e₂ := hle₂ d' d'' hd' hd''
  rw [hglue.1]
  push_cast
  linarith

/-- If the numbers change sign with the orientation, a cobordism raises them when it does so
upside down. -/
theorem Raises.of_upsideDown {W : BordismB A B}
    (hA : Manifold3.IsRationalHomologySphere (𝓡 3) A.carrier)
    (hB : Manifold3.IsRationalHomologySphere (𝓡 3) B.carrier)
    (hneg : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) (d : ℚ),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → δ M t d → δ M.reverse t (-d))
    (h : Raises δ W.upsideDown) : Raises δ W := by
  intro s t t' hin hout d d' q hd hd' hq
  have e := h s.conjugate t' t hout.conjugate hin.conjugate
    (-d') (-d) q (hneg B t' d' hB hd') (hneg A t d hA hd) hq.conjugate
  change 4 * -d' + q + (Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) : ℚ) ≤ 4 * -d at e
  linarith

end FloerTheory.NegativeDefinite

end
