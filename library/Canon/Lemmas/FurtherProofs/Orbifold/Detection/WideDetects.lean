/-
Countably many functions on the connections over an orbifold detect one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Wide
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Terms

/-!
# Countably many terms which detect one-forms

Cylinder functions over a trivialised part of a closed three-orbifold detect the coclosed one-forms
at the connections without parallel sections.  They are functions of smooth slice terms, and
countably many of these are enough.

## Main result

* `QuaternionBundle.Trivialization.IsWide.exists_countable_detects`
-/

open scoped Manifold Quaternion RealInnerProductSpace
open Set MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

namespace QuaternionBundle.Trivialization.IsWide

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T}
  {V : F.Trivialization e}

omit [CompactSpace X] in
/-- Slice terms detect one-forms which are orthogonal to the gauge orbit of a connection without
parallel sections. -/
private theorem exists_integral_inner_ne_zero {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : V.IsWide) (ha : F.IsConnection a)
    (h0 : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0)
    (hb : F.IsConnection b) (hd : F.covDivergence a b = 0) (hb0 : b ≠ 0) :
    ∃ P : SliceTerm F, P.IsSmoothTerm ∧ ∫ y, ⟪P.toFun a y, b y⟫ ∂T.volume ≠ 0 := by
  obtain ⟨D, hD⟩ := h.exists_deriv_eval_ne_zero ha h0 hb hd hb0
  obtain ⟨P, ⟨hP, -⟩, hPD⟩ := V.exists_sliceTerm D
  refine ⟨P, hP, fun h2 => hD ?_⟩
  have h3 := P.hasDerivAt_function 0 (ha.line hb)
  have h4 (s : ℝ) : P.function (a + s • b) = D.eval e (V.connection a + s • V.form b) := by
    rw [hPD _ ((ha.line hb).isConnection s), V.connection_add_smul]
  have h5 (x : X) : _root_.deriv (fun s : ℝ => (a + s • b) x) 0 = b x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (b x)).const_add (a x)).deriv.trans (one_smul ℝ _)
  simp only [h4, h5, zero_smul, add_zero, h2] at h3
  exact h3.deriv

/-- **Countably many smooth slice terms** detect the coclosed one-forms at the connections without
parallel sections. -/
theorem exists_countable_detects (h : V.IsWide) :
    ∃ 𝓣 : Set (SliceTerm F), 𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧
      SliceTerm.Detects 𝓣 := by
  obtain ⟨𝓣, hs, h𝓣, h1⟩ := SliceTerm.exists_countable (F := F) (𝓢 := {S | S.IsSmoothTerm})
    (C := {z | F.IsConnection z.1 ∧ F.IsConnection z.2 ∧
      (∀ ψ, F.IsTest ψ → F.covForm z.1 ψ = 0 → ψ = 0) ∧
      (∀ y, F.divergence z.2 y + ∑ i, ⁅z.1 y i, z.2 y i⁆ = 0) ∧ z.2 ≠ 0})
    fun ⟨a, b⟩ ⟨ha, hb, hirr, hco, h0⟩ => ⟨ha, hb, h.exists_integral_inner_ne_zero ha
      (fun f hf hr h1 => hirr f ⟨hf, .of_compactSpace _, hr⟩ h1) hb (funext hco) h0⟩
  refine ⟨𝓣, h𝓣, hs, fun a ha hirr b hb hco hT => by_contra fun h0 => ?_⟩
  obtain ⟨S, hS, hS0⟩ := h1 (a, b) ⟨ha, hb, hirr, hco, h0⟩
  exact hS0 (hT S hS)

end QuaternionBundle.Trivialization.IsWide

end FurtherProofs.Orbifold
