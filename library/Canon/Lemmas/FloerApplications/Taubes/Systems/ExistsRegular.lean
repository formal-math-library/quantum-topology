/-
Regular linear equations on the cylinder exist.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.PeriodicTerms
import Canon.Lemmas.FloerApplications.Taubes.Systems.TestFunctions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FredholmBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineFredholm

/-!
# Regular equations on the cylinder

The linear equations on the cylinder with nondegenerate limits are uniquely solvable with further
unknowns and equations, which are given by smooth functions with compact support.

## Main results

* `FarFloer.Taubes.CylinderSystem.exists_isRegular`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes.CylinderSystem

attribute [local instance] circleBorel borelSpace_circle

/-- The products with a test function. -/
private def testForm : testFunctions →ₗ[ℝ] CylinderSobolev →L[ℝ] ℝ where
  toFun f := (innerSL ℝ (testVector f)).comp
    (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

/-- Operators with nondegenerate limits are Fredholm operators. -/
theorem isFredholm_of_mem {A B : Loop} {D : CylinderSobolev →L[ℝ] CylinderSquare}
    (hD : D ∈ loopOperators A B) : D.IsFredholm := by
  obtain ⟨b, h0, h1, e⟩ := hD
  have h2 (t : ℝ) : (circleEnd (-1)).sign * -t = (circleEnd 1).sign * t := by
    have h2 : (circleEnd (-1)).sign = (((-1 : ℤˣ) : ℤ) : ℝ) := rfl
    have h3 : (circleEnd 1).sign = (((1 : ℤˣ) : ℤ) : ℝ) := rfl
    simp [h2, h3]
  exact MetricBundle.isFredholm_of_mem_lineOperators (Ψ := circleEnd 1)
    (fun c => (circleMetric.isIdentification_translate c).trivial)
      (exists_loopTerm.choose_spec.2.2 B.1 B.2.1 B.2.2)
        (exists_loopTerm.choose_spec.2.2 A.1 A.2.1 A.2.2)
    ⟨b, (h1.comp tendsto_neg_atBot_atTop).congr fun t => congrArg b (h2 t),
      (h0.comp tendsto_neg_atTop_atBot).congr fun t => congrArg b (h2 t), e⟩

/-- Fredholm operators become invertible with test functions. -/
private theorem exists_testFunctions {D : CylinderSobolev →L[ℝ] CylinderSquare}
    (hD : D.IsFredholm) : ∃ (m n : ℕ) (ψ : Fin m → testFunctions) (w : Fin n → testFunctions),
      Even m ∧
        (borderedBy D (fun a => testVector (ψ a)) (fun b => testForm (w b)) 0).IsInvertible :=
  exists_even_isInvertible_borderedBy hD not_finiteDimensional_cylinderSquare denseRange_testVector
    fun _ hx => MetricBundle.injective_jetValue _
      ((denseRange_testVector.eq_zero_of_inner_right ℝ hx).trans (map_zero _).symm)

/-- **Regular equations** with given terms exist. -/
theorem exists_isRegular {a : ℝ × ℝ → ℂ →L[ℝ] ℂ} {L : ℤˣ → ℝ → ℂ →L[ℝ] ℂ}
    (ha : Continuous a) (has : ∀ s, ContDiff ℝ ∞ fun t => a (s, t))
    (hap : ∀ s t, a (s, t + 1) = a (s, t)) (hL : ∀ σ, Ends.IsSymmetricLoop (L σ) ∧
      IsNondegeneratePotential (L σ))
    (haL : ∃ R : ℝ, ∀ (σ : ℤˣ) (s t : ℝ), R ≤ σ * s → a (s, t) = L σ t) :
    ∃ b : ValueBorder (ℝ × ℝ), (∀ f ∈ range b.unknown ∪ range b.equation, ContDiff ℝ ∞ f ∧
      (∀ s t, f (s, t + 1) = f (s, t)) ∧ ∃ R : ℝ, ∀ s t, R ≤ |s| → f (s, t) = 0) ∧
        CylinderSystem.IsRegular ⟨a, L, b⟩ := by
  obtain ⟨R, hR⟩ := haL
  let A (σ : ℤˣ) : Loop := ⟨L σ, hL σ⟩
  have h1 : periodicMap a ∈ loopOperators (A 1) (A (-1)) :=
    periodicMap_mem_loopOperators ha has hap (R := R) (fun s t hs => hR 1 s t (by simpa))
      fun s t hs => hR (-1) s t (by simpa using le_neg_of_le_neg hs)
  obtain ⟨m, n, ψ, w, hm, h4⟩ := exists_testFunctions (isFredholm_of_mem h1)
  have h5 (f : ℝ × ℝ → ℂ) : f ∈ range (fun i => (ψ i : ℝ × ℝ → ℂ)) ∪
      range (fun i => (w i : ℝ × ℝ → ℂ)) → f ∈ testFunctions := by
    rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(ψ i).2, (w i).2]
  refine ⟨⟨m, n, fun i => ψ i, fun i => w i⟩, h5, ha, has, hap, fun σ => (hL σ).1,
    fun σ => (hL σ).2, ⟨R, hR⟩, fun f hf => ⟨(h5 f hf).1.continuous, (h5 f hf).2⟩, hm, ?_⟩
  have h6 : operator ⟨a, L, m, n, fun i => ψ i, fun i => w i⟩ =
      borderedBy (periodicMap a) (fun i => testVector (ψ i)) (fun i => testForm (w i)) 0 :=
    congrArg₂ (fun f g => borderedBy (periodicMap a) f g 0)
      (funext fun i => cylinderVector_eq (ψ i)) (funext fun i => congrArg (fun v =>
        (innerSL ℝ v).comp (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue)
          (cylinderVector_eq (w i)))
  exact h6 ▸ h4

end FarFloer.Taubes.CylinderSystem
