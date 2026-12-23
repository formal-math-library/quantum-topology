/-
Field theories of dimension 0|1 whose forms have one degree.
-/
import Canon.Lemmas.FurtherTheorems.StolzTeichner.Classes
import Canon.Lemmas.FurtherTheorems.StolzTeichner.Operations

/-!
# Field theories whose forms have one degree

Every closed form of one degree is the form of a field theory, and a concordance between two such
theories can be taken among them.

## Main results

* `FurtherTheorems.StolzTeichner.exists_closedForm_eq_single`: theories with a given form.
* `FurtherTheorems.StolzTeichner.exists_homogeneous_concordance`: concordances of one degree.
* `FurtherTheorems.StolzTeichner.closedForm_eq_wedgeForms`: products of theories of one degree.
-/

open CategoryTheory Manifold Supermanifold
open Supermanifold.EuclideanFieldTheory
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u uE uH

namespace FurtherTheorems.StolzTeichner

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {n : ℤ}

/-- A closed form of degree `k` is the form of a theory of degree `k`. -/
theorem exists_closedForm_eq_single {k : ℕ} (hk : Even ((k : ℤ) - n))
    (α : LinearMap.ker (extDerivLinear I X k)) :
    ∃ Φ : EuclideanFieldTheory n I X, Φ.closedForm.1 = Pi.single k α.1.1 := by
  obtain ⟨Φ, hΦ⟩ := exists_closedPart_eq (n := n) (Function.update (fun _ => 0) k α)
    fun q hq => Function.update_of_ne (show q ≠ k from fun e => hq (e ▸ hk)) _ _
  refine ⟨Φ, funext fun q => (congrArg (fun β => β.1.1) (hΦ q)).trans ?_⟩
  by_cases hq : q = k
  · subst hq
    rw [Function.update_self, Pi.single_eq_same]
  · rw [Function.update_of_ne hq, Pi.single_eq_of_ne hq]
    rfl

/-- **A concordance between theories of one degree can be taken of that degree.** -/
theorem exists_homogeneous_concordance {Φ Ψ : EuclideanFieldTheory n I X} {k : ℕ}
    (hk : Even ((k : ℤ) - n)) (hΦ : ∀ q, q ≠ k → Φ.closedForm.1 q = 0)
    (hΨ : ∀ q, q ≠ k → Ψ.closedForm.1 q = 0) (h : IsConcordant Φ Ψ) :
    ∃ Θ : EuclideanFieldTheory n (I.prod 𝓘(ℝ)) (X × ℝ), (∀ q, q ≠ k → Θ.closedForm.1 q = 0) ∧
      Nonempty (Θ.pullback (slice I X 0) ≅ Φ) ∧ Nonempty (Θ.pullback (slice I X 1) ≅ Ψ) := by
  obtain ⟨Θ, h'⟩ := h
  have e := (exists_concordance_iff (fun _ h => h) (fun _ => closedPart_eq_zero_of_not_even Φ)
    fun _ => closedPart_eq_zero_of_not_even Ψ).1
      ⟨Θ, fun _ => closedPart_eq_zero_of_not_even Θ, h'⟩
  have hs : ∀ Ξ : EuclideanFieldTheory n I X, (∀ q, q ≠ k → Ξ.closedForm.1 q = 0) →
      ∀ q, q ≠ k → Ξ.closedPart q = 0 := fun Ξ hΞ q hq => Subtype.ext (Subtype.ext (hΞ q hq))
  obtain ⟨Θ', h0, h1⟩ := (exists_concordance_iff (P := fun q => q = k) (fun q hq => hq ▸ hk)
    (hs Φ hΦ) (hs Ψ hΨ)).2 (DFinsupp.ext fun ⟨q, hq⟩ => by
      subst hq
      have e' := congrArg (fun c => c ⟨q, hk⟩) e
      simp only [theoryClass_apply] at e' ⊢
      exact e')
  exact ⟨Θ', fun q hq => congrArg (fun β => β.1.1) (h0 q hq), h1⟩

/-- **The form of a product of theories whose forms have one degree each** is the wedge product of
the two forms. -/
theorem closedForm_eq_wedgeForms {m r : ℤ} {Φ : EuclideanFieldTheory m I X}
    {Ψ : EuclideanFieldTheory n I X} {Θ : EuclideanFieldTheory r I X}
    (h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P = Φ.onPath P * Ψ.onPath P)
    {j k : ℕ}
    (hΦ : ∀ q, q ≠ j → Φ.closedForm.1 q = 0) (hΨ : ∀ q, q ≠ k → Ψ.closedForm.1 q = 0) :
    Θ.closedForm.1 (j + k) = wedgeForms (Φ.closedForm.1 j) (Ψ.closedForm.1 k) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => (closedForm_eq_wedge h _ x v).trans ?_
  have h0 : ∀ i : Finset.antidiagonal (j + k), i.1 ≠ (j, k) →
      wedgeForms (Φ.closedForm.1 i.1.1) (Ψ.closedForm.1 i.1.2) x
        (v ∘ Fin.cast (Finset.mem_antidiagonal.1 i.2)) = 0 := fun i hi => by
    by_cases h1 : i.1.1 = j
    · rw [hΨ _ fun h2 => hi (Prod.ext h1 h2), wedgeForms_zero_right]
      rfl
    · rw [hΦ _ h1, wedgeForms_zero_left]
      rfl
  exact Fintype.sum_eq_single ⟨(j, k), Finset.mem_antidiagonal.2 rfl⟩ fun i hi =>
    h0 i fun h => hi (Subtype.ext h)

end FurtherTheorems.StolzTeichner
