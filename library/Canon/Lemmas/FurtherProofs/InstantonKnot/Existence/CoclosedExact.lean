/-
Coclosed covariant derivatives.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.HodgeSplit
import Canon.Lemmas.GaugeAnalysis.WebFloer.HessianSymmetric

/-!
# Coclosed covariant derivatives

The covariant derivative of a section of the adjoint bundle over a closed manifold vanishes if its
formal adjoint kills it.

## Main results

* `FurtherProofs.InstantonKnot.eq_zero_of_covAdjoint_covDeriv`
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {P : BifoldBundle A} {B b : FrameOneForm A}

/-- **A coclosed covariant derivative vanishes.** -/
theorem eq_zero_of_covAdjoint_covDeriv (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) (hb : P.IsOneForm b)
    (hbγ : ∀ i, ∀ x ∈ A.domain i, b i x = covDeriv B γ i x)
    (h0 : ∀ i, ∀ x ∈ A.domain i, covAdjoint g B b i x = 0) : b = 0 := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hu : ((0, b) : FramePair A) ∈ pairForms P := ⟨(pairForms P).zero_mem.1, hb⟩
  have hv : ((γ, 0) : FramePair A) ∈ pairForms P := ⟨hγ, (pairForms P).zero_mem.2⟩
  have h1 : (freePart g B (0, b)).1 = 0 := funext fun i => funext fun x => by
    by_cases hx : x ∈ A.domain i
    · exact (indicator_of_mem hx _).trans (congrArg Neg.neg (h0 i x hx) |>.trans neg_zero)
    · exact indicator_of_notMem hx _
  have h2 : (freePart g B (γ, 0)).2 = (-1 : ℝ) • b := funext fun i => funext fun x => by
    rw [freePart_section]
    by_cases hx : x ∈ A.domain i
    · refine (indicator_of_mem hx fun y μ => -covDeriv B γ i y μ).trans (funext fun μ => ?_)
      rw [← hbγ i x hx]
      exact (neg_one_smul ℝ (b i x μ)).symm
    · refine (indicator_of_notMem hx fun y μ => -covDeriv B γ i y μ).trans (funext fun μ => ?_)
      refine Eq.trans ?_ (neg_one_smul ℝ (b i x μ)).symm
      rw [hb.2.1 i x hx, Pi.zero_apply, neg_zero]
  have h := integral_pairProduct_freePart_symm (bifoldRiemannMetric g) g hA hB hu hv
  have e1 : pairProduct (bifoldRiemannMetric g) g P (freePart g B (0, b)) (γ, 0) = 0 := by
    funext p
    simp [pairProduct, pairDensity, Perturbation.innerDensity, h1, innerEnd]
  have e2 : ∀ p, pairProduct (bifoldRiemannMetric g) g P (0, b) (freePart g B (γ, 0)) p =
      -pairProduct (bifoldRiemannMetric g) g P (0, b) (0, b) p := fun p => by
    simp only [pairProduct, pairDensity, h2]
    rw [innerDensity_smul_right_of_eq (b' := b) (c := -1) g rfl]
    simp [innerEnd, neg_div]
  simp only [e1, e2, integral_neg, Pi.zero_apply, integral_zero] at h
  exact congrArg Prod.snd (eq_zero_of_integral_pairProduct_self g hu (neg_eq_zero.1 h.symm))

end FurtherProofs.InstantonKnot

end
