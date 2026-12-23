/-
Commuting and inverse fields of linear maps acting on twisted functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.TwistedFields

/-!
# Commuting and inverse fields on twisted functions

Fields of linear maps which commute at each point act on twisted functions of class `L²` and `L²_1`
by commuting operators, and fields which are inverse to each other by inverse operators.

## Main results

* `FurtherProofs.PropertyP.twistedField_comm`, `FurtherProofs.PropertyP.twistedJetMul_comm`.
* `FurtherProofs.PropertyP.isInvertible_twistedField`,
  `FurtherProofs.PropertyP.isInvertible_twistedJetMul`.
-/

open scoped Manifold ContDiff ENNReal Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {M G : Type*} [Group G] [MulAction G M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {S R : M → V →L[ℝ] V}

section Lp

variable [MeasurableSpace M] {μ : Measure M} (hS : MemLp S ∞ μ) (h : IsTwistedField S r V₀ r V₀)
  (hR : MemLp R ∞ μ) (h' : IsTwistedField R r V₀ r V₀)

/-- Commuting fields act on twisted functions by commuting operators. -/
theorem twistedField_comm (hSR : ∀ x v, S x (R x v) = R x (S x v)) :
    twistedField μ S hS h ∘L twistedField μ R hR h' =
      twistedField μ R hR h' ∘L twistedField μ S hS h := by
  refine ContinuousLinearMap.ext fun F => Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_twistedField hS h (twistedField μ R hR h' F), coeFn_twistedField hR h' F,
    coeFn_twistedField hR h' (twistedField μ S hS h F), coeFn_twistedField hS h F] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2, h4, hSR]

include hR h' in
/-- Inverse fields act on twisted functions by inverse operators. -/
theorem isInvertible_twistedField (hSR : ∀ x v, S x (R x v) = v) (hRS : ∀ x v, R x (S x v) = v) :
    (twistedField μ S hS h).IsInvertible := by
  refine .of_inverse (g := twistedField μ R hR h') ?_ ?_ <;>
    refine ContinuousLinearMap.ext fun F => Subtype.ext (Lp.ext ?_)
  · filter_upwards [coeFn_twistedField hS h (twistedField μ R hR h' F), coeFn_twistedField hR h' F]
      with x h1 h2
    exact h1.trans (by rw [h2, hSR]; rfl)
  · filter_upwards [coeFn_twistedField hR h' (twistedField μ S hS h F), coeFn_twistedField hS h F]
      with x h1 h2
    exact h1.trans (by rw [h2, hRS]; rfl)

end Lp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {q : G → ℍ[ℝ]}
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [Fintype ι] [BoundarylessManifold I M]
  [T2Space M] (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
  (hS : IsBoundedField e S) (h : IsTwistedField S r V₀ r V₀)
  (hR : IsBoundedField e R) (h' : IsTwistedField R r V₀ r V₀)

/-- Commuting fields act on twisted jets by commuting operators. -/
theorem twistedJetMul_comm (hSR : ∀ x v, S x (R x v) = R x (S x v)) :
    twistedJetMul he ht hS h ∘L twistedJetMul he ht hR h' =
      twistedJetMul he ht hR h' ∘L twistedJetMul he ht hS h := by
  refine ContinuousLinearMap.ext fun J => Subtype.ext ?_
  refine (jetMul_jetMul he hS hR J.1).trans (Eq.trans ?_ (jetMul_jetMul he hR hS J.1).symm)
  have h1 : (fun x => (S x).comp (R x)) = fun x => (R x).comp (S x) :=
    funext fun x => ContinuousLinearMap.ext (hSR x)
  congr 2

include hR h' in
/-- Inverse fields act on twisted jets by inverse operators. -/
theorem isInvertible_twistedJetMul (hSR : ∀ x v, S x (R x v) = v) (hRS : ∀ x v, R x (S x v) = v) :
    (twistedJetMul he ht hS h).IsInvertible := by
  have key : ∀ {S R : M → V →L[ℝ] V} (hS : IsBoundedField e S) (hR : IsBoundedField e R)
      (_ : ∀ x v, S x (R x v) = v) (J : ↥(frameSobolevJets V he)),
      jetMul he hS (jetMul he hR J) = J := fun {S R} hS hR hSR J => by
    rw [jetMul_jetMul]
    refine Subtype.ext (Lp.ext ?_)
    have h1 : (fun x => (S x).comp (R x)) = fun _ => .id ℝ V :=
      funext fun x => ContinuousLinearMap.ext (hSR x)
    filter_upwards [coeFn_jetMul he (hS.comp hR) J] with x hx
    rw [hx]
    refine Prod.ext (hSR x _) (funext fun i => ?_)
    simp only [h1, frameDeriv_fun_const, zero_apply, add_zero]
    exact hSR x _
  refine .of_inverse (g := twistedJetMul he ht hR h') ?_ ?_ <;>
    refine ContinuousLinearMap.ext fun J => Subtype.ext ?_
  · exact key hS hR hSR J.1
  · exact key hR hS hRS J.1

end FurtherProofs.PropertyP
