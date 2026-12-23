/-
Sums and multiples of perturbations which are slice terms on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTermSum

/-!
# Sums of slice terms on a product end

Sums and multiples of perturbations which are slice terms on a product end are the sums and
multiples of these terms there.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.add`,
  `FurtherProofs.PropertyP.Perturbation.IsEndTerm.smul`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.Perturbation.IsEndTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {hf : IsLocalFrameOn J E' ∞ f univ} {S S' : SliceTerm hf q} {P P' : Perturbation (I := I) e q}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : ℝ × N → M} {ρ : ℝ → ℝ}

/-- Sums. -/
theorem add (h : P.IsEndTerm S τ R j ρ) (h' : P'.IsEndTerm S' τ R j ρ) :
    (P + P').IsEndTerm (S + S') τ R j ρ where
  isLocalOver f g x hfg := congrArg₂ (· + ·) (h.isLocalOver f g x hfg) (h'.isLocalOver f g x hfg)
  toFun_eq {A t} i y hA ht := by
    simp only [Perturbation.add_toFun, SliceTerm.add_toFun, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (h.toFun_eq i y hA ht) (h'.toFun_eq i y hA ht)
  deriv_eq {A a t} i y hA ha ht := by
    simp only [Perturbation.add_deriv, SliceTerm.add_deriv, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (h.deriv_eq i y hA ha ht) (h'.deriv_eq i y hA ha ht)

omit [CompactSpace N] in
/-- Multiples. -/
theorem smul (h : P.IsEndTerm S τ R j ρ) (c : ℝ) : (c • P).IsEndTerm (c • S) τ R j ρ where
  isLocalOver f g x hfg := congrArg (_ * ·) (h.isLocalOver f g x hfg)
  toFun_eq {A t} i y hA ht := by
    simp only [Perturbation.smul_toFun, SliceTerm.smul_toFun, Pi.smul_apply, smul_comm _ c,
      ← Finset.smul_sum]
    exact congrArg (c • ·) (h.toFun_eq i y hA ht)
  deriv_eq {A a t} i y hA ha ht := by
    simp only [Perturbation.smul_deriv, SliceTerm.smul_deriv, Pi.smul_apply, smul_comm _ c,
      ← Finset.smul_sum]
    exact congrArg (c • ·) (h.deriv_eq i y hA ha ht)

end FurtherProofs.PropertyP.Perturbation.IsEndTerm
