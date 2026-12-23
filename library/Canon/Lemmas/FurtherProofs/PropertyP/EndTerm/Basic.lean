/-
Perturbations on a product end which are terms of the slices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductForm
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation

/-!
# Slice terms on product ends

On a product end a perturbation may depend on the connections on the slices only, where it is the
gradient of a function of these connections, multiplied by a function of the time.

## Main definitions

* `FurtherProofs.PropertyP.sliceForm R j A t`: a form on the slice at the time `t`.
* `FurtherProofs.PropertyP.Perturbation.IsEndTerm P S τ R j ρ`: on the end the perturbation `P` is
  the slice term `S` multiplied by `ρ`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}

/-- A form on the slice at the time `t` of a product end, in the frame of the slices. -/
def sliceForm (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M) (A : Fin 4 → M → ℍ[ℝ]) (t : ℝ)
    (i : Fin 3) (y : N) : ℍ[ℝ] :=
  productForm R j A i.succ (t, y)

/-- On the product end the perturbation `P` is the term `S` of the connections on the slices,
multiplied by the function `ρ` of the time. -/
structure Perturbation.IsEndTerm {hf : IsLocalFrameOn J E' ∞ f univ}
    (P : Perturbation (I := I) e q) (S : SliceTerm hf q) (τ : M → ℝ)
    (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M) (ρ : ℝ → ℝ) : Prop where
  isLocalOver : P.IsLocalOver fun x => max 0 (τ x)
  toFun_eq {A : Fin 4 → M → ℍ[ℝ]} {t : ℝ} (i : Fin 3) (y : N) : IsConnection I q A → 0 < t →
    ∑ k, selfDualTurn (R y) i k • P.toFun A k (j (t, y)) =
      ρ t • S.toFun (sliceForm R j A t) i y
  deriv_eq {A a : Fin 4 → M → ℍ[ℝ]} {t : ℝ} (i : Fin 3) (y : N) : IsConnection I q A →
    IsConnection I q a → 0 < t → ∑ k, selfDualTurn (R y) i k • P.deriv A a k (j (t, y)) =
      ρ t • S.deriv (sliceForm R j A t) (sliceForm R j a t) i y

end FurtherProofs.PropertyP
