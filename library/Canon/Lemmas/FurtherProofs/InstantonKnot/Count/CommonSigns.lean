/-
Coherent signs for two orders of the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ReindexedSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.UniqueLimits

/-!
# The same signs for two orders of the ends

A four-manifold may be a half of two other ones, and its ends are listed in two ways.  There are
coherent signs for both orders.  They may be the same signs.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.HasSigns`: the same signs.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsReindexed.hasSigns`: the signs for ends in
  another order.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Q : Perturbation F} {κ₁ κ₂ : Type} {N₁ : κ₁ → SliceDatum J}
  {N₂ : κ₂ → SliceDatum J} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {W₁ : F.Ends N₁ ε₁} {W₂ : F.Ends N₂ ε₂}
  {r₁ : κ₁ → ℕ} {r₂ : κ₂ → ℕ} {d₁ : ∀ k, (N₁ k).CriticalClass → ZMod 2}
  {d₂ : ∀ k, (N₂ k).CriticalClass → ZMod 2} {o₁ : ∀ k, (N₁ k).Signs} {o₂ : ∀ k, (N₂ k).Signs}

/-- The signs `σ₁` are the signs `σ₂` at all connections which have limits at both kinds of ends:
they agree on the invertible operators which arise from the linearised equations by further unknowns
and equations. -/
def SignSystem.HasSigns (σ₁ : W₁.SignSystem Q r₁ d₁ o₁) (σ₂ : W₂.SignSystem Q r₂ d₂ o₂) : Prop :=
  ∀ {P : Family F Unit} (hP₁ : P.IsOver W₁ Q) (hP₂ : P.IsOver W₂ Q) {x₁ x₂} {A : M → FormSpace}
    (hA₁ : A ∈ W₁.withLimits x₁) (hA₂ : A ∈ W₂.withLimits x₂) {p q : ℕ}
    {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)},
    S.IsInvertible → corner S = (P.problem fun _ _ => ()).fieldOperator ((), A) →
      (σ₁.signs hP₁ x₁).sign ⟨((), A), hA₁⟩ S = (σ₂.signs hP₂ x₂).sign ⟨((), A), hA₂⟩ S

/-- **Two orders of the same ends** have the same signs. -/
theorem IsReindexed.hasSigns {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
    {e₁ : κ₁ ≃ κ} {e₂ : κ₂ ≃ κ} (h₁ : W₁.IsReindexed W e₁) (h₂ : W₂.IsReindexed W e₂) {r : κ → ℕ}
    {d : ∀ k, (N k).CriticalClass → ZMod 2} {o : ∀ k, (N k).Signs} (σ : W.SignSystem Q r d o)
    (hr₁ : ∀ k, r₁ k = r (e₁ k)) (hr₂ : ∀ k, r₂ k = r (e₂ k)) (hd₁ : ∀ k, HEq (d₁ k) (d (e₁ k)))
    (hd₂ : ∀ k, HEq (d₂ k) (d (e₂ k))) (ho₁ : ∀ k, HEq (o₁ k) (o (e₁ k)))
    (ho₂ : ∀ k, HEq (o₂ k) (o (e₂ k))) :
    (h₁.signSystem hr₁ hd₁ ho₁ σ).HasSigns (h₂.signSystem hr₂ hd₂ ho₂ σ) := by
  intro P hP₁ hP₂ x₁ x₂ A hA₁ hA₂ p q S _ _
  have h1 {x x'} (hx : A ∈ W.withLimits x) (hx' : A ∈ W.withLimits x') :
      (σ.signs (h₁.isOver_iff.1 hP₁) x).sign ⟨((), A), hx⟩ S =
        (σ.signs (h₁.isOver_iff.1 hP₁) x').sign ⟨((), A), hx'⟩ S := by
    obtain rfl := eq_of_mem_withLimits hx hx'
    rfl
  exact h1 ((h₁.withLimits_eq (h₁.heq_limits x₁)).subset hA₁)
    ((h₂.withLimits_eq (h₂.heq_limits x₂)).subset hA₂)

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
