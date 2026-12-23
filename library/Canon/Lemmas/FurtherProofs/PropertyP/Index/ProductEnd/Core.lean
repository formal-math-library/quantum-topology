/-
Definitions and first lemmas: product ends.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductPart.Core
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductPart.CoreLemmas

/-!
# Product ends: definitions and first lemmas

## Main definitions

* `FurtherProofs.PropertyP.IsProductEnd`: product ends.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedAddCommGroup.toAddCommGroup NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The part of the manifold `M` where `τ` is positive is the product of a half line with the
manifold `N`, with the coordinates `j`: the frame of the product is that of `M` up to the rotations
`R`, which do not depend on the time, and the group acts on the slices. -/
structure IsProductEnd (G : Type*) [Group G] [MulAction G N] [MulAction G M]
    (f : Fin 3 → (y : N) → TangentSpace J y) (e : Fin 4 → (x : M) → TangentSpace I x) (τ : M → ℝ)
    (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M) : Prop where
  source_eq : j.source = Ioi 0 ×ˢ univ
  target_eq : j.target = {x | 0 < τ x}
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ j j.source
  contMDiffOn_symm : ContMDiffOn I (𝓘(ℝ, ℝ).prod J) ∞ j.symm j.target
  contMDiff_turn (i k : Fin 4) : ContMDiff J 𝓘(ℝ) ∞ fun y => R y i k
  turn_mem (y : N) : R y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ
  mfderiv_eq (p : ℝ × N) (i : Fin 4) : 0 < p.1 →
    mfderiv (𝓘(ℝ, ℝ).prod J) I j p (cylinderFrame f i p) = ∑ k, R p.2 i k • e k (j p)
  height (p : ℝ × N) : 0 < p.1 → τ (j p) = p.1
  smul (g : G) (t : ℝ) (y : N) : 0 < t → j (t, g • y) = g • j (t, y)

variable {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ}

namespace IsProductEnd

variable {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  (h : IsProductEnd G f e τ R j) {p : ℝ × N}
include h

/-- Ends are product parts. -/
theorem isProductPart : IsProductPart G f e (Ioi 0) τ R j where
  source_eq := h.source_eq
  target_eq := h.target_eq
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  contMDiff_turn := h.contMDiff_turn
  turn_mem := h.turn_mem
  mfderiv_eq := h.mfderiv_eq
  height := h.height
  smul := h.smul

theorem mem_source (hp : 0 < p.1) : p ∈ j.source :=
  h.isProductPart.mem_source hp

end IsProductEnd

end FurtherProofs.PropertyP
