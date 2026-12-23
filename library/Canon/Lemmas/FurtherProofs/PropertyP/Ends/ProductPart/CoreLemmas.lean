/-
Definitions and first lemmas: product parts.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductPart.Core
import Mathlib.Order.CompletePartialOrder

/-!
# Product parts: definitions and first lemmas

## Main results

* `FurtherProofs.PropertyP.IsProductPart`: products of an open set of times and a manifold.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The part of the manifold `M` where `τ` lies in `S` is the product of `S` with the manifold `N`,
with the coordinates `j`: the frame of the product is that of `M` up to the rotations `R`, which do
not depend on the time, and the group acts on the slices. -/
structure IsProductPart (G : Type*) [Group G] [MulAction G N] [MulAction G M]
    (f : Fin 3 → (y : N) → TangentSpace J y) (e : Fin 4 → (x : M) → TangentSpace I x) (S : Set ℝ)
    (τ : M → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M) :
    Prop where
  source_eq : j.source = S ×ˢ univ
  target_eq : j.target = {x | τ x ∈ S}
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ j j.source
  contMDiffOn_symm : ContMDiffOn I (𝓘(ℝ, ℝ).prod J) ∞ j.symm j.target
  contMDiff_turn (i k : Fin 4) : ContMDiff J 𝓘(ℝ) ∞ fun y => R y i k
  turn_mem (y : N) : R y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ
  mfderiv_eq (p : ℝ × N) (i : Fin 4) : p.1 ∈ S →
    mfderiv (𝓘(ℝ, ℝ).prod J) I j p (cylinderFrame f i p) = ∑ k, R p.2 i k • e k (j p)
  height (p : ℝ × N) : p.1 ∈ S → τ (j p) = p.1
  smul (g : G) (t : ℝ) (y : N) : t ∈ S → j (t, g • y) = g • j (t, y)

variable {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ}

namespace IsProductPart

variable {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {S : Set ℝ} {τ : M → ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} (h : IsProductPart G f e S τ R j) {p : ℝ × N}
include h

theorem mem_source (hp : p.1 ∈ S) : p ∈ j.source := by
  rw [h.source_eq]
  exact ⟨hp, mem_univ _⟩

/-- The times near those of the product part belong to it. -/
theorem eventually_mem (hp : p.1 ∈ S) : ∀ᶠ q in 𝓝 p, q.1 ∈ S := by
  filter_upwards [j.open_source.mem_nhds (h.mem_source hp)] with q hq
  rw [h.source_eq] at hq
  exact hq.1

theorem contMDiffAt (hp : p.1 ∈ S) : ContMDiffAt (𝓘(ℝ, ℝ).prod J) I ∞ j p :=
  h.contMDiffOn.contMDiffAt (j.open_source.mem_nhds (h.mem_source hp))

/-- The time of a point of the product part is its first coordinate. -/
theorem symm_fst {x : M} (hx : τ x ∈ S) : (j.symm x).1 = τ x := by
  have h1 : x ∈ j.target := h.target_eq.superset hx
  have h2 := j.map_target h1
  rw [h.source_eq] at h2
  rw [← h.height _ h2.1, j.right_inv h1]

/-- The coordinates carry the turned frame to that of the manifold. -/
theorem mfderiv_turnedFrame (hp : p.1 ∈ S) (k : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod J) I j p (turnedFrame f R k p) = e k (j p) := by
  rw [turnedFrame, map_sum]
  simp only [map_smul, h.mfderiv_eq p _ hp, Finset.smul_sum, smul_smul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_column_mul_column (h.turn_mem _), ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Derivatives of functions on the end. -/
theorem frameDeriv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hp : p.1 ∈ S)
    {w : M → V} (hw : MDifferentiableAt I 𝓘(ℝ, V) w (j p)) (k : Fin 4) :
    frameDeriv (turnedFrame f R) k (fun p => w (j p)) p = frameDeriv e k w (j p) := by
  unfold frameDeriv
  rw [show (fun p => w (j p)) = w ∘ j from rfl,
    mfderiv_comp p hw ((h.contMDiffAt hp).mdifferentiableAt (by simp))]
  exact congrArg (mfderiv I 𝓘(ℝ, V) w (j p)) (h.mfderiv_turnedFrame hp k)

end IsProductPart

end FurtherProofs.PropertyP
