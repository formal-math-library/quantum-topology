/-
Signs on disjoint unions of halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignPatterns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumSlicing
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tubes

/-!
# The number of signs on a disjoint union

The components of two halves and of their neck give a factor in the number of solutions on their
unions.  It is computed from the invariant functions with the values `1` and `-1`.  On a disjoint
union their number is the product of the numbers on the parts, and on a tube it is the number on its
slice.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsSum.card_signFunctions`
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.card_signFunctions_slice`
* `FurtherProofs.PropertyP.TwistedHalf.IsTube.card_signFunctions`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The signs on a disjoint union are families of signs on the parts. -/
theorem card_signFunctions_sigma {α X : Type*} [Fintype α] {M : α → Type*} [TopologicalSpace X]
    [MulAction (Fin 2 → ℤˣ) X] [∀ a, TopologicalSpace (M a)] [∀ a, MulAction (Fin 2 → ℤˣ) (M a)]
    {j : ∀ a, M a → X} (hj : ∀ a, Topology.IsOpenEmbedding (j a))
    (hb : Bijective fun p : Σ a, M a => j p.1 p.2)
    (hg : ∀ a (g : Fin 2 → ℤˣ) x, j a (g • x) = g • j a x) :
    Nat.card (signFunctions X) = ∏ a, Nat.card (signFunctions (M a)) := by
  rw [← Nat.card_pi]
  refine Nat.card_congr (Equiv.ofBijective (fun γ a => ⟨γ.1 ∘ j a, γ.2.1.comp (hj a).continuous,
    fun g x => ?_⟩) ⟨fun γ γ' h => Subtype.ext (funext fun z => ?_), fun γ => ?_⟩)
  · rw [comp_apply, hg]
    exact γ.2.2 g _
  · obtain ⟨⟨a, x⟩, rfl⟩ := hb.2 z
    exact congrFun (congrArg Subtype.val (congrFun h a)) x
  · let E := Equiv.ofBijective _ hb
    have h1 : ∀ a x, (γ (E.symm (j a x)).1).1 (E.symm (j a x)).2 = (γ a).1 x := fun a x =>
      congrArg (fun p : Σ a, M a => (γ p.1).1 p.2) (E.symm_apply_apply ⟨a, x⟩)
    refine ⟨⟨fun z => (γ (E.symm z).1).1 (E.symm z).2, continuous_iff_continuousAt.2 fun z => ?_,
      fun g z => ?_⟩, funext fun a => Subtype.ext (funext (h1 a))⟩
    · obtain ⟨⟨a, x⟩, rfl⟩ := hb.2 z
      refine (hj a).continuousAt_iff.1 ((γ a).2.1.continuousAt.congr (.of_forall fun y => ?_))
      exact (h1 a y).symm
    · obtain ⟨⟨a, x⟩, rfl⟩ := hb.2 z
      dsimp only
      rw [← hg, h1, h1]
      exact (γ a).2.2 g x

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

namespace TwistedHalf

section Sum

variable {α : Type} [Fintype α] {K : α → Type} [∀ a, TopologicalSpace (K a)]
  [∀ a, ChartedSpace H' (K a)] [∀ a, MulAction (Fin 2 → ℤˣ) (K a)]
  {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]} {L : TwistedHalf f A c}
  {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, K a → N}
  {j : ∀ a, (M a).toPiece → L.toPiece} (h : L.IsSum M φ j)
include h

/-- The signs on a disjoint union of halves. -/
theorem IsSum.card_signFunctions :
    Nat.card (signFunctions L.toPiece) = ∏ a, Nat.card (signFunctions (M a).toPiece) :=
  card_signFunctions_sigma (fun a => (h.isEmbedding a).isOpenEmbedding) h.bijective
    fun a g x => (h.isEmbedding a).map_smul g x

/-- The signs on the slices of a disjoint union of halves. -/
theorem IsSum.card_signFunctions_slice :
    Nat.card (signFunctions N) = ∏ a, Nat.card (signFunctions (K a)) :=
  have h1 := fun a => (h.isFrameEmbedding a).isLocalDiffeomorph
  card_signFunctions_sigma (fun a => .of_continuous_injective_isOpenMap (h1 a).contMDiff.continuous
    (h.isFrameEmbedding a).injective (h1 a).isOpenMap) h.bijective_slices
    fun a g x => (h.isFrameEmbedding a).map_smul g x

end Sum

variable {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [MulAction (Fin 2 → ℤˣ) M]
  {g : Fin 3 → (y : M) → TangentSpace J y} {B : M → Matrix (Fin 4) (Fin 4) ℝ} {b : M → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf f A c} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece}

/-- The signs on a tube. -/
theorem IsTube.card_signFunctions (h : R.IsTube g B b φ τ j) :
    Nat.card (signFunctions R.toPiece) = Nat.card (signFunctions M) := by
  have h0 := h.isProductPart
  have h1 : ∀ p, j.symm (j p) = p := fun p => j.left_inv (h0.mem_source (mem_univ _))
  have h2 : ∀ x, ∃ p, j p = x := fun x =>
    have ⟨y, hy⟩ := h0.exists_eq (mem_univ (τ x))
    ⟨_, hy⟩
  have h3 : Continuous j := continuousOn_univ.1 (j.continuousOn.mono fun p _ =>
    h0.mem_source (mem_univ _))
  have h4 : Continuous j.symm := continuousOn_univ.1 (j.symm.continuousOn.mono fun x _ =>
    h0.target_eq.superset (mem_univ (τ x)))
  refine Nat.card_congr ⟨fun γ => ⟨fun y => γ.1 (j (0, y)),
    γ.2.1.comp (h3.comp (Continuous.prodMk_right 0)), fun g y => ?_⟩, fun γ =>
    ⟨fun x => γ.1 (j.symm x).2, γ.2.1.comp (continuous_snd.comp h4), fun g x => ?_⟩,
    fun γ => Subtype.ext (funext fun x => ?_), fun γ => Subtype.ext (funext fun y => ?_)⟩
  · exact (congrArg γ.1 (h0.smul g 0 y (mem_univ _))).trans (γ.2.2 g _)
  · obtain ⟨⟨t, y⟩, rfl⟩ := h2 x
    dsimp only
    rw [← h0.smul g t y (mem_univ _), h1, h1]
    exact γ.2.2 g y
  · obtain ⟨⟨t, y⟩, rfl⟩ := h2 x
    dsimp only
    rw [h1]
    exact PreconnectedSpace.constant inferInstance
      (γ.2.1.comp (h3.comp (Continuous.prodMk_left y)))
  · dsimp only
    rw [h1]

end TwistedHalf

end FurtherProofs.PropertyP
