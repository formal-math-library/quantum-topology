/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.PowerSystem
import Canon.Lemmas.FurtherProofs.PushPull.ExteriorTwisting

/-!
# The powers of a twisting exist

A twisting of a group acting on itself by conjugation with fibres of infinite dimension has
exterior powers with fibres in the same Hilbert space, as this space is its own tensor square.

## Main results

* `FurtherProofs.PushPull.nonempty_powerSystem`: the powers.
-/

noncomputable section

open KTheory ConjugationTwisting CompactOperatorBundle

namespace FurtherProofs.PushPull

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H P : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P]

/-- The points of `(G × ℝ^d)^(k+1)` are the pairs of one of `(G × ℝ^d)^k` and one of
`G × ℝ^d`. -/
theorem isHomeomorph_snocMap {G : Type*} [Group G] [TopologicalSpace G] (d k : ℕ) :
    IsHomeomorph (snocMap (G := G) (d := d) k).1 :=
  isHomeomorph_iff_exists_inverse.2 ⟨(snocMap (G := G) (d := d) k).1.continuous,
    fun x => (Along.mk _ fun i => x i.castSucc, Along.mk _ (x (Fin.last k))),
    fun _ => Prod.ext
      (funext fun i => Fin.snoc_castSucc (α := fun _ => Suspended G (Conjugation G) d) _ _ i)
      (Fin.snoc_last (α := fun _ => Suspended G (Conjugation G) d) _ _),
    fun x => Fin.snoc_init_self (α := fun _ => Suspended G (Conjugation G) d) x,
    (continuous_pi fun i => continuous_apply i.castSucc).prodMk (continuous_apply (Fin.last k))⟩

variable (G H) in
/-- A twisting of the connections on `k` circles. -/
structure PowerStage (d k : ℕ) where
  /-- The frames. -/
  Frames : Type
  /-- Their topology. -/
  [topologicalSpace : TopologicalSpace Frames]
  /-- The action on them. -/
  [mulAction : MulAction (Fin k → G) Frames]
  /-- The twisting. -/
  twisting : CompactOperatorBundle (Fin k → G) (CirclePower G d k) H Frames

attribute [local instance] PowerStage.topologicalSpace PowerStage.mulAction

/-- **The powers of a twisting** with fibres of infinite dimension. -/
theorem nonempty_powerSystem (τ : CompactOperatorBundle G (Conjugation G) H P)
    (hH : ¬FiniteDimensional ℂ H) (d : ℕ) : Nonempty (PowerSystem τ d) := by
  obtain ⟨T, hT, hd⟩ := exists_tensor_self hH
  have next : ∀ (k : ℕ) (S : PowerStage G H d k), ∃ S' : PowerStage G H d (k + 1),
      Nonempty (Pairing (S.twisting.along (powerHom G (Fin.castSucc (n := k))))
        ((τ.suspension d).along (factorHom G (Fin.last k))) S'.twisting (snocMap k)) :=
    fun k S => by
      obtain ⟨Q, i, i', σ, h⟩ := exists_pairing_of_tensor
        (S.twisting.along (powerHom G (Fin.castSucc (n := k))))
        ((τ.suspension d).along (factorHom G (Fin.last k))) hT hd (snocMap k)
        (isHomeomorph_snocMap d k)
      exact ⟨⟨Q, σ⟩, h⟩
  choose f hf using next
  let S : ∀ k, PowerStage G H d k :=
    fun k => Nat.rec ⟨_, trivialTwisting (Fin 0 → G) (CirclePower G d 0) H⟩ f k
  exact ⟨{
    Frames := fun k => (S k).Frames
    topologicalSpace := fun k => (S k).topologicalSpace
    mulAction := fun k => (S k).mulAction
    twisting := fun k => (S k).twisting
    pairing := fun k => (hf k (S k)).some }⟩

end FurtherProofs.PushPull
