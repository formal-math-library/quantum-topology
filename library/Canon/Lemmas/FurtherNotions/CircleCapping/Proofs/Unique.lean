/-
Surfaces that are capped to isomorphic ones are isomorphic.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CapEmbeddings

/-!
# Capping is injective

Isomorphisms of capped surfaces restrict to isomorphisms of the surfaces that are capped.

## Main results

* `FurtherNotions.CircleCapping.IsCapping.exists_isIso`
-/

open ChainFactorization FurtherNotions StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {L : Type u} {α : OpenClosedBoundary L} {β : OpenBoundary L} {n : ℕ}
  {A : OpenClosedFamily α β.1 0} {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen}
  {g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier}

/-- **Surfaces that are capped to isomorphic ones are isomorphic.** -/
theorem IsCapping.exists_isIso (hA : IsCapping A e g) {α' : OpenClosedBoundary L}
    (θ : Fin (n + 1) → Fin (0 + 1)) {X X' : OpenClosedFamily α' α n}
    {Z Z' : OpenClosedFamily α' β.1 n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → A.carrier → Z.carrier}
    {i' : ExtendedSimplex n → X'.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → A.carrier → Z'.carrier}
    (h : OpenClosedFamily.IsComposite X (A.comap θ) Z i j)
    (h' : OpenClosedFamily.IsComposite X' (A.comap θ) Z' i' j')
    {φ : ExtendedSimplex n → Z.carrier → Z'.carrier} (hφ : OpenClosedFamily.IsIso Z Z' φ) :
    ∃ ψ, OpenClosedFamily.IsIso X X' ψ ∧ (∀ b x, φ b (i b x) = i' b (ψ b x)) ∧
      ∀ b y, φ b (j b y) = j' b y := by
  have hj : ∀ b y, φ b (j b y) = j' b y :=
    hA.eq_of_outgoing ⟨hφ.isSmoothEmbedding.comp h.right.isSmoothEmbedding, fun b y =>
      (hφ.holomorphic b _ (hA.not_isExceptional_right h b y)).comp (h.right.holomorphic b y)
        (h.right.mdifferentiableAt b y) (hφ.mdifferentiableAt b _)⟩ h'.right fun k b z => by
          rw [← h'.outgoing, ← hφ.outgoing, h.outgoing]
  obtain ⟨ψ, hψ, h1⟩ := hφ.exists_left h h' hj fun b x => hA.isExceptional_of_left h b
  exact ⟨ψ, hψ, h1, hj⟩

end FurtherNotions.CircleCapping
