import Canon.GukovManolescu.PlumbedComplement
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Reparam
import Canon.Lemmas.Manifold3.SurgeryMapSnoc
import Canon.Lemmas.Manifold3.SurgeryTubeChange
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.Unroll

/-!
# Surgeries on plumbed knots are plumbed

A surgery on the fibre over a vertex of a plumbing is the plumbed manifold of the tree with a chain
attached at the vertex, the continued fraction of the chain being the coefficient in the 3-sphere.

## Main results

* `FurtherTheorems.PlumbedSurgery.exists_isPlumbingPresentation`: signs in a plumbing link.
* `FurtherTheorems.PlumbedSurgery.exists_isPlumbingPresentation_attachChain`: the surgery on a fibre.
-/

open Metric Knot Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.PlumbedSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A surgery on a plumbing link presents the plumbed manifold: the components are oriented so that
neighbours have linking number `1`. -/
theorem exists_isPlumbingPresentation {n : ℕ} {Γ : Plumbing.Graph n}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (hL : Plumbing.IsPlumbingLink Γ T)
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g) :
    ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T' : Tube L'),
      Γ.IsPlumbingPresentation T' o g := by
  classical
  obtain ⟨σ, hσ, hσL⟩ := FurtherTheory.exists_signs_of_isPlumbingLink hL
  set ε : Fin n → Bool := fun i => decide (σ i = -1)
  have hsign : ∀ i, (bif ε i then (-1 : ℤ) else 1) = σ i := fun i => by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (hσ i)) with h | h <;> simp [ε, h]
  have hs := (hg.reorient ε).of_equiv (T.relabel (Function.Embedding.refl _) ε) (Equiv.refl _)
    fun i x => rfl
  refine ⟨_, T.relabel (Function.Embedding.refl _) ε,
    ⟨FurtherTheory.isChainedLink_reorient hL.1 ε, fun i =>
      (T.sphereLinkingNumber_corePair_relabel _ _ _).trans (hL.2 i)⟩, ?_, by simpa using hs⟩
  ext i j
  have h := hσL i j
  have hl : (L.reorient ε).sphereLinkingNumber i j = σ i * σ j * L.sphereLinkingNumber i j := by
    rw [Link.sphereLinkingNumber_reorient, ← hsign i, ← hsign j]
  simp only [Link.linkingMatrix, Plumbing.Graph.linkingMatrix, Matrix.of_apply] at h ⊢
  by_cases e : i = j
  · rw [if_pos e, if_pos e]
  · rw [if_neg e, if_neg e] at h ⊢
    refine hl.trans ?_
    rw [h]
    linear_combination (σ j * σ j * (if Γ.graph.Adj i j then 1 else 0)) * hσ i +
      (if Γ.graph.Adj i j then 1 else 0) * hσ j

/-- **Surgery on a fibre.**  The surgery with coefficient `p / r` on the fibre over the vertex `v`
of a plumbing, measured from its framing by a leaf of weight `m`, is the plumbed manifold of the
tree with a chain attached at `v`, for each chain with continued fraction `p / r + m`. -/
theorem exists_isPlumbingPresentation_attachChain [T2Space M] {s n : ℕ} {Γ : Plumbing.Graph s}
    {v : Fin s} {m : ℤ} {K : Link (𝓡 3) M 1} {U : Tube K}
    (h : FurtherTheory.IsPlumbedKnotComplement (Γ.attachChain v ![m]) (Fin.last s) o U) {p r : ℤ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hs : IsOrientedDehnSurgery o U (fun _ => p) (fun _ => r) oN) {w : Fin (n + 1) → ℤ}
    (hw : (p + r * m) * (Plumbing.chainPair (List.ofFn w)).2 =
      r * (Plumbing.chainPair (List.ofFn w)).1) :
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + (n + 1))) (V : Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
      (Γ.attachChain v w).IsPlumbingPresentation V oN φ := by
  obtain ⟨L, T, φ, hL, hT, hφ, hU⟩ := h
  rw [show Fin.succAboveEmb (Fin.last s) = Fin.castSuccEmb from
    DFunLike.ext _ _ fun i => Fin.succAbove_last_apply i] at hφ
  obtain ⟨K', U', hU'o, hU'⟩ := hφ.exists_pushedTube hT Fin.castSucc_ne_last
  obtain ⟨φ', hφ'⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1
    (hs.of_eqOn_closedBall hU'o (Diffeomorph.refl (𝓡 3) M ∞) (Manifold.Orientation.Preserves.id _)
      fun i t w hw => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact (hU' 0 _).trans (hU t w hw).symm)
  have hg := hφ.snoc (T := T) hT (fun _ _ => rfl) (hU' 0) hφ'
  obtain ⟨-, -, -, -, a, b, -, -, -, -, -, -, hab, -⟩ := hs
  have hco : IsCoprime (p + r * m) r :=
    IsCoprime.add_mul_left_left ⟨b 0, -a 0, by linear_combination hab 0⟩ m
  obtain ⟨L', T', g', hL', hT', hg'⟩ := exists_chain w hL hT (P := p + r * m) (Q := r) (g := φ' ∘ φ)
    (o := oN) (by
      convert hg using 1
      · funext i
        refine Fin.lastCases ?_ (fun a => ?_) i
        · simp only [Pi.single_eq_same, Fin.snoc_last]
          ring
        · simp
      · funext i
        refine Fin.lastCases ?_ (fun a => ?_) i <;> simp) hco hw
  obtain ⟨L'', T'', h''⟩ := exists_isPlumbingPresentation hL' hg'
  exact ⟨L'', T'', g', h''⟩

end FurtherTheorems.PlumbedSurgery

end
