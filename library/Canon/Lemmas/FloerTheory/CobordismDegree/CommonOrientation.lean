/-
Two embeddings with the same orientation on a common cover.
-/
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.OrientationSmall
import Canon.Lemmas.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.Manifold.LocalCyclePushOn

/-!
# Embeddings with the same orientation

Let `σ` and `ν` be embeddings of a space `Y` into an oriented manifold, and let `q` be a map of an
oriented manifold to `Y` which is injective near a point.  If `σ ∘ q` and `ν ∘ q` are differentiable
there and preserve orientation, then `σ` carries the chains which represent the orientation pulled
back along `ν` at the image point to chains which represent the orientation.

## Main results

* `FloerTheory.CobordismDegree.isLocalCycleAt_push_of_pullback`.
-/

open Set AlgebraicTopology Module
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [T2Space X]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' 1 M] [T2Space M]
  {Y : Type} [TopologicalSpace Y]

/-- **Embeddings with the same orientation.** -/
theorem isLocalCycleAt_push_of_pullback {n : ℕ} (h0 : n ≠ 0) (hn : finrank ℝ E = n)
    (hn' : finrank ℝ E' = n) (hi : ∀ x : X, I.IsInteriorPoint x)
    (hi' : ∀ x : M, I'.IsInteriorPoint x) {o : Manifold.Orientation I X}
    {o' : Manifold.Orientation I' M} {q : C(X, Y)} {σ ν : C(Y, M)} (hσ : Function.Injective σ)
    (hν : Topology.IsOpenEmbedding ν) {x : X} {W : Set X} (hW : IsOpen W) (hx : x ∈ W)
    (hq : InjOn q W) (hσd : MDifferentiableAt I I' (σ ∘ q) x) (hσo : o.PreservesAt o' (σ ∘ q) x)
    (hνd : MDifferentiableAt I I' (ν ∘ q) x) (hνo : o.PreservesAt o' (ν ∘ q) x)
    {z : singularChain Y n}
    (hz : pullbackOrientation ν (fun (c : singularChain M n) y => Manifold.IsLocalCycleAt o' c y) z
      (q x)) :
    Manifold.IsLocalCycleAt o' (singularChainPush n σ z) (σ (q x)) := by
  have hO := Manifold.isOrientation_isLocalCycleAt o hn h0 hi
  have hO' := Manifold.isOrientation_isLocalCycleAt o' hn' h0 hi'
  have hOν := hO'.pullback hν.isLocalHomeomorph (p := ν)
  obtain ⟨c, hcW, hc⟩ := exists_isOrientedFundamentalChain_mem hO (isCompact_singleton (x := x)) hW
    (singleton_subset_iff.2 hx)
  have hcx : Manifold.IsLocalCycleAt o c x := hc.2 x rfl
  have h1 : Manifold.IsLocalCycleAt o' (singularChainPush n (ν.comp q) c) (ν (q x)) :=
    hcx.push_of_mem hn (ν.comp q) (hi x) (hi' _) hνd hνo hW hx
      (fun y hy h => hq hy hx (hν.injective h)) hcW
  have h2 : Manifold.IsLocalCycleAt o' (singularChainPush n (σ.comp q) c) (σ (q x)) :=
    hcx.push_of_mem hn (σ.comp q) (hi x) (hi' _) hσd hσo hW hx
      (fun y hy h => hq hy hx (hσ h)) hcW
  rw [singularChainPush_comp] at h1 h2
  have h3 := (hOν.homologousRel (z := singularChainPush n q c) (x := q x)
    ⟨univ, isOpen_univ, mem_univ _, hν.injective.injOn, _,
      (mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _, HomologousRel.refl _ _, h1⟩
      hz).singularChainPush_compl hσ
  rw [image_singleton] at h3
  exact hO'.of_homologousRel h2 h3

end FloerTheory.CobordismDegree

end
