/-
Surgery along a family of solid tori can be done in two stages.
-/
import Canon.Knot.Tube
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Surgery in stages

Let `κ₁` and `κ₂` be two families of solid tori in an oriented 3-manifold `M` which together
form a tubular neighbourhood of a link, and let `N₁` be obtained from `M` by surgery along the
solid tori `κ₁`.  The complement of the cores of `κ₁` lies in `N₁`, so the solid tori `κ₂` are
solid tori in `N₁` too, and the surgery of `N₁` along them gives the manifold obtained from `M`
by surgery along all the solid tori together.  The same holds for graph claspers: a clasper of
`M` away from the cores of `κ₁` is a clasper of `N₁`, with the image of its framed link.

## Main results

* `Clasper.exists_tube_comp`: the image of some of the solid tori of a tube under a map which is
  an injective local diffeomorphism near them is a tube around a link.
-/

open scoped Manifold ContDiff
open Set

universe v w

namespace FurtherProofs.RationalSurgery.Clasper

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N₁ : Type*} [TopologicalSpace N₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁] [IsManifold (𝓡 3) ∞ N₁]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The image of some of the solid tori of a tube under a map `j` which, on a set `V` that
contains them, is smooth and injective with injective differential, is a tube around a link in
the target of `j`. -/
theorem exists_tube_comp [T2Space N₁] {c c' : ℕ} {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L)
    (f : Fin c' ↪ Fin c) {j : M → N₁} {V : Set M} (hV : ∀ k p, T (f k) p ∈ V)
    (hj : ∀ x ∈ V, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j x) (hinj : InjOn j V)
    (hd : ∀ x ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) j x)) :
    ∃ (L' : Knot.Link (𝓡 3) N₁ c') (T' : Knot.Tube L'), ∀ k, T' k = j ∘ T (f k) := by
  have hL : ∀ k t, L (f k) t ∈ V := fun k t => by
    rw [← T.core]
    exact hV k _
  let L' : Knot.Link (𝓡 3) N₁ c' :=
    { toFun := fun k t => j (L (f k) t)
      contMDiff' := fun k t => (hj _ (hL k t)).comp t (L.contMDiff (f k) t)
      periodic' := fun k t => by
        change j (L (f k) (t + 2 * Real.pi)) = j (L (f k) t)
        rw [L.periodic (f k) t]
      mfderiv_ne_zero' := fun k t h0 => by
        have hc : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (j ∘ L (f k)) t =
            (mfderiv (𝓡 3) (𝓡 3) j (L (f k) t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L (f k)) t) :=
          mfderiv_comp t ((hj _ (hL k t)).mdifferentiableAt (by simp))
            ((L.contMDiff (f k) t).mdifferentiableAt (by simp))
        refine L.mfderiv_ne_zero (f k) t (ContinuousLinearMap.ext fun v => ?_)
        have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (j ∘ L (f k)) t v = 0 := by
          change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => j (L (f k) s)) t v = 0
          rw [h0]
          rfl
        rw [hc] at h1
        exact hd _ (hL k t) (h1.trans (map_zero _).symm)
      injective' := fun i k s t h => by
        obtain ⟨h1, h2⟩ := L.injective (hinj (hL i s) (hL k t) h)
        exact ⟨f.injective h1, h2⟩ }
  exact ⟨L',
    { toFun := fun k => j ∘ T (f k)
      contMDiff' := fun k p => (hj _ (hV k p)).comp p (T.contMDiff (f k) p)
      periodic' := fun k t w => by
        change j (T (f k) (t + 2 * Real.pi, w)) = j (T (f k) (t, w))
        rw [T.periodic]
      mfderiv_injective' := fun k p => by
        rw [mfderiv_comp p ((hj _ (hV k p)).mdifferentiableAt (by simp))
          ((T.contMDiff (f k) p).mdifferentiableAt (by simp))]
        exact (hd _ (hV k p)).comp (T.mfderiv_injective (f k) p)
      injective' := fun i k s t w w' h => by
        obtain ⟨h1, h2⟩ := T.injective (hinj (hV i _) (hV k _) h)
        exact ⟨f.injective h1, h2⟩
      core' := fun k t => by
        change j (T (f k) (t, 0)) = j (L (f k) t)
        rw [T.core] }, fun k => rfl⟩

end FurtherProofs.RationalSurgery.Clasper
