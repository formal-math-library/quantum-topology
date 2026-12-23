/-
Models of the surgery triangle from cycles, small triangles and the triangles of the tops.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.HS.TriangleLevel
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# Models of the surgery triangle

For small widths the quadruples of a frame are admissible and the weighted far points filter
them.  So they are models of the surgery triangle as soon as the tops are cycles, each generator
has one small triangle to its copy, which avoids the weighted points, and the triangles at the
tops form lists of even length, all counted oddly near the complex structure.

## Main definitions

* `FloerAnalysis.Surgery.IsSmallTriangle`: one triangle, which avoids given points.
-/

open Set Filter HeegaardFloer Manifold3
open scoped Manifold ContDiff TensorProduct Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

variable {N : ℕ} {M : MultiDiagram N}

/-- One domain is the list of the domains at `x`, `y`, `v`; some class vanishes on its test set,
which holds the points `z`, and the triangles there are counted oddly. -/
def IsSmallTriangle (Δ : MultiAnalyticData M) (i j l : Fin N)
    (x y v : SymmetricProductSpace M.Surface M.d) (z : Finset M.Surface) : Prop :=
  ∃ (D : Set M.Surface) (f : M.Surface → ℤ),
    HasDomainList M i j l x y v (fun _ : Unit => D) (fun _ => f) ∧ ↑z ⊆ D ∧
    (∃ ψ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) x y v, ∀ p ∈ D, IsTriangleMultiplicity p ψ 0) ∧
    HasOddCountAt Δ i j l x y v D

/-- A small triangle leaves compatible levels unchanged. -/
theorem IsSmallTriangle.level_eq {Δ : MultiAnalyticData M} {i j l : Fin N} (hij : i < j)
    (hjl : j < l) {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l}
    {z : Finset M.Surface} (h : IsSmallTriangle Δ i j l x.1 y.1 v.1 z)
    {A : ∀ i j, M.Generator i j → ℚ} (hA : M.IsLevelSystem z A) :
    A i l v = A i j x + A j l y := by
  obtain ⟨D, f, hlist, hzD, ⟨ψ, hψ⟩, -⟩ := h
  refine HS.level_eq_of_avoids hij hjl ψ (fun m n => ?_) (fun p hp => hψ p (hzD hp))
    (Finset.Subset.refl z) hA
  have hm : M.w m ∈ D := hlist.w_mem () ⟨m, rfl⟩
  refine ⟨fun hn => ?_, fun hn => hn ▸ hψ _ hm⟩
  refine (existsUnique_isTriangleMultiplicity (fun c hc => ?_) (fun c hc => ?_)
    (fun c hc => ?_) ψ).unique hn (hψ _ hm)
  all_goals exact M.w_notMem m _ (mem_iUnion.2 ⟨c, hc⟩)

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
