/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceCapWall
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceExchange
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceFork
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillExists
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillRelations
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkWall
import Canon.Lemmas.FurtherTheorems.SLnInjective.VertexCrossing
import Canon.Lemmas.FurtherTheorems.SLnInjective.VerticesRemoval

/-!
# The relations between the webs over a face

Let the tangles over all faces but one be fixed.  As a function of the tangle over this face the
class of the web satisfies the relations between webs, and it is zero for tangles that begin with a
cap or a fork at a side of the face.

## Main results

* `FurtherTheorems.SLnInjective.isFaceFunctional_faceClass`: all relations.
-/

open scoped Manifold ContDiff
open Set Skein Skein.WebPicture Skein.FramedWeb TangleB CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {R : Type*} [CommRing R] {q : Rˣ}

/-- **A fork at a boundary side.**  Let the tangle over the face `f` begin with the legs of the
first vertex, which pass in front of other strands to the boundary side `k` and two of which are
capped there.  Then the web is zero. -/
theorem faceClass_fork_wall [T2Space S] [Fintype F] (hn : n ≤ 3) (hk : IsFaceCharts o lam κ)
    (q : Rˣ) (X : ∀ f, FaceTangle n (portWord (w f))) (f : F) (k : Fin 3)
    (hfk : lam.IsBoundaryEdge (lam.side f k)) (he : |ε f k| = 1) (v a b : List Bool) (x : Bool)
    (i : ℕ) (hi : i + 2 = n) (h : portWord (w f) ++ fans n ((!x) :: v) =
      a ++ [x, x] ++ (b ++ List.replicate (i + 2) (!x)) ++ fans n v)
    (ha : ∑ l ∈ Finset.Iio k, (w f l).length ≤ a.length)
    (ha' : a.length + 2 ≤ ∑ l ∈ Finset.Iic k, (w f l).length)
    (g : FT.of (a ++ (List.replicate i (!x) ++ (b ++ fans n v))) ⟶ FT.of []) :
    faceClass o q lam κ ε w X f ⟨(!x) :: v,
      put (back (List.replicate (i + 2) (!x)) b) (a ++ [x, x]) (fans n v) h rfl ≫
        put (twoCaps x) a (List.replicate i (!x) ++ (b ++ fans n v))
          (by simp [List.replicate_succ]) (by simp) ≫ g⟩ = 0 := by
  classical
  refine faceClass_eq_zero hk fun hT hgT => ?_
  obtain ⟨Q, L, M, a', b', hc, m, c, T', W', hQ, hQ5, hrow, hD, -, -, hM, hWW', hW', hT'⟩ :=
    hT.exists_fork hk hi ha ha' hgT
  rw [StatedSLnSkein.mk_eq_of_isotopic hWW',
    hW'.mk_eq_zero_of_fork (by omega) hk hfk he hi hQ hQ5 hrow hD hM hc hT']
  exact zero_mem _

/-- **The values of the tangles over one face satisfy the relations** between webs. -/
theorem isFaceFunctional_faceClass [T2Space S] [Fintype F] (hn : n = 2 ∨ n = 3)
    (hk : IsFaceCharts o lam κ) (q : Rˣ)
    (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
    (hε' : ∀ f k, ε f k = 1 ∨ ε f k = -1)
    (hw : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
      w g l = ((w f k).map not).reverse)
    (x : ∀ f, FaceTangle n (portWord (w f))) (f : F) :
    IsFaceFunctional (q ^ 2) (w f) (faceClass o q lam κ ε w x f) := by
  have hn2 : 2 ≤ n := by omega
  have hn3 : n ≤ 3 := by omega
  have hε0 : ∀ f k, ε f k ≠ 0 := fun f k => by
    rcases hε' f k with h | h <;> rw [h] <;> norm_num
  have hε1 : ∀ f k, |ε f k| = 1 := fun f k => by
    rcases hε' f k with h | h <;> rw [h] <;> norm_num
  have hex : ∀ x : ∀ f, FaceTangle n (portWord (w f)), ∃ W : FramedWeb (𝓡∂ 2) S n,
      IsFilled lam κ ε w x W := exists_isFilled (by omega) hk hε (fun f k _ => hε0 f k) hw
  have hskein := isWebFunctional_faceClass (R := R) hk q ε w x f
  have hss := faceClass_sinkSource (R := R) hn hk q hex x f
  refine ⟨fun v s => hskein v s, fun v v' s i j h g => ?_, fun v v' s t g => ?_,
    fun v v' s g => hss v v' s g, fun v a b s h hs g => ?_, fun v a b s i hi h hs g => ?_⟩
  · exact value_crossing_edges hn (fun v s => hskein v s) (fun v v' s g => hss v v' s g) v v' s i j
      h g
  · exact faceClass_exchange hk q x f v v' s t g
  · obtain ⟨k, h1, h2⟩ := hs
    by_cases hfk : lam.IsBoundaryEdge (lam.side f k)
    · exact faceClass_cap_eq_zero hk hn2 hfk (hε1 f k) x h _ h1 h2 g
    · exact faceClass_put_eq_zero hk hε0 hfk x (by simp) h _ h1 h2 _ g
  · obtain ⟨k, h1, h2⟩ := hs
    by_cases hfk : lam.IsBoundaryEdge (lam.side f k)
    · exact faceClass_fork_wall hn3 hk q x f k hfk (hε1 f k) v a b s i hi h h1 h2 g
    · exact faceClass_fork hn3 hk q hε0 x f k hfk v a b s i hi h h1 h2 g

end FurtherTheorems.SLnInjective
