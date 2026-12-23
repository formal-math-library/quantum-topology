/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeCap
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallCap

/-!
# Caps at a boundary edge

Over a face let the web start with a cap of two neighbouring ends at a boundary side.  Then the web
is zero in the stated skein module.

## Main results

* `FurtherTheorems.SLnInjective.faceClass_cap_eq_zero`: the class of such a web.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Skein TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {F E : Type*} [Fintype F] {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {n : ℕ}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {R : Type*} [CommRing R] {r : Rˣ} {f : F}
  {k : Fin 3}

/-- **A cap at a boundary edge.**  Let the tangle over the face `f` start with a cap of two
neighbouring ends at the boundary side `k`.  Then the web is zero. -/
theorem faceClass_cap_eq_zero (hk : IsFaceCharts o lam κ) (hn : 2 ≤ n)
    (hfk : lam.IsBoundaryEdge (lam.side f k)) (he : |ε f k| = 1)
    (x : ∀ f, FaceTangle n (portWord (w f))) {v a b t : List Bool} {s : Bool}
    (h : portWord (w f) ++ fans n v = a ++ [s, !s] ++ b) (ht : t = a ++ [] ++ b)
    (h1 : ∑ l ∈ Finset.Iio k, (w f l).length ≤ a.length)
    (h2 : a.length + 2 ≤ ∑ l ∈ Finset.Iic k, (w f l).length) (g : FT.of t ⟶ FT.of []) :
    faceClass o r lam κ ε w x f
      ⟨v, put (FramedHom.cap' s : FT.of [s, !s] ⟶ FT.of []) a b h ht ≫ g⟩ = 0 := by
  classical
  refine faceClass_eq_zero hk fun {a₀ c₀ T W} hT hm => ?_
  have hm' : FT.IsMember (put (FramedHom.cap' s : FT.of [s, !s] ⟶ FT.of []) a b h ht ≫ g) T := hm
  unfold put at hm'
  rw [Category.assoc, Category.assoc, isMember_eqToHom_comp h] at hm'
  rw [hT.mk_eq_zero_of_cap hk hn hfk he h h1 h2 _ hm']
  exact zero_mem _

end FurtherTheorems.SLnInjective
