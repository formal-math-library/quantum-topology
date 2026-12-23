/-
Links in closed oriented 3-manifolds have tubes that preserve orientation.
-/
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Knot.TubeTopology
import Canon.Manifold3.OrientedSurgery

/-!
# Tubes that preserve orientation

A link in a closed oriented 3-manifold has a tube that preserves orientation: each solid torus is
chosen inside the one of a given tube.

## Main result

* `FurtherProofs.TightWeb.exists_preservesOrientation`
-/

open Set
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {n : ℕ}

/-- **Tubes that preserve orientation exist.** -/
theorem exists_preservesOrientation (L : Knot.Link (𝓡 3) N n) (oN : Manifold.Orientation (𝓡 3) N) :
    ∃ T : Knot.Tube L, T.PreservesOrientation oN := by
  obtain ⟨S⟩ := L.nonempty_tube_of_compactSpace oN
  choose T hT hTS using fun i => (L.component i).exists_tube_subset_of_compactSpace oN
    (S.isOpenMap i).isOpen_range fun y ⟨t, ht⟩ => ⟨(t, 0), (S.core i t).trans ht⟩
  exact ⟨{ toFun := fun i => T i 0
           contMDiff' := fun i => (T i).contMDiff 0
           periodic' := fun i => (T i).periodic 0
           mfderiv_injective' := fun i => (T i).mfderiv_injective 0
           injective' := fun i j s t w w' h => by
             obtain ⟨p, hp⟩ := hTS i 0 (s, w)
             obtain ⟨q, hq⟩ := hTS j 0 (t, w')
             obtain ⟨rfl, -⟩ := S.injective (hp.trans (h.trans hq.symm))
             exact ⟨rfl, ((T i).injective h).2⟩
           core' := fun i t => (T i).core 0 t }, fun i => hT i 0⟩

end FurtherProofs.TightWeb
