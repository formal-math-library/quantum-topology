/-
The genus of a fibre that is the middle of a collar.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.SurfaceTheory

/-!
# Fibres that are the middle of a collar

If a map to the circle is dual to the middle of a collar then its fibre is the surface of the
collar.

## Main results

* `FurtherProofs.InstantonKnot.IsConnectedFibre.exists_genus_of_isDual`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- The fibre over `1` of a map that is dual to the middle of a collar. -/
theorem IsDual.nonempty_homeomorph {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    {u : S × ℝ → Y} {θ : Y → ℂ} (h : IsDual θ u) (hu : IsOpenEmbedding u) :
    Nonempty (S ≃ₜ {y | θ y = 1}) :=
  ⟨(hu.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.trans
    (.setCongr (ext fun y => (h.eq_one_iff y).symm))⟩

/-- The genus of a connected fibre with a collar. -/
theorem IsConnectedFibre.exists_genus_of_isDual {N S : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    [TopologicalSpace S] {E : N → ℂ} (hE : IsConnectedFibre E) (o : Manifold.Orientation (𝓡 3) N)
    {u : S × ℝ → N} (hu : IsOpenEmbedding u) (hd : IsDual E u) :
    ∃ g, Surface.IsOfType S g 0 0 ∧ 2 ≤ g ∧ complexity E = 2 * g - 2 := by
  obtain ⟨S', _, _, _, _, _, _, J, ρ, hJ, hρ⟩ :=
    exists_isCollar hE.contMDiff hE.norm_eq_one hE.mfderiv_ne_zero hE.isConnected
  obtain ⟨g, hg, h⟩ := hE.exists_genus hJ hρ o
  obtain ⟨e⟩ := hd.nonempty_homeomorph hu
  exact ⟨g, hg.of_homeomorph (hJ.nonempty_homeomorph.some.trans e.symm), h⟩

end FurtherProofs.InstantonKnot

end
