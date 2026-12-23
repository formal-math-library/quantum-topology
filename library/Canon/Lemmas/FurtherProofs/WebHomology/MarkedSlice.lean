/-
Instanton homology modulo two over the orbifold of a web with a marked bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.KeptSlice
import Canon.Lemmas.FurtherProofs.WebHomology.Double
import Canon.Lemmas.FurtherProofs.WebHomology.Irreducible
import Canon.Lemmas.FurtherProofs.WebHomology.Slight

/-!
# Slices over orbifolds of webs

## Main result

* `FurtherProofs.WebHomology.IsMarked.exists_modTwoSlice`: a marked bundle over the orbifold of a
  web is the bundle of a three-orbifold with its instanton homology modulo two.
-/

open scoped Manifold ContDiff
open Set Metric

namespace FurtherProofs.WebHomology

open Orbifold TightWeb

/-- **Marked bundles** over the orbifold of a web have data of instanton homology modulo two. -/
theorem IsMarked.exists_modTwoSlice {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] [OrbifoldSpace (𝓡 3) N]
    {K V : Set N} (hK : IsBifold K V) (hV : V.Finite) {T : MetricFrame (𝓡 3) N 3}
    {F : QuaternionBundle T} {φ : OpenPartialHomeomorph N Space} (hF : IsMarked F φ)
    (hφ : closedBall 0 1 ⊆ φ.target) :
    ∃ (Y : ModTwoSlice) (j : OpenPartialHomeomorph Y.datum.Slice N), j.source = univ ∧
      j.target = univ ∧ Y.datum.bundle.AgreesAlong F.toMetricBundle j := by
  have := hK.isNearlyDouble hV
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  let D : SliceDatum (𝓡 3) := { Slice := N, frame := T, bundle := F, term := 0 }
  have : ConnectedSpace D.Slice := inferInstanceAs (ConnectedSpace N)
  have h1 : ball 0 1 ⊆ φ.target := ball_subset_closedBall.trans hφ
  have h2 : (unitPart φ : Set N) = φ.symm '' ball 0 1 :=
    (φ.symm_image_eq_source_inter_preimage h1).symm
  obtain ⟨S, hS, -⟩ := D.exists_isRegularModTwo hK.isSlight (R := (unitPart φ : Set N))
    (unitPart φ).isOpen (by
      rw [h2]
      exact (convex_ball _ _).isPreconnected.image _ (φ.continuousOn_symm.mono h1)) (by
      rw [h2]
      exact (nonempty_ball.2 one_pos).image _) (fun A hA => hF.isIrreducibleOver hφ hA.1)
    (Γ := Empty) (U := isEmptyElim) (b := isEmptyElim) isEmptyElim isEmptyElim
  exact ⟨hS.slice, .refl N, rfl, rfl, .refl F.toMetricBundle⟩

end FurtherProofs.WebHomology
