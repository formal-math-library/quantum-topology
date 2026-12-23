/-
The instanton homology of a link with a Hopf link in a ball off it.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.OneForm
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsKept
import Canon.Lemmas.FurtherProofs.WebHomology.Double
import Canon.Lemmas.FurtherProofs.WebHomology.HopfBifold
import Canon.Lemmas.FurtherProofs.WebHomology.LinkOrbits
import Canon.Lemmas.FurtherProofs.WebHomology.OddHomology

/-!
# The instanton homology of links

Add a Hopf link in a ball to a link in a simply connected closed 3-manifold.  Two automorphisms split
the bundle of the two links, and some regular perturbation has the same critical connections as one
which both keep.  They have an odd number of orbits.

## Main result

* `FurtherProofs.WebHomology.IsHopfBall.exists_floerSlice`: data of instanton homology.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold TightWeb

/-- The part of a chart over the open unit ball is connected. -/
private theorem isConnected_unitPart {X : Type*} [TopologicalSpace X]
    {φ : OpenPartialHomeomorph X Space} (hφ : closedBall 0 1 ⊆ φ.target) :
    IsConnected (unitPart φ : Set X) := by
  have h1 : ball 0 1 ⊆ φ.target := ball_subset_closedBall.trans hφ
  rw [← show φ.symm '' ball 0 1 = unitPart φ from φ.symm_image_eq_source_inter_preimage h1]
  exact .image ⟨nonempty_ball.2 one_pos, (convex_ball _ _).isPreconnected⟩ _
    (φ.continuousOn_symm.mono h1)

/-- **Data of instanton homology** for a link and a Hopf link in a ball off it, with an odd number
of orbits of critical connections. -/
theorem IsHopfBall.exists_floerSlice {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SimplyConnectedSpace X] [ChartedSpace Space X] [IsManifold (𝓡 3) ∞ X] [OrbifoldSpace (𝓡 3) X]
    {o : Manifold.Orientation (𝓡 3) X} {L : Set X} {φ : OpenPartialHomeomorph X Space}
    (hφ : IsHopfBall o L φ) (hL : IsClosed L) {ψ : X → ℂ × ℂ} (hψ : IsHopfMap (𝓡 3) ψ)
    (hX : IsHopfSpace (𝓡 3) ψ)
    (h1 : ∀ x, (ψ x).1 = 0 ↔ x ∈ L ∪ φ.symm '' {v | (hopfFunctions v).1 = 0})
    (h2 : ∀ x, (ψ x).2 = 0 ↔ x ∈ φ.symm '' {v | (hopfFunctions v).2 = 0})
    {T : MetricFrame (𝓡 3) X 3} (hT : T.IsOver o) {F : QuaternionBundle T}
    {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hF : F.IsHopfBy ψ U) (hm : IsMarked F φ) :
    ∃ (M : FloerSlice) (j : OpenPartialHomeomorph M.datum.Slice X)
      (G : Subgroup (M.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])), j.source = univ ∧ j.target = univ ∧
        M.datum.bundle.AgreesAlong F.toMetricBundle j ∧ M.datum.IsSymmetryGroup G ∧
          Odd (Nat.card (M.datum.Orbit G)) := by
  have hb := hX.isBifold hψ
  have := hb.isNearlyDouble finite_empty
  have hs := T.isSlight_compl_regular (by simp)
  have h3 := isConnected_unitPart hφ.closedBall_subset
  -- a perturbation which the signs of the square roots keep
  obtain ⟨c, ha⟩ := F.exists_isTurn hF.isSplitting.mem_left
  obtain ⟨d, hb'⟩ := F.exists_isTurn hF.isSplitting.mem_right
  let N : SliceDatum (𝓡 3) := { Slice := X, frame := T, bundle := F, term := 0 }
  have : ConnectedSpace N.Slice := inferInstanceAs (ConnectedSpace X)
  obtain ⟨S₀, S, -, hr₀, hk, hG₀, hS, hr, hR, hG, hc⟩ := N.exists_isSymmetryGroup_of_isTurn hs
    (unitPart φ).isOpen h3.isPreconnected h3.nonempty
    (fun A hA => hm.isIrreducibleOver hφ.closedBall_subset hA.1) (κ := Fin 2)
    (Φ := ![signAction U (-1) 1, signAction U 1 (-1)]) (b := ![c, d])
    (Fin.forall_fin_two.2 ⟨ha, hb'⟩)
  have h4 := hφ.odd_natCard_orbit (N := { N with term := S₀ }) hL hψ hX h1 h2 hF hm
    hb.isLocallyDouble hr₀ hG₀ (hk 0) (hk 1)
  rw [← SliceDatum.natCard_orbit_congr (N := { N with term := S₀ }) hc] at h4
  obtain ⟨w, hw', hw0⟩ := hX.exists_isSmooth_ne_zero hψ hT
  have : ConnectedSpace (SliceDatum.Slice { N with term := S }) := ‹_›
  obtain ⟨M, hM⟩ := SliceDatum.exists_floerSlice_datum_eq (N := { N with term := S })
    hb.isLocallyDouble hs hw' hw0 hS hr hR
  refine ⟨M, ?_⟩
  rw [hM]
  exact ⟨.refl X, _, rfl, rfl, .refl _, hG, h4⟩

end FurtherProofs.WebHomology
