/-
Two isotopic diagrams with rims, a cycle and a cocycle are not of an L-space.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Proofs.RimCount
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Proofs.TwoDiagrams

/-!
# Two isotopic diagrams with rims

On two isotopic diagrams with rims let the generator of the first short crossings be a cycle of the
first one, and on the second one let nothing have the generator of the second short crossings in its
boundary.  If further points see which generators these are, the manifold is no L-space.

## Main results

* `FurtherProofs.TautFoliation.not_isLSpace_of_rims`
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Link Finsupp
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D D' : PointedDiagram} {L : Type*}

/-- There are as many circles in a family as saddles, and fewer basepoints than that or as many. -/
theorem Rims.k_le_d (R : Rims D L) : D.k ≤ D.d := by
  have : Finite L := .of_equiv _ R.low.symm
  have h := Nat.card_le_card_of_surjective _ R.surjective_disc
  rwa [Nat.card_congr R.low, Nat.card_fin, Nat.card_fin] at h

/-- Generators with a domain between them have a difference of degrees. -/
theorem HasDomain.exists_hasDegreeDifference {x y : D.Generator} {f : D.Surface → ℤ}
    (h : HasDomain D x y f) : ∃ m, D.HasDegreeDifference x y m := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  exact ⟨_, φ, μ, fun i => f (D.w i), hμ, fun i => (hφ _ (D.w_notMem i) _).2 rfl, rfl⟩

/-- **Two isotopic diagrams with rims**, one with a cycle of first short crossings and the other
with a cocycle of second ones. -/
theorem not_isLSpace_of_rims (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hD' : D'.IsDiagramOf o) (hadm : D.IsAdmissible) (hadm' : D'.IsAdmissible) (hk : 2 ≤ D'.k)
    (R : Rims D L) (R' : Rims D' L) {z : Finset D.Surface} {z' : Finset D'.Surface}
    (hz : ∀ p ∈ z, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hz' : ∀ p ∈ z', p ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper))
    (hv : D.VanishesOnPeriodic z) (hiso : D.IsIsotopic z D' z') {M : ℤ} (hM : 4 * D.d < M)
    (hh : HasHeights D z M (R.state ∅) (R.state Finset.univ))
    (hh' : HasHeights D' z' M (R'.state ∅) (R'.state Finset.univ))
    (hx : ∀ (T : AnalyticData D) J, T.IsPath J → D.hatDifferential J (single (R.state ∅) 1) = 0)
    (hu : ∀ (T : AnalyticData D') J, T.IsPath J →
      ∀ b, D'.hatDifferential J b (R'.state Finset.univ) = 0) : ¬IsLSpace Y := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨T⟩ := Diag.nonempty_analyticData D
  obtain ⟨T'⟩ := Diag.nonempty_analyticData D'
  obtain ⟨gr, hgr⟩ := exists_isMaslovRule hD' (Diag.isNull_of_isRationalHomologySphere hY)
  have hd : D.d = D'.d := Fin.equiv_iff_eq.1 ⟨R.low.symm.trans R'.low⟩
  have hkd := R'.k_le_d
  have h1 := D'.d_add_one
  have hd' : 2 ≤ D'.d := hk.trans hkd
  obtain ⟨m, hm⟩ := HasDomain.exists_hasDegreeDifference (hasDomain_chain
    (fun _ _ h => R.hasDomain_state (hd ▸ hd') h) ∅ Finset.univ (Finset.disjoint_empty_left _))
  rw [Finset.empty_union] at hm
  exact not_isLSpace_of_isIsotopic hY hD' hadm hadm' (by omega) hk hd hz hz' hv hiso hM
    R.common_state hh hm R'.common_state hh' (fun _ _ h => R'.hasDomain_state hd' h) (hx T) (hu T')
    (R'.eventually_pointMap_eq_one hadm' hd' hgr T')

end FurtherProofs.TautFoliation

end
