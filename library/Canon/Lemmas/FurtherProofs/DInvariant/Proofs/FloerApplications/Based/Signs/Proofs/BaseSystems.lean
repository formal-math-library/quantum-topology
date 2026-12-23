import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Proofs.NearMaps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.BaseSystems

/-!
# Base systems for the triangles of a based multi-diagram

Systems for all tamed paths that carry one for the tamed families of three families of circles
give those of every triple of a based multi-diagram, chosen before the paths.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.hasTamedTriangleBase_of_tamed`: the base systems.
-/

open Set HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer.Based

/-- **The base systems of based triples**, from tamed families. -/
theorem hasTamedTriangleBase_of_tamed (h : Signs.HasTamedTriangleSystems) {n : ℕ}
    {N : FarFloer.Based.MultiDiagram n} (Δ : FarFloer.Based.MultiAnalyticData N) {i j l : Fin
        n} (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) : HasTamedTriangleBase Δ i j l := by
  obtain ⟨F, hF⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨-, -, -, hdiag, -, hVab, hg⟩ := (hF i j).1
  obtain ⟨-, -, -, -, -, hVlj, -⟩ := (hF l j).1
  obtain ⟨Oab, Obc, Oac, hO⟩ := Signs.exists_baseSystems h N.d_pos
    (N.no_triple_point i j l hij hjl hil) (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) (N.transverse i j hij)
    (N.transverse j l hjl) (N.transverse i l hil)
    (fun k => contMDiff_circle_angle (D := N.pair i j hij) (N.curve_isSmoothEmbedding i k))
    (fun k => contMDiff_circle_angle (D := N.pair i j hij) (N.curve_isSmoothEmbedding j k))
    (fun k => contMDiff_circle_angle (D := N.pair i j hij) (N.curve_isSmoothEmbedding l k))
    Δ.marked Δ.nearDiagonal Δ.metric hdiag hg (disjoint_union_right.1 hVab).1
    (disjoint_union_right.1 hVab).2 (disjoint_union_right.1 hVlj).1
  refine ⟨Oab, Obc, Oac, fun Jab Jbc Jac T K h₁ h₂ h₃ hK => ?_⟩
  obtain ⟨𝒦, G, h𝒦, hne⟩ := hO Jab Jbc Jac h₁ h₂ h₃
  exact ⟨𝒦, G, h𝒦 T K hK, hne⟩

end FurtherProofs.DInvariant.FarFloer.Based

end
