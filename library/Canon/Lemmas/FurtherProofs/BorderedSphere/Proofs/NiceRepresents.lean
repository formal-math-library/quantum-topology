/-
Nice diagrams of the manifolds with sphere boundary.
-/
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.NiceDiagram
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.SaddlePair
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.Existence

/-!
# Nice diagrams of manifolds with sphere boundary

A bordered manifold has a diagram of positive genus, that of a height with a saddle.  If its
boundary is a sphere, an isotopy of the β-circles makes this diagram nice and admissible, and it
still represents the manifold.

## Main results

* `FurtherProofs.BorderedSphere.exists_represents_genus_pos`: diagrams of positive genus.
* `FurtherProofs.BorderedSphere.exists_isNiceBordered`: nice ones.
-/

open scoped Manifold ContDiff unitInterval
open BorderedFloer FloerTheory.BorderedMoves

namespace FurtherProofs.BorderedSphere

variable {k : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y}

/-- **Every bordered manifold has a diagram of positive genus.** -/
theorem exists_represents_genus_pos {Z : PointedMatchedCircle k} {φ : Z.Surface → Y}
    (h : IsBorderedManifold Z o φ) :
    ∃ H : AnalyticBorderedDiagram Z, H.Represents o φ ∧ 0 < H.genus := by
  obtain ⟨M, W, ψ, hW, hrep⟩ := ImmersedCurves.BorderedFloer.IsBorderedManifold.exists_bordism h
  have := hW.connectedSpace
  have : Nonempty M.carrier := ⟨ψ (Z.planePoint 0)⟩
  obtain ⟨f, v, δ, low, high, top, hh⟩ := exists_isTopHeight W
  obtain ⟨f', v', low', high', hh', p, hp, hpt⟩ := exists_isTopHeight_saddle hh
  obtain ⟨H, hH, hg⟩ :=
    ImmersedCurves.BorderedFloer.exists_represents_of_isTopHeight hh' ψ hW
  exact ⟨H, hrep H hH, hg p hp hpt⟩

/-- **Nice diagrams of a manifold with sphere boundary.** -/
theorem exists_isNiceBordered {Z : PointedMatchedCircle 0} {φ : Z.Surface → Y}
    (h : IsBorderedManifold Z o φ) :
    ∃ H : AnalyticBorderedDiagram Z,
      H.Represents o φ ∧ H.IsAdmissible ∧ Gluing.IsNiceBordered H ∧ 1 ≤ H.genus := by
  obtain ⟨H, hH, hg⟩ := exists_represents_genus_pos h
  obtain ⟨N, -, A, r, hr, B, hx, hrN, hBr, hn⟩ := exists_betaCurves_isNice H
  refine ⟨_, ?_, isAdmissible_of_isNice hn, isNiceBordered_of_isNice hn, hg⟩
  exact hH.withBeta hr B.circle_spec hx B.connected (e := fun t : I => (A.map t).toHomeomorph)
    (A.contMDiff_map.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    A.map_zero (fun t x hx => A.map_eq_self t x (hrN hx)) fun j => (hBr j).symm

end FurtherProofs.BorderedSphere
