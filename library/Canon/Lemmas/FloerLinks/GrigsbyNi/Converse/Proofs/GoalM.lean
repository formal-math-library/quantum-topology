/-
Lemmas only: a sheet of bounded complexity bounds the double grading of a link.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Irreducible
import Canon.Lemmas.FloerLinks.Detection.Proofs.LinkStarts
import Canon.Lemmas.FloerLinks.Detection.SplitOfFree
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.CutEdge
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.LeastSheet
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.RoundedEuler
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.StartCount
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.StartHalves

/-!
# A sheet bounds the grading

Granted the lattice hierarchy and covering paths, a link of at least two components that is not
split and has an exterior with a sheet of complexity at most `a` has double grading at most
`a + l` in every layered presentation: the least sheet gives a start whose two counts add up to
twice its Euler characteristic.

## Main results

* `FloerLinks.GrigsbyNi.doubleGrading_le_of_eulerBound`
-/

noncomputable section

open Set Metric Canon Canon.Sutured Grid Grid.Cubical
open scoped Manifold ContDiff
open FloerLinks.Detection FloerLinks.Lattice

namespace FloerLinks.GrigsbyNi

/-- **A sheet bounds the grading.**  For a link of at least two components that is not split, a
sheet of complexity at most `a` in an exterior bounds the double grading of every layered
presentation by `a + l`. -/
theorem doubleGrading_le_of_eulerBound (hpass : PassesToParents)
    (hexact : FinishedRegionsExact) (hkeep : FinishedRegionsPersist)
    (hcover : SampledChainsCover)
    {l : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hl : 2 ≤ l) (hs : ¬ IsSplit L) (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {E : Piece SphereThree} {φ : SphereThree → ℂ} (hX : IsLinkExterior L T.circleTube E φ)
    {a : ℕ} (ha : Manifold3.DoubleSum.EulerBound (Manifold3.DoubleSum.sheet E.height φ) a)
    (Q : LayeredPresentation L) : Q.doubleGrading ≤ a + l := by
  have hW := spheresBoundBalls_complement_of_not_split (zero_lt_two.trans_le hl) hs
  obtain ⟨φ', hX', hstep, c, hc, hca⟩ := hX.exists_isLinkExterior_isStepSheet_of_eulerBound hW ha
  obtain ⟨W, h₀, hE₀, hf₀, hne, hsub, hr, ⟨ε, hadm, hW₀⟩, N, P, σ, c₀, hst⟩ :=
    hX'.exists_isSignedStart hl hT hW hstep
  have hedge : HasEulerChar W.edge (2 * c) := hW₀ ▸ hX'.hasEulerChar_cutEdge hadm hc
  obtain ⟨κ, e, hm⟩ := hst.model
  obtain ⟨hstart, S, next, hcurve, -, hb⟩ := hst.twoSided.exists_isSampledStart_signedLayout
    hst.layered hst.pos hst.nonempty hst.mixed hst.notMem hst.outside hst.model hst.product
  have hchain : ∀ u w, interfaceChain P σ u w = curveChain S next u w := fun u w =>
    (sum_level_zero_signedLayout P σ u w).symm.trans (hb u w)
  have hcount : ((((outerFaces P).biUnion squareVertices).card : ℤ) - (outerFaces P).card) =
      2 * c :=
    (hst.twoSided.hasEulerChar_frontier_roundedSide hst.pos hm.pos hm.le_one hst.notMem
      hst.outside).unique
      (sheets_signedLayout (P := P) (σ := σ) ▸ hm.hasEulerChar_frontier hedge)
  refine doubleGrading_le_of_sampledStart hpass hexact hkeep hcover (zero_lt_two.trans_le hl) hs
    h₀ hE₀ hf₀ hne hsub hr hst.twoSided hst.layered hst.mixed hst.notMem hstart hcurve hb
    (hst.isCurveOf S next hcurve hchain) ?_ hca Q
  rw [hst.twoSided.firstLevelCount_add hst.layered hcurve hchain]
  exact_mod_cast hcount

end FloerLinks.GrigsbyNi

end
