/-
Sequences of surgery steps through diagrams of three-manifolds.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.StabilisedSurgery
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.MOV.Proofs.KnotDiagramSide

/-!
# Sequences of surgeries

A sequence of surgeries on knots, each of which is a surgery step between some diagrams of the two
manifolds, is a sequence of surgery steps which starts at a stabilisation of any given diagram of
the first manifold: the diagrams in between are stabilised until they agree.

## Main definitions

* `FurtherProofs.RibbonDiagrams.IsSurgeryChain k D D'`: `k` surgery steps lead from `D` to `D'`
  through diagrams of connected three-manifolds.

## Main results

* `FurtherProofs.RibbonDiagrams.exists_isStabilisedLevel_isBasedDiagramOf`: a diagram of a
  manifold has stabilisations which are diagrams of the manifold.
* `FurtherProofs.RibbonDiagrams.exists_isSurgeryChain_cons`: one more surgery.
-/

noncomputable section

open Set Function Topology Metric Canon
open scoped Manifold ContDiff

namespace FurtherProofs.RibbonDiagrams

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Stab

variable {M N : BordismB.ClosedOrientedManifold 3} {D D' D₁ D₁' E : PointedDiagram} {k r : ℕ}

/-- The diagram has one basepoint and is a diagram of the connected manifold `M`. -/
def IsBasedDiagramOf (M : BordismB.ClosedOrientedManifold 3) (D : PointedDiagram) : Prop :=
  ConnectedSpace M.carrier ∧ D.k = 1 ∧ D.IsDiagramOf M.orientation

/-- A stage at a side is a diagram of the manifold. -/
theorem isBasedDiagramOf_diagram [ConnectedSpace M.carrier] (A : Stage M.toOther)
    (hA : IsSide A.side) : IsBasedDiagramOf M A.diagram :=
  ⟨inferInstance, A.k_eq_one, _, _, A.map, A.isComplexHeegaardDiagram hA⟩

/-- **A diagram of a manifold has a stabilisation which is a diagram of the manifold.** -/
theorem exists_isStabilisedLevel_one (hD : IsBasedDiagramOf M D) :
    ∃ E, IsBasedDiagramOf M E ∧ IsStabilisedLevel 1 D E := by
  obtain ⟨hc, hk, H₁, H₂, ι, h⟩ := hD
  obtain ⟨ψ, hψ, hinj, z, ho, hK⟩ := exists_isKnotDiagram_smallUnknot hk h
  obtain ⟨Φ, hΦ, hU, hpl⟩ := DInvariant.FloerAnalysis.MOV.exists_isotopic_isKnotSide_isKnotPlaced
    (M := M.toOther) hk h hK
  have hKs := (smallUnknot ψ hψ hinj).isSmoothEmbedding_toCircle 0
  -- the diagram placed for a small unknot
  obtain ⟨A, -, ⟨hAU, y, hA⟩, -, hj⟩ :=
    (Stage.isInvariant_isAdmissible (M := M.toOther)).exists_carried_atKnot
      (A := Stage.ofDiagram hk h)
      (Q := fun _ => True) (r := fun X Y => AreLevel X.diagram Y.diagram)
      (fun X Y h => areLevel_of_isCarried_or_isCircleStep h)
      (fun _ _ => trivial) (fun _ _ => trivial) trivial hΦ hU hpl
  have hlevel : AreLevel D A.diagram := by
    suffices key : ∀ X, Relation.ReflTransGen
        (fun X Y : Stage M.toOther => AreLevel X.diagram Y.diagram ∧ True) (Stage.ofDiagram hk h) X →
        AreLevel D X.diagram from key _ hj
    intro X hX
    induction hX with
    | refl => exact .refl D
    | tail _ hs ih => exact ih.trans hs.1
  -- bent off the unknot and its circles
  obtain ⟨V, hV⟩ := hU.exists_bendOff hKs.isEmbedding.continuous
  obtain ⟨V', ψ', hψ', hl, hu, hm, x, l, hx, hxR⟩ := exists_clearBend hKs.isEmbedding hU hV hA
  have hwy : Disjoint ψ'.source (A.map '' (range A.diagram.w ∪ y)) := by
    rw [← hA.inter_eq]
    exact hψ'.2.2.2.2.mono_right inter_subset_left
  have hU' := hU.of_isBendOff hKs (isBendOff_iff_exists_isBendChart.2 ⟨ψ', hψ'⟩)
  obtain ⟨N, -, hN⟩ := hU
  obtain ⟨Q, e', q, φ, hq, hk', hQ, hst, hmap, hQw, hfix, -⟩ :=
    exists_stabilisation hN.isFlowMovable hψ' hA.toIsPlaced hl hu (z := ∅)
      (by rw [union_empty]; exact hwy.mono_right (image_mono subset_union_left))
  have hplaced := hA.of_isBendChart hKs.isEmbedding.continuous hψ' hk' hQ hQw fun x hx =>
    (hfix x fun hs => absurd hs hx).2
  have hnear : IsNearStabilisation A.diagram Q :=
    ⟨q, φ, l, hmap, hQw.symm, hA.isEmbedding.injective (hx.trans hq.symm) ▸ hxR⟩
  refine ⟨Q, isBasedDiagramOf_diagram (hplaced.stage hU'.isOpen) hU'.isSide, ?_⟩
  exact IsStabilisedLevel.congr (r := 1) A.k_eq_one ⟨Q, hnear, .refl Q⟩ hlevel.symm (.refl Q)

/-- **A diagram of a manifold has stabilisations which are diagrams of the manifold**, any number
of times. -/
theorem exists_isStabilisedLevel_isBasedDiagramOf (r : ℕ) (hD : IsBasedDiagramOf M D) :
    ∃ E, IsBasedDiagramOf M E ∧ IsStabilisedLevel r D E := by
  induction r with
  | zero => exact ⟨D, hD, .refl D⟩
  | succ r ih =>
    obtain ⟨E, hE, hr⟩ := ih
    obtain ⟨F, hF, h⟩ := exists_isStabilisedLevel_one hE
    exact ⟨F, hF, add_comm r 1 ▸ hr.add hD.2.1 h⟩

/-- Surgery steps, `k` of them, lead from `D` to `D'` through diagrams of connected
three-manifolds. -/
def IsSurgeryChain : ℕ → PointedDiagram → PointedDiagram → Prop
  | 0, D, D' => AreLevel D D'
  | k + 1, D, D' => ∃ E, IsSurgeryStep D E ∧ (∃ N, IsBasedDiagramOf N E) ∧ IsSurgeryChain k E D'

/-- Only the ends up to level diagrams matter. -/
theorem IsSurgeryChain.congr (h : IsSurgeryChain k D D') (hD : AreLevel D₁ D)
    (hD' : AreLevel D' D₁') : IsSurgeryChain k D₁ D₁' := by
  induction k generalizing D D₁ with
  | zero => exact hD.trans (AreLevel.trans h hD')
  | succ k ih =>
    obtain ⟨E, hs, hN, h⟩ := h
    exact ⟨E, hs.congr hD (.refl E), hN, ih h (.refl E)⟩

/-- **One more surgery.**  Given a surgery step between diagrams of `M` and `N` and, from a
stabilisation of each diagram of `N`, a sequence of `k` surgery steps to a diagram of `M'`, there
is a sequence of `k + 1` of them from a stabilisation of each diagram of `M`. -/
theorem exists_isSurgeryChain_cons {M' : BordismB.ClosedOrientedManifold 3} {A B : PointedDiagram}
    (hA : IsBasedDiagramOf M A) (hB : IsBasedDiagramOf N B) (hAB : IsSurgeryStep A B)
    (hN : ∀ D, IsBasedDiagramOf N D →
      ∃ r D' E, IsStabilisedLevel r D D' ∧ IsSurgeryChain k D' E ∧ IsBasedDiagramOf M' E)
    (hD : IsBasedDiagramOf M D) :
    ∃ r D' E, IsStabilisedLevel r D D' ∧ IsSurgeryChain (k + 1) D' E ∧ IsBasedDiagramOf M' E := by
  have := hD.1
  obtain ⟨r, s, F, hr, hs⟩ := exists_common_stabilisation (M := M.toOther) hD.2.1 hD.2.2
    hA.2.1 hA.2.2
  obtain ⟨B', hB', hsB⟩ := exists_isStabilisedLevel_isBasedDiagramOf s hB
  have hstep : IsSurgeryStep F B' := hAB.isStabilisedLevel hA.2.1 hs hsB
  obtain ⟨t, D', E, ht, hc, hE⟩ := hN B' hB'
  obtain ⟨B'', hB'', htB⟩ := exists_isStabilisedLevel_isBasedDiagramOf t hB'
  have hkF : F.k = 1 := hr.k_eq.symm.trans hD.2.1
  obtain ⟨F', hF'⟩ := exists_isStabilisedLevel t hkF
  exact ⟨t + r, F', E, hr.add hD.2.1 hF', ⟨B'', hstep.isStabilisedLevel hkF hF' htB, ⟨N, hB''⟩,
    hc.congr (htB.areLevel hB'.2.1 (.refl _) ht) (.refl E)⟩, hE⟩

end FurtherProofs.RibbonDiagrams

end
