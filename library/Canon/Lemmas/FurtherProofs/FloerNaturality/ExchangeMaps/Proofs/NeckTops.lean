/-
Top generators after stabilisation.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckProducts
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.IsReference
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.Proofs.TorsionGuards
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinAdmissible
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinNecks
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelAdmissible
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.GuardedBounds

/-!
# Top generators after stabilisation

If an admissible diagram has a top generator, then so has a diagram on the surface sewn to a torus:
the old circles, with one coordinate circle of the torus more in each family. A third family,
related to the upper one, gives the crossing of the torus by which the neck is entered.

## Main results

* `FurtherProofs.FloerNaturality.HasTopClass.exists_modelDiagram`.
* `FurtherProofs.FloerNaturality.exists_modelDiagram_of_triple`: the same for other properties.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Manifold3
open FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper)
open scoped NNReal ENNReal

noncomputable section

namespace FurtherProofs

open NeckTriangles

namespace FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Top generators after stabilisation** of the outer pair of a triple. -/
theorem HasTopClass.exists_modelDiagram_triple {D : MultiDiagram 3} {m : Fin D.k} (hk : D.k = 1)
    (hD : D.IsAdmissible) (hT : FurtherTheory.FloerNaturality.IsBlock D {1, 2})
    (ht : HasTopClass (D.pair 0 2 (by decide)) m) :
    ∃ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source (circleSet (D.curve 0) ∪ circleSet (D.curve 2) ∪
        range D.w)),
      (modelDiagram (D.pair 0 2 (by decide)) c hc hdis).IsAdmissible ∧
        HasTopClass (modelDiagram (D.pair 0 2 (by decide)) c hc hdis) m := by
  -- a regular path with a top generator
  obtain ⟨Z, r, hr⟩ := ht
  obtain ⟨Δ₀⟩ := nonempty_multiAnalyticData D
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData (MarkedSurface.refl D.Surface) Δ₀)
    (show (0 : Fin 3) ≠ 2 by decide)
  have hord := hasDomainOrder_of_hasDomainGuard m (show (0 : Fin 3) ≠ 2 by decide)
    (hasDomainGuard_of_isAdmissible hk m (by decide) hD le_rfl ∅ subset_rfl)
  obtain ⟨θ, hθ⟩ := HasTop.of_marked (D := D.pair 0 2 (by decide)) hk hord r
    ⟨Δ₀.pairData 0 2 (by decide), lowPathOf _ hR⟩ hr
  let Δ : MultiAnalyticData D := markedMultiData (MarkedSurface.refl D.Surface) Δ₀
  have hR : Δ.IsRegularPath 3 0 2 (by decide) R := hR
  -- a long neck
  obtain ⟨N, hN, hN'⟩ := exists_lowBounds_torsion hk m hT hD
  obtain ⟨P, hP⟩ := exists_regularPath Δ (show (1 : Fin 3) ≠ 2 by decide)
  obtain ⟨T, J, K, S, B, C, O, hT, -, rfl, -, hev⟩ := exists_thinNecks Δ hk hN hN' hP hR
  obtain ⟨ρ, hev⟩ := hev.exists
  obtain ⟨t, hρ, χ, c, hc, hdis, β, Δ', J', K', Θ, h, hd, -⟩ := hev.exists
  have hcount := eventually_hasCountsAbove h hd hT.hasSimpleDiscs hT.hasOldDiscs hk hρ.le
    (i := 0) (j := 2) (by decide) hN' (hT.neg_one_le_discIndex 0 2)
    (fun x hx y hxy => (isClassClosed_torsionGenerators m (by decide) x y hxy).1 hx) m
  obtain ⟨R', hR', hc'⟩ := ((frequently_isRegularPath Δ' (by decide)
    (h.path 0 2 (by decide))).and_eventually hcount).exists
  obtain ⟨r, hr, hr'⟩ := hT.exists_crossing (i := 0) (by decide)
  obtain ⟨τ, hτ⟩ := hT.exists_isCrossingDegree_of_lt (i := 0) (j := 2) (by decide)
  have htop := hasTopClass_of_isRegularPath hR' ⟨_,
    hc'.isTopGenerator_of_eq hT.hasOldDiscs hk (by decide) hτ hr hr' hθ⟩
  clear hcount hc' hd h hr hr' hR'
  obtain ⟨a, q, p, h0, h1, hq, rfl⟩ := hT.exists_eq
  exact ⟨c, hc, disjoint_pair hdis (by decide), (isAdmissible_modelMultiDiagram hc hdis _ hD
    (isAdmissible_thinDiagram h0 h1 hq)).pair (i := 0) (j := 2) (by decide), htop⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Stabilisation keeps a property of diagrams if it does so for the outer pair of each triple whose
upper families have the same windings. -/
theorem exists_modelDiagram_of_triple {Q : ∀ E : PointedDiagram, Fin E.k → Prop}
    (hQ : ∀ {D : MultiDiagram 3} {m : Fin D.k}, D.k = 1 → D.IsAdmissible →
      FurtherTheory.FloerNaturality.IsBlock D {1, 2} → Q (D.pair 0 2 (by decide)) m →
        ∃ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
          (hdis : Disjoint (c.coord 0).source (circleSet (D.curve 0) ∪ circleSet (D.curve 2) ∪
            range D.w)), (modelDiagram (D.pair 0 2 (by decide)) c hc hdis).IsAdmissible ∧
              Q (modelDiagram (D.pair 0 2 (by decide)) c hc hdis) m)
    {E : PointedDiagram} {m : Fin E.k} (hk : E.k = 1) (hE : E.IsAdmissible) (ht : Q E m) :
    ∃ (c : BoundaryCoordinates E.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source (circleSet E.lower ∪ circleSet E.upper ∪ range E.w)),
      (modelDiagram E c hc hdis).IsAdmissible ∧ Q (modelDiagram E c hc hdis) m := by
  have hu := isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_upper E) m
  obtain ⟨r, hr, her⟩ := exists_isReference hk m (c := ![E.lower, E.upper])
    (Fin.forall_fin_two.2 ⟨isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_lower E) m, hu⟩)
    hu
  have hM : ∀ i : Fin 2, ∃ j, (twoFamilies E).curve i = (![E.lower, E.upper] : _ → _) j := fun i =>
    ⟨i, rfl⟩
  let D := ((twoFamilies E).addFamily (hr.isFurtherFamily (M := twoFamilies E) hk hM)).face
    ![0, 2, 1] (by decide) (by decide)
  have hD : D.IsAdmissible :=
    isAdmissible_face (hr.isAdmissible hk hM (isAdmissible_twoFamilies hE)) _ _
  have hw : windingSpan (range (range ∘ D.curve 1)) = windingSpan (range (range ∘ D.curve 2)) :=
    (FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies her).symm
  refine hQ (D := D) hk hD ?_ ht
  rintro a (rfl | rfl) b (rfl | rfl)
  exacts [rfl, hw, hw.symm, rfl]

/-- **Top generators after stabilisation.** -/
theorem HasTopClass.exists_modelDiagram {E : PointedDiagram} {m : Fin E.k} (hk : E.k = 1)
    (hE : E.IsAdmissible) (ht : HasTopClass E m) :
    ∃ (c : BoundaryCoordinates E.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source (circleSet E.lower ∪ circleSet E.upper ∪ range E.w)),
      (modelDiagram E c hc hdis).IsAdmissible ∧ HasTopClass (modelDiagram E c hc hdis) m :=
  exists_modelDiagram_of_triple (fun hk hD hT ht => ht.exists_modelDiagram_triple hk hD hT) hk hE ht

end FloerNaturality

end FurtherProofs
