/-
The end at a collision of two levels of a twisted curve, from a regular model.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.ChordsOfImage
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.MovingEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.PathEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsLevel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsRay
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.EmbeddedChart

/-!
# The end at a collision from a regular model

At a twisted curve of index zero with two neighbouring sets of chords of a sequence of index one
replaced by their join, a model in which the equation is regular splits the level of the join.  The
zeros with offsets are a path of maps; where late nearby maps with the chords of the sequence are
maps of nearby zeros, the maps near that of the curve are one end.

## Main results

* `BorderedFloer.Isotopy.CurveModel.exists_isEndAt_collision`: **the end at a collision**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis Function BorderedFloer.Strips

noncomputable section

namespace BorderedFloer.Isotopy

/-- Two increasing sequences of heights of one curve, each level carrying a point, are equal. -/
private theorem heights_eq {X : Type*} {v : X → ℂ} {E : Set X} {m : ℕ} {t t' : Fin m → ℝ}
    (ht : StrictMono t) (ht' : StrictMono t') (h : ∀ i, ∃ q ∈ E, v q = 1 + t i * Complex.I)
    (h' : ∀ q ∈ E, ∃ i, v q = 1 + t' i * Complex.I) : t = t' := by
  have hsub : range t ⊆ range t' := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨q, hq, hvq⟩ := h i
    obtain ⟨j, hj⟩ := h' q hq
    exact ⟨j, by simpa using congrArg Complex.im (hj.symm.trans hvq)⟩
  refine StrictMono.range_inj ht ht' |>.1 (Set.eq_of_subset_of_ncard_le hsub ?_ (finite_range _))
  rw [Set.ncard_range_of_injective ht.injective, Set.ncard_range_of_injective ht'.injective]

namespace CurveModel

open Linear East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {Js : H.StructureFamily} {x y : H.Generator} {n₀ : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {l : ℕ}
  {L : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι : Type} [Fintype ι]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin L.length)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G}

/-- **The end at a collision.**  Let a model with the levels of a twisted curve of index zero, with
the join of two neighbouring sets in place of them in a strongly boundary monotone sequence of index
one, be regular.  If in every split of the level late nearby maps are maps of nearby zeros, the maps
near that of the curve are one end. -/
theorem exists_isEndAt_collision (he : Topology.IsEmbedding e)
    (hc : H.IsCurve Js x y L Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hJ₀ : J p₀ = Js)
    (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs) (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hone : H.embeddedIndex x y n₀ ρs = 1) (hl : l + 1 < ρs.length)
    (hL : L = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2))
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H.1 Pm Pp u v w) (hn₀ : H.IsDomain Pm Pp u v n₀)
    (hend : (l, w) ∈ H.collisionEnds Js x y n₀ ρs)
    {t : Fin L.length → ℝ} (ht : StrictMono t)
    (hcentre : ∀ j, M.data.centre j = 1 + t j * Complex.I)
    (hsep : Pairwise fun j j' => Disjoint (closedBall (M.data.centre j) (M.data.bump j).rOut)
      (closedBall (M.data.centre j') (M.data.bump j').rOut))
    (hE : ∀ q ∈ E, ∃ j, M.data.centre j = v q)
    (hp : 2 < p) (hp' : p ≠ ⊤) {r c : ℝ} (hr : M.IsChangeRadius r) (hcr : c < r)
    {ξ : (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p}
    (hξ : ∀ i a, ‖CR.rep (combine (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) p ξ.1 i) a‖ ≤ c)
    (hu : M.curve ξ.1 = u)
    {K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q)
    (hdom : ((0 : M.data.Parameter), ξ) ∈ M.structureDomain (p := p)
      (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
      (ContinuousLinearMap.id ℝ M.data.Parameter))
    (hzero : M.structureEquation (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
      (SourceCover.isFrame_valueFrame (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hK) hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ) = 0)
    (hreg : Bijective (M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
      (SourceCover.isFrame_valueFrame (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hK) hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ)))
    (hchart : ∀ w : tautMaps H Js x y n₀ ρs,
      ∃ Φ : OpenPartialHomeomorph (tautMaps H Js x y n₀ ρs) ℝ, w ∈ Φ.source)
    (hnear : ∀ (hlL : l < L.length) (S : East.LevelSplit M (t ⟨l, hlL⟩))
      (pt md tp : X → Fin (4 * k)),
      S.IsSplitAlong (ρs[l]'(l.lt_succ_self.trans hl)) (ρs[l + 1]'hl) pt md tp →
      ∀ wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
      (∀ n, wn n ∈ tautMaps H Js x y n₀ ρs) → Tendsto wn atTop (𝓝 w) →
      ∃ (d : ℕ → ℝ) (e : ℕ → M.data.Parameter ×
          (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
            (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p),
        Tendsto d atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 (0, ξ)) ∧
        ∀ᶠ n in atTop, 0 < d n ∧
          S.SolvesEquations (isSimpleCurve_of_isCurve hc).isStripMap hc.boundary ![0, d n]
            ((p₀, (e n).1), (e n).2.1) ∧
          IsTautological H.1 Pm Pp (S.splitCurve ![0, d n] (e n).2.1)
            (M.data.deform (e n).1) (wn n)) :
    ∃ N R, Orbits.IsEndAt (M := Orbits.timed (tautMaps H Js x y n₀ ρs)) (w.prodMk Orbits.clock)
      N R := by
  let := he.comapMetricSpace
  have hlL : l < L.length := by
    rw [hL]
    simp
    omega
  have ⟨_, hcard, hindex, hwL⟩ := hend
  obtain ⟨t₁, lab, ht₁, hlab, hch⟩ := hc.chords
  have hlevel := exists_centre_east hc hE
  obtain rfl : t = t₁ := heights_eq ht ht₁ (fun j => (hlevel j).imp fun q hq =>
    ⟨hq.1, hq.2.trans (hcentre j)⟩) fun q hq => ⟨_, (hch ⟨q, hq⟩).1⟩
  obtain ⟨S, pt, md, tp, hS, hray⟩ := East.exists_isSplitAlong (n := n₀) M hm hl
    (hL ▸ hc) hV hJ hcard L hL ht hlab hch hlL (by rw [hone, hindex]; norm_num)
  obtain ⟨T, a, ha, hcont, hT0, hmem, hinj, hcov⟩ := East.LevelSplit.exists_collisionPath
    (M := M) S hc hV hJ hJ₀ hl hS hne hray hL ht hlab hch hlL rfl hn₀ hw (c₀ := ⟨l, hlL⟩)
    (hcentre _) hsep hp hp' hr hcr hξ hu hK hKeq hdom hzero hreg (hnear hlL S pt md tp hS)
  refine Orbits.exists_isEndAt_of_path hchart (fun hw' => ?_) ha hcont hT0 hmem hinj hcov
  have h := congrArg List.length (eq_of_mem_tautMaps hw' hwL).1
  simp at h
  omega

end CurveModel

end BorderedFloer.Isotopy
