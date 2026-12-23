/-
The end of twisted curves at a weak splitting or shuffle, with the nearby maps covered.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleNearness
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleWiring
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.EmbeddedChart

/-!
# The end of twisted curves at a join or an odd shuffle

At an embedded twisted curve of index zero with a weak splitting or shuffle in the place of one set
of chords, a regular model whose deformations unfold the branch points and move the heights gives
one end of the maps of index one: the glued curves of matched zeros form a path, and every map of an
embedded curve with the old chords near that of the curve is on it.

## Main results

* `BorderedFloer.Isotopy.CurveModel.exists_isEndAt_double`: **the end**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis Function

noncomputable section

namespace BorderedFloer.Isotopy.CurveModel

open Strips Strips.Linear Strips.East Isotopy.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}

/-- Increasing heights of the same points, over each of which one lies, are the same. -/
private theorem heights_eq {X : Type} {E : Set X} {v : X → ℂ} {m : ℕ} {t t' : Fin m → ℝ}
    (ht : StrictMono t) (ht' : StrictMono t') (h : ∀ i, ∃ q ∈ E, v q = 1 + t i * Complex.I)
    (h' : ∀ q ∈ E, ∃ i, v q = 1 + t' i * Complex.I) : t = t' := by
  refine (ht.range_inj ht').1 (eq_of_subset_of_ncard_le (range_subset_iff.2 fun i => ?_) ?_)
  · obtain ⟨q, hq, he⟩ := h i
    exact (h' q hq).imp fun j hj => by simpa using congrArg Complex.im (hj.symm.trans he)
  · rw [ncard_range_of_injective ht.injective, ncard_range_of_injective ht'.injective]

variable {X : Type} [TopologicalSpace X] [cX : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι : Type} [Fintype ι]
  {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {l : ℕ}
  {τ : Finset (Fin (4 * k) × Fin (4 * k))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The end at a join or an odd shuffle.**  Let an embedded twisted curve with the chords
`ρs.set l τ`, `τ` a weak splitting or shuffle of `ρs[l]`, of index one less than that of `ρs`, carry
a model whose deformations unfold the branch points and move the heights, in which the derivative of
the equation is bijective, and Fredholm in the sections.  Then the maps near its tautological map
are one end. -/
theorem exists_isEndAt_double
    (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin (ρs.set l τ).length)) (hH : H.IsBirth)
    (hv : IsStripMap v Pm Pp) {Js : H.structuresSplitOver V} (hJs : J p₀ = Js.1) (hVo : IsOpen V)
    (hpV : H.puncture ∈ V) {Va : H.Surface → ℂ} (hVa : Isotopy.IsAngularField H Va)
    {hl : l < ρs.length} (hτ : IsWeakSplitting ρs[l] τ ∨ IsWeakShuffle ρs[l] τ)
    (hρs : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hchart : ∀ w : tautMaps H (Js.1 : H.StructureFamily) x y n ρs,
      ∃ Θ : OpenPartialHomeomorph (tautMaps H (Js.1 : H.StructureFamily) x y n ρs) ℝ,
        w ∈ Θ.source)
    (hc : H.IsCurve (Js.1 : H.StructureFamily) x y (ρs.set l τ) Pm Pp E u v)
    (hn : H.IsDomain Pm Pp u v n)
    {v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hv₀ : IsTautological H.1 Pm Pp u v v₀)
    (hindex : H.embeddedIndex x y n ρs = H.embeddedIndex x y n (ρs.set l τ) + 1)
    (hord : ∀ i, 2 ≤ M.data.order i)
    {t : Fin (ρs.set l τ).length → ℝ} (ht : StrictMono t)
    (hcentre : ∀ i, M.data.centre i = 1 + t i * Complex.I)
    (hE : ∀ q ∈ E, ∃ i, M.data.centre i = v q)
    (hsep : Pairwise fun i i' => Disjoint (closedBall (M.data.centre i) (M.data.bump i).rOut)
      (closedBall (M.data.centre i') (M.data.bump i').rOut))
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hcδ : c < δ)
    {ξ : (M.cover.system hv (M.isFrame hc.boundary hv)).sections p}
    (hξ : ∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hc.boundary hv)) p ξ.1 i) a‖ ≤ c)
    (hu : M.curve ξ.1 = u)
    (hread : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    {δ₁ η₁ : ℝ} (hδ₁ : 0 < δ₁) (hη₁ : 0 < η₁)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₁ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ₁ ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    {K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q)
    (hzero : M.structureEquation hv (M.isFrame hc.boundary hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
      (.id ℝ M.data.Parameter) Js (0, ξ) = 0)
    (hreg : Bijective (M.structureDeriv hv (M.isFrame hc.boundary hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
      (.id ℝ M.data.Parameter) Js (0, ξ)))
    (hF : ContinuousLinearMap.IsFredholm ((M.structureDeriv hv (M.isFrame hc.boundary hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
      (.id ℝ M.data.Parameter) Js (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ M.data.Parameter _))) :
    ∃ N L, Orbits.IsEndAt (M := Orbits.timed (tautMaps H (Js.1 : H.StructureFamily) x y n ρs))
      (v₀.prodMk Orbits.clock) N L := by
  have hlt : l < (ρs.set l τ).length := by rwa [List.length_set]
  have hcov : ∀ q ∈ E, ∃ i, v q = 1 + t i * Complex.I := fun q hq =>
    (hE q hq).imp fun i hi => hi.symm.trans (hcentre i)
  have hsur : ∀ i, ∃ q ∈ E, v q = 1 + t i * Complex.I := fun i =>
    (exists_centre_east hc hE i).imp fun q hq => ⟨hq.1, hq.2.trans (hcentre i)⟩
  obtain ⟨t₁, ht₁, hcov₁, hiff, -⟩ := (isSimpleCurve_of_isCurve hc).exists_chords_iff
  obtain rfl := heights_eq ht ht₁ hsur hcov₁
  have hex := exists_nearby_matched (p := p) hl hlt M hH hc hn hv₀ hVo hpV hVa Js.2 hJs.symm hτ
    hindex hord ht hcentre hsep hcov hiff
  obtain ⟨R₀, hR₀, hnear⟩ := hex
  refine M.exists_isEndAt_of_set hv hJs (hVo.mem_nhds hpV) hVa hτ hρs hchart hc hn hv₀ hindex hp hp'
    hδ hcδ hξ hu hK hKeq hzero hreg hR₀ fun t' lab i₀ D cs ht' hlab hch hi₀ hR hD hpair U hU => ?_
  obtain rfl := heights_eq ht ht' hsur fun q hq => ⟨_, (hch ⟨q, hq⟩).1⟩
  obtain rfl : i₀ = ⟨l, hlt⟩ := Fin.ext hi₀
  have hchord : ∀ b, H.HasChord u (D.puncture b) (cs b) := fun b => by
    obtain ⟨hb, he⟩ := hpair b
    simpa [he] using (hch ⟨_, hb⟩).2
  exact hnear D hR hD hchord hv hc.boundary hδ₁ hη₁ hclose hp hp' _ ξ hread
    (hcδ.trans_le hδ.le_radius) hξ hzero hF U hU

end BorderedFloer.Isotopy.CurveModel
