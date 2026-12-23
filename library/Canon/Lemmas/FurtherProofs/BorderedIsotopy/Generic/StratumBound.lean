/-
Generic structures have no twisted simple curves of small index.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.EquationFredholm
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.StratumCover
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.StratumModel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.StratumPiece
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Index.CentreIndex
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.CurveBelowRadius
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.ModelSurjectivity

/-!
# The index of twisted simple curves of a generic structure

For the structures of a dense countable intersection of open sets every twisted simple curve with
non-empty sets of chords that is not made of trivial strips has index, less twice its defect, at
least zero, and at least one if the twist does not depend on the height: otherwise it would lie in a
stratum of smaller index, which pieces of small zeros empty.

## Main results

* `BorderedFloer.Isotopy.exists_isGδ_dense_levelWeight`: the bound.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : Set H.Surface}
  {W : H.Surface → ℂ}

namespace CurveModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι : Type} [Fintype ι] {t : StratumType H.1}
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin t.chords.length)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The piece at the section of a curve**, on the parameters of its stratum. -/
theorem exists_stratumPiece_of_section (K : H.structuresSplitOver V)
    (h : IsSimpleCurve H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) t.bottom t.top t.chords Pm Pp E
      u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H.1 Pm Pp u v w) (ht : IsInStratum H.1 t u v)
    (hD : range M.data.value = criticalValues v) (hV : V ∈ 𝓝 H.puncture)
    (hne : ∀ ρ ∈ t.chords, ρ.Nonempty) (hord : ∀ i, 2 ≤ M.data.order i)
    {s : Fin t.chords.length → ℝ} (hs : StrictMono s)
    (hcentre : ∀ l, M.data.centre l = 1 + s l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L')
    (ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p)
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    (hdom : ((0 : M.data.Parameter), ξ.1) ∈ gluedDomain
      (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) M.params
      fun _ => M.radius)
    {T : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p →L[ℝ]
      (M.cover.system h.isStripMap hL').values p}
    (hw₀ : ((0 : M.data.stratumParameters), ξ) ∈ M.structureDomain h.isStripMap
      (M.isFrame h.boundary h.isStripMap) M.data.stratumParameters.subtypeL)
    (hT : (M.structureDeriv h.isStripMap (M.isFrame h.boundary h.isStripMap) hL' hp'
      M.data.stratumParameters.subtypeL K (0, ξ)).comp (ContinuousLinearMap.inr ℝ _ _) = T)
    (hF : IsFredholm T) {c : ℤ}
    (hc : c = 0 ∨ c = 1 ∧ ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a)
    (hlt : T.toLinearMap.index + Module.finrank ℝ M.data.Parameter < c)
    {m₀ : ℕ} (Y₀ : Fin m₀ → DirectionOf H.1 V)
    (hsurj : ∀ l, ∃ (c : Fin m₀ → ℝ)
      (θ : M.data.stratumParameters ×
        (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p),
      M.structureDeriv h.isStripMap (M.isFrame h.boundary h.isStripMap) hL' hp'
          M.data.stratumParameters.subtypeL K (0, ξ) θ +
        ∑ i, c i • M.structureDirection h.isStripMap (M.isFrame h.boundary h.isStripMap) hL'
          hp' M.data.stratumParameters.subtypeL (Y₀ i) K (0, ξ) = l) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ J, ∀ η ∈ piece J, ∃ Ys : Finset (DirectionOf H.1 V), ∃ N' ∈ 𝓝 η,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H.1 V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece J ∩ N',
          TR.IsNullSingularAt piece Reg (directionFamily J Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V ×
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (K, w),
        (∀ η ∈ piece q.1, Reg q.1 η) →
          q.2 ∉ stratumMaps H t (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have hTη : ∀ η, M.structureDeriv h.isStripMap (M.isFrame h.boundary h.isStripMap) hL' hp'
      M.data.stratumParameters.subtypeL K (0, ξ) (0, η) = T η := fun η => DFunLike.congr_fun hT η
  have := hF.finite_ker
  obtain ⟨Φ, hcover⟩ := M.exists_stratum_cover K h hw ht hD hV hne hord hs hcentre hsep hE hδ hη₀
    hclose hp hp' hL' ξ hξ hdom T
    (fun η => by
      rw [← hTη η]
      exact (M.coe_structureDeriv (ℓ := M.data.stratumParameters.subtypeL) hp K hw₀ (0, η)).trans
        (by simp [sectionIncl]))
    hF.isClosed_range
  have hfin := M.data.finrank_stratumParameters_le
  exact M.exists_stratumPiece h.isStripMap (M.isFrame h.boundary h.isStripMap) hL' hp'
    M.data.stratumParameters.subtypeL hp t K hw₀ hT hF hc (by omega) Y₀
    hsurj Φ hcover

end CurveModel

namespace CurveModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ} {ι : Type}
  [Fintype ι] {t : StratumType H.1} {K : H.structuresSplitOver V}
  (M : CurveModel H V (fun _ : ℝ => K.1) univ 0 u v Pm Pp E ι (Fin t.chords.length))
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The piece of a model whose index at the centre is small.** -/
theorem exists_piece_of_centre_index
    (h : IsSimpleCurve H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) t.bottom t.top t.chords Pm Pp E
      u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H.1 Pm Pp u v w) (ht : IsInStratum H.1 t u v)
    (hD : range M.data.value = criticalValues v) (hV : V ∈ 𝓝 H.puncture)
    (hVc : closure V ⊆ H.endChart.source)
    (hne : ∀ ρ ∈ t.chords, ρ.Nonempty) (hord : ∀ i, 2 ≤ M.data.order i)
    {s : Fin t.chords.length → ℝ} (hs : StrictMono s)
    (hcentre : ∀ l, M.data.centre l = 1 + s l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    {δ η₀ : ℝ} (hδ : M.IsChangeRadius δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ / 2 ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    (hp : 2 < p) (hp' : p ≠ ⊤) {c : ℤ}
    (hc : c = 0 ∨ c = 1 ∧ ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a)
    (hindex₀ : ∀ hL₀ : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre)
        (M.valueStructure (0 : Fin M.cover.size → TR.StripSections 1 p))),
      ((M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).operator
        (M.cover.system h.isStripMap hL₀) p
        (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
        (M.cover.cutoff h.isStripMap hL₀)
        (M.operatorLead (0 : Fin M.cover.size → TR.StripSections 1 p))
        (M.operatorZero h.isStripMap h.boundary
          (0 : Fin M.cover.size → TR.StripSections 1 p))).toLinearMap.index +
        Module.finrank ℝ M.data.Parameter < c) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ J, ∀ η ∈ piece J, ∃ Ys : Finset (DirectionOf H.1 V), ∃ N' ∈ 𝓝 η,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H.1 V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece J ∩ N',
          TR.IsNullSingularAt piece Reg (directionFamily J Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V ×
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (K, w),
        (∀ η ∈ piece q.1, Reg q.1 η) →
          q.2 ∉ stratumMaps H t (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  obtain ⟨ξ, hu, hdec, hpatch, hread, hdom₀, hdom⟩ :=
    M.exists_section_below_radius h K.2 hδ hη₀ hclose hp hp'
  obtain ⟨hL₀, -⟩ := M.exists_branchedSystem h.isStripMap h.boundary hord h.ncard_bot hp hp'
  obtain ⟨hL', hw₀, hT, hF, hindex⟩ := M.exists_isFredholm_structureDeriv h.isStripMap h.boundary
    M.data.stratumParameters.subtypeL hp hp' hδ ξ hdec (half_lt_self hδ.pos)
    (fun i q hq => (hpatch i q hq).2) hdom hL₀
  obtain ⟨m₀, Y₀, hsurj⟩ := M.exists_directions_surjective M.data.stratumParameters.subtypeL h
    rfl hVc hp hp' hδ ξ hu hdec (fun i q hq => (hpatch i q hq).2) hread hdom hL'
  exact M.exists_stratumPiece_of_section K h hw ht hD hV hne hord hs hcentre hsep hE hδ.pos hη₀
    (fun i hi q hq => ⟨(hclose i hi q hq).1, (hclose i hi q hq).2.1, fun z hz =>
      ⟨((hclose i hi q hq).2.2 z hz).1, ((hclose i hi q hq).2.2 z hz).2.1,
        ((hclose i hi q hq).2.2 z hz).2.2.1.trans (half_lt_self hδ.pos),
        ((hclose i hi q hq).2.2 z hz).2.2.2⟩⟩)
    hp hp' hL' ξ (fun i q hq => (hpatch i q hq).1) hdom₀ hw₀ hT hF hc
    ((congrArg (fun z : ℤ => z + (Module.finrank ℝ M.data.Parameter : ℤ)) hindex).trans_lt
      (hindex₀ hL₀)) Y₀ hsurj

end CurveModel

/-- **The piece at a curve of small index.** -/
theorem exists_piece_of_levelWeight_lt (hV : V ∈ 𝓝 H.puncture)
    (hVc : closure V ⊆ H.endChart.source) (hW : IsAngularField H W)
    (t : StratumType H.1) (K : H.structuresSplitOver V)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X}
    {u : X → H.Surface} {v : X → ℂ} {n : H.Surface → ℤ}
    (h : IsSimpleCurve H (K.1 : H.StructureFamily) t.bottom t.top t.chords Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) (ht : IsInStratum H.1 t u v)
    (hne : ∀ ρ ∈ t.chords, ρ.Nonempty) (hn : H.IsDomain Pm Pp u v n)
    {c : ℤ} (hc : c = 0 ∨ c = 1 ∧ ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a)
    (hlt : levelWeight H.1 W t.bottom t.top n t.chords Pm Pp v < c) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ J, ∀ η ∈ piece J, ∃ Ys : Finset (DirectionOf H.1 V), ∃ N' ∈ 𝓝 η,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H.1 V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece J ∩ N',
          TR.IsNullSingularAt piece Reg (directionFamily J Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V ×
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (K, w),
        (∀ η ∈ piece q.1, Reg q.1 η) →
          q.2 ∉ stratumMaps H t (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) := by
  have := h.source.1
  have := h.source.2
  obtain ⟨ι, _, M, s, hs, hcentre, hsep, hE, hord, hvalue, hfield, δ, η₀, hδ, hη₀, hclose⟩ :=
    h.exists_branchModel K hV hW
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hv := h.isStripMap
  refine M.exists_piece_of_centre_index (p := 4) h hw ht hvalue hV hVc hne hord hs hcentre hsep hE
    hδ hη₀ hclose hp hp' hc fun hL₀ => ?_
  have hg : 0 < H.genus := by
    obtain ⟨hle, -, -⟩ := h.fibre_bounds
    obtain ⟨q, -⟩ := ht.1
    by_cases hq : q ∈ Pm ∪ Pp
    · rcases hq with hq | hq
      · rw [← h.ncard_bot]
        exact ncard_pos (hv.finite.subset subset_union_left) |>.2 ⟨q, hq⟩
      · rw [← CurveProjection.ncard_generator t.top, ← h.asymptotic.2.2,
          h.asymptotic.2.1.ncard_image]
        exact ncard_pos (hv.finite.subset subset_union_right) |>.2 ⟨q, hq⟩
    · obtain ⟨hfin, hcard⟩ := hle (v q) (hv.strip q hq)
      exact (ncard_pos hfin |>.2 ⟨q, hq, rfl⟩).trans_le hcard
  have hformula : ((((M.cover.system hv (M.isFrame h.boundary hv)).operator
      (M.cover.system hv hL₀) 4 (M.cover.reading hv (M.isFrame h.boundary hv))
      (M.cover.cutoff hv hL₀) (M.operatorLead (0 : Fin M.cover.size → TR.StripSections 1 4))
      (M.operatorZero hv h.boundary
        (0 : Fin M.cover.size → TR.StripSections 1 4))).toLinearMap.index +
      Module.finrank ℝ M.data.Parameter : ℤ) : ℚ) =
      levelWeight H.1 W t.bottom t.top n t.chords Pm Pp v := by
    rw [M.index_operator_centre hv h.boundary h hV K.2 hn hW hg hord hfield
      hp hp' hL₀, M.data.finrank_parameter, Fintype.card_fin, levelWeight,
      h.ramification_eq_sum_order M.data]
    have := Adjunction.maslovNumber_eq_two_mul_eulerMeasure hW.toIsAngularField
      (h.isChordDomain hV K.2 hn).eq_on_regions (h.hasCornerJumps hn)
    push_cast
    linarith
  rw [← hformula] at hlt
  exact_mod_cast hlt

/-- **Generic structures have no twisted simple curves of small index**, the index less twice the
defect, other than those made of trivial strips: of index below zero, or below one if the twist does
not depend on the height. -/
theorem exists_isGδ_dense_levelWeight (hV : V ∈ 𝓝 H.puncture)
    (hVc : closure V ⊆ H.endChart.source) (hW : IsAngularField H W) {c : ℤ}
    (hc : c = 0 ∨ c = 1 ∧ ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a) :
    ∃ G : Set (H.structuresSplitOver V), IsGδ G ∧ Dense G ∧ ∀ K ∈ G,
      ∀ W' : H.Surface → ℂ, Strips.IsAngularField H.1 W' →
      ∀ (a b : H.Generator) (σ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
        [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] (Pm Pp E : Set X)
        (u : X → H.Surface) (v : X → ℂ)
        (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
        (m : H.Surface → ℤ),
        IsSimpleCurve H (K.1 : H.StructureFamily) a b σ Pm Pp E u v →
        IsTautological H.1 Pm Pp u v w → H.IsDomain Pm Pp u v m → (∀ ρ ∈ σ, ρ.Nonempty) →
        (∃ q, u q ∉ a.1) → c ≤ levelWeight H.1 W' a b m σ Pm Pp v := by
  have := secondCountableTopology_symmetricProduct (H := H.1)
  obtain ⟨G, hG, hGd, hgood⟩ := exists_isGδ_dense_of_pieces (H := H.1)
    (M := C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (fun (t : StratumType H.1) (K : H.structuresSplitOver V) => {w |
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
        (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ),
        IsSimpleCurve H (K.1 : H.StructureFamily) t.bottom t.top t.chords Pm Pp E u v ∧
        IsTautological H.1 Pm Pp u v w ∧ IsInStratum H.1 t u v ∧ (∀ ρ ∈ t.chords, ρ.Nonempty) ∧
        H.IsDomain Pm Pp u v n ∧ levelWeight H.1 W t.bottom t.top n t.chords Pm Pp v < c})
    (fun t K w => w ∉ stratumMaps H t (K.1 : H.StructureFamily))
    (fun t K w hw => by
      obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, hT, ht, hne, hn, hlt⟩ := hw
      obtain ⟨W', i1, i2, i3, i4, piece, Reg, h1, h2, h3, hev⟩ :=
        exists_piece_of_levelWeight_lt hV hVc hW t K h hT ht hne hn hc hlt
      exact ⟨W', i1, i2, i3, i4, piece, Reg, h1, h2, h3, hev.mono fun q hq _ hreg => hq hreg⟩)
  refine ⟨G, hG, hGd, fun K hK W' hW' a b σ X _ _ Pm Pp E u v w m h hT hm hne hnc => ?_⟩
  have hr := (h.isChordDomain hV K.2 hm).eq_on_regions
  have hj := h.hasCornerJumps hm
  rw [levelWeight, Adjunction.maslovNumber_eq_two_mul_eulerMeasure hW' hr hj,
    ← Adjunction.maslovNumber_eq_two_mul_eulerMeasure hW.toIsAngularField hr hj, ← levelWeight]
  by_contra hlt
  obtain ⟨t, rfl, rfl, rfl, ht, hmem⟩ := exists_stratumType h hT hnc
  exact hgood K hK t w ⟨X, inferInstance, inferInstance, Pm, Pp, E, u, v, m, h, hT, ht, hne, hm,
    not_le.1 hlt⟩ hmem

end BorderedFloer.Isotopy
