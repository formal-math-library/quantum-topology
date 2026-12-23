/-
The projection of a twisted curve to the strip.
-/
import Canon.Lemmas.BorderedFloer.CurveProjection
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Setup

/-!
# The projection of a twisted curve to the strip

The second projection of a twisted curve is a branched cover of the strip with as many sheets as
the genus: there are `g` punctures at each end, `g` points over each point of the two lines, at
most `g` over every point, and over `1 + i t` the points on the α-arcs and the punctures at east
infinity are together `k`.

## Main results

* `BorderedFloer.Isotopy.CurveProjection.isStripMap`.
* `BorderedFloer.Isotopy.CurveProjection.ncard_punctures`.
* `BorderedFloer.Isotopy.CurveProjection.ncard_fibre_line`.
* `BorderedFloer.Isotopy.CurveProjection.ncard_arc_add_east`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy.CurveProjection

open BorderedFloer.CurveProjection

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-- A puncture at east infinity lies over the line at `1`. -/
theorem re_east (h : H.IsCurve J x y ρs Pm Pp E u v) {q : X} (hq : q ∈ E) : (v q).re = 1 := by
  obtain ⟨t, lab, -, -, hl⟩ := h.chords
  rw [(hl ⟨q, hq⟩).1]
  simp

/-- The second projection is a map to the strip in the sense of `StripCover`. -/
theorem isStripMap (h : H.IsCurve J x y ρs Pm Pp E u v) : StripCover.IsStripMap v Pm Pp where
  finite := h.punctures.1.subset subset_union_left
  subset_boundary := subset_union_left.trans h.punctures.2.1
  disjoint := h.punctures.2.2.1
  continuousOn := h.continuous.2
  holomorphic e he := (h.holomorphic e he).2.1
  strip := h.strip
  boundary q hb hq := by
    by_cases hE : q ∈ E
    · exact .inr (re_east h hE)
    · rcases h.boundary q ⟨hb, fun h' => h'.elim hq hE⟩ with h1 | h1
      · exact .inr h1.1
      · exact .inl h1.1
  tendsto_bot := h.tendsto.1
  tendsto_top := h.tendsto.2
  meets := h.branchedCover.1

variable [CompactSpace X] [BorderedRiemannSurface X]

/-- There are `g` punctures at each end, and the projection takes each value at most `g` times. -/
theorem ncard_punctures (h : H.IsCurve J x y ρs Pm Pp E u v) :
    Pm.ncard = H.genus ∧ Pp.ncard = H.genus ∧ ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 →
      {q | q ∉ Pm ∪ Pp ∧ v q = w}.Finite ∧ {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard ≤ H.genus := by
  obtain ⟨⟨hinj, himg⟩, -⟩ := h.asymptotic
  have hPm : Pm.ncard = H.genus := by
    rw [← hinj.ncard_image, himg, ncard_generator]
  obtain ⟨d, h1, h2, h3, -, -⟩ := (isStripMap h).exists_degree
  have hd : d = H.genus := h1.symm.trans hPm
  subst hd
  exact ⟨h1, h2, h3⟩

/-- Over each point of the two lines there are exactly `g` points. -/
theorem ncard_fibre_line (h : H.IsCurve J x y ρs Pm Pp E u v) {w : ℂ}
    (hw : w.re = 0 ∨ w.re = 1) : {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = H.genus := by
  obtain ⟨d, h1, -, -, h4, -⟩ := (isStripMap h).exists_degree
  rw [h4 w hw, ← h1, (ncard_punctures h).1]

/-- Over each point of the line at `1` the points on the α-arcs and the punctures at east infinity
are together `k`. -/
theorem ncard_arc_add_east (h : H.IsCurve J x y ρs Pm Pp E u v) (t : ℝ) :
    {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧ u q ∈ ⋃ i, range (H.arc i)}.ncard +
      {q | q ∈ E ∧ v q = 1 + t * Complex.I}.ncard = k := by
  set w : ℂ := 1 + t * Complex.I with hw
  set F := {q | q ∉ Pm ∪ Pp ∧ v q = w} with hF
  have hre : w.re = 1 := by simp [hw]
  have hFfin : F.Finite := ((ncard_punctures h).2.2 w (by simp [hre])).1
  set C := {q | q ∉ Pm ∪ Pp ∧ v q = w ∧ u q ∈ ⋃ i, range (H.alpha i)} with hC
  set A := {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = w ∧ u q ∈ ⋃ i, range (H.arc i)} with hA
  set T := {q | q ∈ E ∧ v q = w} with hT
  have hEP : ∀ q ∈ E, q ∉ Pm ∪ Pp := fun q hq h' =>
    disjoint_left.1 h.punctures.2.2.2 h' hq
  have hp : H.puncture ∉ ⋃ i, range (H.alpha i) := fun hp => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact disjoint_left.1 (H.circle_spec.2.1 i).2 hi H.endChart_spec.1
  have hsplit : F = C ∪ (A ∪ T) := by
    refine subset_antisymm (fun q hq => ?_) ?_
    · by_cases hE : q ∈ E
      · exact .inr (.inr ⟨hE, hq.2⟩)
      have hb : q ∈ (𝓡∂ 2).boundary X := by
        by_contra hb
        have := (isStripMap h).re_mem_Ioo hb
        rw [hq.2, hre] at this
        exact lt_irrefl _ this.2
      rcases h.boundary q ⟨hb, fun h' => h'.elim hq.1 hE⟩ with h1 | h1
      · rcases h1.2 with (h2 | h2) | h2
        · exact absurd ((h.eq_puncture_iff q).1 h2) hE
        · exact .inl ⟨hq.1, hq.2, h2⟩
        · exact .inr (.inl ⟨fun h' => h'.elim hq.1 hE, hq.2, h2⟩)
      · rw [hq.2, hre] at h1
        exact absurd h1.1 one_ne_zero
    · rintro q (hq | hq | hq)
      · exact ⟨hq.1, hq.2.1⟩
      · exact ⟨fun h' => hq.1 (.inl h'), hq.2.1⟩
      · exact ⟨hEP q hq.1, hq.2⟩
  have hCcard : C.ncard = H.alphaCount := by
    choose f hf hu using fun i => (h.monotone t).2.1 i
    have hCf : C = range f := by
      refine subset_antisymm (fun q hq => ?_) ?_
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hq.2.2
        exact ⟨i, (hu i q ⟨hq.1, hq.2.1, hi⟩).symm⟩
      · rintro _ ⟨i, rfl⟩
        exact ⟨(hf i).1, (hf i).2.1, mem_iUnion.2 ⟨i, (hf i).2.2⟩⟩
    rw [hCf, ← image_univ, InjOn.ncard_image, ncard_univ, Nat.card_fin]
    intro i _ j _ hij
    by_contra hne
    exact disjoint_left.1 (H.circle_spec.2.2.2 hne) (hf i).2.2 (hij ▸ (hf j).2.2)
  have hAT : Disjoint A T := disjoint_left.2 fun q hq hq' => hq.1 (.inr hq'.1)
  have hCAT : Disjoint C (A ∪ T) := disjoint_left.2 fun q hq hq' => by
    rcases hq' with hq' | hq'
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hq.2.2
      obtain ⟨j, hj⟩ := mem_iUnion.1 hq'.2.2
      exact disjoint_left.1 ((H.arc_spec.1 j).2.2.2 i) hj hi
    · exact hp ((h.eq_puncture_iff q).2 hq'.1 ▸ hq.2.2)
  have hcard := ncard_fibre_line h (w := w) (.inr hre)
  rw [← hF, hsplit, ncard_union_eq hCAT (hFfin.subset (by rw [hsplit]; exact subset_union_left))
      (hFfin.subset (by rw [hsplit]; exact subset_union_right)),
    ncard_union_eq hAT (hFfin.subset (by rw [hsplit]; exact fun q hq => .inr (.inl hq)))
      (hFfin.subset (by rw [hsplit]; exact fun q hq => .inr (.inr hq))), hCcard] at hcard
  show A.ncard + T.ncard = k
  simp only [AnalyticBorderedDiagram.genus] at hcard
  omega

end BorderedFloer.Isotopy.CurveProjection
