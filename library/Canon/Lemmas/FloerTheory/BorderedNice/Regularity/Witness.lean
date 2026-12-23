/-
The map of a cell read off the tautological map of a curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Matching
import Canon.Lemmas.FloerTheory.BorderedNice.ClassificationMap

/-!
# The map of a cell in the tautological map

Let a curve with a cell for its domain have the tautological map `w`.  Over a point of the open
disc of the cell `w` has exactly one height, that of the map of the cell, and its other values
inside are the common points of the two generators.  The map of the cell has on the edges the
real part one or zero.

## Main results

* `FloerTheory.BorderedNice.Cell.toDisc_eq_of_mem_fibreValues`: the height over the disc.
* `FloerTheory.BorderedNice.Cell.mem_disc_or_common`: the values inside.
* `FloerTheory.BorderedNice.Cell.tendsto_re_map`: the limits on the edges.
-/

open Set Filter Metric HeegaardFloer BorderedFloer BorderedFloer.Strips StripCover
open scoped Real Topology Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedNice.Cell

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}
  (C : Cell H x y ρs n) {J : H.StructureFamily} {V : Set H.Surface} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ} (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hn : H.IsDomain u n)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include C h hn hJ

/-- The puncture is not in the open disc. -/
theorem puncture_notMem_disc : H.puncture ∉ C.param '' ball 0 1 := fun hp => by
  obtain ⟨q, hq, hqp⟩ := (C.bijOn_interior h hn hJ).surjOn hp
  exact ((C.mem_disc_iff h hn hJ).1 hq).2
    (h.punctures.2.1 (.inr ((h.eq_puncture_iff q).1 hqp)))

variable {f : H.Surface → ℂ} (hf : ∀ q, u q ∈ C.param '' ball 0 1 → f (u q) = v q)
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  (hw : IsTautological H Pm Pp u v w)

include hf hw in
/-- **The height over a point of the disc** is that of the map of the cell. -/
theorem toDisc_eq_of_mem_fibreValues {a : H.Surface} {ζ : ℂ} (ha : a ∈ C.param '' ball 0 1)
    (hζ : ‖ζ‖ ≤ 1) (hmem : a ∈ SymmetricProductSpace.points (fibreValues H w ζ)) :
    ζ = toDisc (f a) := by
  obtain ⟨q, hq, rfl⟩ := ((isSimpleCurve_of_isCurve h).mem_fibreValues_iff hw hζ a).1 hmem
  have hb := ((C.mem_disc_iff h hn hJ).1 ha).2
  rw [← hq, IsStripMap.completion_of_notMem
    (fun hP => hb ((CurveProjection.isStripMap h).subset_boundary hP)), hf q ha]

include hf hw in
/-- Over that height the point is a value. -/
theorem mem_fibreValues_toDisc {a : H.Surface} (ha : a ∈ C.param '' ball 0 1) :
    ‖toDisc (f a)‖ ≤ 1 ∧
      a ∈ SymmetricProductSpace.points (fibreValues H w (toDisc (f a))) := by
  obtain ⟨q, hq, rfl⟩ := (C.bijOn_interior h hn hJ).surjOn ha
  have hb := ((C.mem_disc_iff h hn hJ).1 ha).2
  have hP : q ∉ Pm ∪ Pp := fun hP => hb ((CurveProjection.isStripMap h).subset_boundary hP)
  have hle : ‖toDisc (f (u q))‖ ≤ 1 := norm_toDisc_le (hf q ha ▸ h.strip q hP)
  refine ⟨hle, ((isSimpleCurve_of_isCurve h).mem_fibreValues_iff hw hle _).2 ⟨q, ?_, rfl⟩⟩
  rw [IsStripMap.completion_of_notMem hP, hf q ha]

include hw in
/-- **The values inside** are in the open disc or are common points of the generators. -/
theorem mem_disc_or_common {a : H.Surface} {ζ : ℂ} (hζ : ‖ζ‖ < 1)
    (hmem : a ∈ SymmetricProductSpace.points (fibreValues H w ζ)) :
    a ∈ C.param '' ball 0 1 ∨ a ∈ x.1 ∩ y.1 := by
  have hv := CurveProjection.isStripMap h
  obtain ⟨q, hq, rfl⟩ := ((isSimpleCurve_of_isCurve h).mem_fibreValues_iff hw hζ.le a).1 hmem
  by_cases hD : u q ∈ C.param '' closedBall 0 1
  swap
  · obtain ⟨a, ha, hu, -⟩ := C.trivial_of_notMem h hn hJ hD
    exact .inr (by rwa [hu mem_connectedComponent])
  refine .inl (C.mem_disc_of_interior h hn hJ hD fun hb => hζ.ne ?_).1
  by_cases hP : q ∈ Pm ∪ Pp
  · rcases hP with hP | hP
    · rw [← hq, IsStripMap.completion_of_mem_bot hP, norm_one]
    · rw [← hq, hv.completion_of_mem_top hP, norm_neg, norm_one]
  · rw [← hq, IsStripMap.completion_of_notMem hP]
    exact norm_toDisc_of_line (hv.boundary q hb hP)

include hf in
/-- **The limits on the edges**: the real part of the map tends to one at the lower edges and to
zero at the upper ones, off their common points. -/
theorem tendsto_re_map {a : H.Surface} :
    (a ∈ C.alphaEdges → a ∉ C.betaEdges →
        Tendsto (fun b => (f b).re) (𝓝[C.param '' ball 0 1] a) (𝓝 1)) ∧
      (a ∈ C.betaEdges → a ∉ C.alphaEdges →
        Tendsto (fun b => (f b).re) (𝓝[C.param '' ball 0 1] a) (𝓝 0)) := by
  have hv := CurveProjection.isStripMap h
  have key : ∀ c : ℝ, a ∈ C.alphaEdges ∪ C.betaEdges →
      ¬(a ∈ C.alphaEdges ∧ a ∈ C.betaEdges) →
      (∀ q, u q = a → (((v q).re = 1 ∧ a ∈ C.alphaEdges) ∨ ((v q).re = 0 ∧ a ∈ C.betaEdges)) →
        (v q).re = c) →
      Tendsto (fun b => (f b).re) (𝓝[C.param '' ball 0 1] a) (𝓝 c) := by
    intro c ha hnot hc
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hev : ∀ᶠ b in 𝓝 a, ∀ q, u q = b → b ∈ C.param '' ball 0 1 → dist (v q).re c < ε := by
      refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := a)
        (P := fun b q => u q = b → b ∈ C.param '' ball 0 1 → dist (v q).re c < ε)
        fun q _ => ?_).mono fun b hb q => hb q (mem_univ q)
      by_cases hqa : u q = a
      swap
      · filter_upwards [((h.continuous.1.continuousAt.comp continuousAt_snd).tendsto.prodMk_nhds
          continuousAt_fst.tendsto).eventually
            ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hqa)] with z hz he
        exact absurd he hz
      have hD : u q ∈ C.param '' closedBall 0 1 := hqa ▸ C.edges_subset ha
      have hP : q ∉ Pm ∪ Pp := by
        have hnot' : a ∉ x.1 \ y.1 ∪ y.1 \ x.1 := fun hc' => hnot (C.corners_subset_edges hc')
        rintro (hP | hP)
        · exact hnot' (.inl (hqa ▸ (C.bijOn_punctures h).1.mapsTo ⟨hP, hD⟩))
        · exact hnot' (.inr (hqa ▸ (C.bijOn_punctures h).2.mapsTo ⟨hP, hD⟩))
      have hb : q ∈ (𝓡∂ 2).boundary X := by_contra fun hb =>
        C.notMem_disc_of_mem_edges ha (hqa ▸ (C.mem_disc_of_interior h hn hJ hD hb).1)
      have hval : (v q).re = c := by
        have := C.boundary_mem_edges h hn hJ hD hP hb
        exact hc q hqa (by rwa [hqa] at this)
      have hvc : ContinuousAt (fun z : H.Surface × X => (v z.2).re) (a, q) :=
        Complex.continuous_re.continuousAt.comp
          ((hv.continuousOn.continuousAt (hv.finite.isClosed.isOpen_compl.mem_nhds hP)).comp
            continuousAt_snd)
      filter_upwards [hvc.eventually (Metric.ball_mem_nhds _ hε)] with z hz _ _
      rwa [hval] at hz
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with b hb hbW
    obtain ⟨q, hq, rfl⟩ := (C.bijOn_interior h hn hJ).surjOn hbW
    rw [hf q hbW]
    exact hb q rfl hbW
  exact ⟨fun ha hb => key 1 (.inl ha) (fun h => hb h.2) fun q _ hq =>
      hq.elim And.left fun h => absurd h.2 hb,
    fun hb ha => key 0 (.inr hb) (fun h => ha h.1) fun q _ hq =>
      hq.elim (fun h => absurd h.2 ha) And.left⟩

end FloerTheory.BorderedNice.Cell
