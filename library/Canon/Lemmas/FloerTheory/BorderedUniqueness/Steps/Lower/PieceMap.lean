/-
A map of the glued surface that fixes the fixed side, read on the right piece.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.LowerGlued
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.LowerSteps
import Canon.Lemmas.Manifold.CircleExp

/-!
# Maps of the right piece

A map of the glued surface that is the identity on the fixed side and keeps its complement gives a
map of the right piece, the identity on the closure of the chart at the puncture.  It carries the
glued circles of the α-curves to those of the carried curves.  The velocity of a circle is that
of its periodic curve, so regularity may be checked on either.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.pieceMap`: the map of the piece.
* `FloerTheory.BorderedUniqueness.Lower.slidLower`: glued lower circles in the numbering of `H`.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.image_lowerCircle`: the carried glued circles.
* `FloerTheory.BorderedUniqueness.Lower.regular_comp_exp_iff`: circles and periodic curves.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
open BorderedFloer.Gluing
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Glue (fixedSide)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

section Velocity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {c : Circle → S}
  {t : ℝ}

omit [RiemannSurface S] in
/-- A circle is smooth at a point when its periodic curve is. -/
theorem contMDiffAt_comp_exp_iff :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => c (Circle.exp θ)) t ↔
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c (Circle.exp t) := by
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp t :=
    Manifold.isLocalDiffeomorph_circleExp t
  refine ⟨fun h => ?_, fun h => h.comp t hloc.contMDiffAt⟩
  have hleft := hloc.localInverse_left_inv hloc.localInverse_mem_target
  have h' : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞
      ((fun θ : ℝ => c (Circle.exp θ)) ∘ hloc.localInverse) (Circle.exp t) :=
    (hleft.symm ▸ h).comp _ (hloc.localInverse_contMDiffOn.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source))
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source] with w hw
  exact congrArg c (hloc.localInverse_right_inv hw).symm

omit [RiemannSurface S] in
/-- The velocity of the periodic curve is that of the circle. -/
theorem curveVelocity_comp_exp (h : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c (Circle.exp t)) :
    curveVelocity (fun θ : ℝ => c (Circle.exp θ)) t = velocity c (Circle.exp t) := by
  have h1 := Gluing.hasDerivAt_velocity h
  rw [← sub_self t] at h1
  have h2 : HasDerivAt (fun θ : ℝ => chartAt ℂ (c (Circle.exp t)) (c (Circle.exp θ)))
      (velocity c (Circle.exp t)) t := by
    have h3 := h1.comp_sub_const t t
    simp only [← Circle.exp_add, add_sub_cancel] at h3
    exact h3
  unfold curveVelocity
  rw [((contMDiffAt_comp_exp_iff.2 h).mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ, id]
  exact h2.hasFDerivAt.fderiv ▸ one_smul ℝ _

omit [RiemannSurface S] in
/-- Regular circles have regular periodic curves and conversely. -/
theorem regular_comp_exp_iff :
    (ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => c (Circle.exp θ)) t ∧
        curveVelocity (fun θ : ℝ => c (Circle.exp θ)) t ≠ 0) ↔
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c (Circle.exp t) ∧ velocity c (Circle.exp t) ≠ 0 :=
  ⟨fun ⟨h1, h2⟩ => ⟨contMDiffAt_comp_exp_iff.1 h1,
      curveVelocity_comp_exp (contMDiffAt_comp_exp_iff.1 h1) ▸ h2⟩,
    fun ⟨h1, h2⟩ => ⟨contMDiffAt_comp_exp_iff.2 h1, (curveVelocity_comp_exp h1).symm ▸ h2⟩⟩

end Velocity

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- The glued lower circles of `A`, numbered as the lower circles of `H`. -/
abbrev slidLower (A : AlphaCurves H 1) (hx : A.Crosses (BetaCurves.self H))
    (k : Fin (L.genus + H.genus)) : Circle → GluedSurface L H :=
  lowerCircle L (Glue.alphaDiagram A hx) (lowerIndex L H k)

open Classical in
/-- The map of the piece that is `Φ` off the closure of the chart and the identity on it. -/
def pieceMap (L : AnalyticBorderedDiagram W.reverse) (H : AnalyticBorderedDiagram W)
    (Φ : GluedSurface L H → GluedSurface L H) (y : H.Surface) : H.Surface :=
  if y ∈ closure H.endChart.source then y else (right L H).symm (Φ (right L H y))

/-- A point off the closure of the chart is off the fixed side. -/
theorem right_notMem_fixedSide {y : H.Surface} (hy : y ∉ closure H.endChart.source) :
    right L H y ∉ fixedSide L H :=
  not_not.2 (mem_image_of_mem _ hy)

/-- A point of the piece in the closure of the chart is on the fixed side. -/
theorem right_mem_fixedSide {y : H.Surface} (hys : y ∈ (right L H).source)
    (hy : y ∈ closure H.endChart.source) : right L H y ∈ fixedSide L H := by
  rintro ⟨y', hy', he⟩
  exact hy' ((right L H).injOn (Glue.mem_source_of_notMem_closure L H hy') hys he ▸ hy)

/-- Off the closure of the chart the glued lower circles are the α-curves. -/
theorem mem_lowerCircle_iff {y : H.Surface} (hy : y ∉ closure H.endChart.source) :
    right L H y ∈ circleSet (lowerCircle L H) ↔ y ∈ (AlphaCurves.self H).points := by
  have hys := Glue.mem_source_of_notMem_closure L H hy
  have hdisc : y ∉ H.endChart.symm '' ball 0 (1 / 2) :=
    notMem_disc H (fun h => hy (subset_closure h)) (ball_subset_ball (by norm_num))
  constructor
  · intro h
    obtain ⟨(i | i) | i, s, hs⟩ := mem_iUnion.1 h
    · have hs' : left L H (L.alpha i s) = right L H y := hs
      exact absurd (hs' ▸ Glue.left_mem_fixedSide L H (alpha_notMem L i s))
        (right_notMem_fixedSide hy)
    · refine Or.inl (Or.inr (mem_iUnion.2 ⟨i, s, ?_⟩))
      exact (right L H).injOn (mem_piece' L H (notMem_disc H (alpha_notMem H i s)
        (ball_subset_ball (by norm_num)))) hys hs
    · exact Or.inr (mem_iUnion.2 ⟨i, mem_arc_of_right L H hdisc
        (range_gluedArcCircle L H i ▸ ⟨s, hs⟩)⟩)
  · rintro ((h | h) | h)
    · exact absurd (subset_closure (h ▸ H.endChart_spec.1)) hy
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨.inl (.inr i), s, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨.inr i, ?_⟩
      show _ ∈ range (gluedArcCircle L H i)
      rw [range_gluedArcCircle]
      exact (mem_gluedArc_iff L H i _).2 (.inr (.inl ⟨y, ⟨hi, hdisc⟩, rfl⟩))

variable {Φ : GluedSurface L H → GluedSurface L H} (hfix : EqOn Φ id (fixedSide L H))
  (hoff : MapsTo Φ (fixedSide L H)ᶜ (fixedSide L H)ᶜ)

/-- On the closure of the chart the map is the identity. -/
theorem pieceMap_of_mem {y : H.Surface} (hy : y ∈ closure H.endChart.source) :
    pieceMap L H Φ y = y :=
  if_pos hy

include hoff in
/-- Off it the map follows `Φ` and keeps off it. -/
theorem pieceMap_spec {y : H.Surface} (hy : y ∉ closure H.endChart.source) :
    right L H (pieceMap L H Φ y) = Φ (right L H y) ∧
      pieceMap L H Φ y ∉ closure H.endChart.source := by
  obtain ⟨ht, hc⟩ := Glue.symm_notMem_closure L H (hoff (right_notMem_fixedSide hy))
  rw [pieceMap, if_neg hy]
  exact ⟨(right L H).right_inv ht, hc⟩

include hoff in
/-- The map keeps the closure of the chart and its complement. -/
theorem pieceMap_mem_iff {y : H.Surface} :
    pieceMap L H Φ y ∈ closure H.endChart.source ↔ y ∈ closure H.endChart.source := by
  refine ⟨fun h => by_contra fun hy => (pieceMap_spec hoff hy).2 h, fun h => ?_⟩
  rwa [pieceMap_of_mem h]

include hfix hoff in
/-- The map follows `Φ` on the whole piece. -/
theorem right_pieceMap {y : H.Surface} (hy : y ∈ (right L H).source) :
    right L H (pieceMap L H Φ y) = Φ (right L H y) := by
  by_cases hyc : y ∈ closure H.endChart.source
  · rw [pieceMap_of_mem hyc]
    exact (hfix (right_mem_fixedSide hy hyc)).symm
  · exact (pieceMap_spec hoff hyc).1

include hoff in
/-- The map is injective where `Φ` is. -/
theorem injOn_pieceMap {C : Set H.Surface}
    (hinj : InjOn Φ (right L H '' (C \ closure H.endChart.source))) :
    InjOn (pieceMap L H Φ) C := by
  intro y hy y' hy' he
  by_cases h : y ∈ closure H.endChart.source
  · have h' := (pieceMap_mem_iff hoff).1 (he ▸ (pieceMap_mem_iff (Φ := Φ) hoff).2 h)
    rwa [pieceMap_of_mem h, pieceMap_of_mem h'] at he
  · have h' : y' ∉ closure H.endChart.source := fun h' =>
      h ((pieceMap_mem_iff hoff).1 (he.symm ▸ (pieceMap_mem_iff (Φ := Φ) hoff).2 h'))
    refine (right L H).injOn (Glue.mem_source_of_notMem_closure L H h)
      (Glue.mem_source_of_notMem_closure L H h') (hinj (mem_image_of_mem _ ⟨hy, h⟩)
        (mem_image_of_mem _ ⟨hy', h'⟩) ?_)
    rw [← (pieceMap_spec hoff h).1, ← (pieceMap_spec hoff h').1, he]

include hfix hoff in
/-- Off the fixed side the carried points are the images of the lower circles. -/
theorem symm_mem_image_points_iff {p : GluedSurface L H} (hp : p ∉ fixedSide L H) :
    (right L H).symm p ∈ pieceMap L H Φ '' (AlphaCurves.self H).points ↔
      p ∈ Φ '' circleSet (lowerCircle L H) := by
  obtain ⟨ht, hc⟩ := Glue.symm_notMem_closure L H hp
  constructor
  · rintro ⟨y, hy, he⟩
    have hyc : y ∉ closure H.endChart.source := fun h =>
      hc (he ▸ (pieceMap_mem_iff hoff).2 h)
    refine ⟨_, (mem_lowerCircle_iff hyc).2 hy, ?_⟩
    rw [← (pieceMap_spec hoff hyc).1, he, (right L H).right_inv ht]
  · rintro ⟨q, hq, rfl⟩
    have hqf : q ∉ fixedSide L H := fun h => hp (by rwa [hfix h])
    obtain ⟨hqt, hqc⟩ := Glue.symm_notMem_closure L H hqf
    refine ⟨(right L H).symm q, (mem_lowerCircle_iff hqc).1 (by
      rwa [(right L H).right_inv hqt]), ?_⟩
    rw [pieceMap, if_neg hqc, (right L H).right_inv hqt]

variable {A : AlphaCurves H 1} {hx : A.Crosses (BetaCurves.self H)}

include hfix hoff in
/-- **The glued circles of carried curves** are the images of those of `H`. -/
theorem image_lowerCircle (hα : ∀ i, A.alpha i = pieceMap L H Φ ∘ H.alpha i)
    (hc : ∀ i, A.arc i = pieceMap L H Φ ∘ H.arc i)
    (p : (Fin L.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * 1)) :
    range (lowerCircle L (Glue.alphaDiagram A hx) p) = Φ '' range (lowerCircle L H p) := by
  have himg : ∀ {S : Set H.Surface}, S ⊆ (right L H).source →
      right L H '' (pieceMap L H Φ '' S) = Φ '' (right L H '' S) := fun {S} hS => by
    rw [image_image, image_image]
    exact image_congr fun y hy => right_pieceMap hfix hoff (hS hy)
  rcases p with (i | i) | i
  · refine ((hfix.mono ?_).image_eq.trans (image_id _)).symm
    exact range_subset_iff.2 fun s => Glue.left_mem_fixedSide L H (alpha_notMem L i s)
  · show range (right L H ∘ A.alpha i) = Φ '' range (right L H ∘ H.alpha i)
    rw [range_comp, range_comp, hα, range_comp, himg (range_subset_iff.2 fun s =>
      mem_piece' L H (notMem_disc H (alpha_notMem H i s) (ball_subset_ball (by norm_num))))]
  · show range (gluedArcCircle L (Glue.alphaDiagram A hx) i) = Φ '' range (gluedArcCircle L H i)
    rw [range_gluedArcCircle L H i]
    refine (range_gluedArcCircle L (Glue.alphaDiagram A hx) i).trans ?_
    set D : Set H.Surface := H.endChart.symm '' ball 0 (1 / 2)
    have hD : ∀ y, pieceMap L H Φ y ∈ D ↔ y ∈ D := fun y => by
      have hsub : D ⊆ closure H.endChart.source := by
        rintro _ ⟨z, hz, rfl⟩
        exact subset_closure (H.endChart.map_target (mem_endChart_target H
          ((mem_ball_zero_iff.1 hz).trans (by norm_num))))
      by_cases h : y ∈ closure H.endChart.source
      · rw [pieceMap_of_mem h]
      · exact iff_of_false (fun h' => (pieceMap_spec hoff h).2 (hsub h')) fun h' => h (hsub h')
    have hdiff : range (A.arc i) \ D = pieceMap L H Φ '' (range (H.arc i) \ D) := by
      rw [hc i, range_comp]
      ext z
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hz⟩
        exact ⟨y, ⟨hy, fun h => hz ((hD y).2 h)⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hy, fun h => hy' ((hD y).1 h)⟩
    show left L H '' _ ∪ right L H '' (range (A.arc i) \ D) ∪ _ =
      Φ '' (left L H '' _ ∪ right L H '' (range (H.arc i) \ D) ∪ _)
    erw [image_union, image_union, hdiff, himg fun y hy => mem_piece' L H hy.2]
    refine congrArg₂ (· ∪ ·) (congrArg (· ∪ _) ?_) ?_
    · refine (((hfix.mono ?_).image_eq).trans (image_id _)).symm
      rintro _ ⟨x, hx, rfl⟩
      exact Glue.left_mem_fixedSide_of_notMem hx.2
    · refine (((hfix.mono ?_).image_eq).trans (image_id _)).symm
      rintro _ ⟨q, -, r, hr, rfl⟩
      exact Glue.neckPoint_mem_fixedSide hr

end FloerTheory.BorderedUniqueness.Lower

end
