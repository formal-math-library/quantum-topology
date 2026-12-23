/-
The outer part of a disc of a long neck.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckDisc
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.OuterPart
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.ModelBound
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.NeckEdges

/-!
# The outer part of a disc of a long neck

Away from the squares the tuple of the points outside solves the equation of the diagram and has
the two generators as its limits.  The disc passes through a point of the outer band at most as
often as its multiplicity, and it takes outer tuples where the points outside avoid the band.

## Main results

* `FloerAnalysis.Stab.NeckDisc.isStripSolution_outer`: the equation.
* `FloerAnalysis.Stab.NeckDisc.tendsto_outer`: the limits.
* `FloerAnalysis.Stab.NeckDisc.finite_and_ncard_le`: the count.
* `FloerAnalysis.Stab.NeckDisc.isOuterTuple`: the outer tuples.
* `FloerAnalysis.Stab.exists_lintegral_outer_le`: the bound on the Dirichlet integral.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open FloerAnalysis.GLUB (stripBot stripTop tendsto_stripForm_atBot tendsto_stripForm_atTop)

/-- Convergence to a point in a strip end, read in a metric embedding. -/
theorem exists_forall_dist_lt {X W : Type*} [TopologicalSpace X] [PseudoMetricSpace W] {e : X → W}
    (he : Continuous e) {f : ℝ × ℝ → X} {a b : X} (hbot : Tendsto f stripBot (𝓝 a))
    (htop : Tendsto f stripTop (𝓝 b)) :
    (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (f z)) (e a) < ε) ∧
      ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (f z)) (e b) < ε := by
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · have h := ((he.tendsto a).comp hbot) (ball_mem_nhds (e a) hε)
    rw [mem_map, GLUB.stripBot, mem_inf_principal, mem_comap] at h
    obtain ⟨s, hs, hsub⟩ := h
    obtain ⟨R, hR⟩ := mem_atBot_sets.1 hs
    exact ⟨-R, fun z hz => hsub (hR _ (by simpa using hz.2)) ⟨hz.1, mem_univ _⟩⟩
  · have h := ((he.tendsto b).comp htop) (ball_mem_nhds (e b) hε)
    rw [mem_map, GLUB.stripTop, mem_inf_principal, mem_comap] at h
    obtain ⟨s, hs, hsub⟩ := h
    obtain ⟨R, hR⟩ := mem_atTop_sets.1 hs
    exact ⟨R, fun z hz => hsub (hR _ hz.2) ⟨hz.1, mem_univ _⟩⟩

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J}
  {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {x y : D.Generator} {k : Fin D.k → ℕ} {M : ℕ} {t δ ε : ℝ} (U : NeckDisc S B K χ O x y k M t δ ε)

/-- Away from the squares the outer part solves the equation of the diagram. -/
theorem NeckDisc.isStripSolution_outer (hχ : ∀ e ∈ crossNbhd (3 / 2), χ e = 1) :
    IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) (fun z => J z.1)
      U.offSquares U.outer :=
  U.isNeckModel.isStripSolution_outerPart hχ
    ((U.isNeckModel.isStripSolution_stripForm U.mem_moduliSpace).mono U.isOpen_offSquares
      (subset_univ _))
    fun z hz => U.split_and_near z hz.2 hz.1

/-- Its limits are the generators. -/
theorem NeckDisc.tendsto_outer :
    Tendsto U.outer stripBot (𝓝 x.1) ∧ Tendsto U.outer stripTop (𝓝 y.1) :=
  ⟨U.isNeckModel.tendsto_outerPart (tendsto_stripForm_atBot U.mem_moduliSpace.2.1),
    U.isNeckModel.tendsto_outerPart (tendsto_stripForm_atTop U.mem_moduliSpace.2.1)⟩

/-- Where the disc is split, it passes through a point outside exactly when the outer part
does. -/
theorem NeckDisc.mem_points_outer_iff {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hoff : z ∈ U.offSquares) {q : D.Surface}
    (hq : q ∈ (S.coord.coord 0).source → t ^ 3 < ‖S.coord.coord 0 q‖) :
    oldMap U.c q ∈ points (stripForm U.disc z) ↔ q ∈ points (U.outer z) := by
  refine mem_points_outerPart_iff (U.split_and_near z hz hoff).1 ?_
  obtain ⟨h1, h2, -, -⟩ := U.isNeckModel.pow_bounds
  exact (U.isNeckModel.shrunk.mem_outerPiece_source h1 h2).2 fun h => (hq h.1).not_ge h.2

/-- The disc passes through an old point of the region of a basepoint near which the path is `i`
at most as often as its multiplicity there. -/
theorem NeckDisc.finite_and_ncard_le_of_eq_I (hadm : D.IsAdmissible) {i : Fin D.k} {q : D.Surface}
    (hqo : q ∈ (oldMap U.c).source)
    (hqi : q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i))
    (hqoff : oldMap U.c q ∈ offCurves (range ∘ (modelDiagram D U.c U.target U.disjoint).lower)
      (range ∘ (modelDiagram D U.c U.target U.disjoint).upper))
    {V : Set (ModelSurface U.c)} (hV : IsOpen V) (hqV : oldMap U.c q ∈ V)
    (hI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace (ModelSurface U.c) (D.d + 1),
      (∃ a ∈ points y, a ∈ V) → ∀ v : Fin (D.d + 1) → ℂ, U.path s y v = Complex.I • v) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | oldMap U.c q ∈ points (stripForm U.disc z)}.Finite ∧
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        oldMap U.c q ∈ points (stripForm U.disc z)}.ncard ≤ k i := by
  have hM := U.isNeckModel
  obtain ⟨J₀, ⟨-, -, hV₀, -, hBV, -, -⟩, -⟩ := U.data.exists_isNearlySymmetric
  obtain ⟨g, hg, hg0⟩ := exists_nonneg_isDomain
    (fun j => ((modelDiagram D U.c U.target U.disjoint).isClosed_circles j).1)
    (fun j => ((modelDiagram D U.c U.target U.disjoint).isClosed_circles j).2)
    U.data.meetsEveryRegion hV₀ hBV hM.isPath.2.1 U.mem_moduliSpace
  obtain ⟨_, hmult⟩ := exists_nonneg_multiplicity_bound hadm x y fun j => (k j : ℤ)
  have hgq := (hmult U.c U.target U.disjoint U.class' g hg hg0 fun j =>
    ((hg _ ((modelDiagram D U.c U.target U.disjoint).w_notMem j) _).1
      (U.isClassMultiplicity j)).symm).2 i q hqo hqi
  have hn := (hg _ hqoff _).2 hgq.symm
  have hoff := notMem_of_mem_offCurves hqoff
  obtain ⟨-, hW, hcls, -⟩ := id U.mem_moduliSpace
  obtain ⟨hfin, hle⟩ := Bubble.finite_and_ncard_preimage_le
    (S := (modelDiagram D U.c U.target U.disjoint).Surface)
    (V := {y : SymmetricProductSpace (modelDiagram D U.c U.target U.disjoint).Surface
      (modelDiagram D U.c U.target U.disjoint).d | ∃ a ∈ points y, a ∈ V})
    (Bubble.isOpen_setOf_exists_mem (S := (modelDiagram D U.c U.target U.disjoint).Surface) hV)
    hoff.1 hoff.2 (fun p ⟨j, hj⟩ => ⟨_, mem_points_mk.2 ⟨j, hj⟩, hqV⟩) hn hW hcls
    (Bubble.IsHolomorphicIn.of_mem_moduliSpace
      (S := (modelDiagram D U.c U.target U.disjoint).Surface) hI U.mem_moduliSpace)
  exact ⟨hfin, by exact_mod_cast hle⟩

/-- The disc passes through a point of the outer band at most as often as its multiplicity at the
basepoint of the setup. -/
theorem NeckDisc.finite_and_ncard_le (hadm : D.IsAdmissible) {q : D.Surface}
    (hq : q ∈ (S.coord.coord 0).source) (hlo : t ^ 4 < ‖S.coord.coord 0 q‖)
    (hhi : ‖S.coord.coord 0 q‖ < 2) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | oldMap U.c q ∈ points (stripForm U.disc z)}.Finite ∧
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        oldMap U.c q ∈ points (stripForm U.disc z)}.ncard ≤ k S.index := by
  have hM := U.isNeckModel
  have hqo : q ∈ (oldMap U.c).source := hM.shrunk.mem_oldMap_source fun h => by
    linarith [h.2, hM.radii.2.2.1, hM.four_mul_le, pow_pos hM.pos 5, pow_pos hM.pos 20]
  have hband : oldMap U.c q ∈ neckBand U.c S.coord (t ^ 4) 2 :=
    (oldMap_mem_neckBand_iff hqo).2 ⟨hq, hlo, hhi⟩
  exact U.finite_and_ncard_le_of_eq_I hadm hqo (S.source_subset hq)
    (neckBand_offCurves (hc := U.target) (hdis := U.disjoint) hband) (isOpen_neckBand _ _) hband
    fun s hs y' ⟨a, ha, hab⟩ v => hM.eq_I_band s hs y' ⟨a, ha, Or.inr hab⟩ v

/-- The disc passes through a point of the open set about the basepoints at most as often as its
multiplicity at the basepoint of its region. -/
theorem NeckDisc.finite_and_ncard_le_of_mem_guard (hadm : D.IsAdmissible) {i : Fin D.k}
    {q : D.Surface} (hq : q ∈ S.guard)
    (hqi : q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i)) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | oldMap U.c q ∈ points (stripForm U.disc z)}.Finite ∧
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        oldMap U.c q ∈ points (stripForm U.disc z)}.ncard ≤ k i := by
  have hqc : q ∉ (U.c.coord 0).source := fun h =>
    disjoint_left.1 S.disjoint_guard (subset_closure hq) ((U.isNeckModel.shrunk.mem_source q).1 h).1
  have hqs := mem_oldPiece_source U.c U.target hqc
  have hqo := oldPiece_source_subset U.c hqs
  exact U.finite_and_ncard_le_of_eq_I hadm hqo hqi
    ((oldPiece_mem_offCurves_iff (hc := U.target) (hdis := U.disjoint) hqs).2
      (connectedComponentIn_subset _ _ hqi))
    ((oldMap U.c).symm.isOpen_inter_preimage S.isOpen_guard)
    ⟨(oldMap U.c).map_source hqo, by rwa [mem_preimage, (oldMap U.c).left_inv hqo]⟩
    fun s hs y' ⟨a, ha, hat, haU⟩ v => U.isNeckModel.eq_I_guard s hs y'
      ⟨(oldMap U.c).symm a, haU, by rwa [(oldMap U.c).right_inv hat]⟩ v

/-- Off the squares the disc takes outer tuples for a band that the points outside avoid. -/
theorem NeckDisc.isOuterTuple {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hoff : z ∈ U.offSquares) {r : ℝ}
    (hout : ∀ a ∈ points (U.outer z), a ∈ (S.coord.coord 0).source → r ≤ ‖S.coord.coord 0 a‖) :
    IsOuterTuple U.c S.coord U.β t r (stripForm U.disc z) := by
  obtain ⟨hs, hn⟩ := U.split_and_near z hz hoff
  refine ⟨hs, hn, U.isNeckModel.notMem_neckBand_of_split ?_ hs
    (notMem_punctureDisc_of_mem_crossNbhd (by norm_num) hn) hout⟩
  linarith [U.isNeckModel.radii.2.2.1, U.isNeckModel.four_mul_le, pow_pos U.isNeckModel.pos 5]

/-- The Dirichlet integral of the outer part outside the squares is bounded by the area. -/
theorem exists_lintegral_outer_le (S : StabSetup D A J) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) :
    ∃ C : ℝ≥0, ∀ {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
      {O : Set (SymmetricProductSpace D.Surface D.d)} {x y : D.Generator} {k : Fin D.k → ℕ} {M : ℕ}
      {t δ ε : ℝ}, (∀ e ∈ crossNbhd (3 / 2), χ e = 1) → 0 < δ →
      ∀ U : NeckDisc S B K χ O x y k M t δ ε,
        ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (U.centre i) (2 * δ),
          ENNReal.ofReal (‖fderiv ℝ (e ∘ U.outer) z‖ ^ 2) ≤
            ENNReal.ofReal ((C : ℝ) * ((K : ℝ) * M)) := by
  obtain ⟨C, hC⟩ := exists_forall_lintegral_outerPart_le S he
  refine ⟨C, fun {B K χ O x y k M t δ ε} hχ hδ U' => ?_⟩
  set U := (⋃ i, closedBall (U'.centre i) (2 * δ))ᶜ with hUdef
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun i => isClosed_closedBall).isOpen_compl
  rw [sdiff_eq_compl_inter]
  refine (hC B K χ O _ _ _ _ _ _ _ _ U'.isNeckModel hχ _ _ _ _ U'.mem_moduliSpace U
    hUo fun z hz => U'.split_and_near z ⟨Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
      fun i => ?_).trans ?_
  · linarith [not_le.1 fun h => hz.1 (mem_iUnion.2 ⟨i, mem_closedBall.2 h⟩)]
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
  gcongr
  exact (lintegral_mono_set (preimage_mono inter_subset_right)).trans U'.area_le

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
