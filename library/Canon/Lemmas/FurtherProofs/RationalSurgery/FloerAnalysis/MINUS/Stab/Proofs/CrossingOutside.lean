/-
A disc of a long neck away from the squares about its crossings.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsStrip
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StripHoles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.CrossAvoidance
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.NeckEdges

/-!
# Away from the crossings

Let a disc of the path have outer tuples on the boundaries of small squares and near the ends, and
let one point of the band be missed outside the squares.  Then all points of the band are missed
there, so one point is inside `‖ζ‖ < t ^ 3`, and the sum, of small Dirichlet integral, stays near
the cross.  Hence the disc is in the image of `Θ` there.

## Main results

* `FloerAnalysis.Stab.IsNeckModel.notMem_band_outside`: the band is missed.
* `FloerAnalysis.Stab.IsNeckModel.mem_target_outside`: the statement.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J}
  {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)
  {x y : (modelDiagram D c hc hdis).Generator}
  {φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
    (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
    (torus (range ∘ (modelDiagram D c hc hdis).lower))
    (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1 φ)

include hM hu

/-- The strip form of the disc solves the equation and has its edges in the tori. -/
theorem IsNeckModel.strip_solution :
    IsStripSolution (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (torus (range ∘ (modelDiagram D c hc hdis).lower)) (fun z => J' z.1) univ
      (stripForm u) :=
  (exists_strip_facts A' hM.isPath hu).1

/-- On the edges the disc takes outer tuples. -/
theorem IsNeckModel.isOuterTuple_edge {r : ℝ} {z : ℝ × ℝ} (hz : z.1 = 0 ∨ z.1 = 1) :
    IsOuterTuple c S.coord β t r (stripForm u z) := by
  have hv := hM.strip_solution hu
  refine hM.isOuterTuple_of_mem_torus ?_
  obtain ⟨s, τ⟩ := z
  rcases hz with h | h <;> simp only at h <;> subst h
  exacts [Or.inr (hv.edge_zero τ (mem_univ _)), Or.inl (hv.edge_one τ (mem_univ _))]

/-- The ends of the part of the strip without squares: outer tuples on its boundary. -/
theorem IsNeckModel.isOuterTuple_boundary {r : ℝ} {C : Set (ℝ × ℝ)} (hC : C.Finite) {ρ R₀ R : ℝ}
    (hbd : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a ∈ C, ρ ≤ dist z a) →
      ((∃ a ∈ C, dist z a = ρ) ∨ R₀ ≤ |z.2|) → IsOuterTuple c S.coord β t r (stripForm u z))
    (hR : R₀ ≤ R) {z : ℝ × ℝ} (hz : z ∈ stripHoles C ρ R)
    (hzi : z ∉ interior (stripHoles C ρ R)) : IsOuterTuple c S.coord β t r (stripForm u z) := by
  have hfree : ∀ a ∈ C, ρ ≤ dist z a := fun a ha => not_lt.1 fun h =>
    hz.2 (mem_iUnion₂.2 ⟨a, ha, mem_ball.2 h⟩)
  have hzT : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hz.1.1, mem_univ _⟩
  rcases boundary_stripHoles hC hz hzi with h | h | h | h | h
  · exact hM.isOuterTuple_edge hu (Or.inl h)
  · exact hM.isOuterTuple_edge hu (Or.inr h)
  · exact hbd z hzT hfree (Or.inr (by rw [h, abs_neg]; exact hR.trans (le_abs_self R)))
  · exact hbd z hzT hfree (Or.inr (by rw [h]; exact hR.trans (le_abs_self R)))
  · exact hbd z hzT hfree (Or.inl h)

/-- **The band is missed outside the squares** when one of its points is. -/
theorem IsNeckModel.notMem_band_outside {r : ℝ} (hr : r ≤ 2) {C : Set (ℝ × ℝ)} (hC : C.Finite)
    {ρ R₀ : ℝ}
    (hbd : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a ∈ C, ρ ≤ dist z a) →
      ((∃ a ∈ C, dist z a = ρ) ∨ R₀ ≤ |z.2|) → IsOuterTuple c S.coord β t r (stripForm u z))
    {q : ModelSurface c} (hq : q ∈ neckBand c S.coord (t ^ 4) r)
    (hnone : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a ∈ C, ρ ≤ dist z a) →
      q ∉ points (stripForm u z))
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hfree : ∀ a ∈ C, ρ ≤ dist z a)
    {a : ModelSurface c} (ha : a ∈ points (stripForm u z)) :
    a ∉ neckBand c S.coord (t ^ 4) r := by
  intro hab
  have hv := hM.strip_solution hu
  set e := Complex.equivRealProdCLM with he
  set R := max R₀ |z.2| with hRdef
  set Q := stripHoles C ρ R with hQdef
  have hzQ : z ∈ Q := ⟨⟨hz.1, abs_le.1 (le_max_right _ _)⟩, fun h => by
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 h
    exact (mem_ball.1 hzb).not_ge (hfree b hb)⟩
  have hQT : Q ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun w hw => ⟨hw.1.1, mem_univ _⟩
  have hint : interior Q ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    refine (interior_mono hQT).trans ?_
    rw [interior_prod_eq, interior_Icc, interior_univ]
  set Qc : Set ℂ := e.toHomeomorph ⁻¹' Q with hQc
  have hintc : interior Qc = e.toHomeomorph ⁻¹' interior Q :=
    (e.toHomeomorph.preimage_interior Q).symm
  have hl : 4 * t ^ 20 ≤ t ^ 4 := by
    linarith [hM.radii.1, hM.radii.2.1, hM.radii.2.2.1, pow_pos hM.pos 5]
  have hband2 : neckBand c S.coord (t ^ 4) r ⊆ neckBand c S.coord (t ^ 4) 2 := by
    rintro _ ⟨b, ⟨hb, hb₀, h1, h2⟩, rfl⟩
    exact (oldMap_mem_neckBand_iff hb).2 ⟨hb₀, h1, h2.trans_le hr⟩
  set V : Set (SymmetricProductSpace (modelDiagram D c hc hdis).Surface
    (modelDiagram D c hc hdis).d) := {y | ∃ b ∈ points y, b ∈ neckBand c S.coord (t ^ 4) 2}
  set v : ℂ → SymmetricProductSpace (modelDiagram D c hc hdis).Surface
    (modelDiagram D c hc hdis).d := fun w => stripForm u (e w) with hvdef
  obtain ⟨w, hw, hqw⟩ := Bubble.forall_exists_mem_points
    (S := (modelDiagram D c hc hdis).Surface) (f := v) (Q := Qc)
    (P := neckBand c S.coord (t ^ 4) r) (O := V)
    (e.toHomeomorph.isCompact_preimage.2 isCompact_stripHoles)
    (hM.shrunk.isPreconnected_neckBand (by linarith [pow_pos hM.pos 20]) (by linarith))
    (Bubble.isOpen_setOf_exists_mem (S := (modelDiagram D c hc hdis).Surface)
      (isOpen_neckBand _ _))
    ((hv.contMDiffOn.continuousOn.mono fun w hw => ⟨mem_univ w, hQT hw⟩).comp
      e.continuous.continuousOn fun w hw => hw)
    (fun p hp w hw hpw => by
      have hwi : e w ∈ interior Q := by_contra fun h =>
        (hM.isOuterTuple_boundary hu hC hbd (le_max_left _ _) hw h).notMem p hpw hp
      refine ⟨hintc ▸ hwi, ⟨p, hpw, hband2 hp⟩, ?_⟩
      have hfin := (hM.isolated_band_times hu (hband2 hp)).preimage e.injective.injOn
      filter_upwards [nhdsWithin_le_nhds ((hfin.subset (sdiff_subset (t :=
          {w}))).isClosed.compl_mem_nhds
        (x := w) (by simp)), self_mem_nhdsWithin (a := w),
        nhdsWithin_le_nhds ((isOpen_interior.preimage e.continuous).mem_nhds hwi)]
        with w' h1 h2 h3 h4
      exact h1 ⟨⟨hint h3, h4⟩, h2⟩)
    (fun w hw => by
      obtain ⟨hd, hCR⟩ := Bubble.mdifferentiableAt_comp_equivRealProd hv (w := w)
        ⟨mem_univ _, hint (by rwa [hintc] at hw)⟩
      exact ⟨hd, fun ⟨b, hb, hbb⟩ => hCR fun ξ => hM.eq_I_band _
        (Ioo_subset_Icc_self (hint (by rwa [hintc] at hw)).1) _ ⟨b, hb, Or.inr hbb⟩ ξ⟩)
    hab (z₁ := e.symm z) (show e (e.symm z) ∈ Q by rwa [e.apply_symm_apply])
    (by simp only [hvdef]; rwa [e.apply_symm_apply]) q hq
  rw [hintc] at hw
  have hwQ : e w ∈ Q := interior_subset (show e w ∈ interior Q from hw)
  exact hnone _ (hQT hwQ) (fun b hb => not_lt.1 fun h =>
    hwQ.2 (mem_iUnion₂.2 ⟨b, hb, mem_ball.2 h⟩)) hqw

open Classical in
/-- **Away from the squares the disc is in the image of `Θ`.** -/
theorem IsNeckModel.mem_target_outside {F : ℝ × ℝ → ℂ}
    (hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hF : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (F z) =
      torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (stripForm u z))
    (harea : ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength F z) <
      ENNReal.ofReal (Real.pi / 4))
    {r : ℝ} (hr₃ : t ^ 3 < r) (hr : r ≤ 2) {C : Set (ℝ × ℝ)} (hC : C.Finite) {ρ R₀ : ℝ}
    (hρ : 0 < ρ) (hgap : ∀ a ∈ C, ∀ b ∈ C, a.2 ≠ b.2 → 4 * ρ < |a.2 - b.2|)
    (hbd : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a ∈ C, ρ ≤ dist z a) →
      ((∃ a ∈ C, dist z a = ρ) ∨ R₀ ≤ |z.2|) → IsOuterTuple c S.coord β t r (stripForm u z))
    {q : ModelSurface c} (hq : q ∈ neckBand c S.coord (t ^ 4) r)
    (hnone : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a ∈ C, ρ ≤ dist z a) →
      q ∉ points (stripForm u z))
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hfree : ∀ a ∈ C, ρ ≤ dist z a) :
    stripForm u z ∈ Θ.target := by
  have hv := hM.strip_solution hu
  have hno := fun w hw hwf (a : ModelSurface c) => hM.notMem_band_outside hu hr hC hbd hq hnone
    (z := w) hw hwf (a := a)
  obtain ⟨h1, -, h3, h4, h5⟩ := hM.radii
  have hρ3 : 4 * t ^ 20 ≤ t ^ 3 := by linarith [hM.four_mul_le, pow_pos hM.pos 5]
  have hbandρ : t ^ 4 < t ^ 3 := pow_lt_pow_right_of_lt_one₀ hM.pos (by linarith [hM.lt_half])
    (by norm_num)
  have hvc : ContinuousOn (stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hv.contMDiffOn.continuousOn.mono fun w hw => ⟨mem_univ w, hw⟩
  -- split tuples outside the squares
  have hsplit : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a ∈ C, ρ ≤ dist w a) →
      stripForm u w ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
        (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord _)).target :=
            by
    intro w hw hwf
    refine (mem_splitChart_target_iff _ _ _).2 ⟨fun a ha => ?_, ?_⟩
    · rcases hM.shrunk.cases_innerSide hρ3 a with h | ⟨b, hb, rfl, hbout⟩
      · exact Or.inr h
      · refine Or.inl ((outerPiece c S.coord (t ^ 3)).map_source
          ((hM.shrunk.mem_outerPiece_source hρ3 (by linarith)).2 fun h => ?_))
        rcases h.2.lt_or_eq with hlt | heq
        · exact hbout ⟨h.1, hlt⟩
        · exact hno w hw hwf _ ha
            ((oldMap_mem_neckBand_iff hb).2 ⟨h.1, by rw [heq]; exact hbandρ, by rw [heq]; exact
                hr₃⟩)
    · obtain ⟨L, τ, hL, -, hLT, hLf, hwL, hτL⟩ := exists_path_to_edge hρ hgap hw hwf
      rw [countP_eq_of_isPreconnected hL (hvc.mono hLT) (isOpen_innerSide c S.coord _)
        (fun w' hw' a ha hfr => by
          obtain ⟨b, ⟨hb, hb₀, hbs⟩, rfl⟩ := hM.shrunk.frontier_innerSide hρ3 (by linarith) hfr
          have hbn : ‖S.coord.coord 0 b‖ = t ^ 3 := mem_sphere_zero_iff_norm.1 hbs
          exact hno w' (hLT hw') (hLf w' hw') _ ha
            ((oldMap_mem_neckBand_iff hb).2 ⟨hb₀, hbn ▸ hbandρ, hbn ▸ hr₃⟩))
        hwL hτL]
      exact ((mem_splitChart_target_iff _ _ _).1
        (hM.isOuterTuple_edge hu (r := r) (z := ((0 : ℝ), τ)) (Or.inl rfl)).split).2
  refine hM.mem_target_one _ (hsplit z hz hfree) ?_
  obtain ⟨L, τ, hL, hLc, hLT, hLf, hzL, hτL⟩ := exists_path_to_edge hρ hgap hz hfree
  obtain ⟨R₁, hR₁⟩ := (hLc.image continuous_snd).isBounded.subset_closedBall 0
  set R := max R₀ R₁
  have hQT : stripHoles C ρ R ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun w hw => ⟨hw.1.1, mem_univ _⟩
  have hint : interior (stripHoles C ρ R) ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    refine (interior_mono hQT).trans ?_
    rw [interior_prod_eq, interior_Icc, interior_univ]
  have hLQ : L ⊆ stripHoles C ρ R := fun w hw => by
    have h := hR₁ (mem_image_of_mem _ hw)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h
    exact ⟨⟨(hLT hw).1, abs_le.1 (h.trans (le_max_right _ _))⟩, fun h' => by
      obtain ⟨b, hb, hwb⟩ := mem_iUnion₂.1 h'
      exact (mem_ball.1 hwb).not_ge (hLf w hw b hb)⟩
  rw [← hF z hz]
  refine proj_mem_crossNbhd_of_region isCompact_stripHoles (hFc.mono hQT) (fun w hw hwi => ?_) ?_
    ((lintegral_mono_set hint).trans_lt harea) hL hLQ hτL (fun h => by
      have := (hint h).1.1
      exact lt_irrefl _ this) hzL
  · rw [hF w (hQT hw)]
    exact crossNbhd_mono (by norm_num) (hM.isOuterTuple_boundary hu hC hbd
        (le_max_left _ _) hw hwi).near
  rintro w hw ⟨m, n, hcell⟩
  set e := Complex.equivRealProdCLM
  have hopen : IsOpen (interior (stripHoles C ρ R) ∩ F ⁻¹' frameCell m n) :=
    (hFc.mono (interior_subset.trans hQT)).isOpen_inter_preimage isOpen_interior
      (isOpen_frameCell m n)
  filter_upwards [(hopen.preimage e.continuous).mem_nhds (show w ∈ e ⁻¹'
    (interior (stripHoles C ρ R) ∩ F ⁻¹' frameCell m n) from ⟨hw, hcell⟩)] with w' hw'
  have hwT := hint hw'.1
  have hwQ := interior_subset hw'.1
  have hpun : torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (stripForm u (e w')) ∉
      (torusCoordinates.coord 0).symm '' closedBall 0 3 := by
    rw [← hF _ (hQT hwQ)]
    exact proj_notMem_punctureDisc hw'.2
  obtain ⟨hd, hI⟩ := hM.sum_intertwines (Ioo_subset_Icc_self hwT.1)
    (hsplit _ (hQT hwQ) fun b hb => not_lt.1 fun h =>
      hwQ.2 (mem_iUnion₂.2 ⟨b, hb, mem_ball.2 h⟩)) hpun
  have hTn : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 (e w') :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hwT)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  exact differentiableAt_lift (S := (modelDiagram D c hc hdis).Surface) hv
    ⟨mem_univ _, hwT⟩ (A'.sq_apply_of_isPath hM.isPath _ (Ioo_subset_Icc_self hwT.1) _)
    (hFc.continuousAt hTn) (eventually_of_mem hTn hF) hd hI

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
