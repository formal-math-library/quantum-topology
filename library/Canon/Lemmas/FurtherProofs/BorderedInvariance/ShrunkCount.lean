/-
Curves and counts of a bordered diagram with a smaller chart at the puncture.
-/
import Canon.BorderedFloer.Invariants
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.SectorPoint
import Canon.Lemmas.FurtherProofs.BorderedGlue.Basic

/-!
# Counts with a smaller chart at the puncture

The radius of the chart at the puncture plays no role in the counts of curves: the rays to the
puncture stay in one region, and the chords are read near the puncture.  So a diagram and the same
diagram with a shrunk chart have the same type A modules.

## Main results

* `FurtherProofs.BorderedGlue.isCurve_shrinkTo_iff`: the curves are the same.
* `FurtherProofs.BorderedGlue.isTypeAModule_shrinkTo_iff`: the type A modules are the same.
-/

open scoped Topology
open Set Filter BorderedFloer BorderedFloer.AnalyticBorderedDiagram
open FloerTheory.BorderedMoves (endDisc endDisc_subset_source endDisc_mem_nhds ray_iff_scaled)

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k} {H : AnalyticBorderedDiagram W} {s : ℝ}

/-- The points of a ray to the puncture lie in one region. -/
theorem symm_mul_mem_region (hs : s ∈ Ioc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hoff : H.endChart.symm z ∉ H.alphaSet ∪ H.betaSet) :
    H.endChart.symm ((s : ℂ) * z) ∈
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (H.endChart.symm z) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    refine hoff (Or.inl (Or.inl (Or.inl ?_)))
    rw [mem_singleton_iff, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]
  have hu0 : ∀ u ∈ Icc s 1, (0 : ℝ) < u := fun u hu => hs.1.trans_le hu.1
  have hball : ∀ u ∈ Icc s 1, (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun u hu =>
    mul_mem_ball ⟨hu0 u hu, hu.2⟩ hz
  have hc : ContinuousOn (fun u : ℝ => H.endChart.symm ((u : ℂ) * z)) (Icc s 1) :=
    H.endChart.continuousOn_symm.comp (by fun_prop) fun u hu =>
      H.endChart_spec.2.2.1 ▸ hball u hu
  refine (isPreconnected_Icc.image _ hc).subset_connectedComponentIn
    ⟨1, ⟨hs.2, le_rfl⟩, by simp⟩ ?_ (mem_image_of_mem _ ⟨le_rfl, hs.2⟩)
  rintro _ ⟨u, hu, rfl⟩ hmem
  rw [DomainFiniteness.symm_mem_curves_iff H (hball u hu)
    (mul_ne_zero (Complex.ofReal_ne_zero.2 (hu0 u hu).ne') hz0)] at hmem
  rw [DomainFiniteness.symm_mem_curves_iff H hz hz0] at hoff
  exact hoff (hmem.imp fun q hq => (ray_iff_scaled (hu0 u hu) z _).2 hq)

/-- The region of the basepoint is the same. -/
theorem baseRegion_shrinkTo (hs : s ∈ Ioc (0 : ℝ) 1) :
    (shrinkTo H hs).baseRegion = H.baseRegion := by
  have hin : ∀ r ∈ Ioo (0 : ℝ) 1, (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun r hr => by
    simpa [abs_of_pos hr.1] using hr.2
  have hsymm : ∀ r : ℝ, (shrinkTo H hs).endChart.symm (r : ℂ) = H.endChart.symm ((s : ℂ) * r) :=
    fun r => H.shrunkChart_symm_apply hs.1.ne' _
  have hoff : ∀ r ∈ Ioo (0 : ℝ) 1, H.endChart.symm (r : ℂ) ∉ H.alphaSet ∪ H.betaSet :=
    fun r hr hc => by
      have h := DomainFiniteness.baseRay_subset H ⟨r, hr, rfl⟩
      refine hc.elim h.2 fun hb => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 hb
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj h.1
  refine subset_antisymm (iUnion₂_subset ?_) (iUnion₂_subset ?_)
  · rintro _ ⟨r, hr, rfl⟩
    have hsr : s * r ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hs.1 hr.1, (mul_le_of_le_one_left hr.1.le hs.2).trans_lt hr.2⟩
    refine subset_iUnion₂_of_subset (H.endChart.symm ((s * r : ℝ) : ℂ)) ⟨_, hsr, rfl⟩ ?_
    simp only [hsymm, Complex.ofReal_mul]
    exact subset_rfl
  · rintro _ ⟨r, hr, rfl⟩
    refine subset_iUnion₂_of_subset ((shrinkTo H hs).endChart.symm (r : ℂ)) ⟨r, hr, rfl⟩ ?_
    have h := symm_mul_mem_region hs (hin r hr) (hoff r hr)
    rw [← hsymm] at h
    exact (connectedComponentIn_eq h).subset

/-- The middles of the sectors at the puncture lie in the same regions. -/
theorem sectorPoint_shrinkTo_mem (hs : s ∈ Ioc (0 : ℝ) 1) (j : Fin (4 * k + 1)) :
    (shrinkTo H hs).sectorPoint j ∈
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (H.sectorPoint j) := by
  have h := H.sectorPoint_notMem j
  refine (congrArg (· ∈ _) (H.shrunkChart_symm_apply hs.1.ne' _)).mpr
    (symm_mul_mem_region hs ?_ h)
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- **The index is the same.** -/
theorem embeddedIndex_shrinkTo (hs : s ∈ Ioc (0 : ℝ) 1) {n : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    (shrinkTo H hs).embeddedIndex x y n ρs = H.embeddedIndex x y n ρs := by
  have hq : ∀ j, n ((shrinkTo H hs).sectorPoint j) = n (H.sectorPoint j) := fun j =>
    hn _ (H.sectorPoint_notMem j) _ (sectorPoint_shrinkTo_mem hs j)
  have he : (shrinkTo H hs).eulerMeasure n = H.eulerMeasure n :=
    congrArg (fun t : ℚ => FloerAnalysis.eulerMeasure (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n - t / 4) (Finset.sum_congr rfl fun q _ => by rw [hq, hq])
  unfold embeddedIndex
  rw [he]
  rfl

/-- The chords are read near the puncture. -/
theorem hasChord_shrinkTo_iff (hs : s ∈ Ioc (0 : ℝ) 1) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {u : X → H.Surface} (hu : Continuous u) {q : X}
    (hq : u q = H.puncture) (c : Fin (4 * k) × Fin (4 * k)) :
    HasChord (shrinkTo H hs) u q c ↔ H.HasChord u q c := by
  have hsrc : (shrinkTo H hs).endChart.source = endDisc H s := H.shrunkChart_source hs
  have hpolar : ∀ (a : H.Surface) (θ : ℝ),
      (shrinkTo H hs).endChart a = (‖(shrinkTo H hs).endChart a‖ : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) ↔
        H.endChart a = (‖H.endChart a‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := fun a θ => by
    have h := ray_iff_scaled (inv_pos.2 hs.1) (H.endChart a) θ
    rw [Complex.ofReal_inv] at h
    exact h.symm
  constructor
  · rintro ⟨hlt, U, hU, θ, hθc, hθ, hends⟩
    refine ⟨hlt, U, hU, θ, hθc, fun r hr => ?_, hends⟩
    obtain ⟨h1, h2, h3⟩ := hθ r hr
    exact ⟨endDisc_subset_source hs.2 (hsrc.subset h1), (hpolar _ _).1 h2, h3⟩
  · rintro ⟨hlt, U, hU, θ, hθc, hθ, hends⟩
    have hV : u ⁻¹' endDisc H s ∈ 𝓝 q :=
      hu.continuousAt.preimage_mem_nhds (hq ▸ endDisc_mem_nhds hs)
    refine ⟨hlt, U ∩ u ⁻¹' endDisc H s, inter_mem hU hV, θ,
      hθc.mono (sdiff_subset_sdiff_left inter_subset_left), fun r hr => ?_, fun U' hU' a ha => ?_⟩
    · obtain ⟨-, h2, h3⟩ := hθ r ⟨hr.1.1, hr.2⟩
      exact ⟨hsrc.symm.subset hr.1.2, (hpolar _ _).2 h2, h3⟩
    · obtain ⟨r, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hends (U' ∩ u ⁻¹' endDisc H s) (inter_mem hU' hV) a ha
      exact ⟨r, ⟨⟨⟨h1.1, h2, h1.2⟩, h3⟩, h4⟩, h5⟩

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **The curves are the same.** -/
theorem isCurve_shrinkTo_iff (hs : s ∈ Ioc (0 : ℝ) 1) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ} :
    IsEmbeddedCurve (shrinkTo H hs) J x y ρs Pm Pp E u v ↔
      H.IsEmbeddedCurve J x y ρs Pm Pp E u v := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, t, lab, h15, h16, h17⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun q => baseRegion_shrinkTo hs ▸ h12 q,
      h13, h14, t, lab, h15, h16, fun q => ⟨(h17 q).1,
        (hasChord_shrinkTo_iff hs h3.1 ((h7 q).2 q.2) _).1 (h17 q).2⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, t, lab, h15, h16, h17⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      fun q => (baseRegion_shrinkTo (H := H) hs).symm ▸ h12 q,
      h13, h14, t, lab, h15, h16, fun q => ⟨(h17 q).1,
        (hasChord_shrinkTo_iff hs h3.1 ((h7 q).2 q.2) _).2 (h17 q).2⟩⟩

/-- The curves of a class are the same. -/
theorem curves_shrinkTo (hs : s ∈ Ioc (0 : ℝ) 1) (n : H.Surface → ℤ) :
    curves (shrinkTo H hs) J x y n ρs = H.curves J x y n ρs := by
  ext C
  constructor
  · rintro ⟨X, tX, cX, Pm, Pp, E, u, v, h, hn⟩
    exact ⟨X, tX, cX, Pm, Pp, E, u, v, (isCurve_shrinkTo_iff hs).1 h, hn⟩
  · rintro ⟨X, tX, cX, Pm, Pp, E, u, v, h, hn⟩
    exact ⟨X, tX, cX, Pm, Pp, E, u, v, (isCurve_shrinkTo_iff hs).2 h, hn⟩

/-- The moduli spaces are the same. -/
theorem moduliSpace_shrinkTo (hs : s ∈ Ioc (0 : ℝ) 1) (n : H.Surface → ℤ) :
    imageModuliSpace (shrinkTo H hs) J x y n ρs = H.imageModuliSpace J x y n ρs :=
  congrArg (image H.translates) (curves_shrinkTo hs n)

/-- The counts of images are the same. -/
theorem imageCount_shrinkTo (hs : s ∈ Ioc (0 : ℝ) 1) :
    imageCount (shrinkTo H hs) J x y ρs = H.imageCount J x y ρs := by
  have h : ∀ (n : H.Surface → ℤ) (O : Set (Set (H.Surface × ℂ))),
      embeddedIndex (shrinkTo H hs) x y n ρs = 1 ∧
        O ∈ imageModuliSpace (shrinkTo H hs) J x y n ρs ↔
        H.embeddedIndex x y n ρs = 1 ∧ O ∈ H.imageModuliSpace J x y n ρs := fun n O => by
    rw [moduliSpace_shrinkTo]
    refine and_congr_left ?_
    rintro ⟨_, ⟨_, _, _, _, _, _, _, _, _, hn, _⟩, _⟩
    rw [embeddedIndex_shrinkTo hs hn.1]
  have h' : ({O | ∃ n, embeddedIndex (shrinkTo H hs) x y n ρs = 1 ∧
      O ∈ imageModuliSpace (shrinkTo H hs) J x y n ρs} : Set (Set (Set (H.Surface × ℂ)))) =
      {O | ∃ n, H.embeddedIndex x y n ρs = 1 ∧ O ∈ H.imageModuliSpace J x y n ρs} :=
    Set.ext fun O => exists_congr fun n => h n O
  exact congrArg (fun A : Set (Set (Set (H.Surface × ℂ))) => (A.ncard : ZMod 2)) h'

/-- **The counts are the same.** -/
theorem curveCount_shrinkTo (hs : s ∈ Ioc (0 : ℝ) 1) :
    curveCount (shrinkTo H hs) J x y ρs = H.curveCount J x y ρs := by
  by_cases hJ : J ∈ H.admissibleStructures
  · exact (curveCount_eq_imageCount (H := shrinkTo H hs) hJ x y ρs).trans
      ((imageCount_shrinkTo hs).trans (curveCount_eq_imageCount hJ x y ρs).symm)
  · exact (curveCount_of_notMem (H := shrinkTo H hs) hJ x y ρs).trans
      (curveCount_of_notMem hJ x y ρs).symm

open Classical in
/-- The operations are the same. -/
theorem typeAOperation_shrinkTo (hs : s ∈ Ioc (0 : ℝ) 1) (as : List (MatchedAlgebra W)) :
    typeAOperation (shrinkTo H hs) J x as y = H.typeAOperation J x as y :=
  congrArg (fun t : ZMod 2 => (if h : as.length = 1 ∧ x = y then
      (as[0]'(by omega)).coeffAt (H.occupied x) ∅ else 0) + t) (Finset.sum_congr rfl fun ρ _ =>
    congrArg (fun t : ZMod 2 => t * inputCoefficient (H.occupied x) as ρ)
      (curveCount_shrinkTo hs))

/-- **The type A modules are the same.** -/
theorem isTypeAModule_shrinkTo_iff (hs : s ∈ Ioc (0 : ℝ) 1) {M : AInfinityModule (borderedDGA W)} :
    IsTypeAModule (shrinkTo H hs) J M ↔ H.IsTypeAModule J M :=
  and_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl (forall₃_congr fun as _ _ =>
    Eq.congr_right (typeAOperation_shrinkTo hs as)))

end FurtherProofs.BorderedGlue

end
