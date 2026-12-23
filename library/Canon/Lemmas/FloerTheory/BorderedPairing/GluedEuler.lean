/-
The index of a domain of a glued nice diagram is the sum of those of its pieces.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Nice
import Canon.Lemmas.FloerTheory.BorderedNice.EulerMeasure
import Canon.Lemmas.FloerTheory.BorderedPairing.CrossingSums
import Canon.Lemmas.FloerTheory.BorderedPairing.RigidDomains

/-!
# The index of a glued domain

For nice bordered diagrams the Euler measure adds under gluing: a region of the glued diagram is
a bigon or a square of one piece, or is put together from rectangles at the punctures, and then
it is a square, all of them of measure zero.  So the index of a domain of the glued diagram is
the sum of the indices of its pieces without chords.

## Main results

* `FloerTheory.BorderedPairing.eulerMeasure_glued`: the Euler measures add.
* `FloerTheory.BorderedPairing.index_glued`: the indices add.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
  FloerTheory.BorderedNice

noncomputable section

namespace FloerTheory.BorderedPairing

section

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The Euler measure of a function that is one on a region and zero on the others. -/
theorem eulerMeasure_single {R : Set H.Surface}
    (hR : R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet))
    {n : H.Surface → ℤ} (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet, n a = R.indicator 1 a) :
    H.eulerMeasure n = regionMeasure H R := by
  classical
  obtain ⟨x, hx, hRx⟩ := exists_eq_component hR
  have hrc : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a := by
    intro a ha b hb
    rw [hn a ha, hn b (connectedComponentIn_subset _ _ hb), indicator_apply, indicator_apply]
    refine if_congr ?_ rfl rfl
    rw [hRx]
    exact ⟨fun h => connectedComponentIn_eq h ▸ connectedComponentIn_eq hb ▸
        mem_connectedComponentIn ha,
      fun h => connectedComponentIn_eq h ▸ hb⟩
  rw [eulerMeasure_eq_sum hrc, Finset.sum_eq_single R]
  · have hne : R.Nonempty := ⟨x, hRx ▸ mem_connectedComponentIn hx⟩
    have hmem := hne.some_mem
    rw [regionValue, dif_pos hne,
      hn _ (show hne.some ∈ (H.alphaSet ∪ H.betaSet)ᶜ from
        connectedComponentIn_subset _ _ (hRx.subset hmem)),
      indicator_of_mem hmem, Pi.one_apply, Int.cast_one, one_mul]
  · intro R' hR' hne
    obtain ⟨y, hy, hRy⟩ := exists_eq_component ((BorderedFloer.finite_regions (H := H)).mem_toFinset.1 hR')
    have hne' : R'.Nonempty := ⟨y, hRy ▸ mem_connectedComponentIn hy⟩
    have hmem := hne'.some_mem
    rw [regionValue, dif_pos hne',
      hn _ (show hne'.some ∈ (H.alphaSet ∪ H.betaSet)ᶜ from
        connectedComponentIn_subset _ _ (hRy.subset hmem)), indicator_of_notMem ?_,
      Int.cast_zero, zero_mul]
    intro h
    exact hne ((hRy.trans (connectedComponentIn_eq (hRy ▸ hmem))).trans
      ((connectedComponentIn_eq (hRx ▸ h)).symm.trans hRx.symm))
  · exact fun h => absurd ((BorderedFloer.finite_regions (H := H)).mem_toFinset.2 hR) h

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {e : OpenPartialHomeomorph H.Surface Y} {L U : Set Y}

/-- A region of a piece that a region of the surface reaches without an inner region of the piece
is a rectangle at the puncture. -/
theorem IsPieceOf.rectangle_of_reached (he : IsPieceOf H e L U) (hnice : IsNiceBordered H)
    {y : Y} (hnone : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), x ∉ H.alphaSet ∪ H.betaSet →
      e x ∈ connectedComponentIn (L ∪ U)ᶜ y →
      ¬ Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) H.endChart.source)
    (hbase : ∀ a ∈ H.baseRay, e (radialPush H a) ∉ connectedComponentIn (L ∪ U)ᶜ y)
    {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet)
    (haR : e (radialPush H a) ∈ connectedComponentIn (L ∪ U)ᶜ y) :
    ∃ q q' : Fin (4 * k), q'.val = q.val + 1 ∧
      IsEndRectangle H q q' (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) ∧
      Gluing.HasCorners H.alphaSet H.betaSet 2
        (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) := by
  have hdis : Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) H.baseRay :=
    disjoint_left.2 fun z hz hzb => hbase z hzb ((connectedComponentIn_eq haR).symm ▸
      push_mem_component H e he.mem_source he.mem_lower he.mem_upper ha hz)
  rcases hnice.2 a ha hdis with ⟨hd, -, -⟩ | h
  · have hda : a ∉ H.endChart.symm '' ball 0 (1 / 2) :=
      notMem_disc H (disjoint_left.1 hd (mem_connectedComponentIn ha))
        (ball_subset_ball (by norm_num))
    exact absurd hd (hnone a hda ha (by rwa [radialPush_of_notMem H hda] at haR))
  · exact h

/-- A rectangle at the puncture has measure zero. -/
theorem regionMeasure_rectangle (hnice : IsNiceBordered H) {R : Set H.Surface}
    (hR : R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet))
    {q q' : Fin (4 * k)} (hq : q'.val = q.val + 1) (hrect : IsEndRectangle H q q' R)
    (hcor : Gluing.HasCorners H.alphaSet H.betaSet 2 R) : regionMeasure H R = 0 := by
  classical
  obtain ⟨h, hhc, hhi, himg, -⟩ := id hrect
  have hball := (nonempty_homeomorph_rectangle zero_lt_one zero_lt_one hhc hhi).2
  rw [himg] at hball
  have h1 : (Finset.univ.filter fun p : Fin (4 * k) => H.sectorPoint p.castSucc ∈ R) = {q'} := by
    ext p
    simp [sectorPoint_mem_iff hq hrect, Fin.ext_iff, hq]
  have h2 : (Finset.univ.filter fun p : Fin (4 * k) => H.sectorPoint p.succ ∈ R) = {q} := by
    ext p
    simp [sectorPoint_mem_iff hq hrect, Fin.ext_iff]
  simp only [regionMeasure, h1, h2, Finset.card_singleton,
    Cells.eulerCharacteristic_of_homeomorph_ball hball, cornerCount_of_hasCorners hnice.1 hR hcor]
  norm_num

/-- A function that is one on a region and not negative elsewhere has at least the corners of
that region. -/
theorem cornerCount_le_sum {R : Set H.Surface} {n : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet, R.indicator 1 a ≤ n a) :
    (FloerAnalysis.cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) R : ℚ) ≤
      4 * ∑ᶠ p ∈ H.alphaSet ∩ H.betaSet,
        pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n p := by
  have hset : {p | IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) p} =
      H.alphaSet ∩ H.betaSet := Set.ext fun p => isCrossing_iff_mem
  have hfin := hset.symm ▸ BorderedFloer.finite_crossings (H := H)
  rw [cornerCount_eq_sum hfin, ← finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_congr hset fun p _ => rfl, finsum_mem_eq_finite_toFinset_sum _
      (BorderedFloer.finite_crossings (H := H)), finsum_mem_eq_finite_toFinset_sum _
      (BorderedFloer.finite_crossings (H := H))]
  gcongr with p
  exact pointMeasureAt_mono (fun q hq => hn q (by rwa [BorderedFloer.offCurves_eq] at hq)) p

end

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W) (hd : 0 < H₁.genus + H₂.genus)

/-- The indicator of a region is constant on the regions. -/
theorem indicator_eq_on_regions {X : Type*} [TopologicalSpace X] {O : Set X} {y : X} :
    ∀ p ∈ O, ∀ q ∈ connectedComponentIn O p,
      (connectedComponentIn O y).indicator (1 : X → ℤ) q =
        (connectedComponentIn O y).indicator (1 : X → ℤ) p := by
  classical
  intro p hp q hq
  rw [indicator_apply, indicator_apply]
  exact if_congr ⟨fun h => connectedComponentIn_eq h ▸ connectedComponentIn_eq hq ▸
    mem_connectedComponentIn hp, fun h => connectedComponentIn_eq h ▸ hq⟩ rfl rfl

/-- **A region of the glued diagram has the measure of its pieces.** -/
theorem eulerMeasure_glued_region (h₁ : IsNiceBordered H₁) (h₂ : IsNiceBordered H₂)
    {y : GluedSurface H₁ H₂}
    (hy : y ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))
    (hb : gluedBasepoint H₁ H₂ ∉ connectedComponentIn
      (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ y) :
    eulerMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower) (range ∘ (gluedDiagram H₁ H₂ hd).upper)
        ((connectedComponentIn (circleSet (lowerCircle H₁ H₂) ∪
          circleSet (upperCircle H₁ H₂))ᶜ y).indicator 1) =
      H₁.eulerMeasure (pieceDomain H₁ (left H₁ H₂) ((connectedComponentIn
        (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ y).indicator 1)) +
      H₂.eulerMeasure (pieceDomain H₂ (right H₁ H₂) ((connectedComponentIn
        (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ y).indicator 1)) := by
  classical
  set O := (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ with hO
  set R := connectedComponentIn O y with hR
  set a' : Fin (gluedDiagram H₁ H₂ hd).d → Set (GluedSurface H₁ H₂) := range ∘ (gluedDiagram H₁ H₂ hd).lower
  set b' : Fin (gluedDiagram H₁ H₂ hd).d → Set (GluedSurface H₁ H₂) := range ∘ (gluedDiagram H₁ H₂ hd).upper
  have hoff : offCurves a' b' = O := offCurves_glued_eq H₁ H₂ hd
  have hreg : R ∈ regions a' b' := ⟨y, hoff.symm ▸ hy, by rw [hoff]⟩
  have hf : ∀ p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂),
      ∀ p' ∈ connectedComponentIn O p,
        R.indicator (1 : GluedSurface H₁ H₂ → ℤ) p' = R.indicator 1 p := indicator_eq_on_regions
  have hw : R.indicator (1 : GluedSurface H₁ H₂ → ℤ) (gluedBasepoint H₁ H₂) = 0 :=
    indicator_of_notMem hb _
  set N₁ := pieceDomain H₁ (left H₁ H₂) (R.indicator 1) with hN₁
  set N₂ := pieceDomain H₂ (right H₁ H₂) (R.indicator 1) with hN₂
  have hr₁ := (isPieceOf_left H₁ H₂).pieceDomain_eq_on_regions hf
  have hr₂ := (isPieceOf_right H₁ H₂).pieceDomain_eq_on_regions hf
  have hfin : {p | IsCrossing a' b' p}.Finite := by
    refine ((Cells.cellPair (gluedDiagram H₁ H₂ hd)).finite_crossings_set).subset fun p hp => ?_
    exact (Cells.cellPair (gluedDiagram H₁ H₂ hd)).isCrossing_iff.1 hp
  have hcR : (FloerAnalysis.cornerCount a' b' R : ℚ) = 4 *
      ((∑ᶠ p ∈ H₁.alphaSet ∩ H₁.betaSet, pointMeasureAt (fun _ : Fin 1 => H₁.alphaSet)
          (fun _ : Fin 1 => H₁.betaSet) N₁ p) +
        ∑ᶠ p ∈ H₂.alphaSet ∩ H₂.betaSet, pointMeasureAt (fun _ : Fin 1 => H₂.alphaSet)
          (fun _ : Fin 1 => H₂.betaSet) N₂ p) :=
    (cornerCount_eq_sum hfin R).trans (congrArg _ (sum_crossings_eq H₁ H₂ hd hf hfin))
  refine (eulerMeasure_indicator hreg).trans ?_
  obtain ⟨hb₁, hb₂⟩ := pieceDomain_baseRay H₁ H₂ hf hw
  -- a region inside one piece
  have hinner : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z)
      (e : OpenPartialHomeomorph H.Surface (GluedSurface H₁ H₂))
      (_ : IsPieceOf H e (circleSet (lowerCircle H₁ H₂)) (circleSet (upperCircle H₁ H₂)))
      (_ : IsNiceBordered H) (x : H.Surface), x ∉ H.alphaSet ∪ H.betaSet → e x ∈ R →
      Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) H.endChart.source →
      (∀ a ∈ H.baseRay, pieceDomain H e (R.indicator 1) a = 0) →
      R = e '' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x ∧
        (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) = 1 ∧
        H.eulerMeasure (pieceDomain H e (R.indicator 1)) = 1 -
          (∑ᶠ p ∈ H.alphaSet ∩ H.betaSet, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
            (fun _ : Fin 1 => H.betaSet) (pieceDomain H e (R.indicator 1)) p) := by
    intro m Z H e he hn x hx hxR hdis hbase
    set R₁ := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x with hR₁
    obtain ⟨heq, ⟨ψ⟩⟩ := piece_region H e he.mem_source he.mem_lower he.mem_upper hx hdis
    have hRe : R = e '' R₁ := (connectedComponentIn_eq hxR).trans heq
    have hout : ∀ z ∈ R₁, z ∉ H.endChart.symm '' ball 0 (1 / 2) := fun z hz =>
      notMem_disc H (disjoint_left.1 hdis hz) (ball_subset_ball (by norm_num))
    have hval : ∀ a ∉ H.alphaSet ∪ H.betaSet,
        pieceDomain H e (R.indicator 1) a = R₁.indicator 1 a := by
      intro a ha
      rw [pieceDomain_apply ha, indicator_apply, indicator_apply]
      refine if_congr ?_ rfl rfl
      have hne : a ≠ H.puncture := fun h => ha (h ▸ .inl (.inl (.inl rfl)))
      have hpush := radialPush_value H (n := R₁.indicator (1 : H.Surface → ℤ))
        indicator_eq_on_regions ha
      rw [indicator_apply, indicator_apply] at hpush
      rw [hRe]
      constructor
      · rintro ⟨z, hz, hze⟩
        rw [e.injOn (he.mem_source z (hout z hz))
          (he.mem_source _ (radialPush_notMem H a hne)) hze] at hz
        simpa [hz] using hpush.symm
      · intro h
        refine mem_image_of_mem e ?_
        simpa [h] using hpush
    have hxb : Disjoint R₁ H.baseRay := disjoint_left.2 fun z hz hzb => by
      have := hbase z hzb
      rw [hval z (connectedComponentIn_subset _ _ hz), indicator_of_mem hz, Pi.one_apply] at this
      exact one_ne_zero this
    have hreg₁ : R₁ ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) :=
      ⟨x, (BorderedFloer.offCurves_eq (H := H)).symm ▸ hx, by rw [BorderedFloer.offCurves_eq]⟩
    obtain ⟨-, hball, -⟩ | ⟨q, q', hq, hrect, -⟩ := hn.2 x hx hxb
    swap
    · exact absurd (endPoint_spec H q q' (1 / 2) (t := 1 / 2) ⟨by norm_num, by norm_num⟩).1
        (disjoint_left.1 hdis (endPoint_mem H hrect))
    have hnone : ∀ j, H.sectorPoint j ∉ R₁ := fun j hj => disjoint_left.1 hdis hj (by
      obtain ⟨θ, -, -, hθ⟩ := exists_inSector_sectorPoint H j
      rw [hθ]
      exact H.endChart.map_target (mem_endChart_target H (by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; norm_num)))
    obtain ⟨φ⟩ := hball
    refine ⟨hRe, ?_, ?_⟩
    · exact_mod_cast Cells.eulerCharacteristic_of_homeomorph_ball
        ⟨(Homeomorph.setCongr hRe).trans (ψ.symm.trans φ)⟩
    have hset : {p | IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) p} =
        H.alphaSet ∩ H.betaSet := Set.ext fun p => isCrossing_iff_mem
    have hfinH := hset.symm ▸ BorderedFloer.finite_crossings (H := H)
    have hc₁ : (FloerAnalysis.cornerCount (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) R₁ : ℚ) = 4 * ∑ᶠ p ∈ H.alphaSet ∩ H.betaSet,
          pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
            (pieceDomain H e (R.indicator 1)) p := by
      rw [cornerCount_eq_sum hfinH, ← finsum_mem_eq_finite_toFinset_sum _ hfinH]
      refine congrArg _ (finsum_mem_congr hset fun p _ => le_antisymm ?_ ?_) <;>
        refine pointMeasureAt_mono (fun z hz => (le_of_eq ?_)) p
      · exact (hval z (by rwa [BorderedFloer.offCurves_eq] at hz)).symm
      · exact hval z (by rwa [BorderedFloer.offCurves_eq] at hz)
    rw [eulerMeasure_single hreg₁ hval, regionMeasure, hc₁,
      Cells.eulerCharacteristic_of_homeomorph_ball ⟨φ⟩]
    simp [hnone]
  -- the other piece does not meet it
  have hzero : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z)
      (e : OpenPartialHomeomorph H.Surface (GluedSurface H₁ H₂)),
      (∀ a ∉ H.alphaSet ∪ H.betaSet, e (radialPush H a) ∉ R) →
      H.eulerMeasure (pieceDomain H e (R.indicator 1)) = 0 ∧
        ∑ᶠ p ∈ H.alphaSet ∩ H.betaSet, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
          (fun _ : Fin 1 => H.betaSet) (pieceDomain H e (R.indicator 1)) p = 0 := by
    intro m Z H e h
    have h0 : pieceDomain H e (R.indicator 1) = 0 := funext fun a => by
      by_cases ha : a ∈ H.alphaSet ∪ H.betaSet
      · rw [pieceDomain_eq_zero ha]; rfl
      · rw [pieceDomain_apply ha, indicator_of_notMem (h a ha)]; rfl
    refine ⟨?_, finsum_mem_eq_zero_of_forall_eq_zero fun p _ => ?_⟩
    · rw [h0, eulerMeasure_eq_sum fun _ _ _ _ => rfl]
      exact Finset.sum_eq_zero fun R' _ => by
        unfold regionValue
        split_ifs <;> simp
    · simp [h0, pointMeasureAt]
  by_cases hcase₁ : ∃ x ∉ H₁.alphaSet ∪ H₁.betaSet, left H₁ H₂ x ∈ R ∧
      Disjoint (connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ x) H₁.endChart.source
  · obtain ⟨x, hx, hxR, hdis⟩ := hcase₁
    obtain ⟨hRe, hχ, he₁⟩ := hinner H₁ _ (isPieceOf_left H₁ H₂) h₁ x hx hxR hdis hb₁
    obtain ⟨he₂, hc₂⟩ := hzero H₂ (right H₁ H₂) fun a ha h => by
      rw [hRe] at h
      obtain ⟨z, hz, hze⟩ := h
      exact left_ne_right H₁ H₂ (disjoint_left.1 hdis hz) (mem_piece' H₁ H₂
        (radialPush_notMem H₂ a fun h => ha (h ▸ .inl (.inl (.inl rfl))))) hze
    rw [← hN₁] at he₁
    rw [← hN₂] at he₂ hc₂
    rw [hχ, hcR, hc₂, he₁, he₂]
    ring
  by_cases hcase₂ : ∃ x ∉ H₂.alphaSet ∪ H₂.betaSet, right H₁ H₂ x ∈ R ∧
      Disjoint (connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ x) H₂.endChart.source
  · obtain ⟨x, hx, hxR, hdis⟩ := hcase₂
    obtain ⟨hRe, hχ, he₂⟩ := hinner H₂ _ (isPieceOf_right H₁ H₂) h₂ x hx hxR hdis hb₂
    obtain ⟨he₁, hc₁⟩ := hzero H₁ (left H₁ H₂) fun a ha h => by
      rw [hRe] at h
      obtain ⟨z, hz, hze⟩ := h
      exact right_ne_left H₁ H₂ (disjoint_left.1 hdis hz) (mem_piece H₁ H₂
        (radialPush_notMem H₁ a fun h => ha (h ▸ .inl (.inl (.inl rfl))))) hze.symm
    rw [← hN₂] at he₂
    rw [← hN₁] at he₁ hc₁
    rw [hχ, hcR, hc₁, he₂, he₁]
    ring
  -- otherwise all regions of the pieces in it are rectangles
  have hrect₁ : ∀ a ∉ H₁.alphaSet ∪ H₁.betaSet, N₁ a ≠ 0 → ∃ q q' : Fin (4 * k),
      q'.val = q.val + 1 ∧ IsEndRectangle H₁ q q'
        (connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ a) ∧
      Gluing.HasCorners H₁.alphaSet H₁.betaSet 2
        (connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ a) := by
    intro a ha hne
    refine (isPieceOf_left H₁ H₂).rectangle_of_reached h₁ (y := y)
      (fun x _ hx hxR hdis => hcase₁ ⟨x, hx, hxR, hdis⟩) (fun z hz hzR => ?_) ha ?_
    · have hzc : z ∉ H₁.alphaSet ∪ H₁.betaSet := fun h => by
        obtain ⟨hsrc, hna⟩ := DomainFiniteness.baseRay_subset H₁ hz
        rcases h with h | h
        · exact hna h
        · obtain ⟨j, hj⟩ := mem_iUnion.1 h
          exact disjoint_left.1 (H₁.circle_spec.1 j).2 hj hsrc
      have := hb₁ z hz
      rw [pieceDomain_apply hzc, indicator_of_mem (show left H₁ H₂ (radialPush H₁ z) ∈ R from hzR)]
        at this
      exact one_ne_zero this
    · by_contra h
      exact hne (by rw [hN₁, pieceDomain_apply ha, indicator_of_notMem h])
  have hrect₂ : ∀ a ∉ H₂.alphaSet ∪ H₂.betaSet, N₂ a ≠ 0 → ∃ q q' : Fin (4 * k),
      q'.val = q.val + 1 ∧ IsEndRectangle H₂ q q'
        (connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ a) ∧
      Gluing.HasCorners H₂.alphaSet H₂.betaSet 2
        (connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ a) := by
    intro a ha hne
    refine (isPieceOf_right H₁ H₂).rectangle_of_reached h₂ (y := y)
      (fun x _ hx hxR hdis => hcase₂ ⟨x, hx, hxR, hdis⟩) (fun z hz hzR => ?_) ha ?_
    · have hzc : z ∉ H₂.alphaSet ∪ H₂.betaSet := fun h => by
        obtain ⟨hsrc, hna⟩ := DomainFiniteness.baseRay_subset H₂ hz
        rcases h with h | h
        · exact hna h
        · obtain ⟨j, hj⟩ := mem_iUnion.1 h
          exact disjoint_left.1 (H₂.circle_spec.1 j).2 hj hsrc
      have := hb₂ z hz
      rw [pieceDomain_apply hzc,
        indicator_of_mem (show right H₁ H₂ (radialPush H₂ z) ∈ R from hzR)] at this
      exact one_ne_zero this
    · by_contra h
      exact hne (by rw [hN₂, pieceDomain_apply ha, indicator_of_notMem h])
  have heuler : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z)
      (_ : IsNiceBordered H) (n : H.Surface → ℤ),
      (∀ a ∉ H.alphaSet ∪ H.betaSet,
        ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) →
      (∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≠ 0 → ∃ q q' : Fin (4 * m), q'.val = q.val + 1 ∧
        IsEndRectangle H q q' (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) ∧
        Gluing.HasCorners H.alphaSet H.betaSet 2
          (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a)) →
      H.eulerMeasure n = 0 := by
    intro m Z H hn n hrc hn0
    rw [eulerMeasure_eq_sum hrc]
    refine Finset.sum_eq_zero fun R' hR' => ?_
    rw [Set.Finite.mem_toFinset] at hR'
    obtain ⟨x, hx, hRx⟩ := exists_eq_component hR'
    by_cases h0 : n x = 0
    · have hne : R'.Nonempty := ⟨x, hRx ▸ mem_connectedComponentIn hx⟩
      have hmem := hne.some_mem
      rw [regionValue, dif_pos hne, hrc x hx _ (hRx ▸ hmem), h0, Int.cast_zero, zero_mul]
    · obtain ⟨q, q', hq, hr, hc⟩ := hn0 x hx h0
      rw [regionMeasure_rectangle hn hR' hq (hRx ▸ hr) (hRx ▸ hc), mul_zero]
  rw [heuler H₁ h₁ N₁ hr₁ hrect₁, heuler H₂ h₂ N₂ hr₂ hrect₂, add_zero]
  -- so it is a square
  have hcorn : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z)
      (_ : IsNiceBordered H) (n : H.Surface → ℤ),
      (∀ a ∉ H.alphaSet ∪ H.betaSet,
        ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) →
      (∀ a ∉ H.alphaSet ∪ H.betaSet, 0 ≤ n a) → ∀ a ∉ H.alphaSet ∪ H.betaSet, n a = 1 →
      Gluing.HasCorners H.alphaSet H.betaSet 2
          (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) →
      2 ≤ 4 * ∑ᶠ p ∈ H.alphaSet ∩ H.betaSet,
        pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n p := by
    intro m Z H hn n hrc hpos a ha h1 hc
    refine le_trans ?_ (cornerCount_le_sum (R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a)
      fun b hb => ?_)
    · rw [cornerCount_of_hasCorners hn.1
        ⟨a, (BorderedFloer.offCurves_eq (H := H)).symm ▸ ha, by rw [BorderedFloer.offCurves_eq]⟩ hc]
      norm_num
    · rw [indicator_apply]
      split_ifs with h
      · rw [hrc a ha b h, h1]; rfl
      · exact hpos b hb
  have hind : ∀ p, 0 ≤ R.indicator (1 : GluedSurface H₁ H₂ → ℤ) p := fun p =>
    indicator_nonneg (fun _ _ => zero_le_one) p
  have hpos₁ : ∀ a ∉ H₁.alphaSet ∪ H₁.betaSet, 0 ≤ N₁ a := fun a ha => by
    rw [hN₁, pieceDomain_apply ha]; exact hind _
  have hpos₂ : ∀ a ∉ H₂.alphaSet ∪ H₂.betaSet, 0 ≤ N₂ a := fun a ha => by
    rw [hN₂, pieceDomain_apply ha]; exact hind _
  have hone : ∀ p ∈ R, R.indicator (1 : GluedSurface H₁ H₂ → ℤ) p = 1 := fun p hp =>
    indicator_of_mem hp _
  have hmatch : ∀ j, N₂ (H₂.sectorPoint j.rev) = N₁ (H₁.sectorPoint j) := fun j =>
    pieceDomain_sectorPoint_rev H₁ H₂ hf j
  obtain ⟨j, hj⟩ : ∃ j, N₁ (H₁.sectorPoint j) = 1 := by
    have hsec : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z)
        (n : H.Surface → ℤ), (∀ a ∉ H.alphaSet ∪ H.betaSet,
          ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) →
        ∀ a ∉ H.alphaSet ∪ H.betaSet, n a = 1 → ∀ {q q' : Fin (4 * m)}, q'.val = q.val + 1 →
        IsEndRectangle H q q' (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) →
        ∃ j, n (H.sectorPoint j) = 1 := fun H n hrc a ha h1 q q' hq hr =>
      ⟨q.succ, (hrc a ha _ ((sectorPoint_mem_iff hq hr).2 (by simp))).trans h1⟩
    rcases exists_piece_or_neck H₁ H₂ hy with
      ⟨x, hx, hx', he⟩ | ⟨x, hx, hx', he⟩ | ⟨r, hr, θ, -, j, hj, he⟩
    · have h1 : N₁ x = 1 := by
        rw [hN₁, pieceDomain_of_notMem hx' hx, he, hone y (mem_connectedComponentIn hy)]
      obtain ⟨q, q', hq, hrect, -⟩ := hrect₁ x hx' (h1 ▸ one_ne_zero)
      exact hsec H₁ N₁ hr₁ x hx' h1 hq hrect
    · have h1 : N₂ x = 1 := by
        rw [hN₂, pieceDomain_of_notMem hx' hx, he, hone y (mem_connectedComponentIn hy)]
      obtain ⟨q, q', hq, hrect, -⟩ := hrect₂ x hx' (h1 ▸ one_ne_zero)
      obtain ⟨j, hj⟩ := hsec H₂ N₂ hr₂ x hx' h1 hq hrect
      exact ⟨j.rev, by rw [← hmatch, Fin.rev_rev, hj]⟩
    · refine ⟨j, ?_⟩
      rw [hN₁, ← apply_neck H₁ H₂ hf ⟨by linarith [hr.1], by linarith [hr.2]⟩ hj, he,
        hone y (mem_connectedComponentIn hy)]
  have hj₂ : N₂ (H₂.sectorPoint j.rev) = 1 := by rw [hmatch, hj]
  obtain ⟨-, -, -, -, hc₁⟩ := hrect₁ _ (H₁.sectorPoint_notMem j) (hj ▸ one_ne_zero)
  obtain ⟨-, -, -, -, hc₂⟩ := hrect₂ _ (H₂.sectorPoint_notMem j.rev) (hj₂ ▸ one_ne_zero)
  have hge₁ := hcorn H₁ h₁ N₁ hr₁ hpos₁ _ (H₁.sectorPoint_notMem j) hj hc₁
  have hge₂ := hcorn H₂ h₂ N₂ hr₂ hpos₂ _ (H₂.sectorPoint_notMem j.rev) hj₂ hc₂
  have hn := isNiceDiagram_gluedDiagram H₁ H₂ hd h₁ h₂
  set P := Cells.cellPair (gluedDiagram H₁ H₂ hd)
  have hPoff : P.off = O := hoff
  have hregion : P.regionOf y = R := by
    show connectedComponentIn P.off y = R
    rw [hPoff]
    rfl
  have hdisj : Disjoint (P.regionOf y) (range (gluedDiagram H₁ H₂ hd).w) :=
    disjoint_left.2 fun p hp ⟨_, hm⟩ => hb (by rw [← hm, hregion] at hp; exact hp)
  obtain ⟨n, hn24, hpoly⟩ : ∃ n, (n = 2 ∨ n = 4) ∧ Manifold3.IsPolygonRegion univ
      (P.union false) (P.union true) n (P.regionOf y) := by
    rcases (Cells.isNice_cellPair hn).isPolygonRegion (hPoff.symm ▸ hy) hdisj with h | h
    exacts [⟨2, Or.inl rfl, h⟩, ⟨4, Or.inr rfl, h⟩]
  have hcount : FloerAnalysis.cornerCount a' b' R = n := by
    rw [← hregion]
    exact (P.cornerCount_eq (hPoff.symm ▸ hy)).trans (P.ncard_of_isPolygonRegion hpoly)
  have hχ : (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) = 1 := by
    rw [← hregion]
    exact_mod_cast Cells.eulerCharacteristic_of_homeomorph_ball hpoly.2.1
  rw [hcount] at hcR ⊢
  rcases hn24 with rfl | rfl
  · push_cast at hcR
    linarith
  · rw [hχ]
    norm_num

variable {f : GluedSurface H₁ H₂ → ℤ}
  (hf : ∀ p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂),
    ∀ p' ∈ connectedComponentIn
      (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ p, f p' = f p)
  (hw : f (gluedBasepoint H₁ H₂) = 0)
include hf hw

/-- **The Euler measures add** under gluing of nice diagrams. -/
theorem eulerMeasure_glued (h₁ : IsNiceBordered H₁) (h₂ : IsNiceBordered H₂) :
    eulerMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower) (range ∘ (gluedDiagram H₁ H₂ hd).upper) f =
      H₁.eulerMeasure (pieceDomain H₁ (left H₁ H₂) f) +
        H₂.eulerMeasure (pieceDomain H₂ (right H₁ H₂) f) := by
  classical
  set a' : Fin (gluedDiagram H₁ H₂ hd).d → Set (GluedSurface H₁ H₂) := range ∘ (gluedDiagram H₁ H₂ hd).lower
  set b' : Fin (gluedDiagram H₁ H₂ hd).d → Set (GluedSurface H₁ H₂) := range ∘ (gluedDiagram H₁ H₂ hd).upper
  set O := (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ with hO
  have hoff : offCurves a' b' = O := offCurves_glued_eq H₁ H₂ hd
  set P := Cells.cellPair (gluedDiagram H₁ H₂ hd)
  have hn := Cells.isNice_cellPair (isNiceDiagram_gluedDiagram H₁ H₂ hd h₁ h₂)
  have hfin : {R : Set (GluedSurface H₁ H₂) | R ∈ regions a' b' ∧ gluedBasepoint H₁ H₂ ∉ R}.Finite := by
    refine (finite_range P.cornerRegion).subset ?_
    rintro _ ⟨⟨x, hx, rfl⟩, hb⟩
    exact hn.exists_corner hx
      (disjoint_left.2 fun p hp ⟨_, hm⟩ => hb (by rw [← hm] at hp; exact hp))
  set S := hfin.toFinset
  have hmem : ∀ {R}, R ∈ S → ∃ x ∈ O, R = connectedComponentIn O x ∧ gluedBasepoint H₁ H₂ ∉ R := by
    intro R hR
    obtain ⟨⟨x, hx, rfl⟩, hb⟩ := hfin.mem_toFinset.1 hR
    rw [hoff] at hx hb ⊢
    exact ⟨x, hx, rfl, hb⟩
  set v : Set (GluedSurface H₁ H₂) → ℤ := regionValue f
  have hval : ∀ x ∈ O, v (connectedComponentIn O x) = f x := fun x hx => by
    have hne : (connectedComponentIn O x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
    have hs := hne.some_mem
    simp only [v, regionValue, dif_pos hne]
    exact hf x hx _ hs
  -- the function is the combination of the indicators of these regions
  have hsum : ∀ q ∈ O, f q = ∑ R ∈ S, v R * R.indicator 1 q := by
    intro q hq
    by_cases hb : gluedBasepoint H₁ H₂ ∈ connectedComponentIn O q
    · rw [Finset.sum_eq_zero fun R hR => ?_]
      · rw [← hf q hq _ hb, hw]
      · obtain ⟨x, hx, rfl, hbx⟩ := hmem hR
        rw [indicator_of_notMem fun (h : q ∈ connectedComponentIn O x) => hbx ((connectedComponentIn_eq h).symm ▸ hb), mul_zero]
    · rw [Finset.sum_eq_single (connectedComponentIn O q)]
      · rw [hval q hq, indicator_of_mem (mem_connectedComponentIn hq), Pi.one_apply, mul_one]
      · intro R hR hne
        obtain ⟨x, hx, rfl, -⟩ := hmem hR
        rw [indicator_of_notMem fun (h : q ∈ connectedComponentIn O x) =>
          hne (connectedComponentIn_eq h), mul_zero]
      · exact fun h => absurd (hfin.mem_toFinset.2
          ⟨⟨q, hoff.symm ▸ hq, by rw [hoff]⟩, hb⟩) h
  have hpiece : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z)
      (e : OpenPartialHomeomorph H.Surface (GluedSurface H₁ H₂))
      (_ : IsPieceOf H e (circleSet (lowerCircle H₁ H₂)) (circleSet (upperCircle H₁ H₂))),
      H.eulerMeasure (pieceDomain H e f) =
        ∑ R ∈ S, (v R : ℚ) * H.eulerMeasure (pieceDomain H e (R.indicator 1)) := by
    intro m Z H e he
    have hterm : ∀ R ∈ S, (v R : ℚ) * H.eulerMeasure (pieceDomain H e (R.indicator 1)) =
        ∑ R' ∈ (BorderedFloer.finite_regions (H := H)).toFinset, (v R : ℚ) *
          ((regionValue (pieceDomain H e (R.indicator 1)) R' : ℚ) * regionMeasure H R') := by
      intro R hR
      obtain ⟨x, -, rfl, -⟩ := hmem hR
      rw [eulerMeasure_eq_sum (he.pieceDomain_eq_on_regions (indicator_eq_on_regions (O := O) (y := x))),
        Finset.mul_sum]
    rw [eulerMeasure_eq_sum (he.pieceDomain_eq_on_regions hf), Finset.sum_congr rfl hterm,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun R' hR' => ?_
    rw [Set.Finite.mem_toFinset] at hR'
    obtain ⟨x, hx, hRx⟩ := exists_eq_component hR'
    have hne : R'.Nonempty := ⟨x, hRx ▸ mem_connectedComponentIn hx⟩
    have hs : hne.some ∈ (H.alphaSet ∪ H.betaSet)ᶜ :=
      connectedComponentIn_subset _ _ (hRx.subset hne.some_mem)
    simp only [← mul_assoc, ← Finset.sum_mul, regionValue, dif_pos hne, pieceDomain_apply hs]
    congr 1
    rw [hsum _ (restrict_notMem H e he.mem_lower he.mem_upper hs)]
    push_cast
    rfl
  rw [hpiece H₁ _ (isPieceOf_left H₁ H₂), hpiece H₂ _ (isPieceOf_right H₁ H₂),
    ← Finset.sum_add_distrib]
  show FloerAnalysis.eulerMeasure (S := GluedSurface H₁ H₂) a' b' f = _
  unfold FloerAnalysis.eulerMeasure
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := S) _ ?_]
  · refine Finset.sum_congr rfl fun R hR => ?_
    obtain ⟨x, hx, rfl, hbx⟩ := hmem hR
    rw [← mul_add, ← eulerMeasure_glued_region H₁ H₂ hd h₁ h₂ hx hbx]
    exact congrArg _ (eulerMeasure_indicator (a := a') (b := b')
      ⟨x, hoff.symm ▸ hx, by rw [hoff]⟩).symm
  · ext R
    simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe]
    refine ⟨fun ⟨hR, hne⟩ => ⟨hfin.mem_toFinset.2 ⟨hR, fun hb => hne ?_⟩, hne⟩,
      fun ⟨hR, hne⟩ => ⟨(hfin.mem_toFinset.1 hR).1, hne⟩⟩
    obtain ⟨x, hx, rfl⟩ := hR
    rw [hoff] at hx hb ⊢
    rw [show regionValue f (connectedComponentIn O x) = v (connectedComponentIn O x) from rfl,
      hval x hx, ← hf x hx _ hb, hw, Int.cast_zero, zero_mul]

/-- **The indices add.** -/
theorem index_glued (h₁ : IsNiceBordered H₁) (h₂ : IsNiceBordered H₂)
    (z w : (gluedDiagram H₁ H₂ hd).Generator) {x₁ y₁ : H₁.Generator} {x₂ y₂ : H₂.Generator}
    (hz : ∀ t, SymmetricProductSpace.mk t = z.1 →
      range t = left H₁ H₂ '' x₁.1 ∪ right H₁ H₂ '' x₂.1)
    (hz' : ∀ t, SymmetricProductSpace.mk t = w.1 →
      range t = left H₁ H₂ '' y₁.1 ∪ right H₁ H₂ '' y₂.1) :
    eulerMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower) (range ∘ (gluedDiagram H₁ H₂ hd).upper) f +
        FloerAnalysis.pointMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
          (range ∘ (gluedDiagram H₁ H₂ hd).upper) f z.1 +
        FloerAnalysis.pointMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
          (range ∘ (gluedDiagram H₁ H₂ hd).upper) f w.1 =
      H₁.embeddedIndex x₁ y₁ (pieceDomain H₁ (left H₁ H₂) f) [] +
        H₂.embeddedIndex x₂ y₂ (pieceDomain H₂ (right H₁ H₂) f) [] := by
  rw [eulerMeasure_glued H₁ H₂ hd hf hw h₁ h₂, pointMeasure_eq H₁ H₂ hd hf z hz,
    pointMeasure_eq H₁ H₂ hd hf w hz', embeddedIndex_nil, embeddedIndex_nil]
  ring

end FloerTheory.BorderedPairing
