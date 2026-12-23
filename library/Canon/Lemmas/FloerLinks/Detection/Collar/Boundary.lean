/-
Lemmas only: a short push from the boundary of a sector into the region.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Invariance
import Canon.Lemmas.FloerLinks.Detection.Collar.Projection
import Canon.Lemmas.FloerLinks.Detection.Collar.Value

/-!
# Pushing the boundary into the region

At a point of a closed sector that is not between the sheets, the flow of the mixed field of the
sector for a short time carries the nearby points into the region between the sheets, below any
level above seven eighths.  So a map of the region that is invariant along the field below that
level extends smoothly over the boundary, sector by sector, with the field in the kernel of its
differential.

## Main results

* `FloerLinks.Lattice.exists_boundaryPush`: the push.
-/

open Grid.Cubical Finset Set
open scoped ContDiff Topology Manifold

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {κ : ℝ} {v : Vertex} {o : Octant}
  {y : ℝ × ℝ × ℝ}

/-- The cubes of a sector at a vertex. -/
def sectorCubes (sheets : Set Square) (v : Vertex) (o : Octant) : Set Vertex :=
  octantCube v '' {a | SameSector sheets v o a}

/-- The cubes of a sector are in one sector. -/
theorem pairwise_sectorCubes (hac : ∀ u, IsAcuteAt sheets u) :
    (sectorCubes sheets v o).Pairwise (InSector sheets) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ -
  exact (inSector_iff hac).2 (SameSector.symm ha |>.trans hb)

/-- At a point of a closed sector that is not between the sheets, the smoothed indicator of the
sector is at most seven eighths. -/
theorem sectorFun_magnify_le (hac : ∀ u, IsAcuteAt sheets u)
    (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R)) (hκ : 0 < κ)
    (hv : IsNear v y) (hoR : octantCube v o ∈ R) (hy : y ∉ openCells sheets R) :
    sectorFun sheets v o (magnify κ v y) ≤ 7 / 8 := by
  obtain ⟨a, ha, hs⟩ : ∃ a, octantCube v a ∈ cubesAt y ∧ ¬SameSector sheets v o a := by
    by_contra! hall
    refine hy ⟨fun c hc => ?_, fun c hc c' hc' _ => ?_⟩
    · obtain ⟨a, rfl⟩ := exists_octant_of_isNear hv hc
      exact mem_of_sameSector hR (hall a hc) hoR
    · obtain ⟨a, rfl⟩ := exists_octant_of_isNear hv hc
      obtain ⟨b, rfl⟩ := exists_octant_of_isNear hv hc'
      exact (inSector_iff hac).2 ((hall a hc).symm.trans (hall b hc'))
  linarith [eighth_le_octantWeight_magnify hκ ha, sectorFun_add_octantWeight_le
    (p := magnify κ v y) hs]

/-- **The push of the boundary.**  Near a point of a closed sector that is not between the sheets
a smooth map with bijective differential carries the points into the region, below the level `b`;
on the closed sector, composed with it, a map that is invariant along the field below `b` is
unchanged between the sheets and has the mixed field of the sector in the kernel of its
differential. -/
theorem exists_boundaryPush (hac : ∀ u, IsAcuteAt sheets u)
    (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R)) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) {b : ℝ} (hb : 7 / 8 < b) (hv : IsNear v y)
    (ho : octantCube v o ∈ cubesAt y) (hoR : octantCube v o ∈ R)
    (hy : y ∉ openCells sheets R) :
    ∃ O ∈ 𝓝 y, ∃ P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ P ∧
      (∀ z ∈ O, P z ∈ openCells sheets R ∧ IsNear v z) ∧
      (∀ z, Function.Bijective (fderiv ℝ P z)) ∧
      ∀ z ∈ O, ∀ a, SameSector sheets v o a → octantCube v a ∈ cubesAt z →
        cellValue sheets κ (P z) < b ∧
        ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ × ℝ × ℝ → F),
          DifferentiableOn ℝ r (openCells sheets R) →
          (∀ x ∈ openCells sheets R, cellValue sheets κ x < b →
            fderiv ℝ r x (collarField sheets x) = 0) →
          fderiv ℝ (r ∘ P) z (mixedField sheets (sectorCubes sheets v o) z) = 0 ∧
            (z ∈ openCells sheets R → r (P z) = r z) := by
  classical
  set U := openCells sheets R
  set S := sectorCubes sheets v o with hS_def
  have hS : S.Pairwise (InSector sheets) := pairwise_sectorCubes hac
  have hoS : octantCube v o ∈ S := ⟨o, .refl, rfl⟩
  set W := mixedField sheets S
  have hW : ContDiff ℝ ∞ W := contDiff_mixedField sheets S
  let χ : ContDiffBump y := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨Θ, hΘ, h0, hd, hadd, -⟩ := SmoothFlow.exists_contDiff_flow (χ.contDiff.smul hW)
    (χ.hasCompactSupport.smul_right (f' := W))
  replace hd : ∀ t x, HasDerivAt (fun s => Θ s x) (χ (Θ t x) • W (Θ t x)) t := hd
  have hΘc : Continuous fun i : ℝ × (ℝ × ℝ × ℝ) => Θ i.1 i.2 := hΘ.continuous
  obtain ⟨d, hd'⟩ := (hac v).exists_direction o
  let Q : Plane → Octant → Prop := fun q c => SameSector sheets v o c ∧
    IsExposed sheets v c q ∧ |pointCoord q y - normalCoord q v| < 1 / 4 ∧
    ∀ r, 1 / 4 ≤ |pointCoord r y - normalCoord r v| →
      (c.side r = true ↔ (normalCoord r v : ℝ) ≤ pointCoord r y)
  -- jointly near the time zero and the point: coordinates, the field, and the value
  have h0y : Θ 0 y = y := h0 y
  have htend : Filter.Tendsto (fun i : ℝ × (ℝ × ℝ × ℝ) => Θ i.1 i.2) (𝓝 (0, y)) (𝓝 y) := by
    simpa [h0y] using hΘc.tendsto (0, y)
  have hev₁ : ∀ᶠ i : ℝ × (ℝ × ℝ × ℝ) in 𝓝 (0, y),
      ‖Θ i.1 i.2 - y‖ < 1 / 16 ∧ ‖i.2 - y‖ < 1 / 16 ∧ IsNear v (Θ i.1 i.2) ∧ IsNear v i.2 ∧
      sectorFun sheets v o (magnify κ v (Θ i.1 i.2)) < b := by
    refine (((htend.sub_const y).norm.eventually (gt_mem_nhds (by norm_num))).and
      ((((continuous_snd.tendsto (0, y)).sub_const y).norm.eventually
        (gt_mem_nhds (by norm_num))).and
      ((htend.eventually (eventually_isNear hv)).and
      (((continuous_snd.tendsto ((0 : ℝ), y)).eventually (eventually_isNear hv)).and
      (htend.eventually ((contDiff_sectorFun.comp
        (contDiff_magnify κ v)).continuous.continuousAt.eventually (gt_mem_nhds
          ((sectorFun_magnify_le hac hR hκ hv hoR hy).trans_lt hb))))))))
  have hev₂ : ∀ᶠ i : ℝ × (ℝ × ℝ × ℝ) in 𝓝 (0, y), ∀ j ∈ (planes ×ˢ (univ : Finset Octant)).filter
      (fun j => Q j.1 j.2), if j.2.side j.1 then 0 < pointCoord j.1 (W (Θ i.1 i.2))
        else pointCoord j.1 (W (Θ i.1 i.2)) < 0 := by
    refine (Finset.eventually_all _).2 fun j hj => ?_
    obtain ⟨hjs, hje, hjq, hjf⟩ := (mem_filter.1 hj).2
    have hval := pointCoord_mixedField hac hS hv hoS ho hd' hjs hje hjq hjf
    rw [hd'.2 j.2 j.1 hjs hje] at hval
    have hc : Filter.Tendsto (fun i : ℝ × (ℝ × ℝ × ℝ) => pointCoord j.1 (W (Θ i.1 i.2)))
        (𝓝 (0, y)) (𝓝 (pointCoord j.1 (W y))) :=
      (((contDiff_pointCoord j.1).continuous.comp hW.continuous).tendsto y).comp htend
    cases hs : j.2.side j.1 <;>
      simp only [hs, if_true, Bool.false_eq_true, if_false, Int.cast_neg, Int.cast_one,
        neg_neg] at hval ⊢
    · exact hc.eventually (gt_mem_nhds (show pointCoord j.1 (W y) < 0 by linarith))
    · exact hc.eventually (lt_mem_nhds (show 0 < pointCoord j.1 (W y) by linarith))
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 (hev₁.and hev₂)
  have hgood : ∀ t z, |t| < ε → dist z y < ε → _ := fun t z ht hz =>
    hall (show dist (t, z) ((0 : ℝ), y) < ε by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero]; exact max_lt ht hz)
  have hN : ∀ t z, |t| < ε → dist z y < ε → χ (Θ t z) • W (Θ t z) = W (Θ t z) :=
    fun t z ht hz => by
      rw [χ.one_of_mem_closedBall, one_smul]
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hgood t z ht hz).1.1.le.trans (by norm_num)
  -- the points of the sector are carried between the sheets
  have hin : ∀ t z a, |t| < ε → 0 ≤ t → dist z y < ε → SameSector sheets v o a →
      octantCube v a ∈ cubesAt z → (0 < t ∨ z ∈ U) →
      Θ t z ∈ U ∧ cubesAt (Θ t z) ⊆ S ∧ cellValue sheets κ (Θ t z) < b := by
    intro t z a ht ht0 hz hoa ha hor
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, -⟩ := hgood t z ht hz
    have key : ∀ b', octantCube v b' ∈ cubesAt (Θ t z) → SameSector sheets v o b' := by
      intro b' hb'
      rcases ht0.eq_or_lt with rfl | ht0
      · rw [h0] at hb'
        exact hoa.trans (sameSector_of_pairwise hac (hor.resolve_left (lt_irrefl _)).2 ha hb')
      refine sameSector_of_translate hoa fun q c hc hex hcq hne hmix => ?_
      have hsides : ∀ r, a.side r ≠ b'.side r →
          |pointCoord r z - normalCoord r v| ≤ |pointCoord r (Θ t z) - pointCoord r z| ∧
          if a.side r then pointCoord r (Θ t z) ≤ pointCoord r z
          else pointCoord r z ≤ pointCoord r (Θ t z) := fun r hne => by
        have h := ha r
        have h' := hb' r
        rw [normalCoord_octantCube] at h h'
        cases hs : a.side r <;> cases hs' : b'.side r <;> simp only [hs, hs', ne_eq, not_true,
          Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, if_true, if_false,
          Int.cast_sub, Int.cast_one, sub_zero, sub_add_cancel] at hne h h' ⊢
        · refine ⟨?_, by linarith [h.2, h'.1]⟩
          rw [abs_of_nonpos (by linarith [h.2]), abs_of_nonneg (by linarith [h.2, h'.1])]
          linarith [h'.1]
        · refine ⟨?_, by linarith [h.1, h'.2]⟩
          rw [abs_of_nonneg (by linarith [h.1]), abs_of_nonpos (by linarith [h.1, h'.2])]
          linarith [h'.2]
      obtain ⟨hq, hle⟩ := hsides q hne
      have hdiff : ∀ r, |pointCoord r z - pointCoord r y| < 1 / 16 ∧
          |pointCoord r (Θ t z) - pointCoord r y| < 1 / 16 := fun r => by
        have e : ∀ u, |pointCoord r u - pointCoord r y| ≤ ‖u - y‖ := fun u => by
          convert abs_pointCoord_le r (u - y) using 2
          cases r <;> rfl
        exact ⟨(e z).trans_lt h₂, (e _).trans_lt h₁⟩
      have hQ : Q q c := by
        refine ⟨hc, hex, ?_, fun r hr => ?_⟩
        · obtain ⟨e₁, e₂⟩ := hdiff q
          have := abs_sub_le (pointCoord q y) (pointCoord q z) (normalCoord q v)
          rw [abs_sub_comm (pointCoord q y) (pointCoord q z)] at this
          have := abs_sub_le (pointCoord q (Θ t z)) (pointCoord q y) (pointCoord q z)
          rw [abs_sub_comm (pointCoord q y) (pointCoord q z)] at this
          linarith
        · obtain ⟨e₁, e₂⟩ := hdiff r
          have hsame : a.side r = b'.side r := by_contra fun hn => by
            obtain ⟨h, -⟩ := hsides r hn
            have := abs_sub_le (pointCoord r (Θ t z)) (pointCoord r y) (pointCoord r z)
            rw [abs_sub_comm (pointCoord r y) (pointCoord r z)] at this
            have := abs_sub_le (pointCoord r y) (pointCoord r z) (normalCoord r v)
            rw [abs_sub_comm (pointCoord r y) (pointCoord r z)] at this
            linarith
          rw [hmix r hsame]
          have h := ha r
          rw [normalCoord_octantCube] at h
          obtain ⟨e₃, e₄⟩ := abs_lt.1 e₁
          cases hs : a.side r <;> simp only [hs, Bool.false_eq_true, if_true, if_false,
            Int.cast_sub, Int.cast_one, sub_zero, sub_add_cancel] at h ⊢
          · exact iff_of_false (by simp) fun hle => by
              rcases le_abs.1 hr with h' | h' <;> linarith [h.2]
          · exact iff_of_true trivial (by rcases le_abs.1 hr with h' | h' <;> linarith [h.1])
      have hder : ∀ s, HasDerivAt (fun s => pointCoord q (Θ s z))
          (pointCoord q (χ (Θ s z) • W (Θ s z))) s := fun s => by
        cases q
        exacts [(ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ
            (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hd s z),
          (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ
              (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hd s z),
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hd s z)]
      obtain ⟨s, hs, hse⟩ := exists_hasDerivAt_eq_slope (fun s => pointCoord q (Θ s z)) _ ht0
        (continuous_iff_continuousAt.2 fun s => (hder s).continuousAt).continuousOn
        fun s _ => hder s
      have hs' : |s| < ε := by
        rw [abs_of_pos hs.1]; rw [abs_of_pos ht0] at ht; linarith [hs.2]
      rw [hN s z hs' hz, h0, eq_div_iff (sub_pos.2 ht0).ne', sub_zero] at hse
      have hsgn := (hgood s z hs' hz).2 (q, c) (mem_filter.2 ⟨mem_product.2 ⟨mem_planes q,
        mem_univ c⟩, hQ⟩)
      simp only [hcq] at hsgn
      cases hsa : a.side q <;> simp only [hsa, if_true, Bool.false_eq_true, if_false] at hsgn hle
      · linarith [mul_neg_of_neg_of_pos hsgn ht0]
      · linarith [mul_pos hsgn ht0]
    have hsub : cubesAt (Θ t z) ⊆ S := fun c hc => by
      obtain ⟨b', rfl⟩ := exists_octant_of_isNear h₃ hc
      exact ⟨b', key b' hc, rfl⟩
    have hU : Θ t z ∈ U := ⟨fun c hc => by
        obtain ⟨b', hb', rfl⟩ := hsub hc
        exact mem_of_sameSector hR hb' hoR, hS.mono hsub⟩
    refine ⟨hU, hsub, ?_⟩
    obtain ⟨b', hb'⟩ := exists_octantCube_mem h₃
    rwa [cellValue_eq hac hκ hκ₁ hU h₃ hb', sectorFun, sector_eq_of_sameSector (key b' hb'),
      ← sectorFun]
  set τ := ε / 2 with hτdef
  have hτ : 0 < τ := half_pos hε
  have hτε : |τ| < ε := by rw [abs_of_pos hτ]; linarith
  have hy' := (hin τ y o hτε hτ.le (by simpa using hε) .refl ho (.inl hτ)).1
  have hΘτ : ContDiff ℝ ∞ (Θ τ) := hΘ.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨Metric.ball y ε ∩ Θ τ ⁻¹' U, Filter.inter_mem (Metric.ball_mem_nhds y hε)
    ((hΘτ.continuous.tendsto y).eventually ((isOpen_openCells sheets R).mem_nhds hy')),
    Θ τ, hΘτ, fun z hz => ⟨hz.2, (hgood τ z hτε hz.1).1.2.2.2.1⟩, fun z => ?_,
    fun z hz a hoa ha => ?_⟩
  · obtain ⟨A, hA, -⟩ := Detection.exists_hasFDerivAt_flow_comp hΘ h0 hadd
      (hasFDerivAt_const τ z) (hd 0 z)
    rw [hA.fderiv]
    exact A.bijective
  · obtain ⟨hU', hsub', hlt⟩ := hin τ z a hτε hτ.le hz.1 hoa ha (.inl hτ)
    refine ⟨hlt, fun {F} _ _ r hr hinv => ⟨?_, fun hzU => ?_⟩⟩
    · have hvel : fderiv ℝ (Θ τ) z (W z) = W (Θ τ z) := by
        have h₁ : HasDerivAt (fun s => Θ τ (Θ s z)) (fderiv ℝ (Θ τ) z (W z)) 0 := by
          have h := hd 0 z
          rw [hN 0 z (by simpa using hε) hz.1, h0] at h
          exact (hΘτ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h
            (h0 z).symm
        have h₂ : HasDerivAt (fun s => Θ τ (Θ s z)) (W (Θ τ z)) 0 := by
          have h := (hd τ z)
          rw [hN τ z hτε hz.1] at h
          refine (HasDerivAt.comp_const_add (a := τ) (x := (0 : ℝ))
              (by simpa using h)).congr_of_eventuallyEq ?_
          exact Filter.Eventually.of_forall fun s => (hadd τ s z).symm
        exact h₁.unique h₂
      rw [fderiv_comp z (hr.differentiableAt ((isOpen_openCells sheets R).mem_nhds hU'))
        (hΘτ.differentiable (by simp) z), ContinuousLinearMap.comp_apply, hvel,
        show W (Θ τ z) = collarField sheets (Θ τ z) from
          (collarField_eq_mixedField hac hS hsub').symm]
      exact hinv _ hU' hlt
    · have hseg : ∀ s ∈ Icc 0 τ, Θ s z ∈ U ∧ HasDerivAt (fun s => r (Θ s z)) 0 s := fun s hs => by
        have hsε : |s| < ε := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
        obtain ⟨hsU, hssub, hslt⟩ := hin s z a hsε hs.1 hz.1 hoa ha (.inr hzU)
        refine ⟨hsU, ?_⟩
        have h := hd s z
        rw [hN s z hsε hz.1] at h
        refine ((hr.differentiableAt ((isOpen_openCells sheets R).mem_nhds
            hsU)).hasFDerivAt.comp_hasDerivAt
          s h).congr_deriv ?_
        rw [show W (Θ s z) = collarField sheets (Θ s z) from
          (collarField_eq_mixedField hac hS hssub).symm]
        exact hinv _ hsU hslt
      have h := constant_of_has_deriv_right_zero (f := fun s => r (Θ s z)) (a := 0) (b := τ)
        (fun s hs => (hseg s hs).2.continuousAt.continuousWithinAt)
        (fun s hs => (hseg s (Ico_subset_Icc_self hs)).2.hasDerivWithinAt) τ
        (right_mem_Icc.2 hτ.le)
      simpa [h0] using h

end FloerLinks.Lattice
