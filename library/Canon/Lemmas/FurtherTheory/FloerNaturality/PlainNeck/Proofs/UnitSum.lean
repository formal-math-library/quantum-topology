/-
The sum in the torus, read by a cut-off of radius one, near the crossings of a plain neck.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathSum
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ConfinedStrips

/-!
# The sum read by a cut-off of radius one

The sum in the torus of a tuple of a long neck is near the cross for the cut-off of the neck.  Read
by a cut-off of radius one instead, it changes at an outer tuple by a small vector of the one point
inside the unit circle, so it stays near the cross; and in a square about a crossing, where two
points are inside the unit circle, it is holomorphic.

## Main results

* `FurtherTheory.FloerNaturality.torusSum_mem_crossNbhd_of_isOuterNeckTuple`: outer tuples.
* `FurtherTheory.FloerNaturality.torusSum_mem_crossNbhd_of_isCrossingSquare`: the squares about the
  crossings.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FurtherProofs.NeckTriangles PairBlend

/-- A small vector added to a lift keeps the point near the cross. -/
theorem centredProj_add_mem_crossNbhd {z u : ℂ} {η ε : ℝ} (h : centredProj z ∈ crossNbhd η)
    (hu : ‖u‖ ≤ ε) : centredProj (z + u) ∈ crossNbhd (η + ε) := by
  rw [centredProj, proj_mem_crossNbhd_iff] at h ⊢
  refine h.imp (fun ⟨m, hm⟩ => ⟨m, ?_⟩) fun ⟨m, hm⟩ => ⟨m, ?_⟩
  · have hre := (Complex.abs_re_le_norm u).trans hu
    have he : (z + u + (Real.pi + Real.pi * Complex.I)).re - 2 * Real.pi * m =
        (z + (Real.pi + Real.pi * Complex.I)).re - 2 * Real.pi * m + u.re := by
      simp only [Complex.add_re]
      ring
    rw [he]
    exact (abs_add_le _ _).trans_lt (by linarith)
  · have him := (Complex.abs_im_le_norm u).trans hu
    have he : (z + u + (Real.pi + Real.pi * Complex.I)).im - 2 * Real.pi * m =
        (z + (Real.pi + Real.pi * Complex.I)).im - 2 * Real.pi * m + u.im := by
      simp only [Complex.add_im]
      ring
    rw [he]
    exact (abs_add_le _ _).trans_lt (by linarith)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  [CompactSpace X] {d : ℕ} {c₀ c : BoundaryCoordinates X 1} {B B₁ t r : ℝ} {β β₁ : ℂ → ℝ}
  {O : Set (SymmetricProductSpace X d)}

omit [Nonempty X] in
/-- A split tuple with sum near the cross is an outer tuple with a point of the torus, the sum. -/
theorem exists_eq_gluePoint_of_split (hC : IsNeckCoordinate c₀ B t c β)
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)} (hy : y ∈ splitTuples c c₀ t d) {η : ℝ}
    (hη : η ≤ 2)
    (hn : torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∈ crossNbhd η) :
    ∃ e ∈ crossNbhd η, e ∈ (newMap c).source ∧
      y = gluePoint (oldMap c) (outerPart c c₀ t y, newMap c e) ∧
      ∀ a ∈ points (outerPart c c₀ t y), a ∈ (oldMap c).source ∧
        (a ∈ (c₀.coord 0).source → t ^ 3 < ‖c₀.coord 0 a‖) := by
  set Φ := splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ (t ^ 3)) with hΦ
  have hnew := hC.mem_newMap_target_of_sum hy (notMem_punctureDisc_of_mem_crossNbhd hη hn)
  have hsrc := Φ.map_target hy
  have hsum := hC.torusSum_split hsrc
  have hyΦ : Φ (Φ.symm y) = y := Φ.right_inv hy
  have he : newMap c ((newMap c).symm (Φ.symm y).2) = (Φ.symm y).2 := (newMap c).right_inv hnew
  rw [hyΦ] at hsum
  rw [hsum, ← he, pinchMap_newMap c _ ((newMap c).map_target hnew)] at hn
  refine ⟨_, hn, (newMap c).map_target hnew, ?_, fun a ha => ?_⟩
  · rw [he]
    exact hyΦ.symm
  · have h := ((mem_splitChart_source _ _ _).1 hsrc).1 a ha
    exact ⟨h.1, fun ha₀ => not_le.1 fun hle =>
      (hC.shrunk.mem_outerPiece_source hC.four_mul_le_cube (by linarith [hC.radii.2.2.2.2])).1 h
        ⟨ha₀, hle⟩⟩

omit [Nonempty X] in
/-- **The sum of an outer tuple near a crossing.**  When the tuple outside is in the region of a
crossing tuple, the sum read by a cut-off of radius one is near the cross too. -/
theorem torusSum_mem_crossNbhd_of_isOuterNeckTuple (hC : IsNeckCoordinate c₀ B t c β)
    (hβ₁ : IsNeckCutoff β₁ B₁ 1) (htr : t ^ 20 ≤ r) {W : Set (SymmetricProductSpace X d)}
    {L : Set X} (hR : IsCrossingRegion c₀ O W L)
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)} (hy : IsOuterNeckTuple c c₀ β t r y)
    (hyW : outerPart c c₀ t y ∈ W) :
    torusSum (pinchMap c (neckFunction c₀ β₁ (t ^ 20))) y ∈ crossNbhd (3 / 4) := by
  classical
  obtain ⟨e, he, hes, hyg, hpts⟩ := exists_eq_gluePoint_of_split hC hy.split (by norm_num) hy.near
  obtain ⟨hone, hor⟩ := hR.points_mem _ hyW
  obtain ⟨a, ha, haD⟩ := Multiset.countP_pos.1 (hone.symm ▸ one_pos)
  obtain ⟨R, hxR⟩ := Multiset.exists_cons_of_mem ha
  rw [hxR, Multiset.countP_cons_of_pos (p := (· ∈ coordDisc c₀ 1)) _ haD] at hone
  have ha₀ : a ∈ (c₀.coord 0).source := haD.1
  have hyp : points y = newMap c e ::ₘ oldMap c a ::ₘ R.map (oldMap c) := by
    conv_lhs => rw [hyg]
    rw [points_gluePoint, hxR, Multiset.map_cons]
  have hra : r ≤ ‖c₀.coord 0 a‖ := by
    refine not_lt.1 fun h => hy.notMem (oldMap c a) (by simp [hyp]) ?_
    exact (oldMap_mem_neckBand_iff (hpts a ha).1).2
      ⟨ha₀, hC.radii.2.2.2.1.trans ((hpts a ha).2 ha₀), h⟩
  have hr0 : 0 < ‖c₀.coord 0 a‖ := (pow_pos hC.pos 3).trans ((hpts a ha).2 ha₀)
  have hl := pow_pos hC.pos 20
  rw [hC.shrunk.torusSum_eq_blend hβ₁ hC.four_mul_le_one (hpts a ha).1 ha₀ hyp fun z hz => ?_,
    torusBlend_snd, pinchMap_newMap c _ hes]
  · refine crossNbhd_mono (by norm_num) (centredProj_add_mem_crossNbhd (η := 1 / 2) (ε := 1 / 4)
      (by rwa [centredProj_centredLift]) ?_)
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hβ₁.mem_Icc _).1, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (by positivity) (hβ₁.mem_Icc _).2).trans ?_
    rw [div_le_iff₀ hr0]
    linarith
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz
    have hbx : b ∈ points (outerPart c c₀ t y) := hxR ▸ Multiset.mem_cons_of_mem hb
    refine hC.shrunk.pinchMap_eq_center hβ₁ hC.four_mul_le_one (hpts b hbx).1 fun hb₀ => ?_
    have hb1 : b ∉ coordDisc c₀ 1 := fun h => by
      have := Multiset.countP_pos (p := (· ∈ coordDisc c₀ 1)) |>.2 ⟨b, hb, h⟩
      omega
    rcases hor b hbx with h | h
    · exact absurd ⟨h.1, mem_ball_zero_iff.2 (by linarith [h.2])⟩ hb1
    · linarith [not_le.1 fun h' => h.2 ⟨hb₀, h'⟩]

/-- **The sum in a square about a crossing.**  The sum read by a cut-off of radius one is
holomorphic where two points are inside the unit circle, for structures that are `i` there, so a
lift of little area stays near the cross. -/
theorem torusSum_mem_crossNbhd_of_isCrossingSquare (hC : IsNeckCoordinate c₀ B t c β)
    (hβ₁ : IsNeckCutoff β₁ B₁ 1) (htr : t ^ 20 ≤ r)
    (hO : ∀ x ∈ O, ∀ a ∈ points x, a ∈ (c₀.coord 0).source →
      ‖c₀.coord 0 a‖ < 1 ∨ 2 < ‖c₀.coord 0 a‖)
    {v : ℂ → SymmetricProductSpace (ModelSurface c) (d + 1)} {Q : Set ℂ}
    (hQ : IsCrossingSquare c₀ O t r c β v Q) {K : ℝ≥0} {χ : AngleTorus → ℝ}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
    {J : ℂ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ℂ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
    (hJ : ∀ z ∈ interior Q, IsNeckStructure c₀ K χ t c β g (J z) (J' z))
    (hI : ∀ z ∈ interior Q, (open scoped Classical in
      2 ≤ (points (v z)).countP (· ∈ innerSide c c₀ 1)) →
      ∀ ξ : Fin (d + 1) → ℂ, J' z (v z) ξ = Complex.I • ξ)
    (hvc : ContinuousOn v Q) (hv : ∀ z ∈ interior Q, SolvesAt (J' z) v z)
    {F : ℂ → ℂ} (hFc : ContinuousOn F Q) (hF : ∀ z ∈ Q, AngleTorus.proj (F z) =
      torusSum (pinchMap c (neckFunction c₀ β₁ (t ^ 20))) (v z))
    (harea : ∫⁻ w in interior Q, ENNReal.ofReal |(fderiv ℝ F w).det| <
      ENNReal.ofReal (Real.pi / 4))
    {z : ℂ} (hz : z ∈ Q) :
    torusSum (pinchMap c (neckFunction c₀ β₁ (t ^ 20))) (v z) ∈ crossNbhd (7 / 8) := by
  classical
  obtain ⟨W, L, hR, hbd⟩ := hQ.exists_region
  obtain ⟨q, hq, hnone⟩ := hQ.exists_notMem
  set σ := torusSum (d := d + 1) (pinchMap c (neckFunction c₀ β₁ (t ^ 20))) with hσ
  -- the sum is holomorphic at the tuples of the square
  have hhol : ∀ w ∈ Q, MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) σ (v w) := by
    intro w hw
    refine mdifferentiableAt_torusSum fun b hb =>
      hC.shrunk.eventually_mdifferentiableAt_pinchMap hβ₁ hC.four_mul_le_one fun a ha hab ha₀ => ?_
    rw [mul_one]
    by_cases hbi : b ∈ innerSide c c₀ 1
    · exact Or.inl ((hC.shrunk.oldMap_mem_innerSide_iff hC.four_mul_le_one ha).1 (hab ▸ hbi)).2
    obtain ⟨x, hx, hxv⟩ :=
      hC.map_oldRetract_inside hbd hR hQ.isCompact hJ hvc hv hq hnone hw
    have hmem : oldRetract c c₀ 1 b ∈
        points (SymmetricProductSpace.map (oldRetract c c₀ 1) (v w)) := by
      rw [points_map]
      exact Multiset.mem_map_of_mem _ hb
    rw [← hxv, points_appendPoint, Multiset.mem_cons, oldRetract, if_neg hbi, ← hab,
      (oldMap c).left_inv ha] at hmem
    rcases hmem with h | h
    · rw [h, c₀.coord_point 0, norm_zero]
      exact Or.inl one_pos
    · exact hO x hx a h ha₀
  rw [← hF z hz]
  refine proj_mem_crossNbhd_of_isCompact hQ.isCompact hFc (fun w hw hwi => ?_) (fun w hw _ => ?_)
    harea hz
  · rw [hF w hw]
    exact torusSum_mem_crossNbhd_of_isOuterNeckTuple hC hβ₁ htr hR (hbd w hw hwi).1
      (hbd w hw hwi).2
  filter_upwards [isOpen_interior.mem_nhds hw] with w' hw'
  have hwQ := interior_subset hw'
  have hQn := mem_interior_iff_mem_nhds.1 hw'
  have hc' := (hhol w' hwQ).hasMFDerivAt
  set L' : (Fin (d + 1) → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) σ (v w')
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) (v w') σ) L'
    (Set.range 𝓘(ℂ, Fin (d + 1) → ℂ)) (extChartAt 𝓘(ℂ, Fin (d + 1) → ℂ) (v w') (v w')) := hc'.2
  have hr : HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) σ (v w') (L'.restrictScalars ℝ) :=
    ⟨hc'.1, h2.restrictScalars ℝ⟩
  refine (hv w' hw').differentiableAt_lift (hFc.continuousAt hQn) (eventually_of_mem hQn hF)
    hr.mdifferentiableAt fun a => ?_
  rw [hr.mfderiv, hI w' hw'
    (hC.countP_inside hbd hR hQ.isCompact hJ hvc hv hq hnone hwQ).1.ge a]
  exact L'.map_smul Complex.I a

end FurtherTheory.FloerNaturality

end
