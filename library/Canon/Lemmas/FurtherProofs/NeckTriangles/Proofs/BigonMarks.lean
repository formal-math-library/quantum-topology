/-
The low discs of long necks keep off the marked points of the torus.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkCutoffs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.BigonStrips

/-!
# Low discs and the marked points

A confined low disc of a long neck has its sum in the torus near the cross.  The sum is holomorphic
off the discs about the marked points and on the circles at the edges, so that it avoids these discs
when it is of little area.

## Main results

* `FurtherProofs.NeckTriangles.pos_of_lintegral_det_lt`: functions of little area.
* `FurtherProofs.NeckTriangles.NeckBigon.sum_notMem_markDiscs`: the sum is off the marked points.
-/

open MeasureTheory Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- **Little area keeps a function where `h` is positive.**  Let `h` be a function of the plane that
changes no faster than the distance, and let `F` be a function on a compact region whose values at
the frontier have `η ≤ h`.  If `F` is holomorphic where `0 < h < η` and of little area, all its
values have `0 < h`. -/
theorem pos_of_lintegral_det_lt {F : ℂ → ℂ} {Q : Set ℂ} (hQ : IsCompact Q) (hF : ContinuousOn F Q)
    {h : ℂ → ℝ} (hh : LipschitzWith 1 h) {η : ℝ} (hη : 0 < η)
    (hbd : ∀ z ∈ Q, z ∉ interior Q → η ≤ h (F z))
    (hd : ∀ w ∈ interior Q, 0 < h (F w) → h (F w) < η → ∀ᶠ y in 𝓝 w, DifferentiableAt ℂ F y)
    (harea : ∫⁻ w in interior Q, ENNReal.ofReal |(fderiv ℝ F w).det| <
      volume (ball (0 : ℂ) (η / 4))) {z : ℂ} (hz : z ∈ Q) : 0 < h (F z) := by
  by_contra hle
  obtain ⟨L, hLQ, hL, hzL, w, hw, hwi⟩ := exists_isPreconnected_reaching_frontier hQ hz
  obtain ⟨y, hy, hyh⟩ := hL.intermediate_value hzL hw
    (hh.continuous.comp_continuousOn (hF.mono hLQ))
    (show η / 2 ∈ Icc (h (F z)) (h (F w)) from ⟨by linarith, by linarith [hbd w (hLQ hw) hwi]⟩)
  have hnear : ∀ v ∈ ball (F y) (η / 4), |h v - η / 2| < η / 4 := fun v hv => by
    have h1 := hh.dist_le_mul v (F y)
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    exact hyh ▸ h1.trans_lt (mem_ball.1 hv)
  refine notMem_of_lintegral_det_lt hQ hF isOpen_ball (convex_ball (F y) (η / 4)).isPreconnected
    (fun v hv hvi hvU => ?_) (fun v hv hvU => ?_) (harea.trans_eq ?_) (hLQ hy)
    (mem_ball_self (by positivity))
  · linarith [(abs_lt.1 (hnear _ hvU)).2, hbd v hv hvi]
  · exact hd v hv (by linarith [(abs_lt.1 (hnear _ hvU)).1])
      (by linarith [(abs_lt.1 (hnear _ hvU)).2])
  · rw [Complex.volume_ball, Complex.volume_ball]

/-- The lifts of the circles keep a distance from those of the marked discs. -/
theorem MarkedCircles.exists_le_dist (T : MarkedCircles) : ∃ η : ℝ, 0 < η ∧ ∀ w w' : ℂ,
    AngleTorus.proj w ∈ ⋃ i, range (T.circle i) →
    AngleTorus.proj w' ∈ markDiscs T.mark (2 * T.radius) → η ≤ dist w w' := by
  have hcl : IsClosed (⋃ i, range (T.circle i)) :=
    isClosed_iUnion_of_finite fun i => T.isTorusSystem.isClosed_range i
  obtain ⟨η, hη, h⟩ := exists_pos_forall_lt_edist
    ((isCompact_closedBall (0 : ℂ) 8).inter_right (hcl.preimage AngleTorus.continuous_proj))
    ((isCompact_markDiscs T.mark (2 * T.radius)).isClosed.preimage AngleTorus.continuous_proj)
    (disjoint_left.2 fun w hw hw' => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hw.2
      exact disjoint_left.1 (T.markDiscs_disjoint i) hw' hi)
  refine ⟨η, hη, fun w w' hw hw' => ?_⟩
  -- a lift of the point of the circle near zero
  set w₀ : ℂ := ⟨Complex.arg (Circle.exp w.re), Complex.arg (Circle.exp w.im)⟩ with hw₀
  have h₁ : Circle.exp w₀.re = Circle.exp w.re := Circle.exp_arg _
  have h₂ : Circle.exp w₀.im = Circle.exp w.im := Circle.exp_arg _
  have hn : ‖w₀‖ ≤ 8 := (Complex.norm_le_abs_re_add_abs_im w₀).trans (by
    linarith [Complex.abs_arg_le_pi (Circle.exp w.re), Complex.abs_arg_le_pi (Circle.exp w.im),
      Real.pi_lt_four])
  have hp : AngleTorus.proj w₀ = AngleTorus.proj w := congrArg₂ AngleTorus.mk h₁ h₂
  have hp' : AngleTorus.proj (w' - w + w₀) = AngleTorus.proj w' := by
    refine congrArg₂ AngleTorus.mk ?_ ?_
    · rw [Complex.add_re, Complex.sub_re, Circle.exp_add, Circle.exp_sub, h₁, div_mul_cancel]
    · rw [Complex.add_im, Complex.sub_im, Circle.exp_add, Circle.exp_sub, h₂, div_mul_cancel]
  have h' := h w₀ ⟨mem_closedBall_zero_iff.2 hn, by rwa [mem_preimage, hp]⟩ (w' - w + w₀)
    (by rwa [mem_preimage, hp'])
  have hd : dist w₀ (w' - w + w₀) = dist w w' := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    ring
  rw [edist_dist, hd, ← ENNReal.ofReal_coe_nnreal] at h'
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg η.coe_nonneg).1 h' |>.le

namespace NeckBigon

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O O' : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t r : ℝ} {i j : Fin 3} {x y : D.Generator i j} {X : NeckBigon S B C O ρ t x y}

open Classical in
/-- In a square about a crossing two points are inside `‖ζ‖ < 1` and the others are near a crossing
tuple. -/
theorem countP_of_mem_square {Q : Set ℂ}
    (hQ : IsCrossingSquare S.coord O' t r X.c X.β (stripForm X.u ∘ Complex.equivRealProdCLM) Q)
    {w : ℂ} (hw : w ∈ Q) :
    (points (stripForm X.u (Complex.equivRealProdCLM w))).countP (· ∈ innerSide X.c S.coord 1) = 2 ∧
      SymmetricProductSpace.map (oldRetract X.c S.coord 1)
        (stripForm X.u (Complex.equivRealProdCLM w)) ∈
          (fun x => appendPoint (x, S.coord.point 0)) '' O' := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨W, L, hR, hbd⟩ := hQ.exists_region
  obtain ⟨q, hq, hnone⟩ := hQ.exists_notMem
  have hC := X.isNeckTriple.toIsNeckCoordinate
  have hs := fun w (hw : w ∈ interior Q) =>
    X.isNeckTriple.solvesAt_stripForm X.lt X.mem (hQ.mapsTo (interior_subset hw))
  have hvc : ContinuousOn (stripForm X.u ∘ Complex.equivRealProdCLM) Q :=
    (StripDisc.continuousOn_stripForm X.u).comp Complex.equivRealProdCLM.continuous.continuousOn
      fun w hw => prod_mono Ioo_subset_Icc_self Subset.rfl (hQ.mapsTo hw)
  exact ⟨(hC.countP_inside hbd hR hQ.isCompact (fun w hw => (hs w hw).1.toIsNeckStructure) hvc
      (fun w hw => (hs w hw).2) hq hnone hw).1,
    hC.map_oldRetract_inside hbd hR hQ.isCompact (fun w hw => (hs w hw).1.toIsNeckStructure) hvc
      (fun w hw => (hs w hw).2) hq hnone hw⟩

/-- **The sum of a confined disc is near the cross.** -/
theorem IsBounded.sum_mem_crossNbhd {k M : ℕ} {δ : ℝ} (hX : X.IsBounded k M δ)
    (h : IsConfinedStrip S.coord O t r X.c X.β (stripForm X.u)) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) : X.sum z ∈ crossNbhd (7 / 8) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  rcases h z hz with h | ⟨Q, hQ, hzQ⟩
  · exact h.2.1
  obtain ⟨W, L, hR, hbd⟩ := hQ.exists_region
  obtain ⟨q, hq, hnone⟩ := hQ.exists_notMem
  obtain ⟨F, hF, hFd, -⟩ := hX.exists_lift
  obtain ⟨-, ⟨E, hE, -, hnd⟩, -⟩ := exists_strip_facts (D := X.model.pair i j X.lt.ne)
    (X.data.pairData i j X.lt.ne) (X.isNeckTriple.path i j X.lt) X.mem
  set e := Complex.equivRealProdCLM with he
  have hC := X.isNeckTriple.toIsNeckCoordinate
  have hsub : ∀ w ∈ Q, e w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun w hw =>
    prod_mono Ioo_subset_Icc_self Subset.rfl (hQ.mapsTo hw)
  have hs := fun w (hw : w ∈ interior Q) =>
    X.isNeckTriple.solvesAt_stripForm X.lt X.mem (hQ.mapsTo (interior_subset hw))
  have hvc : ContinuousOn (stripForm X.u ∘ e) Q :=
    (StripDisc.continuousOn_stripForm X.u).comp e.continuous.continuousOn hsub
  have key := hC.near_inside hbd hR hQ.isCompact (fun w hw => (hs w hw).1.toIsNeckStructure) hvc
    (fun w hw => (hs w hw).2) hq hnone
    (union_subset subset_union_right (T.markDiscs_subset.trans
      ((crossNbhd_mono (by norm_num)).trans subset_union_left)))
    (fun w hw => (hs w hw).1.sum_holomorphic)
    ((hE.preimage e.injective.injOn).subset fun w hw => by_contra fun hE =>
      hw.2 (hnd _ (hsub w (interior_subset hw.1)) hE))
    (F := stripForm F ∘ e)
    ((StripDisc.continuousOn_stripForm F).comp e.continuous.continuousOn hsub)
    (fun w hw => by
      rw [Function.comp_apply, Function.comp_apply, stripForm_eq_apply F (hsub w hw), hF,
        stripForm_eq_apply X.u (hsub w hw)])
    ((lintegral_abs_det_le hsub).trans_lt hFd) hzQ
  rwa [Function.comp_apply, e.apply_symm_apply] at key

/-- **A lift of the sum is holomorphic** off the marked points, where the points are distinct. -/
theorem differentiableAt_lift (h : IsConfinedStrip S.coord O t r X.c X.β (stripForm X.u))
    {F : ℂ → ℂ} {w : ℂ} (hw : Complex.equivRealProdCLM w ∈ Pinch.openStrip)
    (hFc : ContinuousAt F w)
    (hF : ∀ᶠ v in 𝓝 w, AngleTorus.proj (F v) = X.sum (Complex.equivRealProdCLM v))
    (hnd : (points (stripForm X.u (Complex.equivRealProdCLM w))).Nodup)
    (hcr : X.sum (Complex.equivRealProdCLM w) ∈ crossNbhd (7 / 8))
    (hm : X.sum (Complex.equivRealProdCLM w) ∉ markDiscs T.mark (2 * T.radius)) :
    DifferentiableAt ℂ F w := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hC := X.isNeckTriple.toIsNeckCoordinate
  obtain ⟨h1, h2⟩ := X.isNeckTriple.solvesAt_stripForm X.lt X.mem hw
  have hp := notMem_punctureDisc_of_mem_crossNbhd (by norm_num) hcr
  refine h2.differentiableAt_lift hFc hF
    (mdifferentiableAt_torusSum_of_nodup (S := ModelSurface X.c) hC.contMDiff_pinch hnd) ?_
  rcases h (Complex.equivRealProdCLM w) (prod_mono Ioo_subset_Icc_self Subset.rfl hw) with
    h | ⟨Q, hQ, hzQ⟩
  · exact (h1.sum_intertwines hC h.1 hp).2
  · obtain ⟨h3, h4⟩ := countP_of_mem_square hQ hzQ
    rw [ContinuousLinearEquiv.apply_symm_apply] at h3 h4
    exact h1.sum_holomorphic _ h3 h4 fun h => h.elim hp hm

/-- **The marked points are missed** when the sum is of little area. -/
theorem IsBounded.sum_notMem_markDiscs {k M : ℕ} {δ η : ℝ} (hX : X.IsBounded k M δ)
    (h : IsConfinedStrip S.coord O t r X.c X.β (stripForm X.u)) (hη : 0 < η)
    (hT : ∀ w w' : ℂ, AngleTorus.proj w ∈ ⋃ i, range (T.circle i) →
      AngleTorus.proj w' ∈ markDiscs T.mark (2 * T.radius) → η ≤ dist w w')
    (h0 : T.discIndex i j (X.corner 0) (X.corner 1) ≤ 0)
    (hδ : ENNReal.ofReal δ < volume (ball (0 : ℂ) (η / 2 / 4))) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) : X.sum z ∉ markDiscs T.mark (2 * T.radius) := by
  intro hm
  obtain ⟨F, hF, -, hFd⟩ := hX.exists_lift
  obtain ⟨-, ⟨E, hE, -, hnd⟩, -⟩ := exists_strip_facts (D := X.model.pair i j X.lt.ne)
    (X.data.pairData i j X.lt.ne) (X.isNeckTriple.path i j X.lt) X.mem
  have hC := X.isNeckTriple.toIsNeckCoordinate
  set e := Complex.equivRealProdCLM with he
  set N : Set ℂ := AngleTorus.proj ⁻¹' markDiscs T.mark (2 * T.radius) with hN
  have hNc : IsClosed N :=
    (isCompact_markDiscs T.mark (2 * T.radius)).isClosed.preimage AngleTorus.continuous_proj
  have hFz : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (stripForm F z) = X.sum z :=
    fun z hz => by rw [stripForm_eq_apply F hz, hF, sum, stripForm_eq_apply X.u hz]
  have hzN : stripForm F z ∈ N := by rwa [hN, mem_preimage, hFz z hz]
  have hcirc : ∀ w, AngleTorus.proj w ∈ ⋃ i, range (T.circle i) → η ≤ infDist w N := fun w hw =>
    (le_infDist ⟨_, hzN⟩).2 fun w' hw' => hT w w' hw hw'
  -- far in time the lift is near the circles
  have hW := X.isNeckTriple.isWhitneyDisk_sum X.x'_eq X.y'_eq X.mem.2.1
  have hend : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → (ζ : ℂ).re = 0 →
      ∀ᶠ w in 𝓝 (F ζ), η / 2 ≤ infDist w N := fun ζ hζ hre => by
    have h1 := hcirc (F ζ) ((hF ζ).symm ▸ mem_iUnion.2 ⟨i, hW.2.2.1 ζ hζ hre.ge⟩)
    exact ((lipschitz_infDist_pt N).continuous.tendsto _).eventually_const_le (by linarith)
  have hWF : IsWhitneyDisk univ univ (F StripPath.bottomPoint) (F StripPath.topPoint) F :=
    ⟨fun ζ hζ => congrArg F (Subtype.ext hζ), fun ζ hζ => congrArg F (Subtype.ext hζ),
      fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩
  obtain ⟨R, hR⟩ := exists_forall_abs_of_eventually
    ((GLUB.tendsto_stripForm_atBot hWF).eventually
      (hend _ (by simp [StripPath.bottomPoint]) (by simp [StripPath.bottomPoint])))
    ((GLUB.tendsto_stripForm_atTop hWF).eventually
      (hend _ (by simp [StripPath.topPoint]) (by simp [StripPath.topPoint])))
  -- a rectangle
  set R' := max R |z.2| with hR'
  set P : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-R') R' with hP
  have hsub : ∀ w ∈ e.toHomeomorph ⁻¹' P, e w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun w hw =>
    ⟨hw.1, mem_univ _⟩
  have hint : interior (e.toHomeomorph ⁻¹' P) = e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-R') R') := by
    rw [← e.toHomeomorph.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]
    rfl
  have hc : ContinuousOn (stripForm F ∘ e) (e.toHomeomorph ⁻¹' P) :=
    (StripDisc.continuousOn_stripForm F).comp e.continuous.continuousOn hsub
  refine (pos_of_lintegral_det_lt (F := stripForm F ∘ e)
    (e.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)) hc
    (lipschitz_infDist_pt N) (half_pos hη) (fun w hw hwi => ?_) (fun w hw hw0 _ => ?_)
    ((lintegral_abs_det_le hsub).trans_lt ((hFd h0).trans_lt hδ)) (z := e.symm z) ?_).ne'
    (infDist_zero_of_mem ?_)
  · by_cases hτ : R ≤ |(e w).2|
    · exact hR _ (hsub w hw) hτ
    have hs : (e w).1 = 0 ∨ (e w).1 = 1 := by
      by_contra! hs
      refine hwi (hint ▸ ⟨⟨hw.1.1.lt_of_ne' hs.1, hw.1.2.lt_of_ne hs.2⟩, abs_lt.1 ?_⟩)
      exact (not_le.1 hτ).trans_le (le_max_left _ _)
    refine (half_le_self hη.le).trans (hcirc _ ?_)
    rw [Function.comp_apply, hFz _ (hsub w hw)]
    exact (X.isEdgeTuple hs (e w).2).torusSum_mem hC
  · refine eventually_differentiableAt_of_finite
      ((hc.mono interior_subset).isOpen_inter_preimage isOpen_interior hNc.isOpen_compl)
      (hE.preimage e.injective.injOn) (hc.mono (inter_subset_left.trans interior_subset))
      (fun v hv hvE => ?_) ⟨hw, fun h => hw0.ne' (infDist_zero_of_mem h)⟩
    have hvP := interior_subset hv.1
    have hvs : e v ∈ Pinch.openStrip := ⟨(hint.subset hv.1).1, mem_univ _⟩
    refine differentiableAt_lift h hvs (hc.continuousAt (mem_interior_iff_mem_nhds.1 hv.1))
      (eventually_of_mem (mem_interior_iff_mem_nhds.1 hv.1) fun v' hv' => hFz _ (hsub v' hv'))
      (hnd _ (hsub v hvP) hvE) (hX.sum_mem_crossNbhd h (hsub v hvP)) fun hvm => hv.2 ?_
    rwa [hN, mem_preimage, Function.comp_apply, hFz _ (hsub v hvP)]
  · show e (e.symm z) ∈ P
    rw [e.apply_symm_apply]
    exact ⟨hz.1, abs_le.1 (le_max_right _ _)⟩
  · rwa [Function.comp_apply, e.apply_symm_apply]

end NeckBigon

end FurtherProofs.NeckTriangles

end
