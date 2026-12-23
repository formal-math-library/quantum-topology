/-
The discs of the split path of a long neck are near the split tuples.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.PlainModel
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.TwistedDiscs
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.UnitSum

/-!
# The discs of a plain neck are confined

The split path of a long neck is that of a model with no change near the crossing tuples, so its
discs are confined.  At the times at which they are split they are near the split tuples.  In the
squares about the crossings two points are inside the unit circle, the path is the complex
structure, and the sum read by a cut-off of radius one, which has little area, is holomorphic and
stays near the cross.

## Main results

* `FurtherTheory.FloerNaturality.hasConfinedPlainDiscs`: the discs are confined.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FurtherProofs.NeckTriangles

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- The twentieth root of a short factor is a short parameter. -/
theorem tendsto_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun l : ℝ => l ^ a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rw [Real.zero_rpow ha.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with l hl using Real.rpow_pos_of_pos hl a

/-- **The discs of a plain neck are confined**, between generators with bounded domains the
crossings of whose discs are those of the setup. -/
theorem hasConfinedPlainDiscs (S : StabSetup D A J) (hk1 : D.k = 1) {G : Set D.Generator} {N : ℕ}
    (h : HasLowDomainBound D G N) (hcr : SeesCrossings S G) : HasConfinedPlainDiscs S G := by
  classical
  intro χ hχ hχI hχ0 hχ1 O hO hξ B₁ β₁ hβ₁
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨B, K, hmodel⟩ := exists_isNeckModel_plainPath S hχ hχI hχ0 hχ1 B₁
  -- a smaller open set, whose tuples have no point near the unit circle
  set U₀ : Set D.Surface := (S.coord.coord 0).source ∩ S.coord.coord 0 ⁻¹' ball 0 1 ∪
    ((S.coord.coord 0).symm '' closedBall 0 2)ᶜ with hU₀
  have hU₀o : IsOpen U₀ := ((S.coord.coord 0).isOpen_inter_preimage isOpen_ball).union
    (isClosed_disc S.target (by norm_num)).isOpen_compl
  set O' : Set (SymmetricProductSpace D.Surface D.d) := O ∩ {x | ∀ a ∈ points x, a ∈ U₀}
  have hO' : IsOpen O' := hO.inter (SymmetricProductSpace.isOpen_setOf_forall_mem hU₀o)
  have hO'U : ∀ x ∈ O', ∀ a ∈ points x, a ∈ (S.coord.coord 0).source →
      ‖S.coord.coord 0 a‖ < 1 ∨ 2 < ‖S.coord.coord 0 a‖ := fun x hx a ha ha₀ =>
    (hx.2 a ha).imp (fun h => mem_ball_zero_iff.1 h.2) fun h => not_le.1 fun hle =>
      h ⟨_, mem_closedBall_zero_iff.2 hle, (S.coord.coord 0).left_inv ha₀⟩
  have hξ' : ∀ ξ ∈ S.crossings, ξ ∈ O' := fun ξ hξS => by
    refine ⟨hξ ξ hξS, fun a ha => ?_⟩
    by_cases ha₀ : a ∈ (S.coord.coord 0).source
    · refine Or.inl ⟨ha₀, ?_⟩
      rw [(S.points_crossing ξ hξS).2.2 a ha ha₀, mem_preimage, S.coord.coord_point 0]
      exact mem_ball_self one_pos
    · refine Or.inr ?_
      rintro ⟨w, hw, rfl⟩
      exact ha₀ ((S.coord.coord 0).map_target
        (S.target ▸ closedBall_subset_ball (by norm_num) hw))
  obtain ⟨r, hr, hr4, hev⟩ := exists_eventually_isConfinedStrip S hk1 h hcr B K hχ1 ∅ hO' hξ'
  refine ⟨r / 4, by positivity, ?_⟩
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, (K : ℝ) * t * (K * N) < Real.pi / 4 := by
    have : Tendsto (fun t : ℝ => (K : ℝ) * t * (K * N)) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ => (K : ℝ) * t * (K * N) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually_lt_const (by positivity)
  filter_upwards [(tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 20)).eventually
      (hmodel.and (hev.and hsmall)), self_mem_nhdsWithin,
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
    with l ⟨hm, he, hE⟩ hl0 hlr c hc hdis hsh hpt x hx y hy φ μ hμ hμ1 u hu ζ
  set t : ℝ := l ^ (1 / 20 : ℝ) with ht
  have htl : t ^ 20 = l := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hl0)]
    norm_num
  obtain ⟨β, A', Θ, hM, hdbar⟩ := hm c hc hdis (htl.symm ▸ hsh) hpt
  have hC := isNeckCoordinate_of_isNeckModel hM
  have hout : ∀ w : SymmetricProductSpace D.Surface D.d, (∀ a ∈ points w,
      a ∈ (S.coord.coord 0).source → r ≤ ‖S.coord.coord 0 a‖) →
      w ∈ outerTuples S.coord (r / 4) := fun w hw a ha hmem => by
    obtain ⟨ξ, hξr, rfl⟩ := hmem
    have hξt : ξ ∈ (S.coord.coord 0).target := by
      rw [S.target, mem_ball_zero_iff]
      linarith [mem_closedBall_zero_iff.1 hξr]
    have := hw _ ha ((S.coord.coord 0).map_target hξt)
    rw [(S.coord.coord 0).right_inv hξt] at this
    linarith [mem_closedBall_zero_iff.1 hξr]
  have hend : ∀ v : D.Generator,
      (modelGenerator hc hdis v).1 ∈ confinedTuples c S.coord (r / 4) l (7 / 8) β₁ O := fun v =>
    Or.inl ⟨(v.1, AngleTorus.mk 1 1),
      ⟨hout v.1 fun a ha h => absurd h (notMem_source_of_generator S v ha),
        mk_one_mem_crossNbhd (by norm_num)⟩, rfl⟩
  rcases eq_or_exists_stripForm_eq hu.2.1 ζ with h' | h' | ⟨z, hz, h'⟩
  · exact h' ▸ hend x
  · exact h' ▸ hend y
  rw [← h']
  rcases he c hc hdis β A' _ Θ hM x hx y hy φ μ hμ hμ1 u hu z hz with ⟨h1, h2, h3⟩ | ⟨Q, hQ, hzQ⟩
  · obtain ⟨e, he, hes, hye, hpts⟩ := exists_eq_gluePoint_of_split hC h1 (by norm_num) h2
    refine Or.inl ⟨(outerPart c S.coord t (stripForm u z), e),
      ⟨hout _ fun a ha ha₀ => not_lt.1 fun hlt => h3 (oldMap c a) ?_
        ((oldMap_mem_neckBand_iff (hpts a ha).1).2
          ⟨ha₀, hC.radii.2.2.2.1.trans ((hpts a ha).2 ha₀), hlt⟩), he⟩, hye.symm⟩
    rw [hye, points_gluePoint]
    exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ ha)
  obtain ⟨W, L, hR, hbd⟩ := hQ.exists_region
  obtain ⟨q, hq, hnone⟩ := hQ.exists_notMem
  have hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points x, a ∈ (S.coord.coord 0).source) → ∀ v : Fin D.d → ℂ,
        J s x v = Complex.I • v :=
    fun s hs x hx => S.good.1.2.1 s hs x (S.mem_nearDiagonal x hx)
  obtain ⟨F, -, hFc, -, -, -, -, hF, -, -, -, hdir, -⟩ :=
    exists_neck_lift hM.shrunk hβ₁ hC.four_mul_le_one S.disjoint A' hM.isPath
      (C := (K : ℝ) * t) (by have := hM.pos; positivity) (hdbar β₁ hβ₁) hu
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N))
      (lintegral_areaDensity_strip_le (D := modelDiagram D c hc hdis) (A := A')
        hM.isPath hM.area_le hu (h.isClassMultiplicity hM.isPath hx hy hμ hμ1 hu).1)
  set e := Complex.equivRealProdCLM with he
  have hsub : ∀ w ∈ Q, e w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun w hw =>
    prod_mono Ioo_subset_Icc_self Subset.rfl (hQ.mapsTo hw)
  have hJ : ∀ w ∈ interior Q, IsNeckStructure S.coord K χ t c β A'.metric (J w.re)
      (plainPath c hc hdis χ J w.re) :=
    fun w hw => isNeckStructure_of_isNeckModel hM (hsub w (interior_subset hw)).1
  have hvc : ContinuousOn (stripForm u ∘ e) Q :=
    (StripDisc.continuousOn_stripForm u).comp e.continuous.continuousOn hsub
  have hv : ∀ w ∈ interior Q, SolvesAt (plainPath c hc hdis χ J w.re) (stripForm u ∘ e) w :=
    fun w hw => solvesAt_stripForm_of_isNeckModel hM hu (hQ.mapsTo (interior_subset hw))
  have hzz : (stripForm u ∘ e) (e.symm z) = stripForm u z := by
    rw [Function.comp_apply, e.apply_symm_apply]
  rw [← hzz]
  refine Or.inr ⟨(hC.countP_inside hbd hR hQ.isCompact hJ hvc hv hq hnone hzQ).1,
    image_mono inter_subset_left
      (hC.map_oldRetract_inside hbd hR hQ.isCompact hJ hvc hv hq hnone hzQ), ?_⟩
  rw [← htl] at hlr ⊢
  refine torusSum_mem_crossNbhd_of_isCrossingSquare hC hβ₁ hlr.le hO'U hQ hJ
    (fun w hw h2 v => neckBasePath_eq_I_of_two hJI hM.shrunk (hsub w (interior_subset hw)).1
      hC.four_mul_le_one h2 v) hvc hv (F := F ∘ e) (hFc.comp e.continuous.continuousOn hsub)
    (fun w hw => hF _ (hsub w hw)) ((lintegral_abs_det_le hsub).trans_lt (hdir.trans_lt ?_)) hzQ
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul K.coe_nonneg,
    ← ENNReal.ofReal_mul (by have := hM.pos; positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hE

end FurtherTheory.FloerNaturality

end
