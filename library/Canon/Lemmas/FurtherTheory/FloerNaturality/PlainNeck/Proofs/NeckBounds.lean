/-
The bounds on the discs of long necks between generators with bounded domains.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.LowDomains
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsBands
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsLift
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The bounds on long necks

Where the domains of index at most one are bounded, so is the area of the discs of every long neck.
The sum in the torus has `∂`-bar of square integral at most `t` times a constant times the area,
hence a lift of small Dirichlet integral, and the bumps of the logarithm on the two bands have
Dirichlet integrals of the order of `1 / log (1 / t)`.  So off boundedly many small squares the disc
is split with sum near the cross.

## Main results

* `FurtherTheory.FloerNaturality.HasLowDomainBound.isClassMultiplicity`: the multiplicities of a
  disc of a model.
* `FurtherTheory.FloerNaturality.eventually_neck_bounds`: the bounds.
-/

open MeasureTheory Set Metric Filter Topology SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {G : Set D.Generator} {N : ℕ}

section Model

variable {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}

/-- **The multiplicities of a disc of a model** of index at most one are at most `N`, and at the old
points of the region of a basepoint they are one number, at most `N`. -/
theorem HasLowDomainBound.isClassMultiplicity (h : HasLowDomainBound D G N) (hJ' : A'.IsPath J')
    {x y : D.Generator} (hx : x ∈ G) (hy : y ∈ G)
    {φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) φ μ) (hμ1 : μ ≤ 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 φ) :
    (∀ p ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper), ∀ n,
      IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) p φ n → n ≤ (N : ℤ)) ∧
    ∀ i, ∃ k : ℕ, k ≤ N ∧ ∀ p ∈ (oldMap c).source,
      p ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i) →
      IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c p) φ k := by
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A'.exists_isNearlySymmetric
  obtain ⟨g, hg, hg0⟩ := exists_nonneg_isDomain
    (fun i => ((modelDiagram D c hc hdis).isClosed_circles i).1)
    (fun i => ((modelDiagram D c hc hdis).isClosed_circles i).2) A'.meetsEveryRegion hV hBV
    hJ'.2.1 hu
  obtain ⟨hN, hreg⟩ := h.model hx hy hμ hμ1 hg hg0
  refine ⟨fun p hp n hn => (hg p hp n).1 hn ▸ hN p hp, fun i => ?_⟩
  have hw := (modelDiagram D c hc hdis).w_notMem i
  have hgi : ((g (oldMap c (D.w i))).toNat : ℤ) = g (oldMap c (D.w i)) :=
    Int.toNat_of_nonneg (hg0 _ hw)
  refine ⟨(g (oldMap c (D.w i))).toNat, by exact_mod_cast hgi.trans_le (hN _ hw),
    fun p hp hpw => (hg _ ?_ _).2 (hgi.trans (hreg i p hp hpw).symm)⟩
  by_cases hc' : p ∈ (c.coord 0).source
  · exact neckSet_subset_offCurves (hc := hc) (hdis := hdis) (oldMap_mem_neckSet hp hc')
  · exact (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis)
      (mem_oldPiece_source c hc hc')).2 (connectedComponentIn_subset _ _ hpw)

end Model

/-- **The bounds of long necks.**  For small parameters the discs of index at most one between
generators of `G` have area at most `K N`, a lift of the sum with Dirichlet integral at most `ε`,
and off twice as many squares as their multiplicity they are split with sum near the cross. -/
theorem eventually_neck_bounds (S : StabSetup D A J) (h : HasLowDomainBound D G N) (B : ℝ)
    (K : ℝ≥0) (χ : AngleTorus → ℝ) (O : Set (SymmetricProductSpace D.Surface D.d)) (k : ℕ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
      (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
      (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
        (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
      IsNeckModel S B K χ O t c hc hdis β A' J' Θ →
      ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1) (μ : ℤ),
        IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
          (range ∘ (modelDiagram D c hc hdis).upper) φ μ → μ ≤ 1 →
        (∀ p ∈ (oldMap c).source,
          p ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w S.index) →
          IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
            (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c p) φ k) →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
          (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 φ,
        (∫⁻ z in Complex.equivRealProdCLM ⁻¹' Pinch.openStrip, ENNReal.ofReal
          (areaDensity A'.metric (stripForm u ∘ Complex.equivRealProdCLM) z)) ≤ K * N ∧
        (∃ F : ℝ × ℝ → ℂ, ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ) ∧
          (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (F z) =
            torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (stripForm u z)) ∧
          ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength F z) ≤ ENNReal.ofReal ε) ∧
        ∃ Z : Fin (2 * k) → ℝ × ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          (∀ i, δ < dist z (Z i)) →
          stripForm u z ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
            (isOpen_innerSide c S.coord (t ^ 3))
            (disjoint_outerPiece_innerSide c S.coord _)).target ∧
          torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (stripForm u z) ∈
            crossNbhd (1 / 2) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨C, hC, hbump⟩ := exists_neck_bump (X := D.Surface)
  set r : ℝ := min δ 1 / 2 with hr
  have hr0 : 0 < r := by positivity
  set m : ℝ := 4 * (2 * k : ℕ) + 5 with hm
  set δ' : ℝ := r / m with hδ'
  have hm0 : 0 < m := by positivity
  have hδ'0 : 0 < δ' := div_pos hr0 hm0
  have hcos : 0 < 1 - Real.cos (1 / 4) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (le_trans (by norm_num) Real.pi_gt_three.le :
      (1 / 4 : ℝ) ≤ Real.pi) (by norm_num)
    rw [Real.cos_zero] at this
    exact sub_pos.2 this
  set bound : ℝ := min ε (min (r * (1 - Real.cos (1 / 4)) ^ 4 / 256) 1) with hbound
  have hbound0 : 0 < bound := by positivity
  have hsmallE : ∀ᶠ t : ℝ in 𝓝[>] 0, (K : ℝ) * t * (K * N) < bound := by
    have : Tendsto (fun t : ℝ => (K : ℝ) * t * (K * N)) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ => (K : ℝ) * t * (K * N) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually_lt_const hbound0
  have hsmallI : ∀ᶠ t : ℝ in 𝓝[>] 0, 16 * ((D.d + 1 : ℕ) * k * (C / -Real.log t)) < δ' := by
    have hlog : Tendsto (fun t : ℝ => -Real.log t) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have := (((tendsto_const_nhds (x := C)).div_atTop hlog).const_mul
      ((D.d + 1 : ℕ) * k : ℝ)).const_mul 16
    rw [mul_zero, mul_zero] at this
    exact this.eventually_lt_const hδ'0
  filter_upwards [hsmallE, hsmallI] with t hEt hIt c hc hdis β A' J' Θ hM x hx y hy φ μ hμ hμ1 hk
    u hu
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  have harea := lintegral_areaDensity_strip_le (D := modelDiagram D c hc hdis) (A := A')
    hM.isPath hM.area_le hu (h.isClassMultiplicity hM.isPath hx hy hμ hμ1 hu).1
  refine ⟨harea, ?_⟩
  have h20 : ∀ i : ℕ, i ≤ 18 → 4 * t ^ 20 ≤ t ^ i := fun i hi => by
    refine le_trans ?_ (pow_le_pow_of_le_one ht.le ht1.le hi)
    have h2 : 4 * t ^ 2 ≤ 1 := by nlinarith [hM.lt_half]
    nlinarith [pow_pos ht 18, mul_le_mul_of_nonneg_left h2 (pow_pos ht 18).le]
  have hE0 : 0 ≤ (K : ℝ) * t * (K * N) := by positivity
  have hEval : ENNReal.ofReal ((K : ℝ) * t) * ((K : ℝ≥0∞) * N) =
      ENNReal.ofReal ((K : ℝ) * t * (K * N)) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul K.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨F, E, hFc, hEf, hEO, -, hFs, hF, hF0, hF1, hFb, hdir, hdb⟩ :=
    exists_neck_lift hM.shrunk hM.cutoff (h20 5 (by norm_num)) S.disjoint A' hM.isPath
      (C := (K : ℝ) * t) (by positivity) hM.sum_dbar hu
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)) harea
  rw [hEval] at hdir hdb
  refine ⟨⟨F, hFc, hF, hdir.trans (ENNReal.ofReal_le_ofReal (hEt.le.trans (min_le_left _ _)))⟩, ?_⟩
  have hEle := hEt.trans_le (min_le_right _ _)
  refine hM.exists_squares hu hk (I := C / -Real.log t) (E := (K : ℝ) * t * (K * N))
    (r := r) (δ' := δ') (div_nonneg hC (neg_nonneg.2 (Real.log_nonpos ht.le ht1.le)))
    (fun n hn => hbump c S.coord _ hM.shrunk t ht ht1 n (by omega) ?_) hr0 ?_ hδ'0 ?_ ?_ hIt
    hFc hEf hEO hFs hF hF0 hF1 hFb hE0 hdir hdb ?_ (hEle.trans_le (min_le_right _ _))
  · linarith [h20 (n + 1) (by omega), pow_pos ht 20]
  · exact (div_le_one₀ zero_lt_two).2 ((min_le_right δ (1 : ℝ)).trans one_le_two)
  · rw [← hm, hδ', mul_div_cancel₀ _ hm0.ne']
  · linarith [min_le_left δ (1 : ℝ)]
  · linarith [hEle.trans_le (min_le_left _ _)]

end FurtherTheory.FloerNaturality

end
