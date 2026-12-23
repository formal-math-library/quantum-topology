/-
Linearised equations of three holomorphic disks in the plane, with their Fredholm index.
-/
import Canon.Lemmas.FloerAnalysis.CR.EndsHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Canon.Lemmas.HeegaardFloer.StripObstruction
import Canon.Lemmas.Links2.DiskIndex.Scalar

/-!
# The index of three disks in the plane

## Main results

* `Published2.DiskIndex.exists_operator_bigon`: the bigon between the real axis and the unit circle
  has a Fredholm operator of index one.
* `Published2.DiskIndex.exists_operator_crossing`: the constant disk at the crossing of the two axes
  has one of index zero.
* `Published2.DiskIndex.exists_operator_line`: the operator of a constant disk on a line that is met
  by itself is not Fredholm.
-/

open scoped ContDiff ENNReal Manifold Topology Real

open FloerAnalysis HeegaardFloer MeasureTheory Set Filter FloerAnalysis.Orientation
  HeegaardFloer.PlaneModel

namespace Published2.DiskIndex

private theorem tanh_eq (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  have h : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos x
  have h4 := Real.exp_pos (-x)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h]
  have h5 : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have h6 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  field_simp
  linear_combination (-2 * Real.exp x) * h2

/-- The hyperbolic tangent tends to one. -/
private theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.exp (2 * x) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos))
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.const_div_atTop 2)
  rw [sub_zero] at this
  exact this.congr fun x => (tanh_eq x).symm

private theorem pi_div_two_ne (n : ℤ) : π / 2 ≠ n * π := fun h => by
  have h2 : (1 : ℝ) = 2 * n := by
    have := mul_right_cancel₀ Real.pi_ne_zero (show (1 / 2 : ℝ) * π = n * π by rw [← h]; ring)
    linarith
  have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The linearised equation of the bigon between the real axis and the unit circle is Fredholm of
index one. -/
theorem exists_operator_bigon (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ D : stripBoundarySpace (fun _ => Submodule.span ℝ (realVectors 1))
        (fun _ => Submodule.span ℝ (realVectors 1)) p →L[ℝ]
          Lp (Fin 1 → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      CauchyRiemannType.IsRealCauchyRiemann (fun q => (bigonRep.coframe q).comp
          ((standardStructure q.1 (bigonRep.map q)).comp (bigonRep.frame q))) bigonRep.potential D ∧
        D.IsFredholm ∧ D.toLinearMap.index = 1 := by
  have htop : Tendsto bigonFun atTop (𝓝 (π / 2)) := by
    have := (tendsto_tanh_atTop.comp
      (tendsto_id.const_mul_atTop Real.pi_div_two_pos)).const_mul (π / 2)
    rwa [mul_one] at this
  have hbot : Tendsto bigonFun atBot (𝓝 (-(π / 2))) := by
    refine (htop.comp tendsto_neg_atBot_atTop).neg.congr fun t => ?_
    simp [bigonFun]
  obtain ⟨D, hD, hF, hi⟩ := exists_operator_of_isScalarRep hp hp'
    (isScalarRep_planeRep (u := bigonStrip) (a := bigonFun) fun _ => bigonFrame_ne_zero)
    contDiff_bigonFun.continuous hbot htop
    (fun n h => pi_div_two_ne (-n) (by push_cast; linarith)) pi_div_two_ne
  refine ⟨D, hD, hF, hi.trans ?_⟩
  rw [neg_div, div_div_cancel_left' Real.pi_ne_zero]
  norm_num

/-- The linearised equation of the constant disk at the crossing of the axes is Fredholm of index
zero. -/
theorem exists_operator_crossing (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ D : stripBoundarySpace (fun _ => Submodule.span ℝ (realVectors 1))
        (fun _ => Submodule.span ℝ (realVectors 1)) p →L[ℝ]
          Lp (Fin 1 → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      CauchyRiemannType.IsRealCauchyRiemann (fun q => (crossingRep.coframe q).comp
          ((standardStructure q.1 (crossingRep.map q)).comp (crossingRep.frame q)))
          crossingRep.potential D ∧
        D.IsFredholm ∧ D.toLinearMap.index = 0 := by
  obtain ⟨D, hD, hF, hi⟩ := exists_operator_of_isScalarRep hp hp'
    (isScalarRep_planeRep (u := fun _ => 0) (F := crossingFrame) (a := crossingCoefficient.toFun)
      fun _ _ => Complex.exp_ne_zero _) continuous_const tendsto_const_nhds tendsto_const_nhds
    pi_div_two_ne pi_div_two_ne
  exact ⟨D, hD, hF, hi.trans (sub_self _)⟩

/-- The operator `∂/∂s + i ∂/∂t` with real boundary values is not Fredholm: near it there are
Fredholm operators of index zero and of index one. -/
private theorem not_isFredholm_zero (hp : 2 < p) (hp' : p ≠ ⊤) :
    ¬ (CR.crOperator (F₀ := fun _ => CR.realSubspace 1) (F₁ := fun _ => CR.realSubspace 1) (p := p)
      fun _ => 0).IsFredholm := by
  intro hF
  have := completeSpace_stripBoundarySpace (V := Fin 1 → ℂ) hp hp'
    (fun _ => CR.realSubspace 1) (fun _ => CR.realSubspace 1)
  set D₀ := CR.crOperator (F₀ := fun _ => CR.realSubspace 1) (F₁ := fun _ => CR.realSubspace 1)
    (p := p) fun _ => 0
  obtain ⟨δ, hδ, hball⟩ := (Metric.eventually_nhds_iff (x := D₀)).1
    (eventually_isFredholm_index_eq hF)
  set ε := min (δ / 2) 1
  have hε : 0 < ε := lt_min (half_pos hδ) one_pos
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hεπ : ε < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  have hne : ∀ n : ℤ, ε ≠ n * π := fun n h => by
    have h1 : 0 < n := by
      have : (0 : ℝ) < n := by
        by_contra hn
        nlinarith [Real.pi_pos]
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith [Real.pi_pos]
  have key : ∀ c : ℝ, |c| ≤ ε → (∀ n : ℤ, c ≠ n * π) →
      ⌊ε / π⌋ - ⌊c / π⌋ = D₀.toLinearMap.index := by
    intro c hc hcn
    set κ : Fin 1 → ℝ → ℝ := fun _ t => c + Real.smoothTransition ((t + 1) / 2) * (ε - c)
    have hends : ∀ k, HasEndValues (κ k) c ε 1 := fun _ => CR.hasEndValues_ramp c ε le_rfl
    obtain ⟨-, hi⟩ := CR.isFredholm_index_diagTerm_of_bound hp hp'
      (CR.hasEquicontinuousReps hp hp' _ _)
      (fun c hc => CR.exists_norm_le_crOperator_const hp hp' c hc) (κ := κ) (a := fun _ => c)
      (b := fun _ => ε) (fun k => contDiff_const.add ((Real.smoothTransition.contDiff.comp
        ((contDiff_id.add contDiff_const).div_const 2)).mul contDiff_const)) hends (fun _ => hcn)
      (fun _ => hne)
    obtain ⟨hcont, hb⟩ := CR.diagTerm_props hends
    have hκ : ∀ t, |κ 0 t| ≤ ε := fun t => by
      have h0 := Real.smoothTransition.nonneg ((t + 1) / 2)
      have h1 := Real.smoothTransition.le_one ((t + 1) / 2)
      obtain ⟨h2, h3⟩ := abs_le.1 hc
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    suffices h : dist _ D₀ < δ from by simpa using hi.symm.trans (hball h).2
    refine (dist_eq_norm (CR.crOperator (CR.diagTerm κ)) D₀).trans_lt ?_
    rw [CR.crOperator_eq_add_zeroOrder hcont hb continuousOn_const
      ⟨0, fun _ _ => norm_zero.le⟩, add_sub_cancel_left]
    refine (CR.norm_zeroOrder_le_of_le (hcont.sub continuousOn_const) hε.le
      fun x _ => ?_).trans_lt hεδ
    rw [Pi.sub_apply, sub_zero]
    exact CR.norm_diagTerm_le hε.le fun k => by rw [Subsingleton.elim k 0]; exact hκ _
  have h1 := key ε (abs_of_pos hε).le hne
  have h2 := key (-ε) (by rw [abs_neg, abs_of_pos hε]) fun n h => hne (-n) (by push_cast; linarith)
  rw [← h1, sub_self, Int.floor_eq_zero_iff.2 ⟨by positivity, (div_lt_one Real.pi_pos).2 hεπ⟩,
    zero_sub, neg_eq_zero, Int.floor_eq_zero_iff] at h2
  exact absurd h2.1 (not_le.2 (div_neg_of_neg_of_pos (neg_neg_of_pos hε) Real.pi_pos))

/-- The linearised equation of a constant disk on a line that is met by itself is not Fredholm. -/
theorem exists_operator_line (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ (r : StripRep 1 (Fin 1 → ℂ))
      (D : stripBoundarySpace (fun _ => Submodule.span ℝ (realVectors 1))
        (fun _ => Submodule.span ℝ (realVectors 1)) p →L[ℝ]
          Lp (Fin 1 → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))),
      r.IsOver StripObstruction.lineClass ∧ (∀ q, r.map q = 0) ∧
        r.IsLinearization standardStructure ∧
        CauchyRiemannType.IsRealCauchyRiemann (fun q => (r.coframe q).comp
          ((standardStructure q.1 (r.map q)).comp (r.frame q))) r.potential D ∧ ¬ D.IsFredholm := by
  have hend : ∀ σ, (planeRep (fun _ => 0) (fun _ => 1) fun _ => 0).HasEnd (0 : Fin 1 → ℂ) σ := by
    intro σ
    have h := hasEnd_planeRep (u := fun _ => 0) (F := fun _ => 1) (a := fun _ => 0) (σ := σ)
      one_pos (x := 0) isOpen_univ (subset_univ _) (Gu := fun _ => 0) (GF := fun _ => 1)
      (Ga := fun _ => 0) contDiffOn_const contDiffOn_const contDiffOn_const (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ => rfl) (L := fun _ => 1)
      (fun _ _ => one_ne_zero) (fun _ => differentiableAt_const _) (fun _ _ => rfl)
      fun s _ => by simp
    simpa [map_zero] using h
  have hedge : scalarMul 1 '' realVectors 1 = tangentVectors realAxisTorus (single (0 : ℂ)) := by
    rw [scalarMul_one, map_zero]
    exact (image_id _).trans
      (StripObstruction.realVectors_subset.antisymm (StripObstruction.tangentVectors_subset _))
  have hF : ∀ q ∈ strip, (fun _ : ℝ × ℝ => (1 : ℂ)) q ≠ 0 := fun _ _ => one_ne_zero
  have hover := isSmoothlyOver_planeRep (u := fun _ => 0) (F := fun _ => 1) (a := fun _ => 0)
    (ContinuousMap.const _ 0) StripObstruction.isWhitneyDisk_const
    (φ := StripObstruction.lineClass) rfl
    (fun p _ => by unfold diskExtension; split <;> simp) contDiffOn_const contDiffOn_const
    contDiff_const hF (fun _ => ⟨hedge, hedge⟩) (hend _) (hend _) fun σ =>
    ⟨fun _ => 1, contDiff_const, fun n => ⟨1, one_pos, 0, 0, fun p _ _ => by simp⟩⟩
  have hD := CR.isCauchyRiemannOperator_crOperator (p := p) (F₀ := fun _ => CR.realSubspace 1)
    (F₁ := fun _ => CR.realSubspace 1) (A := CR.diagTerm fun (_ : Fin 1) _ => 0)
    (CR.continuous_diagTerm fun _ => continuous_const).continuousOn
    ⟨0, fun x _ => CR.norm_diagTerm_le le_rfl fun _ => by simp⟩
  have hz : (CR.diagTerm fun (_ : Fin 1) _ => 0) = fun _ => 0 := funext fun x =>
    ContinuousLinearMap.ext fun v => funext fun k => by simp
  rw [show Submodule.span ℝ (realVectors 1) = CR.realSubspace 1 from
    Submodule.span_eq (CR.realSubspace 1)]
  refine ⟨_, _, hover.1, fun q => by simp, isLinearization_planeRep hF (fun _ _ =>
    differentiableAt_const _) fun _ _ => by simp, isRealCauchyRiemann_of_isScalarRep
      (isScalarRep_planeRep hF) hD, ?_⟩
  rw [hz]
  exact not_isFredholm_zero hp hp'

end Published2.DiskIndex
