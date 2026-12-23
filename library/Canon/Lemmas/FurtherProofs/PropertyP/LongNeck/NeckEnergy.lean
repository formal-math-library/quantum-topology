/-
The energy of solutions on manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TimeLaw

/-!
# The energy on long necks

On a neck of a framed four-manifold let the perturbation be the gradient of a bounded function of
the connections on the slices.  The charge of a solution bounds its energy in the direction of the
time, whatever the length of the neck.  So the neck is cut into a bounded number of pieces on which
this energy is small.  If there the slices are close to flat connections, with errors which decay
exponentially from the ends of the piece, then the charge bounds the whole energy.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.IsBoundedOnNecks`: on pieces with little energy in the
  direction of the time the term is bounded in the square mean.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.exists_isBoundedOnNecks`: exponential decay is enough.
* `FurtherProofs.PropertyP.IsProductPart.integral_energyDensity_le`: the bound of the energy.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Cutting an interval.**  If the integral of `h` is at most `D` over the pieces over which that
of `g` is at most `ε`, then it is bounded over the whole interval. -/
theorem setLIntegral_le_of_forall_short {g : ℝ → ℝ} {h : ℝ → ℝ≥0∞} {b ε : ℝ} {D : ℝ≥0∞}
    (hε : 0 < ε) (n : ℕ) {a : ℝ} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (H : ∀ c ∈ Icc a b, ∀ d ∈ Icc c b, ∫ t in c..d, g t ≤ ε → ∫⁻ t in Icc c d, h t ≤ D)
    (hn : ∫ t in a..b, g t ≤ (n + 1) * ε) : ∫⁻ t in Icc a b, h t ≤ (n + 1) * D := by
  induction n generalizing a with
  | zero => simpa using H a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) (by simpa using hn)
  | succ n ih =>
    rcases le_or_gt (∫ t in a..b, g t) ε with h1 | h1
    · refine (H a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) h1).trans ?_
      exact le_mul_of_one_le_left zero_le le_add_self
    have h2 : ContinuousOn (fun c => ∫ t in a..c, g t) (Icc a b) := by
      rw [← uIcc_of_le hab]
      exact intervalIntegral.continuousOn_primitive_interval (by
        rwa [← intervalIntegrable_iff'])
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hab h2
      (show ε ∈ Icc (∫ t in a..a, g t) (∫ t in a..b, g t) from
        ⟨by rw [intervalIntegral.integral_same]; exact hε.le, h1.le⟩)
    have h3 : IntervalIntegrable g volume a c := hg.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hc.1]
      exact Icc_subset_Icc le_rfl hc.2)
    have h4 : IntervalIntegrable g volume c b := hg.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hc.2]
      exact Icc_subset_Icc hc.1 le_rfl)
    have h5 := intervalIntegral.integral_add_adjacent_intervals h3 h4
    have h6 := ih hc.2 h4 (fun c' hc' d hd => H c' ⟨hc.1.trans hc'.1, hc'.2⟩ d hd) (by
      beta_reduce at hce
      push_cast at hn
      linarith)
    rw [← Icc_union_Icc_eq_Icc hc.1 hc.2]
    refine (lintegral_union_le _ _ _).trans ((add_le_add (H a (left_mem_Icc.2 hab) c ⟨hc.1, hc.2⟩
      hce.le) h6).trans_eq ?_)
    push_cast
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}

/-- Let the solution `B` of the equation with the slice term `S` on a neck have at most the energy
`ε` in the direction of the time.  Then the square of the term is at most `D` in the mean, whatever
the length of the neck. -/
def SliceTerm.IsBoundedOnNecks (S : SliceTerm hf q) (ε : ℝ) (D : ℝ≥0∞) : Prop :=
  ∀ (O : Set ℝ) (B : Fin 4 → ℝ × N → ℍ[ℝ]) (a b : ℝ), IsOpen O → a ≤ b → Icc a b ⊆ O →
    IsConnectionOver J q O B →
    (∀ t ∈ Icc a b, ∀ i y, curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y) +
      curvature (isLocalFrameOn_cylinderFrame hf) B (i + 1).succ (i + 2).succ (t, y) +
        S.toFun (fun i y => B i.succ (t, y)) i y = 0) →
    ∫ t in a..b, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ
      (t, y)‖ ^ 2 ∂frameVolume f ≤ ε →
    ∫⁻ t in Icc a b, ∫⁻ y, ∑ i, ‖S.toFun (fun i y => B i.succ (t, y)) i y‖ₑ ^ 2
      ∂frameVolume f ≤ D

/-- The term on a neck with more energy. -/
theorem SliceTerm.IsBoundedOnNecks.setLIntegral_le {S : SliceTerm hf q} {ε : ℝ} {D : ℝ≥0∞}
    (hS : S.IsBoundedOnNecks ε D) (hε : 0 < ε) {O : Set ℝ} {B : Fin 4 → ℝ × N → ℍ[ℝ]} {a b : ℝ}
    (hO : IsOpen O) (hab : a ≤ b) (habO : Icc a b ⊆ O) (hB : IsConnectionOver J q O B)
    (hB0 : ∀ t ∈ Icc a b, ∀ i y, curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y) +
      curvature (isLocalFrameOn_cylinderFrame hf) B (i + 1).succ (i + 2).succ (t, y) +
        S.toFun (fun i y => B i.succ (t, y)) i y = 0)
    (hi : IntervalIntegrable (fun t => ∫ y, ∑ i : Fin 3, ‖curvature
      (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f) volume a b) {n : ℕ}
    (hn : ∫ t in a..b, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ
      (t, y)‖ ^ 2 ∂frameVolume f ≤ (n + 1) * ε) :
    ∫⁻ t in Icc a b, ∫⁻ y, ∑ i, ‖S.toFun (fun i y => B i.succ (t, y)) i y‖ₑ ^ 2
      ∂frameVolume f ≤ (n + 1) * D :=
  setLIntegral_le_of_forall_short hε n hab hi (fun c hc d hd h => hS O B c d hO hd.1
    ((Icc_subset_Icc hc.1 hd.2).trans habO) hB
      (fun t ht => hB0 t (Icc_subset_Icc hc.1 hd.2 ht)) h) hn

variable [BoundarylessManifold J N] [CompactSpace N] {S : SliceTerm hf q}

omit [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N] in
/-- The squares of the components of a form. -/
private theorem sum_enorm_sq_le (a : Fin 3 → N → ℍ[ℝ]) (y : N) :
    ∑ i, ‖a i y‖ₑ ^ 2 ≤ formSize a y ^ 2 := by
  rw [sq, formSize, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => (sq _).trans_le (mul_le_mul_right
    (Finset.single_le_sum (f := fun i => ‖a i y‖ₑ) (fun _ _ => zero_le) hi) _)

omit [BoundarylessManifold J N] [CompactSpace N] in
/-- The term of a connection close to one at which it vanishes. -/
theorem SliceTerm.lintegral_toFun_sq_le (ht : IsTwist f q) {A x : Fin 3 → N → ℍ[ℝ]}
    (hA : IsConnection J q A) (hx : IsConnection J q x) (hx0 : ∀ i y, S.toFun x i y = 0)
    {δ : ℝ≥0} (h : ∀ i y, ‖A i y - x i y‖ ≤ δ) :
    ∫⁻ y, ∑ i, ‖S.toFun A i y‖ₑ ^ 2 ∂frameVolume f ≤
      (S.majorant.bound * 3 * δ) ^ 2 * frameVolume f univ := by
  have h1 : ∀ y, ∑ i, ‖S.toFun A i y‖ₑ ^ 2 ≤ S.majorant.toFun (fun _ => 3 * δ) y ^ 2 := fun y => by
    have h2 : formSize (S.toFun A) y ≤ S.majorant.toFun (fun _ => 3 * δ) y := by
      have h3 := S.formSize_mul_sub_le (f := fun _ => 1) y hx hA contMDiff_const fun g y => by
        rw [mul_one, mul_inv_cancel₀ (ht.ne_zero g)]
      simp only [hx0, one_mul, sub_zero, mul_one, frameDeriv_fun_const, zero_add] at h3
      refine h3.trans (S.majorant.mono (fun y => ?_) y)
      refine (Finset.sum_le_card_nsmul _ _ (δ : ℝ≥0∞) fun i _ => ?_).trans_eq (by simp)
      exact enorm_le_coe.2 ((norm_sub_rev _ _).trans_le (h i y))
    exact (sum_enorm_sq_le _ y).trans (pow_le_pow_left' h2 2)
  refine (lintegral_mono h1).trans ?_
  have h4 : ∀ u : N → ℝ≥0∞, ∫⁻ y, u y ^ 2 ∂frameVolume f = eLpNorm u 2 (frameVolume f) ^ 2 :=
    fun u => by
      simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := frameVolume f) (p := 2)
        two_ne_zero).symm
  rw [h4]
  refine (pow_le_pow_left' (S.majorant.eLpNorm_le measurable_const one_le_two) 2).trans_eq ?_
  rw [mul_pow, ← h4, lintegral_const]
  ring

/-- **Necks of any length.**  Let the slices of the solutions with little energy in the direction of
the time be close to connections at which the term vanishes, up to errors which decay exponentially
with the distance from the ends of the neck.  Then the term is bounded on necks. -/
theorem SliceTerm.exists_isBoundedOnNecks (ht' : IsTwist f q) {X : Set (Fin 3 → N → ℍ[ℝ])}
    (hX : ∀ x ∈ X, IsConnection J q x ∧ ∀ i y, S.toFun x i y = 0) {ε r K : ℝ} (hr : 0 < r)
    (h : ∀ (O : Set ℝ) (B : Fin 4 → ℝ × N → ℍ[ℝ]) (a b : ℝ), IsOpen O → a ≤ b → Icc a b ⊆ O →
      IsConnectionOver J q O B →
      (∀ t ∈ Icc a b, ∀ i y, curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y) +
        curvature (isLocalFrameOn_cylinderFrame hf) B (i + 1).succ (i + 2).succ (t, y) +
          S.toFun (fun i y => B i.succ (t, y)) i y = 0) →
      ∫ t in a..b, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ
        (t, y)‖ ^ 2 ∂frameVolume f ≤ ε →
      ∀ t ∈ Icc (a + 1) (b - 1), ∃ x ∈ X, ∃ w ∈ gaugeGroup J q, ∀ i y,
        ‖gaugeTransform f w (fun i y => B i.succ (t, y)) i y - x i y‖ ≤
          K * (Real.exp (-r * |t - a|) + Real.exp (-r * |t - b|))) :
    ∃ D : ℝ≥0, S.IsBoundedOnNecks ε D := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hv : frameVolume f univ ≠ ⊤ := measure_ne_top _ _
  set E₀ := eLpNorm (fun s : ℝ => Real.exp (-r * |s|)) 2 volume
  have hE₀ : E₀ ≠ ⊤ := (memLp_exp_neg_mul_abs hr two_ne_zero ENNReal.ofNat_ne_top).2.ne
  set D : ℝ≥0∞ := S.bound ^ 2 * frameVolume f univ +
    (S.majorant.bound * 3) ^ 2 * frameVolume f univ * (‖K‖ₑ * (E₀ + E₀)) ^ 2 +
      S.bound ^ 2 * frameVolume f univ
  have hD : D ≠ ⊤ := by finiteness
  refine ⟨D.toNNReal, fun O B a b hO hab habO hB hB0 hε => ?_⟩
  rw [ENNReal.coe_toNNReal hD]
  set v : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, ∑ i, ‖S.toFun (fun i y => B i.succ (t, y)) i y‖ₑ ^ 2
    ∂frameVolume f
  have hA : ∀ t ∈ Icc a b, IsConnection J q fun (i : Fin 3) y => B i.succ (t, y) := fun t ht =>
    (hB.isConnectionPath (φ := fun _ => t) contDiff_const fun _ => habO ht).isConnection 0
  have h1 : ∀ c d, Icc c d ⊆ Icc a b → d ≤ c + 1 →
      ∫⁻ t in Icc c d, v t ≤ S.bound ^ 2 * frameVolume f univ := fun c d hcd hd => by
    refine (setLIntegral_mono' measurableSet_Icc fun t ht => show v t ≤
      S.bound ^ 2 * frameVolume f univ from ?_).trans ?_
    · refine (lintegral_mono fun y => (sum_enorm_sq_le _ y).trans (pow_le_pow_left'
        (S.formSize_le y (hA t (hcd ht))) 2)).trans_eq ?_
      rw [lintegral_const]
    · rw [setLIntegral_const, Real.volume_Icc]
      exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.2 (by linarith))
  have h2 : Icc a b ⊆ (Icc a (min b (a + 1)) ∪ Icc (a + 1) (b - 1)) ∪ Icc (max a (b - 1)) b :=
      fun t ht => by
    rcases le_total t (a + 1) with h3 | h3
    · exact Or.inl (Or.inl ⟨ht.1, le_min ht.2 h3⟩)
    rcases le_total t (b - 1) with h4 | h4
    · exact Or.inl (Or.inr ⟨h3, h4⟩)
    · exact Or.inr ⟨max_le ht.1 h4, ht.2⟩
  refine (lintegral_mono_set h2).trans ((lintegral_union_le _ _ _).trans (add_le_add
    ((lintegral_union_le _ _ _).trans (add_le_add (h1 _ _ (Icc_subset_Icc le_rfl (min_le_left _ _))
      (min_le_right _ _)) ?_)) (h1 _ _ (Icc_subset_Icc (le_max_left _ _) le_rfl)
        (by linarith [le_max_right a (b - 1)]))))
  set k : ℝ → ℝ := fun t => K * (Real.exp (-r * |t - a|) + Real.exp (-r * |t - b|))
  have h3 : ∀ t ∈ Icc (a + 1) (b - 1), v t ≤
      (S.majorant.bound * 3) ^ 2 * frameVolume f univ * ‖k t‖ₑ ^ 2 := fun t ht => by
    obtain ⟨x, hx, w, hw, hxw⟩ := h O B a b hO hab habO hB hB0 hε t ht
    have hA := hA t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h4 := S.lintegral_toFun_sq_le ht' (hA.gaugeTransform ht' hf hw) (hX x hx).1 (hX x hx).2
      (δ := ‖k t‖₊) fun i y => (hxw i y).trans (le_abs_self _)
    have h5 : ∀ i y, ‖S.toFun (gaugeTransform f w fun i y => B i.succ (t, y)) i y‖ₑ =
        ‖S.toFun (fun i y => B i.succ (t, y)) i y‖ₑ := fun i y => by
      rw [S.toFun_gaugeTransform ht' hA hw, ← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul,
        norm_inv, hw.2.1 y, inv_one, one_mul, mul_one]
    simp only [h5] at h4
    refine h4.trans_eq ?_
    rw [← enorm_eq_nnnorm]
    ring
  have hc : Continuous fun s : ℝ => Real.exp (-r * |s|) := by fun_prop
  have h4 : ∀ c, eLpNorm (fun t => Real.exp (-r * |t - c|)) 2 volume = E₀ := fun c =>
    eLpNorm_comp_measurePreserving (g := fun s : ℝ => Real.exp (-r * |s|)) hc.aestronglyMeasurable
      (measurePreserving_sub_right volume c)
  have h5 : eLpNorm k 2 volume ≤ ‖K‖ₑ * (E₀ + E₀) := by
    have h6 := eLpNorm_const_smul K (fun t => Real.exp (-r * |t - a|) + Real.exp (-r * |t - b|)) 2
      volume
    refine h6.trans_le (mul_le_mul_right ((eLpNorm_add_le ?_ ?_ one_le_two).trans_eq ?_) _)
    · exact (hc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    · exact (hc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    · rw [h4, h4]
  refine (setLIntegral_mono' measurableSet_Icc h3).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  have h6 : ∫⁻ t, ‖k t‖ₑ ^ 2 = eLpNorm k 2 volume ^ 2 := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := k) (μ := volume) (p := 2) two_ne_zero).symm
  rw [lintegral_const_mul' _ _ (by finiteness), h6]
  exact mul_le_mul_right (pow_le_pow_left' h5 2) _

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E' ∞ e univ} {O : Set ℝ} {σ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {A : Fin 4 → M → ℍ[ℝ]}

/-- **The self-dual curvature on a long neck**, if there the perturbation is a slice term which is
bounded on necks: its square is bounded by means of the charge of the neck. -/
theorem IsProductPart.setIntegral_selfDualCurvature_le [T2Space N] (h : IsProductPart G f e O σ R j)
    (hO : IsOpen O) (ht : IsTwist e q) (ht' : IsTwist f q) (hσ : Measurable σ) {S : SliceTerm hf q}
    {β ε : ℝ} {D : ℝ≥0} (hS : S.IsBoundedOnNecks ε D) (hε : 0 < ε)
    (hβ : ∀ A, IsConnection J q A → |S.function A| ≤ β) {a b : ℝ} (hab : a ≤ b) (habO : Icc a b ⊆ O)
    (hA : IsConnection I q A) (hA0 : ∀ t ∈ Icc a b, ∀ i y,
      ∑ k, selfDualTurn (R y) i k • selfDualCurvature he A k (j (t, y)) +
        S.toFun (sliceForm R j A t) i y = 0) {n : ℕ}
    (hn : ∫ x in σ ⁻¹' Ioc a b, chargeDensity he A x ∂frameVolume e + 2 * β ≤ (n + 1) * ε) :
    ∫ x in σ ⁻¹' Ioc a b, ∑ i, ‖selfDualCurvature he A i x‖ ^ 2 ∂frameVolume e ≤ (n + 1) * D := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hB := h.isConnectionOver he ht ht' hA
  have hd (k x) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A k) x := (hA k).1.mdifferentiable (by simp) _
  set p : M → ℝ := fun x => ∑ i, ‖selfDualCurvature he A i x‖ ^ 2
  have hp0 : ∀ x, 0 ≤ p x := fun x => Finset.sum_nonneg fun _ _ => by positivity
  have hpe : ∀ x, p x = energyDensity he A x - 2 * chargeDensity he A x := fun x => by
    rw [energyDensity_eq, add_sub_cancel_right]
  have hpc : Continuous p := by
    have h1 := fun i j => (contMDiff_curvature he (fun i => (hA i).1) i j).continuous
    exact continuous_finsetSum _ fun i _ => ((h1 _ _).add (h1 _ _)).norm.pow 2
  have hB1 : ∀ t ∈ Icc a b, ∀ i y,
      curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A) 0 i.succ (t, y) +
        curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A) (i + 1).succ (i + 2).succ
          (t, y) + S.toFun (fun i y => productForm R j A i.succ (t, y)) i y = 0 := by
    intro t hs i y
    have h2 := h.selfDualCurvature_productForm (p := (t, y)) hf he (habO hs) (fun k => hd k _) i
    have h3 := hA0 t hs i y
    rw [← h2] at h3
    exact h3
  have h2 := h.integral_mixed_le S hO ht ht' hσ contDiff_const (ρ := fun _ => 1) monotone_const hβ
    hA hab habO zero_le_one (fun t hs i y => by rw [one_smul]; exact hA0 t hs i y)
  rw [mul_one] at h2
  have h5 : ∫⁻ x in σ ⁻¹' Ioc a b, ENNReal.ofReal (p x) ∂frameVolume e ≤ ((n + 1) * D : ℝ≥0) := by
    rw [h.setLIntegral_eq hf he measurableSet_Ioc (Ioc_subset_Icc_self.trans habO) hσ
      hpc.measurable.ennreal_ofReal]
    refine (le_of_eq (setLIntegral_congr_fun measurableSet_Ioc fun t hs => ?_)).trans
      ((lintegral_mono_set Ioc_subset_Icc_self).trans ((hS.setLIntegral_le hε hO hab habO hB hB1
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (integrable_restrict_prod hf
          fun p hp => tendsto_finsetSum _ fun i _ => (hB.continuousAt_curvature hf hO (habO hp)
            0 _).norm.pow 2).integral_prod_left) (h2.trans hn)).trans_eq (by push_cast; rfl)))
    refine lintegral_congr fun y => ?_
    have h5 : p (j (t, y)) =
        ∑ i, ‖S.toFun (fun i y => productForm R j A i.succ (t, y)) i y‖ ^ 2 := by
      have hs' := Ioc_subset_Icc_self hs
      rw [hpe, ← h.energyDensity_productForm (p := (t, y)) hf he (habO hs') fun k => hd k _,
        ← h.chargeDensity_productForm (p := (t, y)) hf he (habO hs') fun k => hd k _,
        energyDensity_eq, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun i _ => by
        rw [selfDualCurvature, selfDual, eq_neg_of_add_eq_zero_left (hB1 t hs' i y), norm_neg]
    rw [h5, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hp0) hpc.aestronglyMeasurable]
  exact (ENNReal.toReal_le_coe_of_le_coe h5).trans_eq (by push_cast; rfl)

/-- **The energy of solutions on manifolds with long necks.**  Let the perturbation be a slice term
on a neck, bounded on necks, and let `V` bound its square off the neck.  Then the charge bounds the
energy of a solution, whatever the length of the neck. -/
theorem IsProductPart.integral_energyDensity_le [T2Space N] (h : IsProductPart G f e O σ R j)
    (hO : IsOpen O) (ht : IsTwist e q) (ht' : IsTwist f q) (hσ : Measurable σ) {S : SliceTerm hf q}
    {β ε : ℝ} {D : ℝ≥0} (hS : S.IsBoundedOnNecks ε D) (hε : 0 < ε)
    (hβ : ∀ A, IsConnection J q A → |S.function A| ≤ β) {P : Perturbation (I := I) e q} {a b : ℝ}
    (hab : a ≤ b) (habO : Icc a b ⊆ O) (hA : IsSolution he P A)
    (hP : ∀ t ∈ Icc a b, ∀ i y, ∑ k, selfDualTurn (R y) i k • P.toFun A k (j (t, y)) =
      S.toFun (sliceForm R j A t) i y) {V : ℝ}
    (hV : ∫ x in (σ ⁻¹' Ioc a b)ᶜ, ∑ i, ‖P.toFun A i x‖ ^ 2 ∂frameVolume e ≤ V) {c : ℝ}
    (hc : charge he A ≤ c) {n : ℕ} (hn : 2 * Real.pi ^ 2 * c + V / 2 + 2 * β ≤ (n + 1) * ε) :
    ∫ x, energyDensity he A x ∂frameVolume e ≤ 4 * Real.pi ^ 2 * c + V + (n + 1) * D := by
  have hA' := hA.isConnection
  set T := σ ⁻¹' Ioc a b
  have hT : MeasurableSet T := hσ measurableSet_Ioc
  set p : M → ℝ := fun x => ∑ i, ‖P.toFun A i x‖ ^ 2
  have hpF : ∀ x, ∑ i, ‖selfDualCurvature he A i x‖ ^ 2 = p x := fun x =>
    Finset.sum_congr rfl fun i _ => by
      rw [eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add i x), norm_neg]
  have hpe : ∀ x, p x = energyDensity he A x - 2 * chargeDensity he A x := fun x => by
    rw [energyDensity_eq, add_sub_cancel_right, hpF]
  have hic := hA.integrable_chargeDensity
  have hip : Integrable p (frameVolume e) :=
    (hA.integrable.sub (hic.const_mul 2)).congr (.of_forall fun x => (hpe x).symm)
  have h3 : ∫ x in T, chargeDensity he A x ∂frameVolume e ≤ 2 * Real.pi ^ 2 * c + V / 2 := by
    have h4 := integral_add_compl hT hic
    have h5 : ∫ x in Tᶜ, -2 * chargeDensity he A x ∂frameVolume e ≤
        ∫ x in Tᶜ, p x ∂frameVolume e := integral_mono (hic.integrableOn.const_mul _)
      hip.integrableOn fun x => by
        rw [hpe]
        linarith [energyDensity_nonneg he A x]
    have h6 : ∫ x, chargeDensity he A x ∂frameVolume e ≤ 2 * Real.pi ^ 2 * c := by
      rw [charge, inv_mul_le_iff₀ (by positivity)] at hc
      exact hc
    rw [integral_const_mul] at h5
    linarith
  have h4 := h.setIntegral_selfDualCurvature_le (he := he) hO ht ht' hσ hS hε hβ hab habO hA'
    (fun t hs i y => by
      have h2 (k) := eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add k (j (t, y)))
      simp only [h2, smul_neg, Finset.sum_neg_distrib, hP t hs i y]
      exact neg_add_cancel _) (n := n) (by linarith)
  simp only [hpF] at h4
  rw [hA.integral_energyDensity, ← integral_add_compl hT hip]
  have h5 : 4 * Real.pi ^ 2 * charge he A ≤ 4 * Real.pi ^ 2 * c := by gcongr
  linarith

end FurtherProofs.PropertyP
