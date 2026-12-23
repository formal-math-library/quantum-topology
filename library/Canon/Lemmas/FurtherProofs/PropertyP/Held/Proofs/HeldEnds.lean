/-
Solutions on the product of the line with a three-manifold which are held at an end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.ConstantPath
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PeakPath
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Held.PeakOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.HolonomyGradient

/-!
# Held ends

On the product of the line with a closed three-manifold let the equation of anti-self-duality be
perturbed by a small multiple of the gradient of a function of the slices, which is largest at a
flat connection, after some time.  Then the solutions which are near this connection far out are
held solutions.

## Main definitions

* `FurtherProofs.PropertyP.IsHeldEnd`: the perturbation and the flat connection at one end.

## Main results

* `FurtherProofs.PropertyP.IsHeldEnd.isHeldSolution`: the solutions.
* `FurtherProofs.PropertyP.IsHeldEnd.timeEnergy_le_or`: for sequences of solutions with small
  perturbations, the energy at one end does not escape, or the other end has little energy.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

section Term

variable {S : SliceTerm f.isFrame q} {P : PerturbationFamily f} {π : P.Element}
  [CompactSpace N] [T2Space N] (hS : ∀ A, IsConnection (𝓡 3) q A → P.gradient π A = S.toFun A)
include hS

/-- **The function of a term** which is the gradient of a perturbation. -/
theorem SliceTerm.function_eq {A : Form N} (hA : IsConnection (𝓡 3) q A) :
    S.function A = P.eval π A - P.eval π 0 := by
  have h0 : IsConnection (𝓡 3) q (0 : Form N) := fun i => ⟨contMDiff_const, fun _ => rfl,
    fun g y => by simp⟩
  have hp := h0.line hA
  have h1 : ∀ t, HasDerivAt (fun s : ℝ => S.function (0 + s • A) - P.eval π (0 + s • A)) 0 t :=
    fun t => by
      refine ((S.hasDerivAt_function hp t).sub (hasDerivAt_eval P π hp.contMDiff
        (fun s => (hp.isConnection s).closed) t)).congr_deriv (sub_eq_zero.2 ?_)
      rw [hS _ (hp.isConnection t)]
      rfl
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv)
    1 0
  simp only [one_smul, zero_smul, zero_add, S.function_zero] at h2
  linarith

/-- The function is bounded. -/
theorem SliceTerm.exists_abs_function_le :
    ∃ β : ℝ, ∀ A, IsConnection (𝓡 3) q A → |S.function A| ≤ β := by
  obtain ⟨K, hK⟩ := P.exists_abs_eval_le
  refine ⟨K * P.norm π + K * P.norm π, fun A hA => ?_⟩
  rw [SliceTerm.function_eq hS hA]
  exact (abs_sub _ _).trans (add_le_add (hK π A hA.closed) (hK π 0 fun i => ⟨contMDiff_const,
    fun _ => rfl⟩))

/-- A peak of the function. -/
theorem SliceTerm.IsPeak.isHighest {γ : Form N} {δ : ℝ} (hγ : IsConnection (𝓡 3) q γ)
    (h : S.IsPeak γ δ) : IsHighest π q (P.eval π γ) δ where
  eval_le {A} hA := by
    have h1 := h.function_le hA
    rw [SliceTerm.function_eq hS hA, SliceTerm.function_eq hS hγ] at h1
    linarith
  l2Inner_le {A} hA := by
    have h1 := h.integral_sq_le hA
    rw [SliceTerm.function_eq hS hA, SliceTerm.function_eq hS hγ, sub_sub_sub_cancel_right] at h1
    refine le_of_eq_of_le ?_ h1
    rw [hS A hA]
    exact integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun i _ =>
      real_inner_self_eq_norm_sq _)

end Term

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ}

/-- After the time `-c` the perturbation `P` is the gradient `S` of a function of the slices which
is largest at `γ`, multiplied by a function `ρ` which rises from zero after the time `c`.  The
connection `A₀` ends with `γ`. -/
structure IsHeldEnd (P : Perturbation (I := I) e q) (R : N → Matrix (Fin 4) (Fin 4) ℝ)
    (j : ℝ × N → M) (S : SliceTerm f.isFrame q) (ρ : ℝ → ℝ) (A₀ : Fin 4 → M → ℍ[ℝ]) (γ : Form N)
    (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  toFun_eq {A : Fin 4 → M → ℍ[ℝ]} {t : ℝ} (i : Fin 3) (y : N) : IsConnection I q A → -c ≤ t →
    ∑ k, selfDualTurn (R y) i k • P.toFun A k (j (t, y)) = ρ t • S.toFun (sliceForm R j A t) i y
  isRise : IsRise ρ
  eq_zero {t : ℝ} : t ≤ c → ρ t = 0
  isHolonomyGradient : S.IsHolonomyGradient
  exists_isPeak : ∃ δ, S.IsPeak γ δ
  isConnection : IsConnection (𝓡 3) q γ
  eventually_isConstantAt : ∀ᶠ t in atTop, IsConstantAt R j A₀ γ t

variable {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {P : Perturbation (I := I) e q} {S : SliceTerm f.isFrame q} {ρ : ℝ → ℝ}
  {A A₀ : Fin 4 → M → ℍ[ℝ]} {γ : Form N} {c κ : ℝ} [CompactSpace N] [T2Space N]

omit [T2Space N] in
/-- The energy in the direction of the time grows with the interval. -/
theorem IsConnectionOver.integral_timeEnergy_mono {B : Fin 4 → ℝ × N → ℍ[ℝ]}
    (hB : IsConnectionOver (𝓡 3) q univ B) {a b a' b' : ℝ} (ha : a ≤ a') (hab : a' ≤ b')
    (hb : b' ≤ b) : ∫ t in a'..b', timeEnergy f B t ≤ ∫ t in a..b, timeEnergy f B t :=
  intervalIntegral.integral_mono_interval ha hab hb (.of_forall fun _ =>
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((hB.continuous_integral_mixed f.isFrame).intervalIntegrable _ _)

omit [T2Space N] in
/-- Integrable functions have small means on late slices. -/
theorem IsProductPart.frequently_lintegral_le (h : IsProductPart G f.toFun e univ τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) {F : M → ℝ≥0∞} (hF : Measurable F)
    (hF' : ∫⁻ x, F x ∂frameVolume e ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ᶠ t in atTop, ∫⁻ y, F (j (t, y)) ∂frameVolume f.toFun ≤ ε := by
  refine frequently_atTop.2 fun T => ?_
  by_contra! h1
  refine hF' (top_unique ?_)
  have h2 := h.setLIntegral_eq f.isFrame he (measurableSet_Ici (a := T)) (subset_univ _)
    h.contMDiff_time.continuous.measurable hF
  refine le_trans ?_ (setLIntegral_le_lintegral (τ ⁻¹' Ici T) F)
  rw [h2]
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ici fun t ht => (h1 t ht).le)
  rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top hε.ne']

omit [T2Space N] in
/-- The energy in the direction of the time is a part of the energy. -/
theorem IsProductPart.integral_timeEnergy_le (h : IsProductPart G f.toFun e univ τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (hA : IsConnection I q A) (hi : Integrable (energyDensity he A) (frameVolume e)) {a b : ℝ}
    (hab : a ≤ b) : ∫ t in a..b, timeEnergy f (productForm R j A) t ≤
      ∫ x, energyDensity he A x ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  have hB := h.isConnectionOver he ht ht' hA
  obtain ⟨h1, h2⟩ := h.setIntegral_eq f.isFrame he (measurableSet_Ioc (a := a) (b := b))
    (subset_univ _) h.contMDiff_time.continuous.measurable hi.integrableOn
  refine le_trans ?_ (setIntegral_le_integral (s := τ ⁻¹' Ioc a b) hi
    (.of_forall (energyDensity_nonneg he A)))
  rw [h2, intervalIntegral.integral_of_le hab]
  refine setIntegral_mono_on ((hB.continuous_integral_mixed f.isFrame).integrableOn_Ioc)
    h1.integral_prod_left measurableSet_Ioc fun t _ => ?_
  have hc : ∀ i k, Continuous fun y => curvature (isLocalFrameOn_cylinderFrame f.isFrame)
      (productForm R j A) i k (t, y) := fun i k => continuous_iff_continuousAt.2 fun y =>
    (hB.continuousAt_curvature f.isFrame isOpen_univ (mem_univ t) i k).comp
      (continuous_const.prodMk continuous_id).continuousAt
  refine (integral_mono (g := fun y => energyDensity (isLocalFrameOn_cylinderFrame f.isFrame)
    (productForm R j A) (t, y))
    ((continuous_finsetSum _ fun i _ => (hc _ _).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    ((continuous_finsetSum _ fun i _ => ((hc _ _).norm.pow 2).add
      ((hc _ _).norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun y => Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (integral_congr_ae (.of_forall fun y => ?_))
  exact h.energyDensity_productForm f.isFrame he (mem_univ _)
    fun k => (hA k).1.mdifferentiable (by simp) _

omit [CompactSpace N] [T2Space N] in
/-- The equation on the slices. -/
theorem IsHeldEnd.curvature_add_eq_zero (hE : IsHeldEnd P R j S ρ A₀ γ c)
    (hA : IsSolution he (κ • P) A) {t : ℝ} (i : Fin 3) (y : N) (hct : -c ≤ t) :
    ∑ k, selfDualTurn (R y) i k • selfDualCurvature he A k (j (t, y)) +
      (κ * ρ t) • S.toFun (sliceForm R j A t) i y = 0 := by
  rw [mul_smul, ← hE.toFun_eq i y hA.isConnection hct, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [smul_comm κ, ← smul_add]
  exact (congrArg _ (hA.selfDualCurvature_add k _)).trans (smul_zero _)

variable (h : IsProductPart G f.toFun e univ τ R j) (hE : IsHeldEnd P R j S ρ A₀ γ c)
  (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
include h hE ht ht'

/-- The energy in the direction of the time is at most the charge, up to a small number. -/
theorem IsHeldEnd.integral_timeEnergy_le {β : ℝ}
    (hβ : ∀ A, IsConnection (𝓡 3) q A → |S.function A| ≤ β) (hκ : 0 ≤ κ)
    (hA : IsSolution he (κ • P) A) {a b : ℝ} (hca : -c ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, timeEnergy f (productForm R j A) t ≤
      (∫ x in τ ⁻¹' Ioc a b, chargeDensity he A x ∂frameVolume e) + 2 * β * κ := by
  have h1 := h.integral_mixed_le (he := he) S isOpen_univ ht ht'
    h.contMDiff_time.continuous.measurable (ρ := fun t => κ * ρ t)
    (contDiff_const.mul (hE.isRise.contDiff.of_le (by simp)))
    (fun s t hst => mul_le_mul_of_nonneg_left (hE.isRise.monotone hst) hκ) hβ hA.isConnection hab
    (subset_univ _) (mul_nonneg hκ (hE.isRise.mem_Icc a).1)
    fun t hta i y => hE.curvature_add_eq_zero hA i y (hca.trans hta.1)
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ _ hE.isConnection)
  refine h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  exact mul_le_of_le_one_right hκ (hE.isRise.mem_Icc b).2

omit [T2Space N] in
/-- **Solutions with a held end.** -/
theorem IsHeldEnd.isHeldSolution {F : PerturbationFamily f} {π : F.Element}
    (hS : ∀ A, IsConnection (𝓡 3) q A → F.gradient π A = S.toFun A)
    (hA₀ : IsConnection I q A₀) (hA : A ∈ solutionsNear he (κ • P) A₀) {a : ℝ} (hca : -c ≤ a) :
    IsHeldSolution π q ρ κ γ a (productForm R j A) where
  exists_isConnectionOver := ⟨univ, isOpen_univ, subset_univ _, h.isConnectionOver he ht ht'
    hA.1.isConnection⟩
  eq_zero t i y hat := by
    have hc := h.isConnectionOver he ht ht' hA.1.isConnection
    have h3 : IsConnection (𝓡 3) q (timeSlice (productForm R j A) t) :=
      (hc.isConnectionPath (φ := fun _ => t) contDiff_const fun _ => mem_univ _).isConnection 0
    rw [hS _ h3, h.selfDualCurvature_productForm (p := (t, y)) f.isFrame he (mem_univ _)
      (fun k => (hA.1.isConnection k).1.mdifferentiable (by simp) _) i]
    exact hE.curvature_add_eq_zero hA.1 i y (hca.trans hat)
  exists_integral_le := ⟨_, fun b hb => h.integral_timeEnergy_le he ht ht' hA.1.isConnection
    hA.1.integrable hb⟩
  frequently_near η hη := by
    have h1 := hA.1.isConnection.continuous_toForm_sub hA₀
    have h2 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hA.2.memLp_two.2
    rw [ENNReal.toReal_ofNat] at h2
    refine ((h.frequently_lintegral_le he (h1.enorm.measurable.pow_const 2) h2.ne
      (ε := (η : ℝ≥0∞) ^ (2 : ℝ)) (by positivity)).and_eventually
        hE.eventually_isConstantAt).mono fun t ⟨h3, h4⟩ i => ?_
    have h5 : ∀ y, ‖(timeSlice (productForm R j A) t i - γ i) y‖ₑ ≤
        ‖toForm (A - A₀) (j (t, y))‖ₑ := fun y => by
      have h5 : (timeSlice (productForm R j A) t i - γ i) y =
          toForm (productForm R j (A - A₀)) (t, y) i.succ := by
        rw [Pi.sub_apply, ← (h4 y).2 i]
        simp only [toForm_apply, productForm, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
        rfl
      rw [h5, ← ofReal_norm, ← ofReal_norm, ← h.norm_toForm_productForm]
      exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ _)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, one_div, ENNReal.rpow_inv_le_iff two_pos]
    exact (lintegral_mono fun y => ENNReal.rpow_le_rpow (h5 y) zero_le_two).trans h3

omit [T2Space N] hE ht ht' in
/-- Slices are null sets. -/
theorem IsProductPart.frameVolume_time_eq_zero (he : IsLocalFrameOn I E ∞ e univ) (a : ℝ) :
    frameVolume e (τ ⁻¹' {a}) = 0 := by
  obtain ⟨-, h1⟩ := h.map_prod_restrict f.isFrame he (measurableSet_singleton a) (subset_univ _)
    h.contMDiff_time.continuous.measurable
  rw [Measure.restrict_eq_zero.2 Real.volume_singleton, Measure.zero_prod, Measure.map_zero] at h1
  exact Measure.restrict_eq_zero.1 h1.symm

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {o' : Manifold.Orientation (𝓡 3) N} {f' : OrientedFrame o'}
  {R' : N → Matrix (Fin 4) (Fin 4) ℝ} {j' : OpenPartialHomeomorph (ℝ × N) M}
  {S' : SliceTerm f'.isFrame q} {ρ' : ℝ → ℝ} {γ' : Form N}
  (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j')
  (hE' : IsHeldEnd P R' j' S' ρ' A₀ γ' c) (ht'' : IsTwist f'.toFun q)
include h' hE' ht''

/-- **The energy on both sides** of a slice is at most the charge, up to a small number. -/
theorem IsHeldEnd.exists_timeEnergy_add_le (hA₀ : IsConnection I q A₀)
    (hi : Integrable (energyDensity he A₀) (frameVolume e)) :
    ∃ β : ℝ, ∀ κ ≥ 0, ∀ A ∈ solutionsNear he (κ • P) A₀, ∀ a ∈ Icc (-c) c, ∀ b ≥ a, ∀ b' ≥ -a,
      (∫ t in a..b, timeEnergy f (productForm R j A) t) +
        ∫ t in (-a)..b', timeEnergy f' (productForm R' j' A) t ≤
          2 * Real.pi ^ 2 * charge he A₀ + β * κ := by
  obtain ⟨F, π, hS⟩ := hE.isHolonomyGradient.exists_gradient_eq
  obtain ⟨F', π', hS'⟩ := hE'.isHolonomyGradient.exists_gradient_eq
  obtain ⟨β, hβ⟩ := SliceTerm.exists_abs_function_le hS
  obtain ⟨β', hβ'⟩ := SliceTerm.exists_abs_function_le hS'
  refine ⟨2 * β + 2 * β', fun κ hκ A hA a ha b hb b' hb' => ?_⟩
  have hc := hA.1.integrable_chargeDensity
  have hm := h.contMDiff_time.continuous.measurable
  have hlim : ∀ {σ : M → ℝ} {a : ℝ}, Measurable σ → Tendsto (fun n : ℕ =>
      ∫ x in σ ⁻¹' Ioc a n, chargeDensity he A x ∂frameVolume e) atTop
        (𝓝 (∫ x in σ ⁻¹' Ioi a, chargeDensity he A x ∂frameVolume e)) := fun {σ a} hσ => by
    have h1 := tendsto_setIntegral_of_monotone (f := chargeDensity he A) (μ := frameVolume e)
      (s := fun n : ℕ => σ ⁻¹' Ioc a n) (fun n => hσ measurableSet_Ioc) (fun m n hmn =>
        preimage_mono (Ioc_subset_Ioc le_rfl (by simpa using hmn))) hc.integrableOn
    have h2 : ⋃ n : ℕ, Ioc a (n : ℝ) = Ioi a := Subset.antisymm (iUnion_subset fun n t ht => ht.1)
      fun t ht => mem_iUnion.2 ((exists_nat_ge t).imp fun n hn => ⟨ht, hn⟩)
    rwa [← preimage_iUnion, h2] at h1
  have h1 := (hlim (a := a) hm).add (hlim (σ := fun x => -τ x) (a := -a) hm.neg)
  have h2 : (∫ x in τ ⁻¹' Ioi a, chargeDensity he A x ∂frameVolume e) +
      ∫ x in (fun x => -τ x) ⁻¹' Ioi (-a), chargeDensity he A x ∂frameVolume e =
        2 * Real.pi ^ 2 * charge he A₀ := by
    have h2 : ∫ x in (fun x => -τ x) ⁻¹' Ioi (-a), chargeDensity he A x ∂frameVolume e =
        ∫ x in (τ ⁻¹' Ioi a)ᶜ, chargeDensity he A x ∂frameVolume e := by
      refine setIntegral_congr_set (eventuallyEq_set.2 ?_)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h.frameVolume_time_eq_zero he a)] with x hx
      simp only [mem_preimage, mem_Ioi, neg_lt_neg_iff, mem_compl_iff, not_lt]
      exact ⟨le_of_lt, fun h1 => h1.lt_of_ne hx⟩
    have h3 : charge he A = charge he A₀ := charge_eq_of_memLp he h.isExhaustion
      (fun i => (hA.1.isConnection i).1) (fun i => (hA.1.isConnection i).2.1) (fun i => (hA₀ i).1)
      (fun i => (hA₀ i).2.1) hA.1.integrable hi (fun i => memLp_piLp_iff.1 hA.2.symm.memLp_two i)
      fun i => memLp_piLp_iff.1 hA.2.symm.memLp_four i
    rw [h2, integral_add_compl (hm measurableSet_Ioi) hc, ← h3, charge,
      mul_inv_cancel_left₀ (by positivity)]
  rw [h2] at h1
  refine ge_of_tendsto (h1.add_const ((2 * β + 2 * β') * κ)) ?_
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max b b')
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hbn : max b b' ≤ n := hn₀.trans (by exact_mod_cast hn)
  have h3 := ((h.isConnectionOver he ht ht' hA.1.isConnection).integral_timeEnergy_mono (f := f)
    le_rfl hb ((le_max_left _ _).trans hbn)).trans (hE.integral_timeEnergy_le h ht ht' hβ hκ hA.1
      ha.1 (hb.trans ((le_max_left _ _).trans hbn)))
  have h4 := ((h'.isConnectionOver he ht ht'' hA.1.isConnection).integral_timeEnergy_mono
    (f := f') le_rfl hb' ((le_max_right _ _).trans hbn)).trans (hE'.integral_timeEnergy_le h' ht
      ht'' hβ' hκ hA.1 (neg_le_neg ha.2) (hb'.trans ((le_max_right _ _).trans hbn)))
  linarith

variable [ConnectedSpace N] [Finite G] {d : ℝ} (hd : 0 < d) (hl : HasFlatLevels f q d)
  (hc : HasCommutingHarmonicForms f q)

include hd hl hc

/-- **The energy at one end**: after some time there is little energy, or almost all of the energy
is there. -/
theorem IsHeldEnd.timeEnergy_le_or (hA₀ : IsConnection I q A₀)
    (hi : Integrable (energyDensity he A₀) (frameVolume e)) (hcd : charge he A₀ ≤ d) {ν : Type*}
    {l : Ultrafilter ν} {κ : ν → ℝ} (hκ0 : ∀ n, 0 ≤ κ n) (hκ : Tendsto κ l (𝓝 0))
    {A : ν → Fin 4 → M → ℍ[ℝ]} (hA : ∀ n, A n ∈ solutionsNear he (κ n • P) A₀) :
    (∀ θ > 0, ∃ T ≥ -c, ∀ᶠ n in l, ∀ b ≥ T,
      ∫ t in T..b, timeEnergy f (productForm R j (A n)) t ≤ θ) ∨
    ∀ θ > 0, ∀ᶠ n in l, ∀ b ≥ -c,
      ∫ t in (-c)..b, timeEnergy f' (productForm R' j' (A n)) t ≤ θ := by
  refine or_iff_not_imp_left.2 fun hno θ hθ => ?_
  push Not at hno
  obtain ⟨θ₀, hθ₀, hno⟩ := hno
  obtain ⟨F, π, hS⟩ := hE.isHolonomyGradient.exists_gradient_eq
  obtain ⟨δ, hδ⟩ := hE.exists_isPeak
  obtain ⟨β, hβ⟩ := hE.exists_timeEnergy_add_le h ht ht' h' hE' ht'' hA₀ hi
  obtain ⟨ε, hε, κ₀, hκ₀, H⟩ := hl.exists_timeEnergy_le_or hd hc ht' hE.isRise hE.isConnection
    (hδ.isHighest hS hE.isConnection) (θ := min θ₀ (θ / 2)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * Real.pi ^ 2 * d + θ / 2) / ε)
  rw [div_lt_iff₀ hε] at hm
  have hc0 := hE.nonneg
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hκβ : ∀ᶠ n in l, β * κ n ≤ θ / 2 := by
    have h1 := hκ.const_mul β
    rw [mul_zero] at h1
    exact h1.eventually_le_const (by positivity)
  filter_upwards [hno (c + 2 * m) (by linarith), hκβ, hκ.eventually_le_const hκ₀] with n hn hn1 hn2
  obtain ⟨b, hb, hn⟩ := hn
  have hB := h.isConnectionOver he ht ht' (hA n).1.isConnection
  have hB' := h'.isConnectionOver he ht ht'' (hA n).1.isConnection
  have hcharge : 2 * Real.pi ^ 2 * charge he A₀ ≤ 2 * Real.pi ^ 2 * d := by gcongr
  obtain ⟨k, hk, hkε⟩ : ∃ k < m, ∫ t in (c + 2 * k)..(c + 2 * (k + 1 : ℕ)),
      timeEnergy f (productForm R j (A n)) t ≤ ε := by
    by_contra! h1
    have h2 := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => c + 2 * (k : ℝ))
      (n := m) (μ := volume) (f := timeEnergy f (productForm R j (A n))) fun k _ =>
        (hB.continuous_integral_mixed f.isFrame).intervalIntegrable _ _
    have h3 := Finset.card_nsmul_le_sum (Finset.range m) _ ε fun k hk =>
      (h1 k (Finset.mem_range.1 hk)).le
    rw [Finset.card_range, nsmul_eq_mul, h2] at h3
    have h4 := hβ (κ n) (hκ0 n) (A n) (hA n) c ⟨by linarith, le_rfl⟩ (c + 2 * m) (by linarith) (-c)
      le_rfl
    rw [intervalIntegral.integral_same] at h4
    simp only [Nat.cast_zero, mul_zero, add_zero] at h3 h4
    linarith
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases H (κ n) ⟨hκ0 n, hn2⟩ _ _ (hE.isHeldSolution h ht ht' hS hA₀ (hA n) le_rfl)
    (c + 2 * k + 1) (by linarith) (by
      rw [show c + 2 * k + 1 - 1 = c + 2 * (k : ℝ) by ring,
        show c + 2 * k + 1 + 1 = c + 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring]
      exact hkε) with h1 | ⟨b₁, hb₁, h1⟩
  · have h2 := hB.integral_timeEnergy_mono (f := f) (a := c + 2 * k + 1) (b := b) (by linarith) hb
      le_rfl
    linarith [h1 b (by linarith), min_le_left θ₀ (θ / 2)]
  · intro b' hb'
    have h2 := hB.integral_timeEnergy_mono (f := f) (a := c) (b := b₁) (by linarith) hb₁ le_rfl
    have h3 := hβ (κ n) (hκ0 n) (A n) (hA n) c ⟨by linarith, le_rfl⟩ b₁ (by linarith) b' hb'
    linarith [min_le_right θ₀ (θ / 2)]

end FurtherProofs.PropertyP
