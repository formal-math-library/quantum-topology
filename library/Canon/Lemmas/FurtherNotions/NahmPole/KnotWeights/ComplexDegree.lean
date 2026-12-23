/-
Homogeneous solutions of complex degree of the system of a model along a straight knot.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.EdgeBound
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Gap

/-!
# Homogeneous solutions of complex degree

Let `p` and `q` be the two parts of a solution on three coordinates of degree `α + i β`.  The
angular operator maps `p` to `-(α + 1) p - β q` and `q` to `-(α + 1) q + β p`.  It is symmetric on
functions whose quotient by the height is square integrable at the edge off the knot, as that of a
solution is.  So `β = 0` unless `p` and `q` vanish.

## Main results

* `KapustinWitten.KnotEstimate.System.integrableOn_height_sq`: the quotient by the height.
* `KapustinWitten.KnotEstimate.System.eq_zero_of_complex_degree`: the vanishing.
-/

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The derivative along the radius of a part of a field of degree `α + i β`. -/
theorem fderiv_self_of_complex_degree {α β : ℝ} {p q : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ}
    (hp : DifferentiableAt ℝ p x) (h : ∀ c : ℝ, 0 < c → p (c • x) =
      c ^ α • (Real.cos (β * Real.log c) • p x + Real.sin (β * Real.log c) • q x)) :
    fderiv ℝ p x x = α • p x + β • q x := by
  have h1 : HasDerivAt (fun c : ℝ => p (c • x)) (fderiv ℝ p x x) 1 := by
    refine hp.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) ?_ (one_smul ℝ x).symm
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hl : HasDerivAt (fun c : ℝ => β * Real.log c) β 1 := by
    simpa using (Real.hasDerivAt_log one_ne_zero).const_mul β
  have h2 := ((hasDerivAt_id (1 : ℝ)).rpow_const (p := α) (Or.inl one_ne_zero)).smul
    ((hl.cos.smul_const (p x)).add (hl.sin.smul_const (q x)))
  have h3 := h1.unique (h2.congr_of_eventuallyEq ((lt_mem_nhds one_pos).mono fun c hc => h c hc))
  simpa [add_comm] using h3

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- **The quotient of a solution by the height** is square integrable near the edge off the knot, if
the solution is. -/
theorem integrableOn_height_sq [FiniteDimensional ℝ F] {u : (Fin 3 → ℝ) → F}
    (hu : ContDiffOn ℝ ∞ u upperThree) (heq : ∀ x ∈ upperThree, S.opThree u x = 0)
    (hk : ∀ K, IsCompact K → (0 : Fin 3 → ℝ) ∉ K →
      IntegrableOn (fun x => ‖u x‖ ^ 2) (K ∩ upperThree)) {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (h0 : (0 : Fin 3 → ℝ) ∉ K) :
    IntegrableOn (fun x => (x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2) (K ∩ upperThree) := by
  have hU := isOpen_upperThree
  set f : (Fin 3 → ℝ) → ℝ := fun x => (x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2
  have hf : ContinuousOn f upperThree :=
    (((continuous_apply 2).pow 2).continuousOn.inv₀ fun x hx => pow_ne_zero 2 (ne_of_gt hx)).mul
      (hu.continuousOn.norm.pow 2)
  refine hK.induction_on (p := fun I => IntegrableOn f (I ∩ upperThree) volume) (by simp)
    (fun I J hIJ h => h.mono_set (inter_subset_inter_left _ hIJ))
    (fun I J h h' => by rw [union_inter_distrib_right]; exact h.union h') fun x hx => ?_
  rcases lt_trichotomy (x 2) 0 with h2 | h2 | h2
  · refine ⟨{y | y 2 < 0}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (continuous_apply 2) continuous_const).mem_nhds h2), ?_⟩
    rw [show {y : Fin 3 → ℝ | y 2 < 0} ∩ upperThree = ∅ from
      eq_empty_of_forall_notMem fun y hy => lt_asymm (show y 2 < 0 from hy.1) hy.2]
    exact integrableOn_empty
  · set W : Set (Fin 3 → ℝ) := {y | 0 < y 0 ^ 2 + y 1 ^ 2}
    have hr : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_le_of_ne (by positivity) fun h => h0 <| by
      obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
      have h5 : x = 0 := funext fun i => by
        fin_cases i
        exacts [pow_eq_zero_iff two_ne_zero |>.1 h3, pow_eq_zero_iff two_ne_zero |>.1 h4, h2]
      exact h5 ▸ hx
    obtain ⟨O, v, hO, hxO, -, hn, -, i1, -⟩ := S.exists_edge_solution (μ := volume)
      (π := ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (e := Pi.single 2 1)
      (v := fun j : Fin 2 => Pi.single j.castSucc 1) (σ := Fin.succ) (Fin.succ_injective _) rfl
      (fun j => by fin_cases j <;> simp) (isOpen_lt continuous_const
        (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))) hr h2 hr
      (hu.mono fun y hy => hy.2) (fun y _ hy => (S.opThree_eq_spaceOp u y).symm.trans (heq y hy))
      fun K hK hKW => hk K hK fun h => by simpa [W] using hKW h
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), i1⟩
  · have hV : IsOpen {y : Fin 3 → ℝ | x 2 / 2 < y 2} :=
      isOpen_lt continuous_const (continuous_apply 2)
    refine ⟨K ∩ {y | x 2 / 2 < y 2}, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (half_lt_self h2))), ?_⟩
    have hm : MeasurableSet (K ∩ {y | x 2 / 2 < y 2} ∩ upperThree) :=
      (hK.measurableSet.inter hV.measurableSet).inter hU.measurableSet
    refine Integrable.mono' (((hk K hK h0).mono_set
      (inter_subset_inter_left _ inter_subset_left)).const_mul ((x 2 / 2) ^ 2)⁻¹)
      ((hf.mono inter_subset_right).aestronglyMeasurable hm)
      ((ae_restrict_mem hm).mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) hy.1.2.le 2)) (sq_nonneg _)

/-- The angular operator on the product with a function. -/
theorem angular_smul_add {φ : (Fin 3 → ℝ) → ℝ} {u : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    S.angular (fun y => φ y • u y) x = φ x • S.angular u x +
      ∑ b, fderiv ℝ φ x (Pi.single b 1) • S.angularSymbol b x (u x) := by
  simp only [angular, fderiv_fun_smul hφ hu, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_sub, smul_add]
  abel

/-- The angular coefficient along the normal coordinate is at most twice the radius. -/
theorem norm_angularSymbol_two_le (x : Fin 3 → ℝ) (w : F) :
    ‖S.angularSymbol 2 x w‖ ≤ 2 * radius x * ‖w‖ := by
  have h1 : S.angularSymbol 2 x w = S.radialAdj x w - x 2 • w := by simp [angularSymbol, spatial]
  have h2 : |x 2| ≤ radius x := Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun b => x b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 2))
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [S.norm_radialAdj, norm_smul, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg w)]

/-- **A solution of complex degree vanishes.** -/
theorem eq_zero_of_complex_degree [FiniteDimensional ℝ F] {α β : ℝ} (hβ : β ≠ 0)
    {p q : (Fin 3 → ℝ) → F} (hp : ContDiffOn ℝ ∞ p upperThree) (hq : ContDiffOn ℝ ∞ q upperThree)
    (hpS : ∀ x ∈ upperThree, S.opThree p x = 0) (hqS : ∀ x ∈ upperThree, S.opThree q x = 0)
    (hpr : ∀ x ∈ upperThree, fderiv ℝ p x x = α • p x + β • q x)
    (hqr : ∀ x ∈ upperThree, fderiv ℝ q x x = α • q x + -β • p x)
    (hpi : ∀ K, IsCompact K → (0 : Fin 3 → ℝ) ∉ K →
      IntegrableOn (fun x => ‖p x‖ ^ 2) (K ∩ upperThree))
    (hqi : ∀ K, IsCompact K → (0 : Fin 3 → ℝ) ∉ K →
      IntegrableOn (fun x => ‖q x‖ ^ 2) (K ∩ upperThree)) {x : Fin 3 → ℝ} (hx : x ∈ upperThree) :
    p x = 0 ∧ q x = 0 := by
  have hU := isOpen_upperThree
  let t : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hp' := fun y (hy : y ∈ upperThree) => hp.contDiffAt (hU.mem_nhds hy)
  have hq' := fun y (hy : y ∈ upperThree) => hq.contDiffAt (hU.mem_nhds hy)
  have hR := fun y (hy : y ∈ upperThree) => (contDiffAt_radius hy).inv (radius_pos hy).ne'
  -- the angular operator on the two parts
  have hTp : ∀ y ∈ upperThree, S.angular p y = -(α + 1) • p y - β • q y := fun y hy => by
    have h := S.radialAdj_opThree p y
    rw [hpS y hy, map_zero, hpr y hy] at h
    linear_combination (norm := module) -h
  have hTq : ∀ y ∈ upperThree, S.angular q y = β • p y - (α + 1) • q y := fun y hy => by
    have h := S.radialAdj_opThree q y
    rw [hqS y hy, map_zero, hqr y hy] at h
    linear_combination (norm := module) -h
  -- the cut-offs
  obtain ⟨χ, hχ, hχc, hχ0, hχ1⟩ :=
    exists_cutoff_support (isCompact_singleton (x := x)) (singleton_subset_iff.2 hx)
  obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  set K : Set (Fin 3 → ℝ) := {y | radius y ∈ tsupport χ}
  have hKc : IsClosed K := (isClosed_tsupport χ).preimage continuous_radius
  have hK : IsCompact K := by
    obtain ⟨B, hB⟩ := hχc.isBounded.exists_norm_le
    refine Metric.isCompact_of_isClosed_isBounded hKc (isBounded_iff_forall_norm_le.2 ⟨B,
      fun y hy => (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hB _ hy))).2 fun b => ?_⟩)
    exact (Real.abs_le_sqrt (Finset.single_le_sum (f := fun b => y b ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ b))).trans ((le_abs_self _).trans (hB _ hy))
  have hK0 : (0 : Fin 3 → ℝ) ∉ K := fun h => by simpa [radius] using hχ0 h
  let θ : ℝ → (Fin 3 → ℝ) → ℝ := fun δ y => Real.smoothTransition (2 * y 2 / δ - 1)
  let φ : ℝ → (Fin 3 → ℝ) → ℝ := fun δ y => χ (radius y) ^ 2 * θ δ y
  have hφs : ∀ {δ : ℝ}, 0 < δ → HasCompactSupport (φ δ) ∧ tsupport (φ δ) ⊆ upperThree := by
    intro δ hδ
    have h : tsupport (φ δ) ⊆ K ∩ {y | δ / 2 ≤ y 2} := closure_minimal (fun y hy => by
      refine ⟨subset_tsupport _ fun h => hy (by simp [φ, h]),
        not_lt.1 fun (h : y 2 < δ / 2) => hy ?_⟩
      simp only [φ, θ]
      rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
      rw [sub_nonpos, div_le_one hδ]
      linarith) (hKc.inter (isClosed_le continuous_const (continuous_apply 2)))
    exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) (h.trans inter_subset_left),
      h.trans fun y hy => (half_pos hδ).trans_le hy.2⟩
  have hφR : ∀ δ : ℝ, ∀ y ∈ upperThree, HasFDerivAt (φ δ)
      ((θ δ y * (2 * χ (radius y) * deriv χ (radius y) * (radius y)⁻¹)) •
        (∑ b : Fin 3, y b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b) +
        (χ (radius y) ^ 2 * (deriv Real.smoothTransition (2 * y 2 / δ - 1) * (2 / δ))) • t) y := by
    intro δ y hy
    have h1 : HasFDerivAt (fun w => χ (radius w) ^ 2) _ y :=
      ((hχ.differentiable (by simp) (radius y)).hasDerivAt.comp_hasFDerivAt y
        (hasFDerivAt_radius hy)).pow 2
    have h2 : HasFDerivAt (fun w : Fin 3 → ℝ => 2 * w 2 / δ - 1) ((2 / δ) • t) y := by
      refine (((2 / δ) • t).hasFDerivAt.sub_const 1).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ?_)
      simp [t]
      ring
    have h3 : HasFDerivAt (θ δ)
        (deriv Real.smoothTransition (2 * y 2 / δ - 1) • ((2 / δ) • t)) y :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.smoothTransition) y
        ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt h2
    refine (h1.mul h3).congr_fderiv ?_
    ext v
    simp only [t, add_apply, smul_apply, sum_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
      Finset.mul_sum, Function.comp_apply]
    rw [add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (by ring)
    simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  -- the part of the angular operator on the cut-off
  let E : ℝ → (Fin 3 → ℝ) → F := fun δ y =>
    ∑ b, fderiv ℝ (φ δ) y (Pi.single b 1) • S.angularSymbol b y (q y)
  have hE : ∀ δ : ℝ, ∀ y ∈ upperThree, E δ y = (χ (radius y) ^ 2 *
      (deriv Real.smoothTransition (2 * y 2 / δ - 1) * (2 / δ))) • S.angularSymbol 2 y (q y) := by
    intro δ y hy
    have h0 := S.sum_angularSymbol y (q y)
    simp only [Fin.sum_univ_three] at h0
    simp only [E, (hφR δ y hy).fderiv, Fin.sum_univ_three, t, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.single_apply]
    simp
    linear_combination (norm := module)
      (θ δ y * (2 * χ (radius y) * deriv χ (radius y) * (radius y)⁻¹)) • h0
  have hS : ∀ b, Continuous (S.angularSymbol b) := fun b =>
    ((continuous_finsetSum _ fun a _ => (continuous_apply a).smul continuous_const).clm_comp
      continuous_const).sub ((continuous_apply b).smul continuous_const)
  let g : ℝ → (Fin 3 → ℝ) → ℝ := fun δ y => (radius y)⁻¹ * (φ δ y * (‖p y‖ ^ 2 + ‖q y‖ ^ 2))
  have hφat : ∀ δ : ℝ, ∀ y ∈ upperThree, ContDiffAt ℝ 1 (φ δ) y := fun δ y hy =>
    (((hχ.contDiffAt.comp y (contDiffAt_radius hy)).pow 2).mul (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (contDiff_apply ℝ ℝ 2)).div_const δ).sub
        contDiff_const)).contDiffAt).of_le (by simp)
  have hg : ∀ {δ : ℝ}, 0 < δ → Continuous (g δ) ∧ HasCompactSupport (g δ) := fun {δ} hδ =>
    ⟨(NahmPole.contDiff_of_support (t := t) (hφs hδ).2 (fun y hy => ((hR y hy).of_le (by simp)).mul
      ((hφat δ y hy).mul ((((hp' y hy).norm_sq ℝ).add ((hq' y hy).norm_sq ℝ)).of_le (by simp))))
      fun y hy => by simp [hy]).continuous,
      (hφs hδ).1.mono fun y hy h => hy (by simp [g, h])⟩
  -- the symmetry of the angular operator
  have key : ∀ {δ : ℝ}, 0 < δ → β * ∫ y, g δ y = -∫ y, (radius y)⁻¹ * ⟪p y, E δ y⟫ := by
    intro δ hδ
    obtain ⟨hc, hs⟩ := hφs hδ
    let v : (Fin 3 → ℝ) → F := fun y => φ δ y • q y
    have hv : ContDiff ℝ 1 v := NahmPole.contDiff_of_support (t := t) hs
      (fun y hy => (hφat δ y hy).smul ((hq' y hy).of_le (by simp))) fun y hy => by simp [v, hy]
    have hvs : tsupport v ⊆ tsupport (φ δ) := tsupport_smul_subset_left _ _
    have h0 : ∀ y ∉ tsupport (φ δ), φ δ y = 0 ∧ E δ y = 0 ∧ v y = 0 ∧ S.angular v y = 0 :=
      fun y hy => by
        have h1 := image_eq_zero_of_notMem_tsupport hy
        have h2 := image_eq_zero_of_notMem_tsupport fun h => hy (hvs h)
        simp [E, h1, h2, angular, fderiv_of_notMem_tsupport ℝ hy,
          fderiv_of_notMem_tsupport ℝ fun h => hy (hvs h)]
    have i2 : Integrable fun y => (radius y)⁻¹ * ⟪p y, S.angular v y⟫ :=
      NahmPole.integrable_of_support (t := t) hc hs (fun y hy => (hR y hy).continuousAt.mul
        ((hp' y hy).continuousAt.inner ((S.continuousOn_angular hv.contDiffOn).continuousAt
          (hU.mem_nhds hy)))) fun y hy => by simp [(h0 y hy).2.2.2]
    have i4 : Integrable fun y => (radius y)⁻¹ * ⟪p y, E δ y⟫ :=
      NahmPole.integrable_of_support (t := t) hc hs (fun y hy => (hR y hy).continuousAt.mul
        ((hp' y hy).continuousAt.inner (tendsto_finsetSum _ fun b _ =>
          (((hφat δ y hy).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
            continuousAt_const).smul ((hS b).continuousAt.clm_apply (hq' y hy).continuousAt))))
        fun y hy => by simp [(h0 y hy).2.1]
    have h := S.integral_angular_symm (hp.of_le (by simp)) hv (hc.smul_right) (hvs.trans hs)
    have e : ∀ y, (radius y)⁻¹ * ⟪S.angular p y, v y⟫ = (radius y)⁻¹ * ⟪p y, S.angular v y⟫ -
        (β * g δ y + (radius y)⁻¹ * ⟪p y, E δ y⟫) := fun y => by
      by_cases hy : y ∈ tsupport (φ δ)
      · have hyU := hs hy
        rw [S.angular_smul_add ((hφat δ y hyU).differentiableAt one_ne_zero)
          ((hq' y hyU).differentiableAt (by simp)), hTp y hyU, hTq y hyU]
        simp only [v, g, E, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      · simp [g, h0 y hy]
    have i3 : Integrable fun y => β * g δ y :=
      ((hg hδ).1.integrable_of_hasCompactSupport (hg hδ).2).const_mul β
    have i5 : Integrable fun y => β * g δ y + (radius y)⁻¹ * ⟪p y, E δ y⟫ := i3.add i4
    rw [integral_congr_ae (ae_of_all _ e), integral_sub i2 i5, integral_add i3 i4,
      integral_const_mul] at h
    linarith
  -- the part on the cut-off is small
  let G : (Fin 3 → ℝ) → ℝ := fun y => (y 2 ^ 2)⁻¹ * ‖p y‖ ^ 2 + (y 2 ^ 2)⁻¹ * ‖q y‖ ^ 2
  have iG : IntegrableOn G (K ∩ upperThree) :=
    (S.integrableOn_height_sq hp hpS hpi hK hK0).add (S.integrableOn_height_sq hq hqS hqi hK hK0)
  have hKm : MeasurableSet (K ∩ upperThree) := hKc.measurableSet.inter hU.measurableSet
  have small : ∀ {δ : ℝ}, 0 < δ →
      |∫ y, (radius y)⁻¹ * ⟪p y, E δ y⟫| ≤ 4 * M ^ 2 * (∫ y in K ∩ upperThree, G y) * δ := by
    intro δ hδ
    have hb : ∀ y, ‖(radius y)⁻¹ * ⟪p y, E δ y⟫‖ ≤
        (K ∩ upperThree).indicator (fun y => 4 * M ^ 2 * δ * G y) y := fun y => by
      by_cases hy : y ∈ K ∩ upperThree
      · have hy2 : 0 < y 2 := hy.2
        have hR0 := radius_pos hy.2
        have h1 : |deriv Real.smoothTransition (2 * y 2 / δ - 1) * (2 / δ)| ≤
            4 * δ * (y 2 ^ 2)⁻¹ := by
          rcases le_total δ (y 2) with h | h
          · rw [Real.deriv_smoothTransition_of_one_le, zero_mul, abs_zero]
            · positivity
            · rw [le_sub_iff_add_le, le_div_iff₀ hδ]
              linarith
          · rw [abs_of_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
              (by positivity))]
            refine (mul_le_mul_of_nonneg_right (Real.deriv_smoothTransition_le_two _)
              (by positivity)).trans ?_
            rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ hδ (by positivity)]
            nlinarith [mul_le_mul h h hy2.le hδ.le]
        have h2 : ‖E δ y‖ ≤ M ^ 2 * (4 * δ * (y 2 ^ 2)⁻¹) * (2 * radius y * ‖q y‖) := by
          rw [hE δ y hy.2, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have h3 : χ (radius y) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
          exact mul_le_mul (mul_le_mul h3 h1 (abs_nonneg _) (sq_nonneg _))
            (S.norm_angularSymbol_two_le y _) (norm_nonneg _) (by positivity)
        have h3 := (abs_real_inner_le_norm (p y) (E δ y)).trans
          (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        rw [indicator_of_mem hy, norm_mul, norm_inv, Real.norm_of_nonneg hR0.le, Real.norm_eq_abs,
          inv_mul_le_iff₀ hR0]
        refine h3.trans ?_
        have h4 := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M) hδ.le)
          (inv_nonneg.2 (sq_nonneg (y 2)))) (mul_nonneg hR0.le (sq_nonneg (‖p y‖ - ‖q y‖)))
        simp only [G]
        linarith
      · rw [indicator_of_notMem hy]
        have h0 : E δ y = 0 := by
          by_cases hyU : y ∈ upperThree
          · rw [hE δ y hyU, image_eq_zero_of_notMem_tsupport fun h => hy ⟨h, hyU⟩]
            simp
          · simp [E, fderiv_of_notMem_tsupport ℝ fun h => hyU ((hφs hδ).2 h)]
        simp [h0]
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff hKm).2 (iG.const_mul _))
      (ae_of_all _ hb)).trans_eq ?_
    rw [integral_indicator hKm, integral_const_mul]
    ring
  by_contra hne
  have hpos : 0 < ∫ y, g (x 2) y := by
    refine (hg hx).1.integral_pos_of_hasCompactSupport_nonneg_nonzero (hg hx).2 (fun y => ?_)
      (x := x) ?_
    · exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (mul_nonneg (mul_nonneg (sq_nonneg _)
        (Real.smoothTransition.nonneg _)) (by positivity))
    · have h1 : θ (x 2) x = 1 := by
        simp only [θ]
        rw [mul_div_cancel_right₀ _ (ne_of_gt hx)]
        norm_num
      simp only [g, φ, h1, hχ1 x rfl]
      refine mul_ne_zero (inv_ne_zero (radius_pos hx).ne')
        (mul_ne_zero (by norm_num) fun h => hne ?_)
      obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
      exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2),
        norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)⟩
  have hmono : ∀ {δ : ℝ}, 0 < δ → δ ≤ x 2 → ∫ y, g (x 2) y ≤ ∫ y, g δ y := by
    intro δ hδ hδx
    refine integral_mono ((hg hx).1.integrable_of_hasCompactSupport (hg hx).2)
      ((hg hδ).1.integrable_of_hasCompactSupport (hg hδ).2) fun y => ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (sq_nonneg _)) (by positivity)) (inv_nonneg.2 (Real.sqrt_nonneg _))
    rcases le_total 0 (y 2) with h | h
    · refine Real.smoothTransition.monotone (sub_le_sub_right ?_ 1)
      gcongr
    · simp only [θ]
      rw [Real.smoothTransition.zero_of_nonpos]
      · exact Real.smoothTransition.nonneg _
      · have h1 : 2 * y 2 / x 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hx)
        linarith
  have hlim : Tendsto (fun δ => 4 * M ^ 2 * (∫ y in K ∩ upperThree, G y) * δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const_mul _).tendsto' 0 0 (mul_zero _))
  refine (mul_pos (abs_pos.2 hβ) hpos).not_ge (ge_of_tendsto hlim ?_)
  filter_upwards [Ioc_mem_nhdsGT hx] with δ hδ
  refine (mul_le_mul_of_nonneg_left (hmono hδ.1 hδ.2) (abs_nonneg β)).trans ?_
  refine le_trans ?_ (small hδ.1)
  rw [← abs_neg (∫ y, _), ← key hδ.1, abs_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg β)

end KapustinWitten.KnotEstimate.System

end
