/-
Regular trajectories and the linearised flow equation between Sobolev spaces.
-/
import Canon.Lemmas.InstantonFloer.Closed.SobolevOperator.FrameDerivatives
import Canon.Lemmas.InstantonFloer.Closed.SobolevOperator.RegularSolutions
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Regular trajectories in Sobolev spaces

The linearised flow equation along a trajectory is a bounded operator from the sections of class
`L²_1` to the forms of class `L²`, with weights which grow exponentially at the ends.  Between
non-degenerate ends, and for all small weights, zero included, a trajectory is regular if and only
if this operator is onto.

## Main definitions

* `InstantonFloer.Closed.compactSections e`: the smooth sections with compact support.
* `InstantonFloer.Closed.l2Sq e a b u`: the square of the norm of class `L²`.
* `InstantonFloer.Closed.sobolevSq e a b u`: the square of the norm of class `L²_1`.
* `InstantonFloer.Closed.IsSobolevOperator P π A a b D`: the operator between the Sobolev spaces.

## Main result

* `InstantonFloer.Closed.isRegular_iff_onto_sobolev`: **the criterion.**
-/

open Set Module Filter Topology MeasureTheory UniformSpace
open FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The smooth sections over the cylinder `ℝ × M` with compact support. -/
def compactSections : Submodule ℝ (PairPath M) where
  carrier := {u | u ∈ sections e ∧ HasCompactSupport u}
  zero_mem' := ⟨coe_sectionsSubmodule (e := e) ▸ zero_mem (sectionsSubmodule e), .zero⟩
  add_mem' {u v} hu hv := by
    rw [← coe_sectionsSubmodule] at *
    exact ⟨add_mem (S := Submodule ℝ (PairPath M)) hu.1 hv.1, hu.2.add hv.2⟩
  smul_mem' c u hu := by
    rw [← coe_sectionsSubmodule] at *
    exact ⟨Submodule.smul_mem _ c hu.1, hu.2.smul_left (f := fun _ => c)⟩

variable [MeasurableSpace M] [BorelSpace M]

variable (e) in
/-- The square of the norm of class `L²` of a path of pairs, with the weight `exp (a |t|)` for
negative and `exp (b |t|)` for positive times. -/
def l2Sq (a b : ℝ) (u : PairPath M) : ℝ :=
  ∫ t, Real.exp (max (-a * t) (b * t)) ^ 2 *
    ∫ x, pairInner (u t) (u t) x ∂Manifold.frameVolume e.toFun

variable (e) in
/-- The square of the norm of class `L²_1` with the same weight: the norms of class `L²` of the
path, of its derivative in time and of its derivatives along the frame. -/
def sobolevSq (a b : ℝ) (u : PairPath M) : ℝ :=
  l2Sq e a b u + l2Sq e a b (timeDeriv u) +
    ∑ i, l2Sq e a b fun t => (e.deriv i (u t).1, fun k => e.deriv i ((u t).2 k))

variable (P : PerturbationFamily e) (π : P.Element)

/-- The operator `D` is the **linearised flow equation between Sobolev spaces** with weights.  The
smooth sections with compact support are dense in its domain, which has the norm of class `L²_1`;
their forms are dense in its codomain, which has the norm of class `L²`; and `D` takes a smooth
section to the forms in the linearised equation.  If the two spaces are complete they are the
Sobolev spaces. -/
def IsSobolevOperator (A : ℝ → Form M) (a b : ℝ) {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] F) : Prop :=
  ∃ (J : compactSections e →ₗ[ℝ] E) (J' : compactSections e →ₗ[ℝ] F), DenseRange J ∧ DenseRange J' ∧
    (∀ u, ‖J u‖ ^ 2 = sobolevSq e a b u) ∧
    (∀ w, ‖J' w‖ ^ 2 = l2Sq e a b fun t => (0, ((w : PairPath M) t).2)) ∧
    ∀ u w : compactSections e,
      (∀ t, (linearizedOperator P π A u t).2 = ((w : PairPath M) t).2) → D (J u) = J' w

variable {P π} [CompactSpace M] [T2Space M] {a b : ℝ} {u : PairPath M}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Bounded paths with compact support are sections with compact support. -/
theorem mem_compactSections (hu : IsBddPairPath e u) (hs : HasCompactSupport u) :
    u ∈ compactSections e :=
  ⟨mem_sections_of_hasCompactSupport ⟨⟨hu.smooth_fst, hu.smooth_snd⟩, hu.re_eq_zero⟩ hs, hs⟩

omit [T2Space M] in
/-- The norm of class `L²` of a path is that of its fields. -/
theorem l2Sq_eq_mass (hu : IsBddPairPath e u) :
    l2Sq e a b u = mass (fun t => max (-a * t) (b * t)) hu.fieldPath :=
  integral_congr_ae (.of_forall fun t => by
    simp only [← real_inner_self_eq_norm_sq, inner_eq_integral_pairInner, hu.toPair_fieldPath])

omit [T2Space M] in
/-- The norm of class `L²_1` of a path is that of its fields. -/
theorem sobolevSq_eq_mass (hu : IsBddPairPath e u) :
    sobolevSq e a b u = mass (fun t => max (-a * t) (b * t)) hu.fieldPath +
      mass (fun t => max (-a * t) (b * t)) hu.timeDeriv.fieldPath +
        ∑ i, mass (fun t => max (-a * t) (b * t)) fun t => derivEnd e i (hu.fieldPath t) := by
  rw [sobolevSq, l2Sq_eq_mass hu, l2Sq_eq_mass hu.timeDeriv]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun t => ?_))
  simp only [← real_inner_self_eq_norm_sq, inner_eq_integral_pairInner, toPair_derivEnd,
    hu.toPair_fieldPath]

omit [T2Space M] in
/-- The norm of class `L²` of the forms. -/
theorem l2Sq_forms_eq_mass (hu : IsBddPairPath e u) :
    l2Sq e a b (fun t => (0, (u t).2)) =
      mass (fun t => max (-a * t) (b * t)) fun t => formPart (hu.fieldPath t) :=
  integral_congr_ae (.of_forall fun t => by
    simp only [← real_inner_self_eq_norm_sq, inner_eq_integral_pairInner, toPair_formPart,
      hu.toPair_fieldPath])

omit [T2Space M] in
/-- The forms are bounded by the pair. -/
theorem norm_formPart_le (U : PairFields e) : ‖formPart U‖ ≤ ‖U‖ := by
  have h : formPart (formPart U) = formPart U := toPair_injective (by simp only [toPair_formPart])
  have h1 := real_inner_le_norm U (formPart U)
  rw [← h, ← isSymmetric_formPart, h, real_inner_self_eq_norm_sq, sq] at h1
  rcases (norm_nonneg (formPart U)).eq_or_lt with h0 | h0
  · exact h0 ▸ norm_nonneg U
  · exact le_of_mul_le_mul_right h1 h0

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The forms of a path with compact support. -/
theorem isBddPairPath_forms (hu : IsBddPairPath e u) (hs : HasCompactSupport u) :
    IsBddPairPath e (fun t => (0, (u t).2)) ∧ HasCompactSupport fun t => ((0, (u t).2) : Pair M) :=
  have h : HasCompactSupport fun t => ((0, (u t).2) : Pair M) :=
    hs.mono fun t ht h0 => ht (by simp [h0])
  ⟨isBddPairPath_of_mem (mem_sections_of_hasCompactSupport
    ⟨⟨contMDiff_const, hu.smooth_snd⟩, fun t x => ⟨rfl, (hu.re_eq_zero t x).2⟩⟩ h), h⟩

variable [ConnectedSpace M] {α β : Form M}

section Onto

variable {A : ℝ → Form M} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : E →L[ℝ] F}

omit [ConnectedSpace M] in
/-- Along a regular trajectory the equation is onto. -/
private theorem surjective_of_solutions [CompleteSpace E] (hα : IsConnection α) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hD : IsSobolevOperator P π A a b D) {L : ℝ} (hL : 0 ≤ L)
    (hsol : ∀ {w : PairPath M} (hw : IsBddPairPath e w), HasCompactSupport w → ∀ η > 0,
      ∃ (u r : PairPath M) (hu : IsBddPairPath e u) (hr : IsBddPairPath e r),
        HasCompactSupport u ∧ HasCompactSupport r ∧
        (∀ t, (linearizedOperator P π A u t).2 = (w t + r t).2) ∧
        mass (smallWeight a b) hr.fieldPath ≤ η * mass (smallWeight a b) hw.fieldPath ∧
        ∫ t, Real.exp (smallWeight a b t) ^ 2 * (‖hu.fieldPath t‖ ^ 2 +
          (‖hu.timeDeriv.fieldPath t‖ ^ 2 + ‖extendedHessianEnd hα (hu.fieldPath t)‖ ^ 2)) ≤
            L * mass (smallWeight a b) hw.fieldPath) : Function.Surjective D := by
  obtain ⟨J, J', hJ, hJ', hJn, hJn', hDJ⟩ := hD
  set c := (a + b) / 2 * Real.log 2
  obtain ⟨C, hC, hderiv⟩ := exists_norm_derivEnd_sq_le (e := e) hα
  have hSc : Continuous (smallWeight a b) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_smallWeight a b t).continuousAt
  refine surjective_of_forall_exists_near D (C := √(Real.exp c ^ 2 * (2 + 3 * C) * L * (25 / 16)))
    (q := 1 / 2) (by norm_num) fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp⟩
  have hy0 := norm_pos_iff.2 hy
  obtain ⟨w, hw⟩ := hJ'.exists_dist_lt y (ε := ‖y‖ / 4) (by positivity)
  rw [dist_eq_norm] at hw
  obtain ⟨hwf, hws⟩ := isBddPairPath_forms (isBddPairPath_of_mem w.2.1) w.2.2
  have hWc : Continuous fun t => max (-a * t) (b * t) := by fun_prop
  have hm : mass (smallWeight a b) hwf.fieldPath ≤ 25 / 16 * ‖y‖ ^ 2 := by
    have h1 := mass_le_mul_integral (p := hwf.fieldPath) (c := 0) (K := 1)
      (fun t => (smallWeight_le ha hb t).trans_eq (add_zero _).symm)
      (hwf.integrable_norm_sq hα hws hWc) fun t => (one_mul _).ge
    have h2 : ‖J' w‖ ^ 2 = mass (fun t => max (-a * t) (b * t)) hwf.fieldPath :=
      (hJn' w).trans (l2Sq_eq_mass hwf)
    have h3 : ‖J' w‖ ≤ 5 / 4 * ‖y‖ := by
      have := norm_sub_norm_le (J' w) y
      rw [norm_sub_rev] at this
      linarith
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [Real.exp_zero, one_pow, one_mul, one_mul, ← mass, ← h2] at h1
    linarith
  obtain ⟨u, r, hu, hr, hus, hrs, heq, hrm, hum⟩ :=
    hsol hwf hws (Real.exp (-c) ^ 2 / 25) (by positivity)
  let U : compactSections e := ⟨u, mem_compactSections hu hus⟩
  let R : compactSections e := ⟨r, mem_compactSections hr hrs⟩
  have hDU : D (J U) = J' w + J' R := by
    rw [← map_add]
    exact hDJ U (w + R) heq
  have hR : ‖J' R‖ ≤ ‖y‖ / 4 := by
    have h1 := mass_le_mul_integral (p := fun t => formPart (hr.fieldPath t)) (K := 1)
      (max_le_smallWeight ha hb) (hr.integrable_norm_sq hα hrs hSc) fun t =>
        (pow_le_pow_left₀ (norm_nonneg _) (norm_formPart_le _) 2).trans_eq (one_mul _).symm
    rw [← l2Sq_forms_eq_mass hr, mul_one, ← mass] at h1
    have h2 : Real.exp c ^ 2 * (Real.exp (-c) ^ 2 / 25) = 1 / 25 := by
      rw [mul_div_assoc', ← mul_pow, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_pow]
    have h3 := mul_le_mul_of_nonneg_left hrm (sq_nonneg (Real.exp c))
    rw [← mul_assoc, h2] at h3
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have h4 := (hJn' R).trans_le (h1.trans h3)
    linarith
  refine ⟨J U, ?_, ?_⟩
  · have hi := hu.integrable_norm_sq_add hα hus hSc
    have hW := max_le_smallWeight ha hb
    have h1 := mass_le_mul_integral (p := hu.fieldPath) (K := 1) hW hi fun t => by nlinarith
    have h2 := mass_le_mul_integral (p := hu.timeDeriv.fieldPath) (K := 1) hW hi fun t => by
      nlinarith
    have h3 (i : Fin 3) := mass_le_mul_integral (p := fun t => derivEnd e i (hu.fieldPath t))
      (K := C) hW hi fun t => (hderiv _ i).trans (mul_le_mul_of_nonneg_left (by nlinarith) hC)
    have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
    have h5 := (hJn U).trans (sobolevSq_eq_mass hu)
    have h6 := mul_le_mul_of_nonneg_left (hum.trans (mul_le_mul_of_nonneg_left hm hL))
      (by positivity : 0 ≤ Real.exp c ^ 2 * (2 + 3 * C))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h4
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), h5]
    linarith
  · rw [hDU, ← sub_sub]
    exact (norm_sub_le _ _).trans (by linarith)

/-- The linearised operator is `d/dt` and the extended Hessian up to a bounded term. -/
theorem exists_isZeroOrderPath_linearizedOperator (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) : ∃ K B, IsZeroOrderPath hα K B ∧ ∀ (u : smoothPaths M) t,
      linearizedOperator P π A u t = timeDeriv (u : PairPath M) t +
        toPair (K t (smoothField e u t) - extendedHessianEnd hα (smoothField e u t)) := by
  have h0 : ∀ j, IsBddSmooth j fun _ : ℝ => (0 : ℝ) := fun j => isBddSmooth_const _ j
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P π hα h.1
    (isBddPairPath_sub_of_isFlowLine h hα hβ hα) h0 h0
  refine ⟨_, B, hB, fun u t => ?_⟩
  have h1 := toPair_velocityTerm_smoothField (P := P) (π := π) (p := fun _ => 0) h hα u t
  rw [zero_smul, show ((0, 0) : Pair M) = 0 from rfl, sub_zero] at h1
  exact h1.symm

/-- The linearised operator keeps the sections with compact support. -/
theorem linearizedOperator_mem_compactSections (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (u : compactSections e) :
    linearizedOperator P π A u ∈ compactSections e := by
  obtain ⟨K, B, hB, hD⟩ := exists_isZeroOrderPath_linearizedOperator (P := P) (π := π) h hα hβ
  have hus : (u : PairPath M) ∈ sectionsSubmodule e :=
    (Set.ext_iff.1 coe_sectionsSubmodule _).2 u.2.1
  refine ⟨(Set.ext_iff.1 coe_sectionsSubmodule _).1 (hB.maps_sections hα hD u hus),
    HasCompactSupport.intro (u.2.2.isCompact.union (hasCompactSupport_timeDeriv u.2.2).isCompact)
      fun t ht => ?_⟩
  rw [mem_union, not_or] at ht
  have h0 : smoothField e ⟨u, sectionsSubmodule_le_smoothPaths hus⟩ t = 0 := toPair_injective (by
    rw [toPair_smoothField, map_zero]
    exact image_eq_zero_of_notMem_tsupport ht.1)
  refine (hD ⟨u, sectionsSubmodule_le_smoothPaths hus⟩ t).trans ?_
  rw [h0, map_zero, map_zero, sub_zero, map_zero, add_zero]
  exact image_eq_zero_of_notMem_tsupport ht.2

omit [ConnectedSpace M] in
/-- Sections with compact support pair with decaying sections. -/
private theorem integrable_inner_fieldPath (hα : IsConnection α) {w c : PairPath M}
    (hw : IsBddPairPath e w) (hs : HasCompactSupport w) (hc : IsBddPairPath e c) :
    Integrable fun t => ⟪hw.fieldPath t, hc.fieldPath t⟫ := by
  have h := (hw.continuous_coe_fieldPath hα).inner (𝕜 := ℝ) (hc.continuous_coe_fieldPath hα)
  simp only [Completion.inner_coe] at h
  exact h.integrable_of_hasCompactSupport (hs.mono fun t ht h0 => ht (by
    simp only [hw.fieldPath_eq_zero h0, inner_zero_left]))

/-- Where the equation is onto the trajectory is regular. -/
private theorem isRegular_of_surjective (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hD : IsSobolevOperator P π A a b D) (hsurj : Function.Surjective D) :
    IsRegular P π A := by
  obtain ⟨J, J', hJ, -, -, hJn', hDJ⟩ := hD
  refine isRegular_of_forall_orthogonal h hα hβ hαn hβn fun c hc hc1 horth => ?_
  have hcb := isBddPairPath_of_mem hc
  have hcc := (hcb.continuous_coe_fieldPath hα).norm
  simp only [Completion.norm_coe] at hcc
  have hci := integrable_norm_sq_of_mem hα hc
  have hc0 {w : PairPath M} (hw : IsBddPairPath e w) (t : ℝ) :
      ⟪hw.fieldPath t, hcb.fieldPath t⟫ = l2Inner e (w t).2 (c t).2 := by
    rw [inner_eq_integral_pairInner, hw.toPair_fieldPath, hcb.toPair_fieldPath,
      integral_pairInner_zero_fst (hc1 t)]
  -- sections with compact support are orthogonal to `c`
  have key {w : PairPath M} (hw : IsBddPairPath e w) (hs : HasCompactSupport w) :
      ∫ t, ⟪hw.fieldPath t, hcb.fieldPath t⟫ = 0 := by
    by_contra hI
    set I := ∫ t, ⟪hw.fieldPath t, hcb.fieldPath t⟫
    have hI0 := abs_pos.2 hI
    have hN : 0 ≤ ∫ t, ‖hcb.fieldPath t‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    set N := ∫ t, ‖hcb.fieldPath t‖ ^ 2
    have hδ : 0 < |I| / (1 + N) := by positivity
    set δ := |I| / (1 + N)
    let W : compactSections e := ⟨w, mem_compactSections hw hs⟩
    obtain ⟨u, hu⟩ := (hsurj.denseRange.comp hJ D.continuous).exists_dist_lt (J' W) hδ
    let v : compactSections e := ⟨_, linearizedOperator_mem_compactSections h hα hβ u⟩
    rw [Function.comp_apply, dist_eq_norm, hDJ u v fun t => rfl, ← map_sub] at hu
    have hv := isBddPairPath_of_mem v.2.1
    obtain ⟨hx, hxs⟩ := isBddPairPath_forms (isBddPairPath_of_mem (W - v).2.1) (W - v).2.2
    have h1 : I = ∫ t, ⟪hx.fieldPath t, hcb.fieldPath t⟫ := by
      have h2 : ∫ t, ⟪hv.fieldPath t, hcb.fieldPath t⟫ = 0 := by
        simp only [hc0]
        exact horth u u.2.1
      rw [← sub_zero I, ← h2, ← integral_sub (integrable_inner_fieldPath hα hw hs hcb)
        (integrable_inner_fieldPath hα hv v.2.2 hcb)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      have h3 : hw.fieldPath t - hv.fieldPath t =
          (isBddPairPath_of_mem (W - v).2.1).fieldPath t := toPair_injective (by
        rw [map_sub, hw.toPair_fieldPath, hv.toPair_fieldPath, IsBddPairPath.toPair_fieldPath]
        rfl)
      show ⟪hw.fieldPath t, hcb.fieldPath t⟫ - ⟪hv.fieldPath t, hcb.fieldPath t⟫ = _
      rw [← inner_sub_left, h3, hc0]
      exact (hc0 hx t).symm
    have hxm : ∫ t, ‖hx.fieldPath t‖ ^ 2 ≤ δ ^ 2 := by
      have h2 := mass_le_mul_integral (p := hx.fieldPath) (φ := fun _ => 0) (c := 0) (K := 1)
        (ψ := fun t => max (-a * t) (b * t)) (fun t => ?_)
        (hx.integrable_norm_sq hα hxs (by fun_prop)) fun t => (one_mul _).ge
      · simp only [mass, Real.exp_zero, one_pow, one_mul] at h2
        refine h2.trans ?_
        rw [← mass, ← l2Sq_eq_mass hx, ← hJn']
        exact pow_le_pow_left₀ (norm_nonneg _) hu.le 2
      · rw [add_zero]
        rcases le_total t 0 with ht | ht
        · exact le_max_of_le_left (by nlinarith)
        · exact le_max_of_le_right (by positivity)
    have hxi : Integrable fun t => ‖hx.fieldPath t‖ ^ 2 := by
      simpa using hx.integrable_norm_sq hα hxs (φ := fun _ => 0) continuous_const
    have h2 := norm_integral_le_of_norm_le (f := fun t => ⟪hx.fieldPath t, hcb.fieldPath t⟫)
      ((hxi.const_mul (1 / (2 * δ))).fun_add (hci.const_mul (δ / 2))) (.of_forall fun t => by
        refine (norm_inner_le_norm _ _).trans (sub_nonneg.1 ?_)
        have h3 : 0 ≤ 1 / (2 * δ) * (‖hx.fieldPath t‖ - δ * ‖hcb.fieldPath t‖) ^ 2 := by positivity
        refine h3.trans_eq ?_
        field_simp
        ring)
    rw [← h1, Real.norm_eq_abs, integral_add (hxi.const_mul _) (hci.const_mul _),
      integral_const_mul, integral_const_mul] at h2
    have h3 : 1 / (2 * δ) * ∫ t, ‖hx.fieldPath t‖ ^ 2 ≤ δ / 2 := by
      refine (mul_le_mul_of_nonneg_left hxm (by positivity)).trans_eq ?_
      field_simp
    have h4 : δ * (1 + N) = |I| := div_mul_cancel₀ _ (by positivity)
    have h5 : |I| ≤ δ / 2 + δ / 2 * N := h2.trans (add_le_add h3 le_rfl)
    linarith
  funext t
  obtain ⟨χ, hχ, hχs, -, hχ1, -⟩ := exists_slow_cutoff |t| one_pos
  have hw := isBddPairPath_smul hcb (hχ.mul hχ) (hχs.mul_left (f := χ))
  have h1 := key hw ((hχs.mul_left (f := χ)).smul_right (f' := c))
  have h2 (s : ℝ) : ⟪hw.fieldPath s, hcb.fieldPath s⟫ = χ s ^ 2 * ‖hcb.fieldPath s‖ ^ 2 := by
    have h3 : hw.fieldPath s = (χ s * χ s) • hcb.fieldPath s := toPair_injective (by
      rw [map_smul, hw.toPair_fieldPath, hcb.toPair_fieldPath])
    rw [h3, real_inner_smul_left, real_inner_self_eq_norm_sq, sq (χ s)]
  simp only [h2] at h1
  have hcont : Continuous fun s => χ s ^ 2 * ‖hcb.fieldPath s‖ ^ 2 :=
    (hχ.continuous.pow 2).mul (hcc.pow 2)
  have h4 := (integral_eq_zero_iff_of_nonneg (fun s => by positivity)
    (hcont.integrable_of_hasCompactSupport (hχs.mono fun s hs h0 => hs (by simp [h0])))).1 h1
  have h5 := congrFun ((Continuous.ae_eq_iff_eq volume hcont continuous_zero).1 h4) t
  rw [hχ1 t le_rfl, one_pow, one_mul, Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at h5
  rw [← hcb.toPair_fieldPath, h5, map_zero]
  rfl

end Onto

/-- **Regular trajectories in Sobolev spaces.**  Let the ends `α` and `β` be non-degenerate.  For
all small weights, zero included, a trajectory from `α` to `β` is regular if and only if the
linearised flow equation is onto between the Sobolev spaces.  This operator exists, by
`InstantonFloer.Closed.exists_isSobolevOperator`. -/
theorem isRegular_iff_onto_sobolev (hα : IsConnection α) (hβ : IsConnection β)
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β) :
    ∃ ε > 0, ∀ A, IsFlowLine P π α β A → ∀ a b, 0 ≤ a → a < ε → 0 ≤ b → b < ε →
      ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] F),
        IsSobolevOperator P π A a b D → (IsRegular P π A ↔ Function.Surjective D) := by
  obtain ⟨ε, hε, hsol⟩ := exists_compactSolution_of_isRegular hα hβ hαn hβn
  refine ⟨ε, hε, fun A h a b ha ha' hb hb' E F _ _ _ _ _ D hD => ⟨fun hreg => ?_,
    isRegular_of_surjective h hα hβ hαn hβn ha hb hD⟩⟩
  obtain ⟨L, hL, hex⟩ := hsol h hreg ha ha' hb hb'
  exact surjective_of_solutions hα ha hb hD hL hex

end InstantonFloer.Closed
