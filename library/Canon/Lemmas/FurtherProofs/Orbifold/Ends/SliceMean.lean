/-
Means of the function of a slice term over the times of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Extension
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceMajorant
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms

/-!
# Means over the times of a cylinder

A slice term is a bounded function of the connections on a closed three-manifold.  Its mean over the
times, with a weight of compact support, is a function of the paths of connections.  By the
estimates of the slice term it extends to a function of class `C²` of the paths of class `L²_1`.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.enorm_function_add_sub_le`: the remainder of the function
  of a slice term.
* `FurtherProofs.Orbifold.SliceTerm.exists_contDiff_mean`: the extension of the mean.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

open FurtherProofs.InstantonKnot (exists_contDiff_extension)

private theorem enorm_inner_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p q : V) : ‖⟪p, q⟫‖ₑ ≤ ‖p‖ₑ * ‖q‖ₑ :=
  ENNReal.coe_le_coe.2 (nnnorm_inner_le_nnnorm (𝕜 := ℝ) p q)

private theorem deriv_line {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A a : X → V)
    (s : ℝ) : (fun x => _root_.deriv (fun s : ℝ => (A + s • a) x) s) = a :=
  funext fun x => (((hasDerivAt_id s).smul_const (a x)).const_add (A x)).deriv.trans (one_smul ℝ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

section Line

variable (hA : F.IsConnection A) (ha : F.IsConnection a)
include hA ha

omit [I.Boundaryless] in
private theorem hasDerivAt_function_line (s : ℝ) : HasDerivAt (fun s : ℝ => S.function (A + s • a))
    (∫ x, ⟪S.toFun (A + s • a) x, a x⟫ ∂T.volume) s := by
  have h := S.hasDerivAt_function s (hA.line ha)
  simpa only [congrFun (deriv_line A a s)] using h

omit [I.Boundaryless] in
private theorem hasDerivAt_toFun_line (x : N) (s : ℝ) :
    HasDerivAt (fun s : ℝ => S.toFun (A + s • a) x) (S.deriv (A + s • a) a x) s := by
  have h := S.hasDerivAt s x (hA.line ha)
  rwa [deriv_line] at h

omit [I.Boundaryless] in
/-- The gradient varies at most as much as the averages of the connection. -/
theorem enorm_toFun_add_sub_le (x : N) :
    ‖S.toFun (A + a) x - S.toFun A x‖ₑ ≤ S.majorant.toFun (fun y => ‖a y‖ₑ) x := by
  have h := S.enorm_mul_sub_le x hA (hA.add ha) QuaternionBundle.isSmooth_one
  simp only [QuaternionBundle.deriv_one, one_mul, mul_one, zero_add] at h
  refine le_trans (le_of_eq rfl) (h.trans (le_of_eq ?_))
  refine congrArg (fun f => S.majorant.toFun f x) (funext fun y => ?_)
  rw [← enorm_neg]
  refine congrArg enorm (PiLp.ext fun i => ?_)
  simp

omit [I.Boundaryless] in
/-- The second differences of the gradient. -/
theorem enorm_toFun_secondDifference_le (hb : F.IsConnection b) (x : N) :
    ‖S.toFun (A + b + a) x - S.toFun (A + b) x - S.toFun (A + a) x + S.toFun A x‖ₑ ≤
      S.majorant.toFun (fun y => ‖b y‖ₑ) x * S.majorant.toFun (fun y => ‖a y‖ₑ) x := by
  set K := S.majorant.toFun (fun y => ‖b y‖ₑ) x * S.majorant.toFun (fun y => ‖a y‖ₑ) x
  rcases eq_or_ne K ⊤ with hK | hK
  · exact hK ▸ le_top
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := K.toReal)
    (fun s _ => ((hasDerivAt_toFun_line (S := S) (hA.add hb) ha x s).sub
      (hasDerivAt_toFun_line hA ha x s)).hasDerivWithinAt) fun s _ => by
        rw [← toReal_enorm, add_right_comm A b]
        exact ENNReal.toReal_mono hK (S.enorm_deriv_sub_le x (hA.add (ha.const_smul s)) ha hb)
  rw [← ENNReal.ofReal_toReal hK, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (congrArg norm ?_)) h1)
  simp only [Pi.sub_apply, one_smul, zero_smul, add_zero]
  abel

end Line

section Function

variable [CompactSpace N]

private theorem integrable_inner (ha : F.IsConnection a) (hb : F.IsConnection b) :
    Integrable (fun x => ⟪a x, b x⟫) T.volume :=
  (ha.1.contMDiff_inner hb.1).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable (hA : F.IsConnection A) (ha : F.IsConnection a)
include hA ha

/-- The function varies at most as much as the connection. -/
theorem abs_function_sub_le {d : ℝ} (hd : ∀ x, ‖a x‖ ≤ d) :
    |S.function (A + a) - S.function A| ≤ S.bound * d * T.volume.real univ := by
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hasDerivAt_function_line (S := S) hA ha s).hasDerivWithinAt) fun s _ =>
      norm_integral_le_of_norm_le_const (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans
        (mul_le_mul (NNReal.coe_le_coe.2 (enorm_le_coe.1 (S.enorm_le x (hA.add (ha.const_smul s)))))
          (hd x) (norm_nonneg _) S.bound.coe_nonneg))
  simpa using h1

/-- **The remainder of the function of a slice term.** -/
theorem enorm_function_add_sub_le :
    ‖S.function (A + a) - S.function A - ∫ x, ⟪S.toFun A x, a x⟫ ∂T.volume‖ₑ ≤
      ∫⁻ x, S.majorant.toFun (fun y => ‖a y‖ₑ) x * ‖a x‖ₑ ∂T.volume := by
  set K := ∫⁻ x, S.majorant.toFun (fun y => ‖a y‖ₑ) x * ‖a x‖ₑ ∂T.volume
  rcases eq_or_ne K ⊤ with hK | hK
  · exact hK ▸ le_top
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := K.toReal)
    (fun s _ => ((hasDerivAt_function_line (S := S) hA ha s).sub
      ((hasDerivAt_id s).mul_const (∫ x, ⟪S.toFun A x, a x⟫ ∂T.volume))).hasDerivWithinAt)
      fun s hs => by
        rw [one_mul, ← toReal_enorm, ← integral_sub
          (integrable_inner (isConnection (hA.add (ha.const_smul s))) ha)
          (integrable_inner (isConnection hA) ha)]
        refine ENNReal.toReal_mono hK ((enorm_integral_le_lintegral_enorm _).trans
          (lintegral_mono fun x => ?_))
        rw [← inner_sub_left]
        refine (enorm_inner_le _ _).trans (mul_le_mul_left
          ((enorm_toFun_add_sub_le hA (ha.const_smul s) x).trans
            (S.majorant.mono (fun y => ?_) x)) _)
        rw [Pi.smul_apply, enorm_smul]
        refine mul_le_of_le_one_left' ?_
        rw [Real.enorm_of_nonneg hs.1]
        exact ENNReal.ofReal_le_one.2 hs.2.le
  rw [← ENNReal.ofReal_toReal hK, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (congrArg norm ?_)) h1)
  simp
  abel

end Function

section Mean

variable {A v w u : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {ρ : ℝ → ℝ}

omit [I.Boundaryless] in
/-- The mean exists. -/
theorem integrable_function (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hA : F.IsConnectionPath A) : Integrable fun t => ρ t * S.function (A t) :=
  (hρ.mul (continuous_iff_continuousAt.2 fun t =>
    (S.hasDerivAt_function t hA).continuousAt)).integrable_of_hasCompactSupport hc.mul_right

omit [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
private theorem add_path [CompleteSpace E] (hA : F.IsConnectionPath A)
    (hv : F.IsConnectionPath v) : F.IsConnectionPath (A + v) :=
  ⟨hA.isSmooth.add hv.isSmooth, fun t x i => by simp [hA.re_eq_zero, hv.re_eq_zero]⟩

/-- The derivative of the mean, at a point of the cylinder. -/
private def density (S : SliceTerm F) (ρ : ℝ → ℝ) (A v : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (p : ℝ × N) : ℝ := ρ p.1 * ⟪S.toFun (A p.1) p.2, v p.1 p.2⟫

omit [I.Boundaryless] in
/-- Products with a section of a cylinder. -/
private theorem lintegral_mul_enorm_le {g : ℝ × N → ℝ≥0∞} (hg : Measurable g)
    (hv : F.IsConnectionPath v) : ∫⁻ p, g p * ‖v p.1 p.2‖ₑ ∂T.cylinder.volume ≤
      eLpNorm g 2 T.cylinder.volume *
        eLpNorm (fun p : ℝ × N => v p.1 p.2) 2 T.cylinder.volume := by
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hg.aemeasurable
    hv.isSmooth.stronglyMeasurable.enorm.aemeasurable).trans_eq ?_
  simp [eLpNorm_eq_lintegral_rpow_enorm_toReal]

variable [CompactSpace N] (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (hA : F.IsConnectionPath A)
  (hv : F.IsConnectionPath v)
include hρ hc hA hv

private theorem integrable_density : Integrable (density S ρ A v) T.cylinder.volume := by
  have h1 := ((S.isConnectionPath hA).isSmooth.contMDiff_inner hv.isSmooth).continuous
  refine ((hρ.comp continuous_fst).mul h1).integrable_of_hasCompactSupport
    (HasCompactSupport.intro' (hc.prod isCompact_univ)
      ((isClosed_tsupport ρ).prod isClosed_univ) fun p hp => ?_)
  show ρ p.1 * _ = 0
  rw [image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, mem_univ _⟩, zero_mul]

variable [SecondCountableTopology N]

/-- The size of a path on the cylinder, averaged on the slices. -/
private def average (S : SliceTerm F) (v : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : ℝ × N → ℝ≥0∞ :=
  S.cylinderMajorant.toFun fun p => ‖v p.1 p.2‖ₑ

omit hρ hc hA [CompactSpace N] in
private theorem measurable_average : Measurable (average S v) :=
  S.cylinderMajorant.measurable hv.isSmooth.stronglyMeasurable.enorm

/-- The remainder of the mean. -/
private theorem enorm_mean_sub_le {R : ℝ≥0} (hR : ∀ t, ‖ρ t‖ₑ ≤ R) :
    ‖(∫ t, ρ t * S.function (A t + v t)) - (∫ t, ρ t * S.function (A t)) -
        ∫ p, density S ρ A v p ∂T.cylinder.volume‖ₑ ≤
      ∫⁻ p, R * average S v p * ‖v p.1 p.2‖ₑ ∂T.cylinder.volume := by
  have h1 := integrable_function (S := S) hρ hc (add_path hA hv)
  have h2 := integrable_function (S := S) hρ hc hA
  have h3 := integrable_density (S := S) hρ hc hA hv
  have hm : Measurable fun p : ℝ × N => R * average S v p * ‖v p.1 p.2‖ₑ :=
    (measurable_const.mul (measurable_average hv)).mul hv.isSmooth.stronglyMeasurable.enorm
  rw [T.volume_cylinder] at h3 ⊢
  have h4 := h3.integral_prod_left
  rw [integral_prod _ h3, lintegral_prod _ hm.aemeasurable]
  simp only [density, integral_const_mul] at h4 ⊢
  refine le_trans (le_of_eq (congrArg enorm ?_)) ((enorm_integral_le_lintegral_enorm fun t =>
    ρ t * S.function (A t + v t) - ρ t * S.function (A t) -
      ρ t * ∫ x, ⟪S.toFun (A t) x, v t x⟫ ∂T.volume).trans (lintegral_mono fun t => ?_))
  · exact ((integral_sub (h1.sub h2) h4).trans (congrArg (· - _) (integral_sub h1 h2))).symm
  · rw [← mul_sub, ← mul_sub, enorm_mul]
    refine (mul_le_mul' (hR t) (enorm_function_add_sub_le (hA.isConnection t)
      (hv.isConnection t))).trans_eq ?_
    have h5 : Measurable fun x => ‖v t x‖ₑ := (hv.isConnection t).1.stronglyMeasurable.enorm
    exact (lintegral_const_mul _ ((S.majorant.measurable h5).mul h5)).symm.trans
      (lintegral_congr fun x => (mul_assoc _ _ _).symm)

/-- Differences of the derivative of the mean. -/
private theorem enorm_integral_density_sub_le (hw : F.IsConnectionPath w) {R : ℝ≥0}
    (hR : ∀ t, ‖ρ t‖ₑ ≤ R) :
    ‖(∫ p, density S ρ (A + w) v p ∂T.cylinder.volume) -
        ∫ p, density S ρ A v p ∂T.cylinder.volume‖ₑ ≤
      ∫⁻ p, R * average S w p * ‖v p.1 p.2‖ₑ ∂T.cylinder.volume := by
  rw [← integral_sub (integrable_density hρ hc (add_path hA hw) hv)
    (integrable_density hρ hc hA hv)]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun p => ?_)
  rw [density, density, ← mul_sub, ← inner_sub_left, enorm_mul, mul_assoc]
  exact mul_le_mul' (hR _) ((enorm_inner_le _ _).trans (mul_le_mul_left
    (enorm_toFun_add_sub_le (hA.isConnection _) (hw.isConnection _) _) _))

/-- Second differences of the derivative of the mean. -/
private theorem enorm_integral_density_secondDifference_le (hw : F.IsConnectionPath w)
    (hu : F.IsConnectionPath u) {R : ℝ≥0} (hR : ∀ t, ‖ρ t‖ₑ ≤ R) :
    ‖(∫ p, density S ρ (A + w + u) v p ∂T.cylinder.volume) -
        (∫ p, density S ρ (A + w) v p ∂T.cylinder.volume) -
        (∫ p, density S ρ (A + u) v p ∂T.cylinder.volume) +
        ∫ p, density S ρ A v p ∂T.cylinder.volume‖ₑ ≤
      ∫⁻ p, R * (average S w p * average S u p) * ‖v p.1 p.2‖ₑ ∂T.cylinder.volume := by
  have h1 := integrable_density (S := S) hρ hc (add_path (add_path hA hw) hu) hv
  have h2 := integrable_density (S := S) hρ hc (add_path hA hw) hv
  have h3 := integrable_density (S := S) hρ hc (add_path hA hu) hv
  refine le_trans (le_of_eq (congrArg enorm ?_)) ((enorm_integral_le_lintegral_enorm fun p =>
    density S ρ (A + w + u) v p - density S ρ (A + w) v p - density S ρ (A + u) v p +
      density S ρ A v p).trans (lintegral_mono fun p => ?_))
  · exact ((integral_add ((h1.sub h2).sub h3) (integrable_density hρ hc hA hv)).trans
      (congrArg (· + _) ((integral_sub (h1.sub h2) h3).trans
        (congrArg (· - _) (integral_sub h1 h2))))).symm
  simp only [density]
  rw [← mul_sub, ← mul_sub, ← mul_add, ← inner_sub_left, ← inner_sub_left, ← inner_add_left,
    enorm_mul, mul_assoc]
  exact mul_le_mul' (hR _) ((enorm_inner_le _ _).trans (mul_le_mul_left
    (enorm_toFun_secondDifference_le (hA.isConnection _) (hu.isConnection _) (hw.isConnection _) _)
      _))

end Mean

/-- **The mean of the function of a slice term** over the times of a cylinder is of class `C²` on
every space of paths whose norm bounds those of `L²` and `L⁴`. -/
theorem exists_contDiff_mean [CompactSpace N]
    [SecondCountableTopology N] (S : SliceTerm F) {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {e : X →ₗ[ℝ] Y} (he : DenseRange e)
    {P : X →ₗ[ℝ] ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hP : ∀ x, F.IsConnectionPath (P x))
    {C : ℝ≥0}
    (h2 : ∀ x, eLpNorm (fun p : ℝ × N => P x p.1 p.2) 2 T.cylinder.volume ≤ C * ‖e x‖ₑ)
    (h4 : ∀ x, eLpNorm (fun p : ℝ × N => P x p.1 p.2) 4 T.cylinder.volume ≤ C * ‖e x‖ₑ)
    {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnectionPath A) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) :
    ∃ c : Y → ℝ, ContDiff ℝ 2 c ∧ ∀ x, c (e x) = ∫ t, ρ t * S.function (A t + P x t) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ≥0, ∀ t, ‖ρ t‖ₑ ≤ R := by
    obtain ⟨R, hR⟩ := hρ.bounded_above_of_compact_support hc
    refine ⟨R.toNNReal, fun t => ?_⟩
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hR t)
  have h1 : MemLp (fun p : ℝ × N => ρ p.1 * S.bound) 2 T.cylinder.volume :=
    ((hρ.comp continuous_fst).mul_const _).memLp_of_hasCompactSupport (HasCompactSupport.intro'
      (hc.prod isCompact_univ) ((isClosed_tsupport ρ).prod isClosed_univ) fun p hp =>
        mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, mem_univ _⟩) _)
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, eLpNorm (fun p : ℝ × N => ρ p.1 * S.bound) 2 T.cylinder.volume = L :=
    ⟨_, (ENNReal.coe_toNNReal h1.2.ne).symm⟩
  set B := S.majorant.bound * C
  have hav (x : X) {p : ℝ≥0∞} (hp : 1 ≤ p)
      (h : eLpNorm (fun p : ℝ × N => P x p.1 p.2) p T.cylinder.volume ≤ C * ‖e x‖ₑ) :
      eLpNorm (average S (P x)) p T.cylinder.volume ≤ B * ‖e x‖ₑ := by
    refine (S.cylinderMajorant.eLpNorm_le (hP x).isSmooth.stronglyMeasurable.enorm hp).trans ?_
    rw [eLpNorm_enorm, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right h _
  have hq (x : X) : F.IsConnectionPath (A + P x) := add_path hA (hP x)
  set K := L * C + R * B * C + R * (B * B) * C
  have hK {r : ℝ} {k m : ℝ≥0} (h : ‖r‖ₑ ≤ k * m) (hk : k ≤ K) : ‖r‖ ≤ K * m := by
    have h' : ‖r‖₊ ≤ K * m := by
      refine le_trans ?_ (mul_le_mul_left hk m)
      exact_mod_cast h
    exact_mod_cast h'
  have hG (v : X) {G : ℝ × N → ℝ≥0∞} (hG : Measurable G) {k m : ℝ≥0}
      (h : eLpNorm G 2 T.cylinder.volume ≤ k * m) :
      ∫⁻ p, R * G p * ‖P v p.1 p.2‖ₑ ∂T.cylinder.volume ≤
        (R * k * C : ℝ≥0) * (m * ‖e v‖₊ : ℝ≥0) := by
    simp only [mul_assoc (R : ℝ≥0∞)]
    refine (lintegral_const_mul _ (hG.mul (hP v).isSmooth.stronglyMeasurable.enorm)).trans_le
      ((mul_le_mul_right ((lintegral_mul_enorm_le hG (hP v)).trans
        (mul_le_mul' h (h2 v))) _).trans_eq ?_)
    rw [enorm_eq_nnnorm]
    push_cast
    ring
  refine exists_contDiff_extension he (C := K) (f' := fun x =>
    { toFun := fun v => ∫ p, density S ρ (A + P x) (P v) p ∂T.cylinder.volume
      map_add' := fun v w => ?_
      map_smul' := fun c v => ?_ }) (fun x v => ?_) (fun x v => ?_) (fun x w v => ?_)
        fun x w u v => ?_
  · rw [← integral_add (integrable_density hρ hc (hq x) (hP v))
      (integrable_density hρ hc (hq x) (hP w)), map_add]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [density, Pi.add_apply, inner_add_right, mul_add]
  · rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul, map_smul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [density, Pi.smul_apply, real_inner_smul_right, mul_left_comm]
  · refine hK (k := L * C) (m := ‖e v‖₊) ?_ (le_add_right le_self_add)
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun p => ?_).trans
      ((lintegral_mul_enorm_le (g := fun p => ‖ρ p.1 * S.bound‖ₑ)
        ((hρ.measurable.comp measurable_fst).mul_const _).enorm (hP v)).trans
          ((mul_le_mul' ((eLpNorm_enorm _).trans hL).le (h2 v)).trans_eq ?_)))
    · rw [density, enorm_mul, enorm_mul, Real.enorm_of_nonneg S.bound.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, mul_assoc]
      exact mul_le_mul_right ((enorm_inner_le _ _).trans (mul_le_mul_left
        (S.enorm_le _ ((hq x).isConnection _)) _)) _
    · rw [ENNReal.coe_mul, mul_assoc]
      rfl
  · refine (hK (k := R * B * C) (m := ‖e v‖₊ * ‖e v‖₊) ?_
      ((le_add_left le_rfl).trans le_self_add)).trans_eq (by rw [sq]; rfl)
    have h3 := enorm_mean_sub_le (S := S) hρ hc (hq x) (hP v) hR
    simp only [Pi.add_apply, add_assoc] at h3
    rw [map_add]
    exact h3.trans (hG v (measurable_average (hP v)) (hav v one_le_two (h2 v)))
  · have h3 := enorm_integral_density_sub_le (S := S) hρ hc (hq x) (hP v) (hP w) hR
    rw [add_assoc, ← map_add] at h3
    exact (hK (h3.trans (hG v (measurable_average (hP w)) (hav w one_le_two (h2 w))))
      ((le_add_left le_rfl).trans le_self_add)).trans_eq (mul_assoc _ _ _).symm
  · have h3 := enorm_integral_density_secondDifference_le (S := S) hρ hc (hq x) (hP v) (hP w) (hP u)
      hR
    simp only [add_assoc A, ← map_add] at h3
    have h5 : eLpNorm (fun p => average S (P w) p * average S (P u) p) 2 T.cylinder.volume ≤
        (B * B : ℝ≥0) * (‖e w‖₊ * ‖e u‖₊ : ℝ≥0) := by
      refine (PropertyP.eLpNorm_mul_le_two (measurable_average (hP w)).aemeasurable
        (measurable_average (hP u)).aemeasurable).trans ((mul_le_mul'
          (hav w (by norm_num) (h4 w)) (hav u (by norm_num) (h4 u))).trans_eq ?_)
      rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_mul_mul_comm]
      rfl
    refine (hK (h3.trans (hG v ((measurable_average (hP w)).mul (measurable_average (hP u))) h5))
      (le_add_left le_rfl)).trans_eq ?_
    simp only [NNReal.coe_mul, coe_nnnorm, mul_assoc]

end FurtherProofs.Orbifold.SliceTerm
