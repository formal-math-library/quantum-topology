/-
Bounds for the extended Hessian of a perturbed Chern-Simons function.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothCongr
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Perturbed

/-!
# Bounds for the extended Hessian

The extended Hessian of a perturbed Chern-Simons function depends continuously on the connection, in
the supremum norm, and its values at gauge transforms are conjugate.  Where it is bounded below in
`L²` and the gradient is bounded, it is bounded below in the supremum norm.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsRegular`: all critical points are irreducible and
  non-degenerate.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.norm_curvature_le`: the curvature is bounded by the
  gradient.
* `FurtherProofs.Orbifold.SliceTerm.hessian_gaugeTransform`: the Hessian at a transform.
* `FurtherProofs.Orbifold.SliceTerm.exists_enorm_hessian_sub_le`: it varies continuously.
* `FurtherProofs.Orbifold.SliceTerm.exists_norm_le_of_hessian`: the bound below.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (consForm hessianBracket)
open FurtherProofs.InstantonKnot (pathForm pathVelocity)

open OrbifoldSpace

/-- Bilinear maps of finite-dimensional spaces are bounded. -/
private theorem exists_enorm_apply_apply_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : X →ₗ[ℝ] Y →ₗ[ℝ] Z) :
    ∃ K : ℝ≥0, ∀ x y, ‖B x y‖ₑ ≤ K * ‖x‖ₑ * ‖y‖ₑ :=
  ⟨‖B.toContinuousBilinearMap‖₊, fun x y => by
    simp only [enorm_eq_nnnorm]
    exact_mod_cast B.toContinuousBilinearMap.le_opNorm₂ x y⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  (S : SliceTerm F) {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [MeasurableSpace E]
  [BorelSpace E] in
/-- A pair which does not depend on the time, as a one-form on the cylinder. -/
private theorem isSmooth_static (u : SmoothSection F.imaginaryPairs) :
    F.cylinder.forms.IsSmooth fun p : ℝ × N => consForm 3 ℍ[ℝ] (u p.2).1 := by
  have h := QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth
  exact MetricBundle.isSmooth_forms_cylinder_iff.2 ⟨
    fun k => (h.1 k).comp contMDiff_snd.contMDiffOn fun _ hp => hp,
    fun k => (h.2 k).comp contMDiff_snd.contMDiffOn fun _ hp => hp⟩

omit [MeasurableSpace N] [BorelSpace N] [T2Space N] in
/-- The deformation operator on a pair which does not depend on the time is the extended Hessian. -/
private theorem deformation_static (hA : F.forms.IsSmooth A)
    (u : SmoothSection F.imaginaryPairs) (p : ℝ × N) :
    F.cylinder.deformation (pathForm fun _ => A) (fun p : ℝ × N => consForm 3 ℍ[ℝ] (u p.2).1) p =
      consForm 3 ℍ[ℝ] (F.hessian hA u p.2).1 := by
  have h := (isSmooth_static u).isDiffAt p
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · refine Eq.trans ?_ (QuaternionBundle.hessian_fst hA u p.2).symm
    rw [QuaternionBundle.deformation_apply_zero, Fin.sum_univ_succ]
    refine (congrArg (· + _) (MetricBundle.divergence_cylinder h)).trans ?_
    show _root_.deriv (fun _ => (u p.2).1.fst) p.1 + F.divergence (fun y => (u y).1.snd) p.2 +
      (⁅(0 : ℍ[ℝ]), (u p.2).1.fst⁆ + ∑ i, ⁅A p.2 i, (u p.2).1.snd i⁆) = _
    rw [deriv_const, zero_add, Ring.lie_def, zero_mul, mul_zero, sub_zero, zero_add]
  · refine Eq.trans ?_ (QuaternionBundle.hessian_snd hA u p.2 i).symm
    rw [QuaternionBundle.deformation_apply_succ, PropertyP.selfDual, QuaternionBundle.covExtDeriv,
      QuaternionBundle.covExtDeriv, QuaternionBundle.covExtDeriv, QuaternionBundle.covForm_apply]
    refine (congrArg₂ (fun a b => a + _ - _ + (b + _ - _)) (MetricBundle.extDeriv_cylinder_zero h i)
      (MetricBundle.extDeriv_cylinder_succ h (i + 1) (i + 2))).trans ?_
    show _root_.deriv (fun _ => (u p.2).1.snd i) p.1 - F.deriv i (fun y => (u y).1.fst) p.2 +
      ⁅(0 : ℍ[ℝ]), (u p.2).1.snd i⁆ - ⁅A p.2 i, (u p.2).1.fst⁆ +
        (F.extDeriv (fun y => (u y).1.snd) (i + 1) (i + 2) p.2 +
          ⁅A p.2 (i + 1), (u p.2).1.snd (i + 2)⁆ - ⁅A p.2 (i + 2), (u p.2).1.snd (i + 1)⁆) = _
    rw [deriv_const, Ring.lie_def 0, zero_mul, mul_zero]
    abel

/-- **The supremum of a pair** is bounded by its norm in `L²` and by the extended Hessian. -/
theorem QuaternionBundle.exists_norm_le_hessian_add (T : MetricFrame I N 3) : ∃ C : ℝ, 0 < C ∧
    ∀ (F : QuaternionBundle T) (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hA : F.IsConnection A)
      (u : SmoothSection F.imaginaryPairs) (r K m : ℝ), 0 < r → r ≤ 1 →
      (∀ x, ‖F.starCurvature A x‖ ≤ K) → (∀ x, ‖u x‖ ≤ m) → (∀ x, ‖F.hessian hA.1 u x‖ ≤ m) →
        ∀ x, ‖u x‖ ≤ C * ((r + r ^ 2 * (2 * K)) * m + (r ^ 2)⁻¹ * (√(2 * r) * ‖u‖)) := by
  have := secondCountableTopology_quotient I N
  obtain ⟨C, hC, hstrip⟩ := MetricBundle.exists_norm_le_strip T ℍ[ℝ]
  refine ⟨C, hC, fun F A hA u r K m hr hr1 hK hm hh x => ?_⟩
  have h := hstrip (F.cylinder.recentre hA.path.isConnection_pathForm.1).toMetricBundle
    (fun p => consForm 3 ℍ[ℝ] (u p.2).1) 0 r (2 * K) m
    ((isSmooth_forms_recentre _).2 (isSmooth_static u)) hr hr1
    (fun p _ => ⟨fun i j => ?_, ((consForm 3 ℍ[ℝ]).norm_map _).trans_le (hm p.2), ?_⟩) x
  · have h1 : ∫ p in Ioo (0 - r) (0 + r) ×ˢ univ, ‖consForm 3 ℍ[ℝ] (u p.2).1‖ ^ 2
        ∂T.cylinder.volume = 2 * r * ‖u‖ ^ 2 := by
      have h2 : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂T.volume := by
        rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
        simp only [real_inner_self_eq_norm_sq]
      rw [MetricFrame.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ, h2]
      simp only [LinearIsometryEquiv.norm_map]
      refine (integral_fun_snd fun x => ‖(u x).1‖ ^ 2).trans ?_
      rw [smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le (by linarith)]
      congr 1
      ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u)] at h
    exact ((consForm 3 ℍ[ℝ]).norm_map _).symm.trans_le h
  · have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK p.2)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
    rw [QuaternionBundle.curvatureMap_recentre, Ring.lie_def]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_comm ‖q‖, ← two_mul, mul_assoc]
    gcongr
    refine (hA.path.norm_curvature_le p.1 p.2 i j).trans ?_
    rw [show pathVelocity (fun _ => A) p.1 p.2 = 0 from deriv_const _ _, norm_zero, zero_add]
    exact hK p.2
  · rw [QuaternionBundle.sum_valueSymbol_recentre, deformation_static hA.1]
    exact ((consForm 3 ℍ[ℝ]).norm_map _).trans_le (hh p.2)

omit [T2Space N] in
/-- The norm in `L²` is bounded by the supremum. -/
theorem SmoothSection.norm_le {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} (u : SmoothSection F)
    {m : ℝ} (h0 : 0 ≤ m) (hm : ∀ x, ‖u x‖ ≤ m) : ‖u‖ ≤ √(T.volume.real univ) * m := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def, mul_pow, Real.sq_sqrt (by positivity),
    ← smul_eq_mul, ← integral_const]
  simp only [real_inner_self_eq_norm_sq]
  refine integral_mono ?_ (integrable_const _) fun x => pow_le_pow_left₀ (norm_nonneg _) (hm x) 2
  exact (u.isSmooth.continuous_norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)

namespace SliceTerm

open FurtherProofs.Orbifold.QuaternionBundle

/-- All critical connections are irreducible and non-degenerate. -/
def IsRegular : Prop :=
  ∀ A (hA : S.IsCritical A) u, S.hessian hA.1 u = 0 → u = 0

omit [T2Space N] [CompactSpace N] in
/-- The curvature is bounded by the gradient. -/
theorem norm_curvature_le (hA : F.IsConnection A) (i j : Fin 3) (x : N) :
    ‖F.curvature A i j x‖ ≤ ‖S.gradient A x‖ + S.bound := by
  have h1 := hA.path.norm_curvature_le 0 x i.succ j.succ
  rw [QuaternionBundle.curvature_cylinder_succ (hA.path.isConnection_pathForm.1.isDiffAt _),
    show pathVelocity (fun _ => A) 0 x = 0 from deriv_const _ _, norm_zero, zero_add] at h1
  have h2 : F.starCurvature A x = S.gradient A x - S.toFun A x :=
    PiLp.ext fun i => (add_sub_cancel_right _ _).symm
  refine h1.trans ?_
  rw [h2]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (enorm_le_coe.1 (S.enorm_le x hA)))

omit [CompactSpace N] [T2Space N] in
/-- The transforms of a critical connection are critical. -/
theorem IsCritical.gaugeTransform {S : SliceTerm F} (hA : S.IsCritical A) {u : N → ℍ[ℝ]}
    (hu : u ∈ F.gaugeGroup) : S.IsCritical (F.gaugeTransform u A) :=
  S.isCritical_iff.2 ⟨hA.1.gaugeTransform hu, fun x => norm_eq_zero.1 <| by
    rw [S.norm_gradient_gaugeTransform hA.1 hu, (S.isCritical_iff.1 hA).2, norm_zero]⟩

/-- **The extended Hessian at a gauge transform.** -/
theorem hessian_gaugeTransform {g : N → ℍ[ℝ]} (hA : F.IsConnection A) (hg : g ∈ F.gaugeGroup)
    (u : SmoothSection F.imaginaryPairs) :
    S.hessian (hA.gaugeTransform hg) (conjPair hg u) = conjPair hg (S.hessian hA u) := by
  refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · refine (congrArg (fun v : SmoothSection F.imaginaryPairs => (v x).1.fst + 0)
      (QuaternionBundle.hessian_gaugeTransform hA hg u)).trans ?_
    show (g x)⁻¹ * (F.hessian hA.1 u x).1.fst * g x + 0 =
      (g x)⁻¹ * ((F.hessian hA.1 u x).1.fst + 0) * g x
    rw [add_zero, add_zero]
  · refine (congrArg₂ (· + ·) (congrArg (fun v : SmoothSection F.imaginaryPairs => (v x).1.snd)
      (QuaternionBundle.hessian_gaugeTransform hA hg u)) (congrFun
        (S.deriv_gaugeTransform hA (isConnection_snd u) hg) x)).trans (PiLp.ext fun i => ?_)
    exact (add_mul _ _ _).symm.trans (congrArg (· * g x) (mul_add _ _ _).symm)

omit [T2Space N] in
/-- **The extended Hessian varies continuously** with the connection. -/
theorem exists_enorm_hessian_sub_le : ∃ C : ℝ≥0, ∀ (A B) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (ε : ℝ≥0), (∀ x, ‖A x - B x‖ ≤ ε) → ∀ u x,
      ‖(S.hessian hA u - S.hessian hB u) x‖ₑ ≤
        C * ε * (‖u x‖ₑ + S.majorant.toFun (fun y => ‖(u y).1.snd‖ₑ) x) := by
  obtain ⟨K, hK⟩ := exists_enorm_apply_apply_le hessianBracket
  refine ⟨K + S.bound, fun A B hA hB ε h u x => ?_⟩
  set a := fun y => (u y).1.snd
  have hb (x : N) : ‖(A - B) x‖ₑ ≤ ε := enorm_le_coe.2 (h x)
  have e : ((S.hessian hA u - S.hessian hB u) x).1 = hessianBracket ((A - B) x) (u x).1 +
      WithLp.toLp 2 (0, S.deriv A a x - S.deriv B a x) := by
    have h1 : ((S.hessian hA u - S.hessian hB u) x).1 =
        ((F.hessian hA.1 u x).1 + WithLp.toLp 2 (0, S.deriv A a x)) -
          ((F.hessian hB.1 u x).1 + WithLp.toLp 2 (0, S.deriv B a x)) := rfl
    have h2 (p q : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : WithLp.toLp 2 ((0 : ℍ[ℝ]), p - q) =
        WithLp.toLp 2 (0, p) - WithLp.toLp 2 (0, q) :=
      WithLp.ofLp_injective 2 (Prod.ext (sub_zero 0).symm rfl)
    rw [h1, QuaternionBundle.coe_hessian, QuaternionBundle.coe_hessian, Pi.sub_apply, map_sub,
      LinearMap.sub_apply, h2]
    abel
  have h2 := S.enorm_deriv_sub_le x hB (isConnection_snd u) (hA.sub hB)
  rw [add_sub_cancel] at h2
  have h3 : ‖WithLp.toLp 2 ((0 : ℍ[ℝ]), S.deriv A a x - S.deriv B a x)‖ₑ ≤
      ε * S.bound * S.majorant.toFun (fun y => ‖a y‖ₑ) x :=
    (enorm_le_iff_norm_le.2 (WithLp.norm_toLp_snd 2 _ _ _).le).trans
      (h2.trans (mul_le_mul_left (S.majorant_le hb x) _))
  refine (congrArg (‖·‖ₑ) e).trans_le ((enorm_add_le _ _).trans ((add_le_add ((hK _ _).trans
    (mul_le_mul_left (mul_le_mul_right (hb x) _) _)) h3).trans ?_))
  rw [ENNReal.coe_add, mul_add, mul_comm (ε : ℝ≥0∞)]
  exact add_le_add (mul_le_mul_left (mul_le_mul_left le_self_add _) _)
    (mul_le_mul_left (mul_le_mul_left le_add_self _) _)

omit [T2Space N] in
/-- The extended Hessian varies continuously in `L²`. -/
theorem exists_norm_hessian_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ (A B) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (ε : ℝ), (∀ x, ‖A x - B x‖ ≤ ε) →
      ∀ u, ‖S.hessian hA u - S.hessian hB u‖ ≤ C * ε * ‖u‖ := by
  obtain ⟨C, hC⟩ := S.exists_enorm_hessian_sub_le
  refine ⟨(C * (1 + S.majorant.bound) + 1 : ℝ≥0), by positivity, fun A B hA hB ε h u => ?_⟩
  obtain hN | ⟨⟨x⟩⟩ := isEmpty_or_nonempty N
  · rw [show u = 0 from DFunLike.ext _ _ isEmptyElim, map_zero, map_zero, sub_zero, norm_zero,
      mul_zero]
  lift ε to ℝ≥0 using (norm_nonneg _).trans (h x)
  have hu : Measurable fun y => ‖u y‖ₑ := by
    simpa only [← ofReal_norm] using u.isSmooth.continuous_norm.measurable.ennreal_ofReal
  have ha : Measurable fun y => ‖(u y).1.snd‖ₑ := by
    simpa only [← ofReal_norm] using
      (isConnection_snd u).1.continuous_norm.measurable.ennreal_ofReal
  have h1 := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (μ := T.volume) (c := C * ε)
    (f := S.hessian hA u - S.hessian hB u)
    (g := fun x => ‖u x‖ₑ + S.majorant.toFun (fun y => ‖(u y).1.snd‖ₑ) x)
    (.of_forall fun x => by
      rw [enorm_eq_self, ENNReal.coe_mul]
      exact hC A B hA hB ε h u x) 2
  have h2 := (S.majorant.eLpNorm_le ha one_le_two).trans (mul_le_mul_right
    ((eLpNorm_mono_enorm fun x => ?_).trans_eq u.eLpNorm_eq) _)
  have h3 := (eLpNorm_add_le hu.aestronglyMeasurable (S.majorant.measurable ha).aestronglyMeasurable
    one_le_two).trans (add_le_add ((eLpNorm_enorm u).trans u.eLpNorm_eq).le h2)
  · have h4 := (SmoothSection.eLpNorm_eq _).symm.trans_le (h1.trans (mul_le_mul_right h3 _))
    simp only [enorm_eq_nnnorm] at h4
    have h5 : ‖S.hessian hA u - S.hessian hB u‖₊ ≤
        (C * (1 + S.majorant.bound) + 1) * ε * ‖u‖₊ := by
      refine (by exact_mod_cast h4 : _ ≤ C * ε * (‖u‖₊ + S.majorant.bound * ‖u‖₊)).trans ?_
      rw [add_mul, add_mul]
      exact (le_of_eq (by ring)).trans le_self_add
    exact h5
  · exact (enorm_eq_self _).trans_le (WithLp.enorm_snd_le _ (u x).1)

omit [T2Space N] in
/-- The extended Hessian varies continuously in the supremum norm. -/
theorem exists_norm_hessian_sub_apply_le : ∃ C : ℝ, 0 < C ∧ ∀ (A B) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (ε m : ℝ), (∀ x, ‖A x - B x‖ ≤ ε) → ∀ u, (∀ x, ‖u x‖ ≤ m) →
      ∀ x, ‖(S.hessian hA u - S.hessian hB u) x‖ ≤ C * ε * m := by
  obtain ⟨C, hC⟩ := S.exists_enorm_hessian_sub_le
  refine ⟨(C * (1 + S.bound) + 1 : ℝ≥0), by positivity, fun A B hA hB ε m h u hu x => ?_⟩
  lift ε to ℝ≥0 using (norm_nonneg _).trans (h x)
  lift m to ℝ≥0 using (norm_nonneg _).trans (hu x)
  have h1 := (hC A B hA hB ε h u x).trans (mul_le_mul_right (add_le_add (enorm_le_coe.2 (hu x))
    (S.majorant_le (fun y => (WithLp.enorm_snd_le _ (u y).1).trans (enorm_le_coe.2 (hu y))) x)) _)
  have h2 : ‖(S.hessian hA u - S.hessian hB u) x‖₊ ≤ (C * (1 + S.bound) + 1) * ε * m := by
    simp only [enorm_eq_nnnorm] at h1
    refine (by exact_mod_cast h1 : _ ≤ C * ε * (m + m * S.bound)).trans ?_
    rw [add_mul, add_mul]
    exact (le_of_eq (by ring)).trans le_self_add
  exact h2

/-- **The supremum of a pair** is bounded by that of the extended Hessian, at connections with
bounded gradient at which the extended Hessian is bounded below. -/
theorem exists_norm_le_of_hessian {δ c : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ A (hA : F.IsConnection A), (∀ x, ‖S.gradient A x‖ ≤ δ) →
      (∀ u, c * ‖u‖ ≤ ‖S.hessian hA u‖) → ∀ u m, (∀ x, ‖S.hessian hA u x‖ ≤ m) →
        ∀ x, ‖u x‖ ≤ C * m := by
  obtain ⟨C, hC, hbound⟩ := QuaternionBundle.exists_norm_le_hessian_add T
  set K := δ + S.bound
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      C * ((r + r ^ 2 * (2 * K)) * (1 + S.bound)) ≤ 1 / 2 := by
    set D := 2 * C * ((1 + 2 * K) * (1 + S.bound))
    have hD : 0 < D := by positivity
    refine ⟨min 1 D⁻¹, by positivity, min_le_left _ _, ?_⟩
    have h1 : min 1 D⁻¹ * D ≤ 1 := by
      rw [← inv_mul_cancel₀ hD.ne']
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
    have h2 : min 1 D⁻¹ ^ 2 ≤ min 1 D⁻¹ :=
      pow_le_of_le_one (by positivity) (min_le_left _ _) two_ne_zero
    calc _ ≤ C * ((min 1 D⁻¹ + min 1 D⁻¹ * (2 * K)) * (1 + S.bound)) := by gcongr
      _ = min 1 D⁻¹ * D / 2 := by simp only [D]; ring
      _ ≤ 1 / 2 := by linarith
  refine ⟨1 + 2 * C * ((r ^ 2)⁻¹ * (√(2 * r) * (c⁻¹ * √(T.volume.real univ)))), by positivity,
    fun A hA hv hgap u m hm x => ?_⟩
  have h0 : 0 ≤ m := (norm_nonneg _).trans (hm x)
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn ⟨x, trivial⟩
    u.isSmooth.continuous_norm.continuousOn
  replace hy (z : N) : ‖u z‖ ≤ ‖u y‖ := hy (mem_univ z)
  have h1 (z : N) : ‖F.hessian hA.1 u z‖ ≤ m + ‖u y‖ * S.bound := by
    have h2 : (F.hessian hA.1 u z).1 = (S.hessian hA u z).1 -
      WithLp.toLp 2 (0, S.deriv A (fun y => (u y).1.snd) z) := (add_sub_cancel_right _ _).symm
    refine (congrArg norm h2).trans_le ((norm_sub_le _ _).trans (add_le_add (hm z) ?_))
    rw [WithLp.norm_toLp_snd, mul_comm]
    exact S.norm_deriv_le hA (isConnection_snd u)
      (fun w => (WithLp.norm_snd_le _ (u w).1).trans (hy w)) z
  have hK (z : N) : ‖F.starCurvature A z‖ ≤ K := by
    have h2 : F.starCurvature A z = S.gradient A z - S.toFun A z :=
      PiLp.ext fun i => (add_sub_cancel_right _ _).symm
    rw [h2]
    exact (norm_sub_le _ _).trans (add_le_add (hv z) (enorm_le_coe.1 (S.enorm_le z hA)))
  have h2 := hbound F A hA u r K (m + ‖u y‖ * (1 + S.bound)) hr hr1 hK
    (fun z => (hy z).trans (by nlinarith [norm_nonneg (u y), S.bound.coe_nonneg]))
    (fun z => (h1 z).trans (by nlinarith [norm_nonneg (u y)])) y
  have h3 : ‖u‖ ≤ c⁻¹ * (√(T.volume.real univ) * m) := by
    rw [← div_eq_inv_mul, le_div_iff₀' hc]
    exact (hgap u).trans (SmoothSection.norm_le _ h0 hm)
  refine (hy x).trans ?_
  have h4 : C * ((r + r ^ 2 * (2 * K)) * (m + ‖u y‖ * (1 + S.bound))) ≤ 1 / 2 * (m + ‖u y‖) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr2 (by positivity))
    rw [mul_assoc, mul_assoc]
    gcongr
    nlinarith [mul_nonneg h0 S.bound.coe_nonneg]
  have h5 : C * ((r ^ 2)⁻¹ * (√(2 * r) * ‖u‖)) ≤
      C * ((r ^ 2)⁻¹ * (√(2 * r) * (c⁻¹ * (√(T.volume.real univ) * m)))) := by gcongr
  rw [mul_add] at h2
  linarith

end SliceTerm

end FurtherProofs.Orbifold
