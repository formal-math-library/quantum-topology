/-
Obstructions of the linearised equation are bounded in `L⁴`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.QuarterTurns

/-!
# Obstructions in `L⁴`

An obstruction of the linearised equation at a solution over a cylinder solves an elliptic equation.
In the formula of Weitzenböck for it only the self-dual part of the curvature of the solution
appears, and this part is the gradient of the perturbation.  So the norm of the obstruction in `L⁴`
on a piece of the cylinder is bounded by the norm in `L²` on a larger piece, with one constant for
all solutions.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.integral_adjoint_sq_le`: the image of an obstruction
  under the adjoint operator.
* `FurtherProofs.InstantonKnot.SliceTerm.exists_eLpNorm_four_le`: the bound in `L⁴`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Bounds of norms in `L²` as bounds of integrals. -/
theorem eLpNorm_le_iff {X V W : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {μ ν : Measure X}
    {u : X → V} {v : X → W} (hu : MemLp u 2 μ) (hv : MemLp v 2 ν) (c : ℝ≥0) :
    eLpNorm u 2 μ ≤ c * eLpNorm v 2 ν ↔
      ∫ x, ‖u x‖ ^ 2 ∂μ ≤ (c : ℝ) ^ 2 * ∫ x, ‖v x‖ ^ 2 ∂ν := by
  rw [← PropertyP.norm_sq_eq_integral hu.coeFn_toLp, ← PropertyP.norm_sq_eq_integral hv.coeFn_toLp,
    ← mul_pow, sq_le_sq₀ (norm_nonneg _) (by positivity), Lp.norm_toLp, Lp.norm_toLp,
    ← ENNReal.toReal_le_toReal hu.eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hv.eLpNorm_ne_top), ENNReal.toReal_mul]
  rfl

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [CompactSpace N]

/-- The curvature of the cylinder on self-dual forms is bounded. -/
theorem MetricFrame.exists_norm_curvatureMap_values_le (T : MetricFrame I N 3) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : ∃ R, ∀ p i j,
      ‖(MetricBundle.trivial T.cylinder V).values.curvatureMap i j p‖ ≤ R := by
  obtain ⟨R, hR⟩ := (MetricBundle.trivial T.cylinder V).values.exists_norm_curvatureMap_le
    (isCompact_singleton.prod isCompact_univ : IsCompact (({0} : Set ℝ) ×ˢ (univ : Set N)))
  refine ⟨R, fun p i j => ?_⟩
  have h := (T.isIdentification_translate (-p.1)).trivial (V := V)
  rw [h.values.curvatureMap_eq (mem_univ p)]
  exact hR _ ⟨mem_singleton_iff.2 (add_neg_cancel p.1), mem_univ _⟩ i j

end Cylinder

section Adjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

section Turn

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F G : MetricBundle T V} {a : M → PiLp 2 fun _ : Fin 4 => V}

/-- Bundles with the same rotations to the gauges have the same smooth one-forms. -/
theorem MetricBundle.isSmooth_forms_of_turn_eq (h : F.turn = G.turn) (ha : F.forms.IsSmooth a) :
    G.forms.IsSmooth a := by
  cases F
  cases G
  cases h
  exact ha

/-- Bundles with the same rotations to the gauges have the same smooth pairs of a section and a
self-dual two-form. -/
theorem MetricBundle.isSmooth_values_of_turn_eq (h : F.turn = G.turn) (ha : F.values.IsSmooth a) :
    G.values.IsSmooth a := by
  cases F
  cases G
  cases h
  exact ha

end Turn

section Recentre

variable {F : QuaternionBundle T} {A a : M → FormSpace} [CompleteSpace E]

/-- The smooth one-forms do not depend on the reference connection. -/
theorem QuaternionBundle.isSmooth_forms_recentre (hA : F.forms.IsSmooth A)
    (ha : F.forms.IsSmooth a) : (F.recentre hA).forms.IsSmooth a :=
  MetricBundle.isSmooth_forms_of_turn_eq (F := F.toMetricBundle)
    (G := (F.recentre hA).toMetricBundle) rfl ha

/-- The smooth pairs of a section and a self-dual two-form do not depend on the reference
connection. -/
theorem QuaternionBundle.isSmooth_values_recentre (hA : F.forms.IsSmooth A)
    (ha : F.values.IsSmooth a) : (F.recentre hA).values.IsSmooth a :=
  MetricBundle.isSmooth_values_of_turn_eq (F := F.toMetricBundle)
    (G := (F.recentre hA).toMetricBundle) rfl ha

end Recentre

/-- The adjoint of the deformation operator carries imaginary sections to imaginary one-forms. -/
theorem QuaternionBundle.isConnection_adjoint (G : QuaternionBundle T) {ψ : M → FormSpace}
    (hψ : G.values.IsSmooth ψ) (h0 : ∀ x i, (ψ x i).re = 0) : G.IsConnection fun x =>
      ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i)) (G.values.deriv i ψ x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  constructor
  · refine (congrArg G.forms.IsSmooth (funext fun x => ?_)).mp
      ((isParallelSymbol_iff.1 G.isParallelSymbol_valueSymbol.adjoint).isSmooth
        (MetricBundle.isSmooth_gradient hψ))
    rw [ContinuousLinearMap.coe_coe, symbolMap_apply]
    rfl
  · intro x j
    have h1 (i m : Fin 4) : (G.values.deriv i ψ x m).re = 0 := by
      have h2 := G.isParallel_re.values.deriv (hψ.isDiffAt x) i
      have h3 : (fun y => mapForm 4 ((innerₗ ℍ[ℝ]) 1) (ψ y)) = fun _ => 0 := funext fun y =>
        PiLp.ext fun l => by simp [Quaternion.inner_def, h0]
      rw [h3] at h2
      have h4 := congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => a m) h2
      have h5 := MetricBundle.deriv_eq_zero_of_notMem_tsupport
        (F := (MetricBundle.trivial T ℝ).values) (f := fun _ => 0) i (x := x) (by simp [tsupport])
      simpa [h5, Quaternion.inner_def] using h4.symm
    have h2 (i : Fin 4) (v : FormSpace) (hv : ∀ m, (v m).re = 0) :
        ((-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i)) v j).re = 0 := by
      have h3 (k : Fin 4) : (valueSymbol ℍ[ℝ] k v j).re = 0 := by
        simp [valueSymbol_apply, hv, Fin.sum_univ_four]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [ContinuousLinearMap.adjoint_id, hv]
      · simp [adjoint_valueSymbol_succ, h3]
    simp only [Fin.sum_univ_four, PiLp.add_apply, Quaternion.re_add, h2 _ _ (h1 _), add_zero]

end Adjoint

namespace SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {A a ψ : ℝ × N → FormSpace}

omit [T2Space N] in
/-- The derivative of a slice term is bounded in `L²`. -/
theorem eLpNorm_line_deriv_le (hA : F.cylinder.IsConnection A) (ha : F.cylinder.IsConnection a) :
    eLpNorm (S.line.deriv A a) 2 T.cylinder.volume ≤
      S.majorant.bound * eLpNorm a 2 T.cylinder.volume := by
  refine (eLpNorm_mono_enorm (g := S.cylinderMajorant.toFun fun p => ‖a p‖ₑ) fun p => ?_).trans
    ((S.cylinderMajorant.eLpNorm_le ha.1.stronglyMeasurable.enorm one_le_two).trans_eq
      (congrArg _ (eLpNorm_congr_enorm_ae (ae_of_all _ fun p => enorm_enorm _))))
  rw [line_deriv, enorm_eq_self, ← ofReal_norm (headForm _ _ _), norm_headForm, ofReal_norm]
  refine (S.enorm_deriv_le p.2 (hA.isConnectionPath_timeSlice.isConnection _)
    (ha.isConnectionPath_timeSlice.isConnection _)).trans (S.majorant.mono (fun y => ?_) _)
  exact enorm_le_iff_norm_le.2 (norm_tailForm_le (a (p.1, y)))

omit [T2Space N] in
/-- The derivative of a slice term only depends on the slice. -/
theorem line_deriv_eq_zero (hA : F.cylinder.IsConnection A) (ha : F.cylinder.IsConnection a)
    {p : ℝ × N} (hp : ∀ y, a (p.1, y) = 0) : S.line.deriv A a p = 0 := by
  have h1 : timeSlice a p.1 = (0 : ℝ) • timeSlice a p.1 := funext fun y => PiLp.ext fun i => by
    simp [timeSlice, hp y]
  rw [line_deriv, h1, S.deriv_smul 0 (hA.isConnectionPath_timeSlice.isConnection _)
    (ha.isConnectionPath_timeSlice.isConnection _), zero_smul, Pi.zero_apply, map_zero]

/-- **The image of an obstruction under the adjoint operator** is bounded by the obstruction. -/
theorem integral_adjoint_sq_le (hψ : S.line.IsObstruction A ψ) (hA : F.cylinder.IsConnection A)
    {χ : ℝ → ℝ} {r R : ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ t, t ∉ Icc r R → χ t = 0)
    (h1 : ∀ t, |χ t| ≤ 1) {K : ℝ} (hK : S.majorant.bound ≤ K) (hK0 : 0 < K) :
    ∫ p, ‖χ p.1 • ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
      ((F.cylinder.recentre hA.1).values.deriv i ψ p)‖ ^ 2 ∂T.cylinder.volume ≤
        K ^ 2 * ∫ p in Icc r R ×ˢ univ, ‖ψ p‖ ^ 2 ∂T.cylinder.volume := by
  set G := F.cylinder.recentre hA.1
  set D : ℝ × N → FormSpace := fun p => ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
    (G.values.deriv i ψ p)
  have hψG : G.values.IsSmooth ψ := QuaternionBundle.isSmooth_values_recentre hA.1 hψ.isSmooth
  have hD : F.cylinder.IsConnection D := G.isConnection_adjoint hψG hψ.re_eq_zero
  have hχ' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × N => χ p.1 :=
    hχ.contMDiff.comp contMDiff_fst
  set a : ℝ × N → FormSpace := fun p => χ p.1 ^ 2 • D p
  have ha : F.cylinder.IsConnection a := hD.smul (hχ'.pow 2)
  have ha0 {p : ℝ × N} (hp : p.1 ∉ Icc r R) : a p = 0 := by simp [a, hs _ hp]
  have hac : HasCompactSupport a := HasCompactSupport.intro
    ((isCompact_Icc (a := r) (b := R)).prod isCompact_univ) fun p hp => ha0 fun h =>
      hp ⟨h, mem_univ _⟩
  set μ := T.cylinder.volume
  set d := S.line.deriv A a
  have hd : F.cylinder.values.IsSmooth d := S.line.isSmooth_deriv hA ha
  have hd0 {p : ℝ × N} (hp : p.1 ∉ Icc r R) : d p = 0 := line_deriv_eq_zero hA ha fun y => ha0 hp
  have hslab {f : ℝ × N → ℝ} (hf : Continuous f) (h0 : ∀ p : ℝ × N, p.1 ∉ Icc r R → f p = 0) :
      Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.intro
        ((isCompact_Icc (a := r) (b := R)).prod isCompact_univ) fun p hp => h0 p fun h =>
          hp ⟨h, mem_univ _⟩)
  have h0 := hψ.integral_eq_zero ha hac
  have i2 := hslab (hψ.isSmooth.contMDiff_inner hd).continuous fun p hp => by
    rw [hd0 hp, inner_zero_right]
  -- the equation
  have h2 : ∫ p, ‖χ p.1 • D p‖ ^ 2 ∂μ = -∫ p, ⟪ψ p, d p⟫ ∂μ := by
    have h2 := G.isParallelSymbol_valueSymbol.integral_inner
      (QuaternionBundle.isSmooth_forms_recentre hA.1 ha.1) hψG (.inl hac)
    have h3 (p : ℝ × N) : ⟪a p, ∑ i, ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i)
        (G.values.deriv i ψ p)⟫ = -‖χ p.1 • D p‖ ^ 2 := by
      have h4 : ∑ i, ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i) (G.values.deriv i ψ p) =
        -D p := by simp [D]
      rw [h4, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
    simp only [h3, integral_neg, neg_neg] at h2
    have hdef : F.cylinder.values.IsSmooth (F.cylinder.deformation A a) :=
      MetricBundle.isSmooth_iff.2 fun p =>
        QuaternionBundle.isSmoothAt_deformation (hA.1.isSmoothAt p) (ha.1.isSmoothAt p)
    have i1 := (hψ.isSmooth.contMDiff_inner hdef).continuous.integrable_of_hasCompactSupport
      (μ := μ) (hac.mono' fun p hp => by_contra fun h => hp (by
        simp [← QuaternionBundle.sum_valueSymbol_recentre hA.1,
          MetricBundle.deriv_eq_zero_of_notMem_tsupport _ h]))
    have h4 := (integral_add i1 i2).symm.trans ((integral_congr_ae (ae_of_all _ fun p =>
      (inner_add_right _ _ _).symm)).trans h0)
    rw [← h2, eq_neg_iff_add_eq_zero, ← h4]
    refine congrArg (· + _) (integral_congr_ae (ae_of_all _ fun p => ?_))
    simp only
    rw [real_inner_comm, QuaternionBundle.sum_valueSymbol_recentre hA.1]
  -- the bound
  have hcs {v : ℝ × N → FormSpace} (h0 : ∀ p : ℝ × N, p.1 ∉ Icc r R → v p = 0) :
      HasCompactSupport v := HasCompactSupport.intro
        ((isCompact_Icc (a := r) (b := R)).prod isCompact_univ) fun p hp => h0 p fun h =>
          hp ⟨h, mem_univ _⟩
  have hda : MemLp d 2 μ := hd.memLp 2 (hcs fun _ => hd0)
  have haa : MemLp a 2 μ := ha.1.memLp 2 hac
  have h3 := (eLpNorm_le_iff hda haa _).1 (eLpNorm_line_deriv_le (S := S) hA ha)
  have h4 : ∫ p, ‖a p‖ ^ 2 ∂μ ≤ ∫ p, ‖χ p.1 • D p‖ ^ 2 ∂μ := by
    refine integral_mono (haa.integrable_norm_pow two_ne_zero) (hslab
      (hD.smul hχ').1.contMDiff_norm_sq.continuous fun p hp => by simp [hs _ hp]) fun p => ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, norm_smul, norm_pow, pow_two, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (h1 p.1)
  have hm : MeasurableSet (Icc r R ×ˢ (univ : Set N)) := measurableSet_Icc.prod .univ
  have i3 := (hψ.memLp.integrable_norm_pow two_ne_zero).indicator hm
  have i4 := hda.integrable_norm_pow two_ne_zero
  have h5 : -∫ p, ⟪ψ p, d p⟫ ∂μ ≤ K ^ 2 / 2 * ∫ p in Icc r R ×ˢ univ, ‖ψ p‖ ^ 2 ∂μ +
      (2 * K ^ 2)⁻¹ * ∫ p, ‖d p‖ ^ 2 ∂μ := by
    rw [← integral_neg, ← integral_indicator hm, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i3.const_mul _) (i4.const_mul _)]
    refine integral_mono i2.neg ((i3.const_mul _).add (i4.const_mul _)) fun p => ?_
    by_cases hp : p.1 ∈ Icc r R
    · simp only [indicator_of_mem (show p ∈ Icc r R ×ˢ (univ : Set N) from ⟨hp, mem_univ _⟩)]
      have h6 := (neg_le_abs _).trans (abs_real_inner_le_norm (ψ p) (d p))
      have h7 : K ^ 2 / 2 * ‖ψ p‖ ^ 2 + (2 * K ^ 2)⁻¹ * ‖d p‖ ^ 2 - ‖ψ p‖ * ‖d p‖ =
          (K * ‖ψ p‖ - K⁻¹ * ‖d p‖) ^ 2 / 2 := by
        field_simp
        ring
      have h8 : 0 ≤ (K * ‖ψ p‖ - K⁻¹ * ‖d p‖) ^ 2 / 2 := by positivity
      linarith
    · simp only [hd0 hp, inner_zero_right, neg_zero, norm_zero]
      have := indicator_nonneg (s := Icc r R ×ˢ (univ : Set N)) (fun p _ => sq_nonneg ‖ψ p‖) p
      positivity
  have h6 : ∫ p, ‖d p‖ ^ 2 ∂μ ≤ K ^ 2 * -∫ p, ⟪ψ p, d p⟫ ∂μ := by
    rw [← h2]
    exact h3.trans (mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) hK 2) h4
      (integral_nonneg fun p => sq_nonneg _) (sq_nonneg K))
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (2 * K ^ 2)⁻¹)
  have h8 : (2 * K ^ 2)⁻¹ * (K ^ 2 * -∫ p, ⟪ψ p, d p⟫ ∂μ) = (-∫ p, ⟪ψ p, d p⟫ ∂μ) / 2 := by
    field_simp
  rw [h2]
  linarith

omit [T2Space N] [CompactSpace N] [SecondCountableTopology N] in
/-- The self-dual part of the curvature of a solution is bounded. -/
theorem IsSolutionOn.norm_selfDual_curvatureMap_le (h : S.IsSolutionOn univ A) (p : ℝ × N)
    (m : Fin 3) : ‖PropertyP.selfDual
      ((F.cylinder.recentre h.isConnection.1).curvatureMap · · p) m‖ ≤ 2 * S.bound := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  have h1 : ‖F.cylinder.selfDualCurvature A m p‖ ≤ S.bound := by
    rw [eq_neg_of_add_eq_zero_left (h.selfDualCurvature_add p.1 (mem_univ _) p.2 m), norm_neg]
    exact (PiLp.norm_apply_le _ m).trans (enorm_le_coe.1 (S.enorm_le p.2
      (h.isConnection.isConnectionPath_timeSlice.isConnection p.1)))
  have h2 : PropertyP.selfDual ((F.cylinder.recentre h.isConnection.1).curvatureMap · · p) m q =
      F.cylinder.selfDualCurvature A m p * q - q * F.cylinder.selfDualCurvature A m p := by
    simp only [PropertyP.selfDual, QuaternionBundle.selfDualCurvature, add_apply,
      QuaternionBundle.curvatureMap_recentre, Ring.lie_def]
    noncomm_ring
  rw [h2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_comm ‖q‖, ← two_mul, mul_assoc]
  gcongr

variable (F) in
/-- **Obstructions are bounded in `L⁴`** by their norms in `L²` nearby, with one constant for all
solutions. -/
theorem exists_eLpNorm_four_le (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ (S : SliceTerm F)
    (A ψ : ℝ × N → FormSpace), S.bound ≤ K → S.majorant.bound ≤ K → S.IsSolutionOn univ A →
      S.line.IsObstruction A ψ → ∀ t : ℝ,
        eLpNorm ψ 4 (T.cylinder.volume.restrict (Icc t (t + 1) ×ˢ univ)) ≤
          C * eLpNorm ψ 2 (T.cylinder.volume.restrict (Icc (t - 1) (t + 2) ×ˢ univ)) := by
  obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_cylinder
  obtain ⟨R, hR⟩ := T.exists_norm_curvatureMap_values_le ℍ[ℝ]
  set f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 3 / 2, by norm_num, by norm_num⟩
  obtain ⟨D, hD⟩ := ((f.contDiff (n := (⊤ : ℕ∞))).continuous_deriv
    (by simp)).bounded_above_of_compact_support f.hasCompactSupport.deriv
  set b : ℝ≥0 := NNReal.sqrt (2 * ((K + 1) ^ 2 + D.toNNReal ^ 2) + (6 * K + 8 * R.toNNReal))
  refine ⟨(C + 1) * (1 + 4 * b), fun S A ψ hK hK' hA hψ t => ?_⟩
  set μ := T.cylinder.volume
  set G := F.cylinder.recentre hA.isConnection.1
  set s := Icc (t - 1) (t + 2) ×ˢ (univ : Set N)
  have hχ : ContDiff ℝ ∞ fun s : ℝ => f (s - t) := f.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχ' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × N => f (p.1 - t) :=
    hχ.contMDiff.comp contMDiff_fst
  have h0 (s : ℝ) (hs : s ∉ Icc (t - 1) (t + 2)) : f (s - t) = 0 := by
    refine f.zero_of_le_dist ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rw [Real.dist_eq, le_abs]
    change 3 / 2 ≤ _ ∨ 3 / 2 ≤ _
    rcases hs with hs | hs
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  have h1 (s : ℝ) : |f (s - t)| ≤ 1 := by
    rw [abs_of_nonneg f.nonneg]
    exact f.le_one
  set u : ℝ × N → FormSpace := fun p => f (p.1 - t) • ψ p
  have hψG : G.values.IsSmooth ψ :=
    QuaternionBundle.isSmooth_values_recentre hA.isConnection.1 hψ.isSmooth
  have hu : G.values.IsSmooth u := hψG.smul hχ'
  have hcu : HasCompactSupport u := HasCompactSupport.intro
    ((isCompact_Icc (a := t - 1) (b := t + 2)).prod isCompact_univ) fun p hp => by
      simp [u, h0 p.1 fun h => hp ⟨h, mem_univ _⟩]
  have hm : MeasurableSet s := measurableSet_Icc.prod .univ
  have i1 := (hψ.memLp.integrable_norm_pow two_ne_zero).indicator hm
  have g1 : ∫ p, ‖u p‖ ^ 2 ∂μ ≤ ∫ p in s, ‖ψ p‖ ^ 2 ∂μ := by
    rw [← integral_indicator hm]
    refine integral_mono ((hu.memLp 2 hcu).integrable_norm_pow two_ne_zero) i1 fun p => ?_
    by_cases hp : p ∈ s
    · rw [indicator_of_mem hp]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (h1 p.1)
    · simp [u, hp, h0 p.1 fun h => hp ⟨h, mem_univ _⟩]
  have g2 := integral_adjoint_sq_le hψ hA.isConnection hχ h0 h1
    (K := K + 1) ((NNReal.coe_le_coe.2 hK').trans (lt_add_one _).le) (by positivity)
  have g3 : ∫ p, ‖∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
      (G.values.deriv i u p)‖ ^ 2 ∂μ ≤
        2 * ((K + 1) ^ 2 + D ^ 2) * ∫ p in s, ‖ψ p‖ ^ 2 ∂μ := by
    have hDψ := (G.isConnection_adjoint hψG hψ.re_eq_zero).1.smul hχ'
    have i2 := (hDψ.memLp 2 (HasCompactSupport.intro
      ((isCompact_Icc (a := t - 1) (b := t + 2)).prod isCompact_univ) fun p hp => by
        simp [h0 p.1 fun h => hp ⟨h, mem_univ _⟩])).integrable_norm_pow two_ne_zero
    have h2 : ∫ p, ‖∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
        (G.values.deriv i u p)‖ ^ 2 ∂μ ≤ ∫ p, (2 * ‖f (p.1 - t) •
          ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i)) (G.values.deriv i ψ p)‖ ^ 2 +
            2 * D ^ 2 * s.indicator (fun p => ‖ψ p‖ ^ 2) p) ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _)
        ((i2.const_mul 2).add (i1.const_mul _)) (ae_of_all _ fun p => ?_)
      have hd := hχ'.mdifferentiableAt (x := p) (by simp)
      have h3 (i : Fin 4) := MetricBundle.deriv_smul (i := i) hd (hψG.isDiffAt p)
      have h4 : frameDeriv T.cylinder.frame 0 (fun p => f (p.1 - t)) p = deriv f (p.1 - t) :=
        (frameDeriv_cylinderFrame_zero hd).trans (deriv_comp_sub_const (f := f) t p.1)
      have h5 (i : Fin 3) : frameDeriv T.cylinder.frame i.succ (fun p => f (p.1 - t)) p = 0 :=
        (frameDeriv_cylinderFrame_succ hd i).trans
          (frameDeriv_fun_const T.frame i (f (p.1 - t)) p.2)
      have h6 : ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i)) (G.values.deriv i u p) =
          f (p.1 - t) • ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
            (G.values.deriv i ψ p) - deriv f (p.1 - t) • ψ p := by
        simp only [u, h3, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
        rw [Fin.sum_univ_succ, h4]
        simp only [h5, zero_smul, neg_zero, Finset.sum_const_zero, add_zero, valueSymbol_zero,
          ContinuousLinearMap.adjoint_id, neg_apply, ContinuousLinearMap.id_apply, smul_neg]
        abel
      simp only [h6]
      by_cases hp : p ∈ s
      · rw [indicator_of_mem hp]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (add_sq_le.trans ?_)
        rw [mul_add, mul_assoc, ← mul_pow, norm_smul (deriv f _)]
        gcongr
        exact hD _
      · have h7 : f (p.1 - t) = 0 := h0 p.1 fun h => hp ⟨h, mem_univ _⟩
        have h8 : deriv f (p.1 - t) = 0 :=
          IsLocalMin.deriv_eq_zero (.of_forall fun s => h7.trans_le f.nonneg)
        simp [h7, h8, hp]
    rw [integral_add (i2.const_mul 2) (i1.const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator hm] at h2
    linarith
  have g4 := G.isParallelSymbol_valueSymbol.adjoint.integral_norm_gradient_sq_le
    isDiracSymbol_valueSymbol.adjoint hu hcu (c := fun _ => 6 * K + 8 * R) continuous_const
    fun p => (G.sum_inner_values_le (hR p) (u p)).trans ?_
  · have hv : G.values.forms.IsSmooth (G.values.gradient u) := MetricBundle.isSmooth_gradient hu
    have hvc : HasCompactSupport (G.values.gradient u) := hcu.mono' fun p hp => by_contra fun h =>
      hp (MetricBundle.gradient_eq_zero_of_notMem_tsupport h)
    have hψs : MemLp ψ 2 (μ.restrict s) := hψ.memLp.restrict s
    have h2 : eLpNorm u 2 μ ≤ eLpNorm ψ 2 (μ.restrict s) := by
      simpa using (eLpNorm_le_iff (hu.memLp 2 hcu) hψs 1).2 (by simpa using g1)
    have h3 : eLpNorm (G.values.gradient u) 2 μ ≤ b * eLpNorm ψ 2 (μ.restrict s) := by
      refine (eLpNorm_le_iff (hv.memLp 2 hvc) hψs b).2 (g4.trans ?_)
      have hb : (b : ℝ) ^ 2 = 2 * ((K + 1) ^ 2 + D ^ 2) + (6 * K + 8 * R.toNNReal) := by
        rw [← NNReal.coe_pow, NNReal.sq_sqrt]
        push_cast
        rw [Real.coe_toNNReal D ((norm_nonneg _).trans (hD 0))]
      rw [hb, add_mul, integral_const_mul]
      refine add_le_add g3 ?_
      have hR' := Real.le_coe_toNNReal R
      have hu0 : 0 ≤ ∫ p, ‖u p‖ ^ 2 ∂μ := integral_nonneg fun p => sq_nonneg _
      exact (mul_le_mul_of_nonneg_right (by linarith) hu0).trans
        (mul_le_mul_of_nonneg_left g1 (by positivity))
    have h4 := hu.eLpNorm_four_le hC hcu (subset_univ _)
    have h5 (i : Fin 4) : eLpNorm (G.values.deriv i u) 2 μ ≤ b * eLpNorm ψ 2 (μ.restrict s) :=
      (eLpNorm_mono fun p => PiLp.norm_apply_le (G.values.gradient u p) i).trans h3
    have h6 : eLpNorm ψ 4 (μ.restrict (Icc t (t + 1) ×ˢ univ)) ≤ eLpNorm u 4 μ := by
      refine (eLpNorm_congr_ae ((ae_restrict_mem (measurableSet_Icc.prod .univ)).mono
        fun p hp => ?_)).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
      have h7 : f (p.1 - t) = 1 := by
        refine f.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        change -(1 / 2) ≤ _ ∧ _ ≤ 1 / 2
        exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      simp [u, h7]
    refine h6.trans (h4.trans ?_)
    push_cast
    rw [mul_assoc]
    gcongr
    rw [add_mul, one_mul]
    refine add_le_add h2 ((Finset.sum_le_sum fun i _ => h5 i).trans_eq ?_)
    simp [mul_assoc]
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h2 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) =>
      (hA.norm_selfDual_curvatureMap_le p m).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hK) two_pos.le)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    linarith

end SliceTerm

end FurtherProofs.InstantonKnot
