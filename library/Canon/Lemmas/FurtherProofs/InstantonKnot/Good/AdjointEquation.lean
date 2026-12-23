/-
Obstructions of the linearised equation solve the adjoint equation on the slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.FourthPower
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearDecay

/-!
# The adjoint equation

Along a path of connections the linearised equation of anti-self-duality over the cylinder is the
evolution equation of the perturbed Hessians.  So its obstructions solve the evolution equation with
the opposite sign.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.consForm_deriv_add_hessian_path`: the linearised
  equation along a path of connections.
* `FurtherProofs.InstantonKnot.SliceTerm.hessian_path_of_isObstruction`: the adjoint equation.
-/

open scoped Manifold ContDiff Quaternion NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {b ψ : ℝ × N → FormSpace}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] [SecondCountableTopology N] in
/-- Paths of pairs as one-forms over the cylinder. -/
private theorem exists_isConnection_pair {w : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
    (hw : F.imaginaryPairs.cylinder.IsSmooth w) :
    ∃ (b : ℝ × N → FormSpace) (hb : F.cylinder.IsConnection b), hb.pair = w :=
  ⟨_, QuaternionBundle.isConnection_toForm (F.isParallel_imaginaryPair.symm.isSmooth hw),
    funext fun p => imaginaryPair.apply_symm_apply (w p)⟩

namespace SliceTerm

/-- **The linearised equation along a path of connections** is an evolution equation. -/
theorem consForm_deriv_add_hessian_path (ha : F.IsConnectionPath a)
    (hb : F.cylinder.IsConnection b) (p : ℝ × N) :
    consForm 3 ℍ[ℝ] (F.imaginaryPairs.cylinder.deriv 0 hb.pair p +
      S.hessian (ha.isConnection p.1) (hb.isSmooth_pair.path p.1) p.2).1 =
        F.cylinder.deformation (pathForm a) b p + S.line.deriv (pathForm a) b p := by
  have h1 := hb.consForm_deriv_add_hessian (ha.isConnection p.1).1 p
  have h2 : F.cylinder.deformation (pathForm a) b p =
      F.cylinder.deformation (pathForm fun _ => a p.1) b p := by
    rw [QuaternionBundle.deformation_eq, QuaternionBundle.deformation_eq]
    rfl
  rw [h2, ← h1, line_deriv]
  exact (congrArg (fun v => consForm 3 ℍ[ℝ] v) (add_assoc _ _ _).symm).trans
    (map_add (consForm 3 ℍ[ℝ]) _ _)

/-- The perturbed Hessians along a path of connections carry smooth sections to smooth sections. -/
theorem isSmooth_hessian_path (ha : F.IsConnectionPath a)
    {u : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
    (hu : F.imaginaryPairs.cylinder.IsSmooth u) :
    F.imaginaryPairs.cylinder.IsSmooth fun p =>
      S.hessian (ha.isConnection p.1) (hu.path p.1) p.2 := by
  obtain ⟨b, hb, rfl⟩ := exists_isConnection_pair hu
  have hA := ha.isConnection_pathForm
  have h1 : F.cylinder.values.IsSmooth fun p =>
      F.cylinder.deformation (pathForm a) b p + S.line.deriv (pathForm a) b p :=
    (MetricBundle.isSmooth_iff.2 fun p => QuaternionBundle.isSmoothAt_deformation
      (hA.1.isSmoothAt p) (hb.1.isSmoothAt p)).add (S.line.isSmooth_deriv hA hb)
  have h2 : F.cylinder.IsConnection fun p =>
      F.cylinder.deformation (pathForm a) b p + S.line.deriv (pathForm a) b p := by
    refine ⟨F.toMetricBundle.cylinder_values ▸ h1, fun p => ?_⟩
    beta_reduce
    rw [← consForm_deriv_add_hessian_path ha hb]
    set w := F.imaginaryPairs.cylinder.deriv 0 hb.pair p +
      S.hessian (ha.isConnection p.1) (hb.isSmooth_pair.path p.1) p.2
    exact Fin.cases w.2.1 w.2.2
  have h3 := h2.isSmooth_pair.sub hb.isSmooth_pair.cylinder_deriv_zero
  refine (congrArg F.imaginaryPairs.cylinder.IsSmooth (funext fun p => ?_)).mp h3
  refine (eq_sub_iff_add_eq'.2 (Subtype.ext ?_)).symm
  exact ((consForm 3 ℍ[ℝ]).symm_apply_apply _).symm.trans
    (congrArg (consForm 3 ℍ[ℝ]).symm (consForm_deriv_add_hessian_path ha hb p))

omit [T2Space N] in
/-- Obstructions are one-forms over the cylinder. -/
theorem isConnection_of_isObstruction {A : ℝ × N → FormSpace} (h : S.line.IsObstruction A ψ) :
    F.cylinder.IsConnection ψ :=
  ⟨F.toMetricBundle.cylinder_values ▸ h.isSmooth, h.re_eq_zero⟩

omit [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] in
/-- Paths which vanish at late and early times. -/
private theorem path_eq_zero {w : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
    (hw : F.imaginaryPairs.cylinder.IsSmooth w) {R t : ℝ} (hR : ∀ p : ℝ × N, R < |p.1| → w p = 0)
    (ht : R < |t|) : hw.path t = 0 ∧ hw.cylinder_deriv_zero.path t = 0 := by
  refine ⟨DFunLike.ext _ _ fun y => hR (t, y) ht, DFunLike.ext _ _ fun y => ?_⟩
  refine MetricBundle.deriv_eq_zero_of_notMem_tsupport 0 fun h => ?_
  have h1 : IsOpen {p : ℝ × N | R < |p.1|} :=
    isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
  exact notMem_tsupport_iff_eventuallyEq.2 (eventually_of_mem
    (h1.mem_nhds (show (t, y) ∈ {p : ℝ × N | R < |p.1|} from ht)) fun p hp => hR p hp) h

/-- The linearised equation in the weak sense. -/
private theorem integral_inner_path (ha : F.IsConnectionPath a)
    (h : S.line.IsObstruction (pathForm a) ψ) (hψ : F.cylinder.IsConnection ψ)
    {w : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
    (hw : F.imaginaryPairs.cylinder.IsSmooth w) {R : ℝ} (hR : ∀ p : ℝ × N, R < |p.1| → w p = 0) :
    ∫ t, ⟪hψ.isSmooth_pair.path t, hw.cylinder_deriv_zero.path t +
      S.hessian (ha.isConnection t) (hw.path t)⟫ = 0 := by
  obtain ⟨b, hb, rfl⟩ := exists_isConnection_pair hw
  have hc : HasCompactSupport b := HasCompactSupport.intro
    ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) fun p hp => by
      have h1 : R < |p.1| := not_le.1 fun h => hp ⟨abs_le.1 h, mem_univ _⟩
      exact norm_eq_zero.1 ((hb.norm_pair p).symm.trans (by rw [hR p h1, norm_zero]))
  have h1 (p : ℝ × N) : ⟪ψ p, F.cylinder.deformation (pathForm a) b p +
      S.line.deriv (pathForm a) b p⟫ = ⟪hψ.pair p, F.imaginaryPairs.cylinder.deriv 0 hb.pair p +
        S.hessian (ha.isConnection p.1) (hw.path p.1) p.2⟫ := by
    rw [← consForm_deriv_add_hessian_path ha hb]
    refine (congrArg (⟪·, _⟫) ((consForm 3 ℍ[ℝ]).apply_symm_apply (ψ p)).symm).trans ?_
    exact (consForm 3 ℍ[ℝ]).inner_map_map _ _
  have h2 : Integrable (fun p => ⟪hψ.pair p, F.imaginaryPairs.cylinder.deriv 0 hb.pair p +
      S.hessian (ha.isConnection p.1) (hw.path p.1) p.2⟫) T.cylinder.volume := by
    refine (hψ.isSmooth_pair.contMDiff_inner (hw.cylinder_deriv_zero.add
      (isSmooth_hessian_path ha hw))).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.intro ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ)
          fun p hp => ?_)
    obtain ⟨h3, h4⟩ := path_eq_zero hw hR (not_le.1 fun h => hp ⟨abs_le.1 h, mem_univ _⟩)
    have h5 : F.imaginaryPairs.cylinder.deriv 0 hb.pair p = 0 := DFunLike.congr_fun h4 p.2
    rw [h3, map_zero, h5]
    exact (congrArg (⟪hψ.pair p, ·⟫) (add_zero 0)).trans (inner_zero_right _)
  have h3 := h.integral_eq_zero hb hc
  simp only [h1] at h3
  rw [MetricFrame.volume_cylinder] at h2 h3
  rw [integral_prod _ h2] at h3
  refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) h3
  exact SmoothSection.inner_def _ _

omit [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] in
/-- Continuous functions that vanish at late and early times are integrable. -/
private theorem integrable_of_late {R : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ s, R < |s| → f s = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    fun s hs => h0 s (not_le.1 fun h => hs (abs_le.1 h)))

omit [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] in
/-- Integration by parts in time. -/
private theorem integral_inner_path_deriv {u w : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
    (hu : F.imaginaryPairs.cylinder.IsSmooth u) (hw : F.imaginaryPairs.cylinder.IsSmooth w) {R : ℝ}
    (hR : ∀ p : ℝ × N, R < |p.1| → w p = 0) :
    Integrable (fun s => ⟪hu.path s, hw.cylinder_deriv_zero.path s⟫ +
      ⟪hu.cylinder_deriv_zero.path s, hw.path s⟫) ∧
    ∫ s, (⟪hu.path s, hw.cylinder_deriv_zero.path s⟫ +
      ⟪hu.cylinder_deriv_zero.path s, hw.path s⟫) = 0 := by
  have h0 (s : ℝ) (hs : R < |s|) := path_eq_zero hw hR hs
  have i2 : Integrable fun s => ⟪hu.path s, hw.cylinder_deriv_zero.path s⟫ +
      ⟪hu.cylinder_deriv_zero.path s, hw.path s⟫ := by
    refine integrable_of_late (R := R) ((hu.continuous_path.inner
      hw.cylinder_deriv_zero.continuous_path).add
        (hu.cylinder_deriv_zero.continuous_path.inner hw.continuous_path)) fun s hs => ?_
    rw [(h0 s hs).1, (h0 s hs).2, inner_zero_right, inner_zero_right, add_zero]
  have h3 {s : ℝ} (hs : R < |s|) : 0 = ⟪hu.path s, hw.path s⟫ := by
    rw [(h0 s hs).1, inner_zero_right]
  exact ⟨i2, (integral_of_hasDerivAt_of_tendsto (fun s => (hu.hasDerivAt_path s).inner ℝ
    (hw.hasDerivAt_path s)) i2
    (tendsto_const_nhds.congr' ((tendsto_abs_atBot_atTop.eventually_gt_atTop _).mono fun _ => h3))
    (tendsto_const_nhds.congr'
      ((tendsto_abs_atTop_atTop.eventually_gt_atTop _).mono fun _ => h3))).trans (sub_self 0)⟩

/-- The adjoint equation in the weak sense. -/
private theorem integral_inner_sub (ha : F.IsConnectionPath a)
    (h : S.line.IsObstruction (pathForm a) ψ) (hψ : F.cylinder.IsConnection ψ)
    {w : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
    (hw : F.imaginaryPairs.cylinder.IsSmooth w) {R : ℝ} (hR : ∀ p : ℝ × N, R < |p.1| → w p = 0) :
    ∫ t, ⟪S.hessian (ha.isConnection t) (hψ.isSmooth_pair.path t) -
      hψ.isSmooth_pair.cylinder_deriv_zero.path t, hw.path t⟫ = 0 := by
  obtain ⟨i2, h1⟩ := integral_inner_path_deriv hψ.isSmooth_pair hw hR
  have i1 : Integrable fun s => ⟪hψ.isSmooth_pair.path s, hw.cylinder_deriv_zero.path s +
      S.hessian (ha.isConnection s) (hw.path s)⟫ := by
    refine integrable_of_late (R := R) (hψ.isSmooth_pair.continuous_path.inner
      (hw.cylinder_deriv_zero.continuous_path.add
        (isSmooth_hessian_path ha hw).continuous_path)) fun s hs => ?_
    rw [(path_eq_zero hw hR hs).1, (path_eq_zero hw hR hs).2, map_zero, add_zero, inner_zero_right]
  refine Eq.trans (integral_congr_ae (.of_forall fun s => ?_)) ((integral_sub i1 i2).trans
    (by rw [integral_inner_path ha h hψ hw hR, h1, sub_zero]))
  beta_reduce
  rw [inner_add_right, ← S.isSymmetric_hessian, add_sub_add_left_eq_sub, ← inner_sub_left]

/-- **Obstructions solve the adjoint equation** along a path of connections. -/
theorem hessian_path_of_isObstruction (ha : F.IsConnectionPath a)
    (h : S.line.IsObstruction (pathForm a) ψ) (hψ : F.cylinder.IsConnection ψ) (t : ℝ) :
    S.hessian (ha.isConnection t) (hψ.isSmooth_pair.path t) =
      hψ.isSmooth_pair.cylinder_deriv_zero.path t := by
  have hz := (isSmooth_hessian_path (S := S) ha hψ.isSmooth_pair).sub
    hψ.isSmooth_pair.cylinder_deriv_zero
  let χ : ContDiffBump t := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × N => χ p.1 :=
    χ.contDiff.contMDiff.comp contMDiff_fst
  have hR (s : ℝ) (hs : |t| + 2 < |s|) : χ s = 0 := by
    refine χ.zero_of_le_dist ?_
    rw [Real.dist_eq]
    have := abs_sub_abs_le_abs_sub s t
    show 2 ≤ |s - t|
    linarith
  have h2 := integral_inner_sub ha h hψ (hz.smul hχ) (R := |t| + 2)
    fun p hp => by rw [hR p.1 hp, zero_smul]
  have h5 (s : ℝ) : ⟪S.hessian (ha.isConnection s) (hψ.isSmooth_pair.path s) -
      hψ.isSmooth_pair.cylinder_deriv_zero.path s, (hz.smul hχ).path s⟫ =
        χ s * ‖hz.path s‖ ^ 2 := by
    have h4 : (hz.smul hχ).path s = χ s • hz.path s := DFunLike.ext _ _ fun y => rfl
    have h5 : hz.path s = S.hessian (ha.isConnection s) (hψ.isSmooth_pair.path s) -
      hψ.isSmooth_pair.cylinder_deriv_zero.path s := DFunLike.ext _ _ fun y => rfl
    rw [h4, ← h5, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [h5] at h2
  have h3 : Continuous fun s => χ s * ‖hz.path s‖ ^ 2 :=
    χ.continuous.mul (hz.continuous_path.norm.pow 2)
  have h4 := congrFun ((h3.ae_eq_iff_eq volume continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun s => mul_nonneg χ.nonneg (sq_nonneg _))
      (integrable_of_late h3 fun s hs => by rw [hR s hs, zero_mul])).1 h2)) t
  rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_mul] at h4
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))

end SliceTerm

end FurtherProofs.InstantonKnot
