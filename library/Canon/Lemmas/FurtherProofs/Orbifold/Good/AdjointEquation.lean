/-
Obstructions of the linearised equation solve the adjoint equation on the slices, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.MovingConnection
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.NearDecay
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear

/-!
# The adjoint equation over orbifolds

Along a path of connections the linearised equation of anti-self-duality over the cylinder is the
evolution equation of the perturbed Hessians.  So its obstructions solve the evolution equation with
the opposite sign.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.consForm_deriv_add_hessian_path`: the linearised
  equation along a path of connections.
* `FurtherProofs.Orbifold.SliceTerm.hessian_path_of_integral_eq_zero`: **the adjoint equation** on
  an open set of times, for a perturbation which changes with the time.
* `FurtherProofs.Orbifold.SliceTerm.hessian_path_of_isObstruction`: the adjoint equation of an
  obstruction.
-/

open scoped Manifold ContDiff Quaternion NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (consForm imaginary imaginaryPair pairsIn pathForm valuesIn)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [SecondCountableTopology N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {b ψ : ℝ × N → FormSpace} {φ : ℝ → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [SecondCountableTopology N] in
/-- Paths of pairs as one-forms over the cylinder. -/
private theorem exists_isConnection_pair
    {w : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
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

/-- Obstructions are one-forms over the cylinder. -/
theorem isConnection_of_isObstruction {A : ℝ × N → FormSpace}
    (h : S.line.IsObstruction A ψ) : F.cylinder.IsConnection ψ :=
  ⟨F.toMetricBundle.cylinder_values ▸ h.isSmooth, h.re_eq_zero⟩

omit [SecondCountableTopology N] in
/-- The Hessian of a multiple of a perturbation. -/
private theorem hessian_smul (c : ℝ) {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)
    (u : SmoothSection F.imaginaryPairs) (x : N) :
    (c • S).hessian hA u x = F.hessian hA.1 u x + c • S.hessianTerm hA u x :=
  congrArg (F.hessian hA.1 u x + ·) (Subtype.ext
    (WithLp.ofLp_injective 2 (Prod.ext (smul_zero c).symm rfl)))

omit [SecondCountableTopology N] in
/-- The Hessians of a perturbation which changes with the time carry smooth paths to such. -/
private theorem isSmooth_smul_hessian (hφ : ContDiff ℝ ∞ φ) (ha : F.IsConnectionPath a)
    {u : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
    (hu : F.imaginaryPairs.cylinder.IsSmooth u) :
    F.imaginaryPairs.cylinder.IsSmooth fun p =>
      (φ p.1 • S).hessian (ha.isConnection p.1) (hu.path p.1) p.2 := by
  have h0 := isSmooth_hessian_path ((0 : ℝ) • S) ha hu
  have h1 : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × N => φ p.1 :=
    hφ.contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := I) (N := OrbifoldSpace.Cover I N))
  refine (congrArg F.imaginaryPairs.cylinder.IsSmooth (funext fun p => ?_)).mp
    (h0.add (((isSmooth_hessian_path S ha hu).sub h0).smul h1))
  have h2 : S.hessian (ha.isConnection p.1) (hu.path p.1) p.2 = F.hessian (ha.isConnection p.1).1
    (hu.path p.1) p.2 + S.hessianTerm (ha.isConnection p.1) (hu.path p.1) p.2 := rfl
  simp only [hessian_smul, h2, zero_smul, add_zero, add_sub_cancel_left]

omit [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] in
/-- Paths which vanish off a closed set of times. -/
private theorem path_eq_zero {w : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
    (hw : F.imaginaryPairs.cylinder.IsSmooth w) {K : Set ℝ} (hK : IsClosed K) {t : ℝ}
    (hwK : ∀ p : ℝ × N, p.1 ∉ K → w p = 0) (ht : t ∉ K) :
    hw.path t = 0 ∧ hw.cylinder_deriv_zero.path t = 0 := by
  refine ⟨DFunLike.ext _ _ fun y => hwK (t, y) ht, DFunLike.ext _ _ fun y => ?_⟩
  refine MetricBundle.deriv_eq_zero_of_notMem_tsupport 0 (notMem_tsupport_iff_eventuallyEq.2 ?_)
  exact eventually_of_mem ((hK.isOpen_compl.preimage continuous_fst).mem_nhds ht) hwK

/-- The linearised equation in the weak sense. -/
private theorem integral_inner_path [T2Space N] (hφ : ContDiff ℝ ∞ φ) (ha : F.IsConnectionPath a)
    (hψ : F.cylinder.IsConnection ψ) {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ b, F.cylinder.IsConnection b → HasCompactSupport b → tsupport b ⊆ Prod.fst ⁻¹' K →
      ∫ p, ⟪ψ p, F.cylinder.deformation (pathForm a) b p +
        φ p.1 • S.line.deriv (pathForm a) b p⟫ ∂T.cylinder.volume = 0)
    {w : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
    (hw : F.imaginaryPairs.cylinder.IsSmooth w) (hwK : ∀ p : ℝ × N, p.1 ∉ K → w p = 0) :
    ∫ t, ⟪hψ.isSmooth_pair.path t, hw.cylinder_deriv_zero.path t +
      (φ t • S).hessian (ha.isConnection t) (hw.path t)⟫ = 0 := by
  obtain ⟨b, hb, rfl⟩ := exists_isConnection_pair hw
  have hbK (p : ℝ × N) (hp : p.1 ∉ K) : b p = 0 :=
    norm_eq_zero.1 ((hb.norm_pair p).symm.trans (by rw [hwK p hp, norm_zero]))
  have hc : HasCompactSupport b := HasCompactSupport.intro (hK.prod isCompact_univ)
    fun p hp => hbK p fun h => hp ⟨h, mem_univ _⟩
  have h1 (p : ℝ × N) : ⟪ψ p, F.cylinder.deformation (pathForm a) b p +
      φ p.1 • S.line.deriv (pathForm a) b p⟫ =
        ⟪hψ.pair p, F.imaginaryPairs.cylinder.deriv 0 hb.pair p +
          (φ p.1 • S).hessian (ha.isConnection p.1) (hw.path p.1) p.2⟫ := by
    have h2 : φ p.1 • S.line.deriv (pathForm a) b p =
        (φ p.1 • S).line.deriv (pathForm a) b p := by
      rw [line_deriv, line_deriv, ← map_smul]
      rfl
    rw [h2, ← consForm_deriv_add_hessian_path ha hb]
    refine (congrArg (⟪·, _⟫) ((consForm 3 ℍ[ℝ]).apply_symm_apply (ψ p)).symm).trans ?_
    exact (consForm 3 ℍ[ℝ]).inner_map_map _ _
  have h2 : Integrable (fun p => ⟪hψ.pair p, F.imaginaryPairs.cylinder.deriv 0 hb.pair p +
      (φ p.1 • S).hessian (ha.isConnection p.1) (hw.path p.1) p.2⟫) T.cylinder.volume := by
    refine (hψ.isSmooth_pair.contMDiff_inner (hw.cylinder_deriv_zero.add
      (isSmooth_smul_hessian hφ ha hw))).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (hK.prod isCompact_univ) fun p hp => ?_)
    obtain ⟨h3, h4⟩ := path_eq_zero hw hK.isClosed hwK fun h : p.1 ∈ K => hp ⟨h, mem_univ _⟩
    have h5 : F.imaginaryPairs.cylinder.deriv 0 hb.pair p = 0 := DFunLike.congr_fun h4 p.2
    rw [h3, map_zero, h5]
    exact (congrArg (⟪hψ.pair p, ·⟫) (add_zero 0)).trans (inner_zero_right _)
  have h3 := h b hb hc (closure_minimal (fun p hp => not_not.1 fun h => hp (hbK p h))
    (hK.isClosed.preimage continuous_fst))
  simp only [h1] at h3
  rw [MetricFrame.volume_cylinder] at h2 h3
  rw [integral_prod _ h2] at h3
  refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) h3
  exact SmoothSection.inner_def _ _

omit [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] in
/-- Continuous functions that vanish off a compact set are integrable. -/
private theorem integrable_of_compact {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ s, s ∉ K → f s = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)

omit [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] in
/-- Integration by parts in time. -/
private theorem integral_inner_path_deriv
    {u w : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
    (hu : F.imaginaryPairs.cylinder.IsSmooth u) (hw : F.imaginaryPairs.cylinder.IsSmooth w)
    {K : Set ℝ} (hK : IsCompact K) (hwK : ∀ p : ℝ × N, p.1 ∉ K → w p = 0) :
    Integrable (fun s => ⟪hu.path s, hw.cylinder_deriv_zero.path s⟫ +
      ⟪hu.cylinder_deriv_zero.path s, hw.path s⟫) ∧
    ∫ s, (⟪hu.path s, hw.cylinder_deriv_zero.path s⟫ +
      ⟪hu.cylinder_deriv_zero.path s, hw.path s⟫) = 0 := by
  have h0 (s : ℝ) (hs : s ∉ K) := path_eq_zero hw hK.isClosed hwK hs
  have i2 : Integrable fun s => ⟪hu.path s, hw.cylinder_deriv_zero.path s⟫ +
      ⟪hu.cylinder_deriv_zero.path s, hw.path s⟫ := by
    refine integrable_of_compact hK ((hu.continuous_path.inner
      hw.cylinder_deriv_zero.continuous_path).add
        (hu.cylinder_deriv_zero.continuous_path.inner hw.continuous_path)) fun s hs => ?_
    rw [(h0 s hs).1, (h0 s hs).2, inner_zero_right, inner_zero_right, add_zero]
  have h3 : ∀ᶠ s in cocompact ℝ, 0 = ⟪hu.path s, hw.path s⟫ := by
    filter_upwards [hK.compl_mem_cocompact] with s hs
    rw [(h0 s hs).1, inner_zero_right]
  exact ⟨i2, (integral_of_hasDerivAt_of_tendsto (fun s => (hu.hasDerivAt_path s).inner ℝ
    (hw.hasDerivAt_path s)) i2 (tendsto_const_nhds.congr' (atBot_le_cocompact h3))
    (tendsto_const_nhds.congr' (atTop_le_cocompact h3))).trans (sub_self 0)⟩

/-- The adjoint equation in the weak sense. -/
private theorem integral_inner_sub [T2Space N] (hφ : ContDiff ℝ ∞ φ) (ha : F.IsConnectionPath a)
    (hψ : F.cylinder.IsConnection ψ) {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ b, F.cylinder.IsConnection b → HasCompactSupport b → tsupport b ⊆ Prod.fst ⁻¹' K →
      ∫ p, ⟪ψ p, F.cylinder.deformation (pathForm a) b p +
        φ p.1 • S.line.deriv (pathForm a) b p⟫ ∂T.cylinder.volume = 0)
    {w : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
    (hw : F.imaginaryPairs.cylinder.IsSmooth w) (hwK : ∀ p : ℝ × N, p.1 ∉ K → w p = 0) :
    ∫ t, ⟪(φ t • S).hessian (ha.isConnection t) (hψ.isSmooth_pair.path t) -
      hψ.isSmooth_pair.cylinder_deriv_zero.path t, hw.path t⟫ = 0 := by
  obtain ⟨i2, h1⟩ := integral_inner_path_deriv hψ.isSmooth_pair hw hK hwK
  have i1 : Integrable fun s => ⟪hψ.isSmooth_pair.path s, hw.cylinder_deriv_zero.path s +
      (φ s • S).hessian (ha.isConnection s) (hw.path s)⟫ := by
    refine integrable_of_compact hK (hψ.isSmooth_pair.continuous_path.inner
      (hw.cylinder_deriv_zero.continuous_path.add
        (isSmooth_smul_hessian hφ ha hw).continuous_path)) fun s hs => ?_
    obtain ⟨h2, h3⟩ := path_eq_zero hw hK.isClosed hwK hs
    rw [h2, h3, map_zero, add_zero, inner_zero_right]
  refine Eq.trans (integral_congr_ae (.of_forall fun s => ?_)) ((integral_sub i1 i2).trans
    (by rw [integral_inner_path hφ ha hψ hK h hw hwK, h1, sub_zero]))
  beta_reduce
  rw [inner_add_right, ← (φ s • S).isSymmetric_hessian, add_sub_add_left_eq_sub, ← inner_sub_left]

/-- **The adjoint equation on an open set of times**, for a perturbation which changes with the
time. -/
theorem hessian_path_of_integral_eq_zero [T2Space N] (ha : F.IsConnectionPath a)
    (hφ : ContDiff ℝ ∞ φ) (hψ : F.cylinder.IsConnection ψ) {O : Set ℝ} (hO : IsOpen O)
    (h : ∀ b, F.cylinder.IsConnection b → HasCompactSupport b → tsupport b ⊆ Prod.fst ⁻¹' O →
      ∫ p, ⟪ψ p, F.cylinder.deformation (pathForm a) b p +
        φ p.1 • S.line.deriv (pathForm a) b p⟫ ∂T.cylinder.volume = 0) {t : ℝ} (ht : t ∈ O) :
    (φ t • S).hessian (ha.isConnection t) (hψ.isSmooth_pair.path t) =
      hψ.isSmooth_pair.cylinder_deriv_zero.path t := by
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds ht)
  let χ : ContDiffBump t := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hK := isCompact_closedBall t r
  have hχ0 {s : ℝ} (hs : s ∉ Metric.closedBall t r) : χ s = 0 :=
    χ.zero_of_le_dist (le_of_not_ge hs)
  have hz := (isSmooth_smul_hessian (S := S) hφ ha hψ.isSmooth_pair).sub
    hψ.isSmooth_pair.cylinder_deriv_zero
  have hχ : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × N => χ p.1 :=
    χ.contDiff.contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := I) (N := OrbifoldSpace.Cover I N))
  have h2 := integral_inner_sub hφ ha hψ hK
    (fun b hb hc hbK => h b hb hc (hbK.trans (preimage_mono hrO))) (hz.smul hχ)
    fun p hp => by rw [hχ0 hp, zero_smul]
  have h5 (s : ℝ) : ⟪(φ s • S).hessian (ha.isConnection s) (hψ.isSmooth_pair.path s) -
      hψ.isSmooth_pair.cylinder_deriv_zero.path s, (hz.smul hχ).path s⟫ =
        χ s * ‖hz.path s‖ ^ 2 := by
    have h4 : (hz.smul hχ).path s = χ s • hz.path s := DFunLike.ext _ _ fun y => rfl
    have h5 : hz.path s = (φ s • S).hessian (ha.isConnection s) (hψ.isSmooth_pair.path s) -
      hψ.isSmooth_pair.cylinder_deriv_zero.path s := DFunLike.ext _ _ fun y => rfl
    rw [h4, ← h5, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [h5] at h2
  have h3 : Continuous fun s => χ s * ‖hz.path s‖ ^ 2 :=
    χ.continuous.mul (hz.continuous_path.norm.pow 2)
  have h4 := congrFun ((h3.ae_eq_iff_eq volume continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun s => mul_nonneg χ.nonneg (sq_nonneg _))
      (integrable_of_compact hK h3 fun s hs => by rw [hχ0 hs, zero_mul])).1 h2)) t
  rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_mul] at h4
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))

/-- **Obstructions solve the adjoint equation** along a path of connections. -/
theorem hessian_path_of_isObstruction [T2Space N] (ha : F.IsConnectionPath a)
    (h : S.line.IsObstruction (pathForm a) ψ) (hψ : F.cylinder.IsConnection ψ) (t : ℝ) :
    S.hessian (ha.isConnection t) (hψ.isSmooth_pair.path t) =
      hψ.isSmooth_pair.cylinder_deriv_zero.path t := by
  rw [← hessian_path_of_integral_eq_zero (φ := fun _ => 1) ha contDiff_const hψ isOpen_univ
    (fun b hb hc _ => by simpa only [one_smul] using h.integral_eq_zero hb hc) (mem_univ t)]
  refine DFunLike.ext _ _ fun y => ?_
  rw [hessian_smul, one_smul]
  rfl

omit [SecondCountableTopology N] in
/-- **The components of the adjoint equation** for one-forms on the slices. -/
theorem hasDerivAt_of_hessian_path {w : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) (hw : F.IsConnectionPath w) {t : ℝ}
    (h : S.hessian (ha.isConnection t) (hw.isConnection_pathForm.isSmooth_pair.path t) =
      hw.isConnection_pathForm.isSmooth_pair.cylinder_deriv_zero.path t) :
    F.covDivergence (a t) (w t) = 0 ∧ ∀ x, HasDerivAt (fun s => w s x) (WithLp.toLp 2 fun i =>
      F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x + S.deriv (a t) (w t) x i) t := by
  have hc := hw.isConnection_pathForm
  have hpair (x : N) : HasDerivAt (fun s => (hc.pair (s, x)).1)
      (S.hessian (ha.isConnection t) (hc.isSmooth_pair.path t) x).1 t :=
    ((pairsIn imaginary (valuesIn 3 imaginary)).subtypeL.hasFDerivAt.comp_hasDerivAt t
      (MetricBundle.hasDerivAt_cylinder (hc.isSmooth_pair.isDiffAt (t, x)))).congr_deriv
        (congrArg Subtype.val (DFunLike.congr_fun h x)).symm
  refine ⟨funext fun x => ?_, fun x => ?_⟩
  · have h2 := (WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
      (hpair x)
    have h4 : F.covDivergence (a t) (w t) x + 0 = 0 :=
      (congrArg (· + 0) (QuaternionBundle.hessian_fst (ha.isConnection t).1
        (hc.isSmooth_pair.path t) x).symm).trans (h2.unique (hasDerivAt_const t (0 : ℍ[ℝ])))
    rwa [add_zero] at h4
  · refine ((WithLp.sndL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
      (hpair x)).congr_deriv (PiLp.ext fun i => ?_)
    refine (congrArg (· + S.deriv (a t) (w t) x i) (QuaternionBundle.hessian_snd
      (ha.isConnection t).1 (hc.isSmooth_pair.path t) x i)).trans ?_
    have h3 : F.covForm (a t) (fun y => (hc.isSmooth_pair.path t y).1.fst) x i = 0 := by
      refine (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i)
        (QuaternionBundle.covForm_eq_zero_of_notMem_tsupport (φ := 0) (a t) (by simp)))
    rw [h3, sub_zero]
    rfl

end SliceTerm

end FurtherProofs.Orbifold
