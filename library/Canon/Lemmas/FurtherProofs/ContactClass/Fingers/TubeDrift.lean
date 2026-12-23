/-
Integral curves in the tubes about a link that drift little along the cores.
-/
import Canon.Lemmas.Knot.PolarChart
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.CoreGeneralPosition
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Drift along the core of a tube

An integral curve that runs in a half plane of a tube to the core moves little along the core, if
the field is nearly radial.

## Main results

* `FurtherProofs.ContactClass.exists_apply_eq_of_drift`: the bound of the drift.
* `FurtherProofs.ContactClass.exists_abs_le_of_apply_eq_zero`: planes that are transverse to the
  cores.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- An integral curve in the coordinates of a tube. -/
theorem exists_hasDerivAt_tube (T : Knot.Tube L) {V : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ V) {i : Fin n} {s : ℝ} {p v : ℝ × ℂ} (hp : γ s = T i p)
    (hv : V (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v) :
    ∃ u : ℝ → ℝ × ℂ, HasDerivAt u v s ∧ u s = p ∧ ∀ᶠ r in 𝓝 s, γ r = T i (u r) := by
  have hT := T.isLocalDiffeomorphAt_self' i p
  have h1 := hT.localInverse_mdifferentiableAt (by simp)
  have h2 : ∀ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) hT.localInverse (T i p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p w) = w := fun w => by
    refine (mfderiv_comp_apply p h1 ((T.contMDiff_self i).mdifferentiableAt (by simp))
      w).symm.trans ?_
    rw [hT.localInverse_eventuallyEq_left.mfderiv_eq, mfderiv_id]
    rfl
  have h3 : ∀ {x : M}, x = T i p → ∃ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ,
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) hT.localInverse x A ∧ A (V x) = v := by
    rintro _ rfl
    exact ⟨_, h1.hasMFDerivAt, (congrArg _ hv).trans (h2 v)⟩
  obtain ⟨A, h4, h5⟩ := h3 hp
  refine ⟨hT.localInverse ∘ γ, ?_, ?_, ?_⟩
  · have h6 : HasFDerivAt (hT.localInverse ∘ γ)
        (A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from V (γ s)))) s :=
      hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp s h4 (hγ s))
    exact h6.hasDerivAt.congr_deriv ((congrArg A (one_smul ℝ _)).trans h5)
  · rw [comp_apply, hp]
    exact hT.localInverse_left_inv hT.localInverse_mem_target
  · filter_upwards [(hγ.continuous.continuousAt (x := s)).eventually
      (hT.localInverse_open_source.mem_nhds (hp ▸ hT.localInverse_mem_source))] with r hr
    exact (hT.localInverse_right_inv hr).symm

/-- **Small drift.**  An integral curve in a half plane of a tube runs to the core and moves little
along it. -/
theorem exists_apply_eq_of_drift [T2Space M] (T : Knot.Tube L)
    {V : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ V) {i : Fin n}
    {δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ)
    (hV : ∀ t r : ℝ, 0 < r → r < 1 → ∃ a b : ℝ, V (T i (t, -(r : ℂ))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(r : ℂ)) (a, (b : ℂ)) ∧ 0 < b ∧
        |a| < δ * (N * r ^ (N - 1)) * b)
    (hπ : ∀ s (p : ℝ × ℂ), γ s = T i p → ∃ r : ℝ, 0 < r ∧ p.2 = -r) {t₀ r₀ : ℝ}
    (h0 : γ 0 = T i (t₀, -(r₀ : ℂ))) (hr : r₀ < 1) {s : ℝ} (hs : 0 ≤ s) :
    ∃ t r : ℝ, |t - t₀| ≤ δ ∧ r ∈ Icc 0 1 ∧ γ s = T i (t, -(r : ℂ)) := by
  have hr₀ : 0 < r₀ := by
    obtain ⟨r, hr, h⟩ := hπ 0 _ h0
    rwa [show r₀ = r by exact_mod_cast neg_injective h]
  let E : Set (ℝ × ℝ) := {q | |q.1 - t₀| ≤ δ * (r₀ ^ N - q.2 ^ N) ∧ q.2 ∈ Icc 0 r₀}
  have hE : IsCompact E := by
    refine (isCompact_Icc (a := (t₀ - δ * r₀ ^ N, (0 : ℝ)))
      (b := (t₀ + δ * r₀ ^ N, r₀))).of_isClosed_subset ?_ fun q hq => ?_
    · exact (isClosed_le (f := fun q : ℝ × ℝ => |q.1 - t₀|) (by fun_prop) (by fun_prop)).inter
        (isClosed_Icc.preimage continuous_snd)
    · have h1 := abs_le.1 hq.1
      have h2 := mul_nonneg hδ (pow_nonneg hq.2.1 N)
      exact ⟨⟨by linarith, hq.2.1⟩, by linarith, hq.2.2⟩
  have hC : IsClosed ((fun q : ℝ × ℝ => T i (q.1, -(q.2 : ℂ))) '' E) :=
    (hE.image ((T.contMDiff_self i).continuous.comp (by fun_prop))).isClosed
  have key := IsClosed.Icc_subset_of_forall_exists_gt
    ((hC.preimage hγ.continuous).inter (isClosed_Icc (a := 0) (b := s)))
    ⟨(t₀, r₀), ⟨by simp, hr₀.le, le_rfl⟩, h0.symm⟩ ?_
  · obtain ⟨q, ⟨h1, h2⟩, h3⟩ := key (right_mem_Icc.2 hs)
    refine ⟨q.1, q.2, h1.trans (mul_le_of_le_one_right hδ ?_), ⟨h2.1, h2.2.trans hr.le⟩, h3.symm⟩
    linarith [pow_nonneg h2.1 N, pow_le_one₀ (n := N) hr₀.le hr.le]
  · rintro x ⟨⟨⟨t₁, r₁⟩, ⟨h1, h2⟩, h3⟩, -⟩ y hy
    have hr₁ : 0 < r₁ := by
      obtain ⟨r, hr, h⟩ := hπ x _ h3.symm
      rwa [show r₁ = r by exact_mod_cast neg_injective h]
    obtain ⟨a, b, hab, hb, hlt⟩ := hV t₁ r₁ hr₁ (h2.2.trans_lt hr)
    obtain ⟨u, hu, hux, huγ⟩ := exists_hasDerivAt_tube T hγ h3.symm hab
    have hfall : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' x → f' < 0 → ∀ᶠ z in 𝓝[>] x, f z < f x :=
      fun hf h => by
        filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hf).mono_left
          (nhdsWithin_mono x fun _ h => ne_of_gt h)).eventually (gt_mem_nhds h),
          self_mem_nhdsWithin] with z hz hxz
        rw [slope_def_field, div_neg_iff] at hz
        have := sub_pos.2 (mem_Ioi.1 hxz)
        rcases hz with hz | hz <;> linarith
    have d1 : HasDerivAt (fun z => (u z).1) a x :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x hu
    have d2 : HasDerivAt (fun z => -(u z).2.re) (-b) x :=
      (-(Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).hasFDerivAt.comp_hasDerivAt x hu
    have d3 := (d2.pow N).const_mul δ
    have hx2 : -(u x).2.re = r₁ := by simp [hux]
    rw [hx2] at d3
    have hab' := abs_lt.1 hlt
    have e1 := hfall (d1.add d3) (by linarith)
    have e2 := hfall (d1.neg.add d3) (by linarith)
    obtain ⟨z, ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, hz⟩ := (((e1.and e2).and (hfall d2 (neg_neg_of_pos hb))).and
      (huγ.filter_mono nhdsWithin_le_nhds)).and (Ioc_mem_nhdsGT hy) |>.exists
    obtain ⟨r, hr', hr''⟩ := hπ z (u z) h7
    have hz2 : -(u z).2.re = r := by simp [hr'']
    simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply, hz2, hx2] at h4 h5 h6
    rw [hux] at h4 h5
    refine ⟨z, ⟨((u z).1, r), ⟨?_, hr'.le, h6.le.trans h2.2⟩, ?_⟩, hz⟩
    · have := abs_le.1 h1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact (congrArg (fun w => T i ((u z).1, w)) hr''.symm).trans h7.symm

/-- In the closed tubes the plane field of a form that is positive along the cores makes angles with
the cores that are bounded below. -/
theorem exists_abs_le_of_apply_eq_zero {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (T : Knot.Tube L) (hpos : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      0 < α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))]) :
    ∃ K : ℝ, ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ a b : ℝ,
      α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (a, (b : ℂ))] = 0 → |a| ≤ K * |b| := by
  -- the form in the coordinates of the tubes
  let β (i : Fin n) (p : ℝ × ℂ) : (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
    Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) α p
  have hβ : ∀ i, Continuous (β i) := fun i => ((Manifold.isSmoothForm_self_iff (E := ℝ × ℂ) _).1
    (hα.pullback (T.contMDiff_self i))).continuous
  have hβα : ∀ i p v, β i p ![v] = α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v] :=
    fun i p v => congrArg (α (T i p)) (funext fun k => by rw [Subsingleton.elim k 0]; rfl)
  have hper : ∀ i p (m : ℤ), β i (p + (m • (2 * Real.pi), 0)) = β i p := fun i p m => by
    have h1 : ∀ q, T i (q + (m • (2 * Real.pi), 0)) = T i q := fun q =>
      T.apply_eq_iff.2 ⟨rfl, by simp, m, by simp⟩
    have h2 := Knot.Tube.mfderiv_add_const_of_periodic h1 (p := p)
      ((T.contMDiff_self i).mdifferentiableAt (by simp))
    let A (x : M) (D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) : (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
      (α x).compContinuousLinearMap D
    exact congrArg₂ A (h1 p) h2
  have hlin : ∀ i p (a b : ℝ), β i p ![(a, (b : ℂ))] = a * β i p ![(1, 0)] + b * β i p ![(0, 1)] :=
    fun i p a b => by
      rw [show (a, (b : ℂ)) = a • ((1 : ℝ), (0 : ℂ)) + b • ((0 : ℝ), (1 : ℂ)) by simp]
      exact ((β i p).vecCons_add _ _ _).trans
        (congrArg₂ (· + ·) ((β i p).vecCons_smul _ _ _) ((β i p).vecCons_smul _ _ _))
  have hpos' : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → 0 < β i p ![(1, 0)] := fun i p hp => by
    rw [hβα]
    exact hpos i p hp
  have hc : ∀ i v, Continuous fun p => β i p ![v] := fun i v =>
    (ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) ℝ ![v]).continuous.comp (hβ i)
  choose K hK using fun i => ((isCompact_Icc (a := 0) (b := 2 * Real.pi)).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn
      ((hc i (0, 1)).continuousOn.div (hc i (1, 0)).continuousOn
        fun p hp => (hpos' i p (by simpa using hp.2)).ne')
  obtain ⟨K', hK'⟩ := Finite.exists_le K
  refine ⟨K', fun i p hp a b hab => ?_⟩
  rw [← hβα, hlin] at hab
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos p.1 0
  have h1 := hK i (p + (m • (2 * Real.pi), 0)) ⟨⟨hm.1, by simpa using hm.2.le⟩, by simpa using hp⟩
  have h2 := hpos' i p hp
  rw [Pi.div_apply, hper, norm_div, Real.norm_of_nonneg h2.le, div_le_iff₀ h2,
    Real.norm_eq_abs] at h1
  refine le_of_mul_le_mul_right ?_ h2
  rw [← abs_of_pos h2, ← abs_mul, eq_neg_of_add_eq_zero_left hab, abs_neg, abs_mul, abs_of_pos h2]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hK' i)) h2.le) (abs_nonneg b),
    mul_nonneg (sub_nonneg.2 h1) (abs_nonneg b)]

end FurtherProofs.ContactClass
