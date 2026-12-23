/-
The boundary term of Stokes' theorem in a periodic collar.
-/
import Canon.Lemmas.Gauge.KirkKlassen.Collar
import Canon.Lemmas.Gauge.KirkKlassen.CollarSign
import Canon.Lemmas.Gauge.KirkKlassen.CollarVolume
import Canon.Lemmas.Gauge.KirkKlassen.Variation
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The boundary term in a periodic collar

* `Gauge.integral_extDeriv_eq_of_collar`: a smooth two-form whose pull-back to a negatively
  oriented periodic collar of the whole boundary is `k dx ∧ dy` has exterior derivative of
  integral `k`.
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge

/-- The pull-back of a two-form `k dx ∧ dy`, scaled by a function of the height. -/
theorem extDeriv_height_smul_apply {φ : ℝ → ℝ} {γ : EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℂ} {z : EuclideanSpace ℝ (Fin 3)} {k : ℂ}
    (hφ : DifferentiableAt ℝ φ (z 0)) (hd : DifferentiableAt ℝ γ z)
    (h : ∀ᶠ y in 𝓝 z, ∀ u v : EuclideanSpace ℝ (Fin 3),
      γ y ![u, v] = (φ (y 0) * (u 1 * v 2 - u 2 * v 1)) • k) :
    _root_.extDeriv γ z ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
      EuclideanSpace.single 2 1] = deriv φ (z 0) • k := by
  have hf : ∀ u v : EuclideanSpace ℝ (Fin 3), fderiv ℝ (fun y => γ y ![u, v]) z =
      ((u 1 * v 2 - u 2 * v 1) * deriv φ (z 0)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight k := by
    intro u v
    refine HasFDerivAt.fderiv ?_
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => φ (y 0))
        (deriv φ (z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z :=
      hφ.hasDerivAt.comp_hasFDerivAt z (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    have h2 := (h1.mul_const (u 1 * v 2 - u 2 * v 1)).smul_const k
    refine HasFDerivAt.congr_of_eventuallyEq (h2.congr_fderiv ?_) (h.mono fun y hy => hy u v)
    ext w
    simp [smul_smul]
    ring
  have hr := extDerivWithin_univ γ
  have h3 := extDerivWithin_two_apply (hd.differentiableWithinAt (s := univ))
    uniqueDiffWithinAt_univ
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  rw [hr] at h3
  rw [h3]
  simp only [fderivWithin_univ, hf]
  simp

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M}

/-- The integral over the unit box of the derivative of a function of the height. -/
theorem setIntegral_box_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ z in {z : EuclideanSpace ℝ (Fin 3) | z 0 ∈ Ioo (0 : ℝ) (1 / 2) ∧ z 1 ∈ Ico (0 : ℝ) 1 ∧
      z 2 ∈ Ico (0 : ℝ) 1}, deriv φ (z 0) = φ (1 / 2) - φ 0 := by
  set f : Fin 3 → ℝ → ℝ := ![(Ioo (0 : ℝ) (1 / 2)).indicator (deriv φ),
    (Ico (0 : ℝ) 1).indicator 1, (Ico (0 : ℝ) 1).indicator 1]
  set S : Set (EuclideanSpace ℝ (Fin 3)) := {z | z 0 ∈ Ioo (0 : ℝ) (1 / 2) ∧
    z 1 ∈ Ico (0 : ℝ) 1 ∧ z 2 ∈ Ico (0 : ℝ) 1}
  have hm : ∀ i : Fin 3, Measurable fun z : EuclideanSpace ℝ (Fin 3) => z i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable
  have hS : MeasurableSet S :=
    (hm 0 measurableSet_Ioo).inter ((hm 1 measurableSet_Ico).inter (hm 2 measurableSet_Ico))
  have h1 : ∀ z : EuclideanSpace ℝ (Fin 3),
      S.indicator (fun z => deriv φ (z 0)) z = ∏ i, f i (z i) := by
    intro z
    by_cases a : z 0 ∈ Ioo (0 : ℝ) (1 / 2) <;> by_cases b : z 1 ∈ Ico (0 : ℝ) 1 <;>
      by_cases d : z 2 ∈ Ico (0 : ℝ) 1 <;>
      simp [Fin.prod_univ_three, f, S, indicator_apply, b, d, -mem_Ioo, -mem_Ico]
  rw [← integral_indicator hS, integral_congr_ae (Eventually.of_forall h1),
    ← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding,
    integral_fintype_prod_volume_eq_prod f, Fin.prod_univ_three]
  have h0 : ∫ x, f 0 x = φ (1 / 2) - φ 0 := by
    show ∫ x, (Ioo (0 : ℝ) (1 / 2)).indicator (deriv φ) x = _
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num)]
    exact intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hφ.differentiable (by simp) x)
      ((hφ.continuous_deriv (by simp)).intervalIntegrable _ _)
  have h2 : ∀ i : Fin 3, i ≠ 0 → ∫ x, f i x = 1 := by
    intro i hi
    have : f i = (Ico (0 : ℝ) 1).indicator 1 := by fin_cases i <;> simp_all [f]
    rw [this, integral_indicator_one measurableSet_Ico]
    simp
  rw [h0, h2 1 (by decide), h2 2 (by decide), mul_one, mul_one]

/-- **The boundary term.**  If the pull-back of the smooth two-form `Φ` to a negatively oriented
periodic collar of the boundary is `k dx ∧ dy`, then the integral of `dΦ` is `k`. -/
theorem integral_extDeriv_eq_of_collar
    (hc : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ c)
    (hcd : ∀ p, Function.Injective (mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) c p))
    (hcp : ∀ p q : (ℝ × ℝ) × Icc (0 : ℝ) 1, c p = c q ↔
      p.2 = q.2 ∧ (∃ k : ℤ, p.1.1 - q.1.1 = k) ∧ ∃ k : ℤ, p.1.2 - q.1.2 = k)
    (hcb : ((𝓡∂ 3).boundary M) = c '' {p | (p.2 : ℝ) = 0})
    (oM : Manifold.Orientation (𝓡∂ 3) M)
    (hσ : ∀ z : EuclideanSpace ℝ (Fin 3), 0 < z 0 → z 0 < 1 / 2 →
      frameSign (oM.toFun (collarMap c z)) (fun i =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z (collarBasis i)) = -1)
    {Φ : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℂ} (hΦ : IsSmoothForm (𝓡∂ 3) Φ)
    {k : ℂ}
    (hk : ∀ z : EuclideanSpace ℝ (Fin 3), 0 < z 0 → z 0 < 1 / 2 →
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        Φ (collarMap c z)
          ![mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z u,
            mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z v] =
          (u 1 * v 2 - u 2 * v 1) • k) :
    Manifold.integral (𝓡∂ 3) oM (Manifold.extDeriv (𝓡∂ 3) Φ) = k := by
  obtain ⟨χ, hχ, hχb, hχc, K, hK, hχ0, hKz⟩ := exists_collarCutoff hcp hc hcd hcb
  set η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℂ := fun x => χ x • Φ x
  have hη : IsSmoothForm (𝓡∂ 3) η :=
    IsSmoothForm.bilinear_comp (ContinuousLinearMap.lsmul ℝ ℝ) hχ hΦ
  -- the part off the boundary does not contribute
  have hrest : Manifold.integral (𝓡∂ 3) oM (Manifold.extDeriv (𝓡∂ 3) (Φ - η)) = 0 := by
    refine integral_extDeriv_eq_zero_of_eventually_zero oM rfl (hΦ.sub hη) fun x hx => ?_
    filter_upwards [hχb x hx] with y hy
    show Φ y - χ y • Φ y = 0
    rw [hy, one_smul, sub_self]
  have hsplit : Manifold.extDeriv (𝓡∂ 3) Φ = fun x =>
      Manifold.extDeriv (𝓡∂ 3) η x + Manifold.extDeriv (𝓡∂ 3) (Φ - η) x := by
    funext x
    rw [← extDeriv_add_apply (hη.differentiableWithinAt x) ((hΦ.sub hη).differentiableWithinAt x),
      add_sub_cancel]
  rw [hsplit, integral_add_of_continuousInCharts (𝓡∂ 3) oM hη.extDeriv.continuousInCharts
    (hΦ.sub hη).extDeriv.continuousInCharts (by rw [finrank_euclideanSpace_fin]), hrest, add_zero]
  -- the part in the collar
  set U : Set (EuclideanSpace ℝ (Fin 3)) := {z | z 0 ∈ Ioo (0 : ℝ) (1 / 2) ∧
    z 1 ∈ Ico (0 : ℝ) 1 ∧ z 2 ∈ Ico (0 : ℝ) 1}
  have hm : ∀ i : Fin 3, Measurable fun z : EuclideanSpace ℝ (Fin 3) => z i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable
  have hU : MeasurableSet U :=
    (hm 0 measurableSet_Ioo).inter ((hm 1 measurableSet_Ico).inter (hm 2 measurableSet_Ico))
  have hrange : ∀ z : EuclideanSpace ℝ (Fin 3), 0 < z 0 → range (𝓡∂ 3) ∈ 𝓝 z := fun z hz => by
    rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
    exact hz
  have hsm : ∀ z : EuclideanSpace ℝ (Fin 3), 0 < z 0 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ (collarMap c) z := fun z hz =>
    (contMDiffOn_collarMap hc z (mem_of_mem_nhds (hrange z hz))).contMDiffAt (hrange z hz)
  have hinj : InjOn (collarMap c) U := by
    intro z hz y hy he
    obtain ⟨e0, ⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      collarMap_eq_collarMap hcp hz.1.1.le hz.1.2.le hy.1.1.le hy.1.2.le he
    have hint : ∀ {s t : ℝ} {m : ℤ}, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 → s - t = m → s = t := by
      intro s t m hs ht hm
      have h1 : (-1 : ℝ) < (m : ℝ) := by linarith [hs.1, ht.2]
      have h2 : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
      have h3 : m = 0 := by
        have := Int.cast_lt (R := ℝ).1 (by simpa using h2 : (m : ℝ) < ((1 : ℤ) : ℝ))
        have := Int.cast_lt (R := ℝ).1 (by simpa using h1 : ((-1 : ℤ) : ℝ) < (m : ℝ))
        omega
      rw [h3, Int.cast_zero] at hm
      linarith
    ext i
    fin_cases i
    exacts [e0, hint hz.2.1 hy.2.1 ha, hint hz.2.2 hy.2.2 hb]
  have hd0 : ∀ x ∉ K, Manifold.extDeriv (𝓡∂ 3) η x = 0 := fun x hx => by
    rw [extDeriv_congr_of_eqOn hK.isOpen_compl (η' := 0)
      (fun y hy => (congrArg (· • Φ y) (hχ0 y hy)).trans (zero_smul ℝ (Φ y))) hx]
    have h := Manifold.extDeriv_smul (I := 𝓡∂ 3) (0 : ℝ)
      (0 : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℂ)
    rw [zero_smul, zero_smul] at h
    exact congrFun h x
  have h3 : 2 + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by rw [finrank_euclideanSpace_fin]
  have hplane : collarBasis.addHaar {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} = 0 := by
    have e : {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} = ((LinearMap.ker
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap :
        Submodule ℝ (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) := by
      ext y
      simp
    rw [e]
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    have h0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈
        (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := trivial
    rw [← htop] at h0
    simp at h0
  rw [integral_eq_setIntegral_of_null (𝓡∂ 3) oM hη.extDeriv.continuousInCharts h3 collarBasis hU
    (fun z hz => (hsm z hz.1.1).mdifferentiableAt (by simp)) hinj fun x => ?_]
  swap
  · refine measure_mono_null (fun y hy => ?_) hplane
    obtain ⟨hyt, hy1, hy2⟩ := hy
    set e := extChartAt (𝓡∂ 3) x
    have hyK : e.symm y ∈ K := by
      by_contra h
      exact hy1 (hd0 _ h)
    obtain ⟨z, hz0, hz4, hz1, hz2, hz⟩ := hKz _ hyK
    rcases hz0.eq_or_lt with h0 | h0
    · have hb : e.symm y ∈ (𝓡∂ 3).boundary M := by
        rw [hcb, ← hz]
        refine ⟨collarPoint z, ?_, rfl⟩
        show ((collarPoint z).2 : ℝ) = 0
        rw [collarPoint_snd hz0 (by linarith), ← h0]
      have := (isBoundaryPoint_iff_extChartAt_apply_zero (e.map_target hyt)).1 hb
      rwa [e.right_inv hyt] at this
    · exact absurd ⟨z, ⟨⟨h0, by linarith⟩, hz1, hz2⟩, hz⟩ hy2
  -- the pull-back
  have hval : ∀ z ∈ U, frameSign (oM.toFun (collarMap c z)) (fun i =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z (collarBasis i)) •
      Manifold.extDeriv (𝓡∂ 3) η (collarMap c z) (fun i =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z
          (collarBasis (Fin.cast h3 i))) = -(deriv collarCutoff (z 0) • k) := by
    intro z hz
    have hev : ∀ᶠ y in 𝓝 z, y 0 ∈ Ioo (0 : ℝ) (1 / 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hz.1)
    have hsm' : ∀ᶠ y in 𝓝 z,
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ (collarMap c) y :=
      hev.mono fun y hy => hsm y hy.1
    set γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℂ :=
      Manifold.pullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) η
    have hγd : DifferentiableAt ℝ γ z := by
      have h := (contDiffWithinAt_formInChart_pullback hsm' (hη.contDiffWithinAt (collarMap c z))
        ).differentiableWithinAt (by simp)
      rw [formInChart_modelSpace, ModelWithCorners.range_eq_univ] at h
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at h
      exact differentiableWithinAt_univ.1 h
    have hpull := extDeriv_pullback_apply hsm' (hη.differentiableWithinAt (collarMap c z))
    rw [hσ z hz.1.1 hz.1.2, neg_one_smul, neg_inj]
    have hval' := extDeriv_height_smul_apply (φ := collarCutoff) (k := k)
      (contDiff_collarCutoff.differentiable (by simp) _) hγd
      (hev.mono fun y hy u v => by
        have hγy : ∀ a : Fin 2 → EuclideanSpace ℝ (Fin 3), γ y a = χ (collarMap c y) •
            Φ (collarMap c y) fun i =>
              mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) y (a i) :=
          fun a => rfl
        have hcomp : (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) y
            (![u, v] i)) =
            ![mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) y u,
              mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) y v] := by
          funext i
          fin_cases i <;> rfl
        rw [hγy, hcomp, hχc y hy.1.le hy.2, hk y hy.1 hy.2, smul_smul])
    rw [← congrFun (extDeriv_self (E := EuclideanSpace ℝ (Fin 3)) (V := ℂ) (k := 2) γ) z,
      hpull] at hval'
    refine Eq.trans ?_ hval'
    show _ = Manifold.extDeriv (𝓡∂ 3) η (collarMap c z) fun i =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) z (_)
    congr 1
    funext i
    rw [collarBasis_apply]
    congr 1
    fin_cases i <;> rfl
  rw [setIntegral_congr_fun hU hval, collarBasis_addHaar, integral_neg, integral_smul_const,
    setIntegral_box_deriv contDiff_collarCutoff, collarCutoff_eq_zero (by norm_num),
    collarCutoff_eq_one (by norm_num)]
  simp

end Gauge
