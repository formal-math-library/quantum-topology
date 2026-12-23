/-
Lengths of vectors near the zeros of two complex functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CoefficientBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Value
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Lift
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Frame

/-!
# Lengths in the orbifold of a Hopf map

On the orbifold of two complex functions the square roots of the functions are smooth.  So, in the
metrics of the orbifold, the vectors near a zero of a function `f` are longer than on the manifold,
by a factor of at most `C / √|f|`.

## Main result

* `FurtherProofs.Orbifold.IsHopfSpace.exists_abs_coeff_le`
-/

open scoped Manifold ContDiff Topology
open Function Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M] {ψ : M → ℂ × ℂ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : V → M} {n : ℕ}

/-- The derivative of a smooth function is bounded near a point. -/
private theorem exists_norm_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} {p : V} (hf : ContDiffAt ℝ ∞ f p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 p, ‖fderiv ℝ f z‖ ≤ C :=
  ⟨‖fderiv ℝ f p‖ + 1, by positivity, ((hf.fderiv_right (m := ∞)
    (by simp)).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)).mono
      fun _ h => h.le⟩

/-- The chain rule for three maps. -/
private theorem mfderiv_mfderiv_mfderiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N P Z : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H' P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : N → Z} {e : P → N} {f : V → P} {k : V → Z} {p : V}
    (hg : MDifferentiableAt J 𝓘(ℝ, Z) g (e (f p))) (he : MDifferentiableAt J J e (f p))
    (hf : MDifferentiableAt 𝓘(ℝ, V) J f p) (hk : k =ᶠ[𝓝 p] g ∘ e ∘ f) (v : V) :
    mfderiv J 𝓘(ℝ, Z) g (e (f p)) (mfderiv J J e (f p) (mfderiv 𝓘(ℝ, V) J f p v)) =
      fderiv ℝ k p v := by
  rw [← mfderiv_eq_fderiv, hk.mfderiv_eq, mfderiv_comp p (I' := J) hg (he.comp p hf),
    mfderiv_comp p he hf]
  rfl

/-- The derivative of a square root. -/
private theorem norm_le_of_mul_eq {a b s w : ℂ} {K : ℝ} (h : 2 * a * b = w) (ha : a ^ 2 = s)
    (hs : s ≠ 0) (hw : ‖w‖ ≤ K) : ‖b‖ ≤ K * (√‖s‖)⁻¹ := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 fun h0 => hs (by rw [← ha, h0, zero_pow two_ne_zero])
  rw [← ha, norm_pow, Real.sqrt_sq ha0.le, ← div_eq_mul_inv, le_div_iff₀ ha0]
  refine le_trans ?_ hw
  rw [← h, norm_mul, norm_mul, Complex.norm_ofNat]
  nlinarith [mul_nonneg ha0.le (norm_nonneg b)]

/-- **Lengths near the zeros of the functions.** -/
theorem IsHopfSpace.exists_abs_coeff_le (h : IsHopfSpace I ψ) (hψ : IsHopfMap I ψ)
    (T : MetricFrame I M n) (hq : ContMDiff 𝓘(ℝ, V) I ∞ q) (p₀ : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 p₀, ∀ f : V → RegularPart I M, MDifferentiableAt 𝓘(ℝ, V) I f p →
      val ∘ f =ᶠ[𝓝 p] q → ∀ i (v : V), |T.onRegular.coeff i (f p) (mfderiv 𝓘(ℝ, V) I f p v)| ≤
        C * (1 + (√‖(ψ (q p)).1‖)⁻¹ + (√‖(ψ (q p)).2‖)⁻¹) * ‖v‖ := by
  obtain ⟨W, r, hyW, hr, -⟩ := h.exists_isRoot (lift (q p₀))
  set φ := extChartAt I (q p₀)
  have hφ : ContMDiffOn I 𝓘(ℝ, E) ∞ φ (chartAt H (q p₀)).source := contMDiffOn_extChartAt
  have hS : (chartAt H (q p₀)).source ∈ 𝓝 (q p₀) := chart_source_mem_nhds H _
  have hG : ContMDiffAt I 𝓘(ℝ, E × ℂ × ℂ) ∞ (fun y => (φ (proj y), r y)) (lift (q p₀)) :=
    ContMDiffAt.prodMk_space (ContMDiffAt.comp (g := φ) (lift (q p₀))
      (hφ.contMDiffAt (by rwa [proj_lift])) (h.contMDiff_proj _))
      (hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hyW))
  obtain ⟨C₀, hC₀, hb⟩ := T.cover.exists_abs_le hG (h.injective_mfderiv hr hyW
    (by rw [proj_lift]; exact mdifferentiableAt_extChartAt (mem_chart_source H _))
    (by
      rw [proj_lift]
      exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).injective))
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_fderiv_le (f := φ ∘ q) (p := p₀)
    ((hφ.contMDiffAt hS).comp p₀ (hq p₀)).contDiffAt
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_fderiv_le (f := ψ ∘ q) (p := p₀)
    (hψ.contMDiff.comp hq).contMDiffAt.contDiffAt
  have hN := (isOpenMap_proj (I := I) (X := M)).image_mem_nhds (hb.and (hr.isOpen.mem_nhds hyW))
  rw [proj_lift] at hN
  refine ⟨C₀ * (C₁ + C₂), by positivity, ?_⟩
  filter_upwards [hq.continuous.continuousAt.eventually hN, h1, h2,
    hq.continuous.continuousAt.eventually hS] with p ⟨y, hy, hyp⟩ hp1 hp2 hp3 f hf hfq i v
  have hfp : (f p).val = q p := hfq.self_of_nhds
  obtain ⟨e, he, hfe, rfl⟩ := exists_isSheet (hyp.trans hfp.symm)
  have hde := (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hfe)).mdifferentiableAt (by simp)
  have hdp := h.contMDiff_proj.mdifferentiableAt (x := e (f p)) (by simp)
  have hdr := (hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hy.2)).mdifferentiableAt (by simp)
  have hq' : ∀ᶠ z in 𝓝 p, q z = proj (e (f z)) := by
    filter_upwards [hfq, hf.continuousAt.eventually (e.open_source.mem_nhds hfe)] with z hz hz'
    exact hz.symm.trans (he _ hz').symm
  let u : E := mfderiv I I e (f p) (mfderiv 𝓘(ℝ, V) I f p v)
  have hu : u = ∑ j, T.onRegular.coeff j (f p) (mfderiv 𝓘(ℝ, V) I f p v) •
      (T.cover.frame j (e (f p)) : E) := by
    have h3 := congrArg (mfderiv I I e (f p))
      (T.onRegular.sum_coeff_smul (f p) (mfderiv 𝓘(ℝ, V) I f p v))
    rw [map_sum] at h3
    refine h3.symm.trans (Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans ?_)
    exact congrArg (fun w : E => T.onRegular.coeff j (f p) (mfderiv 𝓘(ℝ, V) I f p v) • w)
      ((T.isIdentification_sheet he).mfderiv_frame j _ hfe)
  have hφq : MDifferentiableAt I 𝓘(ℝ, E) (φ ∘ proj) (e (f p)) :=
    ((hφ.contMDiffAt ((chartAt H (q p₀)).open_source.mem_nhds (by
      rw [hyp]
      exact hp3))).mdifferentiableAt (by simp)).comp _ hdp
  have h4 : mfderiv I 𝓘(ℝ, E) (φ ∘ proj) (e (f p)) u = fderiv ℝ (φ ∘ q) p v :=
    mfderiv_mfderiv_mfderiv hφq hde hf (hq'.mono fun z hz => congrArg φ hz) v
  let b : ℂ × ℂ := mfderiv I 𝓘(ℝ, ℂ × ℂ) r (e (f p)) u
  have h5 : (2 * (r (e (f p))).1 * b.1, 2 * (r (e (f p))).2 * b.2) = fderiv ℝ (ψ ∘ q) p v :=
    (hr.mfderiv_mul hy.2 u).trans (mfderiv_mfderiv_mfderiv
      ((hψ.contMDiff.mdifferentiableAt (by simp)).comp _ hdp) hde hf
        (hq'.mono fun z hz => congrArg ψ hz) v)
  have h6 : ∑ j, T.onRegular.coeff j (f p) (mfderiv 𝓘(ℝ, V) I f p v) •
      Manifold.frameDeriv T.cover.frame j (fun y => (φ (proj y), r y)) (e (f p)) =
        (fderiv ℝ (φ ∘ q) p v, b) := by
    have hc := (hφq.prodMk_space hdr).hasMFDerivAt
    have h7 : mfderiv I 𝓘(ℝ, E × ℂ × ℂ) (fun y => (φ (proj y), r y)) (e (f p)) u =
        (mfderiv I 𝓘(ℝ, E) (φ ∘ proj) (e (f p)) u, b) :=
      Prod.ext
        (congrArg (fun L : E →L[ℝ] E => L u)
          ((ContinuousLinearMap.fst ℝ E (ℂ × ℂ)).hasMFDerivAt.comp _ hc).mfderiv.symm)
        (congrArg (fun L : E →L[ℝ] ℂ × ℂ => L u)
          ((ContinuousLinearMap.snd ℝ E (ℂ × ℂ)).hasMFDerivAt.comp _ hc).mfderiv.symm)
    have h8 := congrArg (mfderiv I 𝓘(ℝ, E × ℂ × ℂ) (fun y => (φ (proj y), r y)) (e (f p))) hu
    exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)).symm.trans
      (h8.symm.trans (h7.trans (Prod.ext h4 rfl)))
  have h7 := (h.mem_regular_iff (y := e (f p))).1 (by
    rw [← lift_mem_regular_iff, hyp, ← hfp]
    exact (f p).2)
  have h8 := hr.sq_eq hy.2
  rw [hyp] at h7 h8
  have h9 : ‖fderiv ℝ (ψ ∘ q) p v‖ ≤ C₂ * ‖v‖ := ContinuousLinearMap.le_of_opNorm_le _ hp2 v
  have h10 := norm_le_of_mul_eq (congrArg Prod.fst h5) (congrArg Prod.fst h8) h7.1
    ((norm_fst_le _).trans h9)
  have h11 := norm_le_of_mul_eq (congrArg Prod.snd h5) (congrArg Prod.snd h8) h7.2
    ((norm_snd_le _).trans h9)
  have h12 := hy.1 (fun j => T.onRegular.coeff j (f p) (mfderiv 𝓘(ℝ, V) I f p v)) i
  rw [h6] at h12
  refine h12.trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₀
  have h13 : 0 ≤ (√‖(ψ (q p)).1‖)⁻¹ := by positivity
  have h14 : 0 ≤ (√‖(ψ (q p)).2‖)⁻¹ := by positivity
  have h15 {K s : ℝ} (hK : 0 ≤ K) (hK' : K ≤ C₁ + C₂)
      (hs : s ≤ 1 + (√‖(ψ (q p)).1‖)⁻¹ + (√‖(ψ (q p)).2‖)⁻¹) :
      K * ‖v‖ * s ≤ (C₁ + C₂) * ((1 + (√‖(ψ (q p)).1‖)⁻¹ + (√‖(ψ (q p)).2‖)⁻¹) * ‖v‖) := by
    rw [mul_assoc, mul_comm ‖v‖]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (norm_nonneg v)) hK).trans
      (mul_le_mul_of_nonneg_right hK' (by positivity))
  refine norm_prod_le_iff.2 ⟨(ContinuousLinearMap.le_of_opNorm_le _ hp1 v).trans ?_,
    norm_prod_le_iff.2 ⟨h10.trans (h15 hC₂ ?_ ?_), h11.trans (h15 hC₂ ?_ ?_)⟩⟩
  · rw [← mul_one (C₁ * ‖v‖)]
    exact h15 hC₁ (by linarith) (by linarith)
  all_goals linarith

end FurtherProofs.Orbifold
