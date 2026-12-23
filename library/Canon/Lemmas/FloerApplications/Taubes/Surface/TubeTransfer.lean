/-
Functions on a punctured surface with support in a tube and functions on the cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Transfer
import Canon.Lemmas.FloerApplications.Taubes.Surface.Tubes
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.LeftMode

/-!
# Transfers between a punctured surface and the cylinder

A cut-off with support in a tube carries functions on the surface to functions on the cylinder, and
conversely.

## Main definitions

* `FarFloer.Taubes.IsTube.cut`, `FarFloer.Taubes.IsTube.glue`
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {f : v.Domain → ℂ} {z₀ z : v.Domain} {w : ℂ} {q : ℝ × ℝ}

/-- The Cauchy-Riemann derivative at a point only depends on the function near the point. -/
theorem dbarField_congr {f g : ℝ → ℝ → ℂ} (h : ∀ᶠ q' in 𝓝 q, f q'.1 q'.2 = g q'.1 q'.2) :
    dbarField f q.1 q.2 = dbarField g q.1 q.2 := by
  have h1 : Tendsto (fun s => (s, q.2)) (𝓝 q.1) (𝓝 q) :=
    (Continuous.prodMk_left q.2).tendsto q.1
  have h2 : Tendsto (fun t => (q.1, t)) (𝓝 q.2) (𝓝 q) :=
    (Continuous.prodMk_right q.1).tendsto q.2
  have h3 : (fun s => f s q.2) =ᶠ[𝓝 q.1] fun s => g s q.2 := h1.eventually h
  have h4 : f q.1 =ᶠ[𝓝 q.2] g q.1 := h2.eventually h
  exact congrArg₂ (fun a b => a + I * b) h3.deriv_eq h4.deriv_eq

/-- Products of smooth functions. -/
theorem contMDiffAt_mul {f g : v.Domain → ℂ} (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z)
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => f z * g z) z :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiffAt (hf.prodMk_space hg)

theorem norm_tubeLift_le {a : v.Domain → ℂ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ z, ‖a z‖ ≤ C) (q : ℝ × ℝ) :
    ‖tubeLift z₀ w a q‖ ≤ C := by
  by_cases h : annulus w (q.1 + q.2 * I) ∈ (chartAt ℂ z₀).target
  · exact (tubeLift_of_mem h).symm ▸ ha _
  · rwa [tubeLift_of_notMem h, norm_zero]

theorem dbarField_tubeLift_eq_zero (h : ∀ᶠ y in 𝓝 (annulus w (q.1 + q.2 * I)),
    (chartAt ℂ z₀).target.indicator (f ∘ (chartAt ℂ z₀).symm) y = 0) :
    dbarField (fun s t => tubeLift z₀ w f (s, t)) q.1 q.2 = 0 := by
  have h1 : dbarField (fun _ _ => 0) q.1 q.2 = 0 := by
    simp [dbarField, timeDerivative, circleDerivative]
  exact (dbarField_congr ((tendsto_annulus w q).eventually h)).trans h1

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X) {K : Set v.Domain} {ρ : v.Domain → ℝ}

namespace IsTube

omit [CompactSpace v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- The products of test functions with a function on a tube. -/
theorem mul_mem_surfaceTests (hK : IsTube v z₀ w K) {a : v.Domain → ℂ} (hs : ∀ z ∉ K, a z = 0)
    (ha : ∀ z ∈ K, z ∈ v.interior → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a z) (hf : f ∈ surfaceTests v) :
    (fun z => a z * f z) ∈ surfaceTests v := by
  refine ⟨fun z hz => ContMDiffAt.contMDiffWithinAt ?_, fun p hp => ?_⟩
  · by_cases hzK : z ∈ K
    · exact contMDiffAt_mul (ha z hzK hz) (hf.1.contMDiffAt (isOpen_punctured.mem_nhds hz))
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
      rw [hs y hy, zero_mul]
  · filter_upwards [hf.2 p hp] with z hz
    rw [hz, Pi.zero_apply, mul_zero]

include hX in
/-- The factor times a continuous function on a tube is bounded. -/
theorem exists_norm_mul_le (hK : IsTube v z₀ w K) {a : v.Domain → ℂ} (ha : Continuous a)
    (hs : ∀ z ∉ K, a z = 0) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖tubeFactor X z₀ w z * a z‖ ≤ C ∧ ‖(tubeFactor X z₀ w z)⁻¹ * a z‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨D, hD⟩ := hK.exists_norm_tubeFactor_le hX
  refine ⟨|D| * |C|, by positivity, fun z => ?_⟩
  by_cases hz : z ∈ K
  · have h1 := (hC z (mem_univ z)).trans (le_abs_self C)
    rw [norm_mul, norm_mul]
    exact ⟨mul_le_mul ((hD z hz).1.trans (le_abs_self D)) h1 (norm_nonneg _) (abs_nonneg D),
      mul_le_mul ((hD z hz).2.trans (le_abs_self D)) h1 (norm_nonneg _) (abs_nonneg D)⟩
  · rw [hs z hz, mul_zero, mul_zero, norm_zero]
    exact ⟨by positivity, by positivity⟩

/-- **Cutting.** -/
def cut (hK : IsTube v z₀ w K) (hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hs : ∀ z ∉ K, ρ z = 0) :
    TestSpace.Transfer (testSpace hX) cylinderSpace where
  map := tubePoint z₀ w
  m := .ofMul (tubeLift z₀ w fun z => ρ z) (by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuous.continuousOn
    exact ⟨|C|, norm_tubeLift_le (abs_nonneg C) fun z =>
      (norm_real _).trans_le ((hC z (mem_univ z)).trans (le_abs_self C))⟩)
  n := .ofMul (tubeLift z₀ w fun z => tubeFactor X z₀ w z * ρ z) (by
    obtain ⟨C, hC, h⟩ := exists_norm_mul_le hX hK (continuous_ofReal.comp hρ.continuous)
      fun z hz => by rw [Function.comp_apply, hs z hz, ofReal_zero]
    exact ⟨C, norm_tubeLift_le hC fun z => (h z).1⟩)
  q := .ofMul (tubeLift z₀ w fun z => tubeFactor X z₀ w z *
    surfaceOperator v X 0 (fun z => (ρ z : ℂ)) z) (by
    obtain ⟨C, hC, h⟩ := exists_norm_mul_le hX hK (continuous_surfaceOperator hX
      (ofRealCLM.contDiff.comp_contMDiff hρ)) fun z hz => surfaceOperator_eq_zero fun _ => (by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy
        exact congrArg ofReal (hs y hy))
    exact ⟨C, norm_tubeLift_le hC fun z => (h z).1⟩)
  mem {f} hf := by
    simp only [Coefficient.ofMul_apply, tubeLift_mul]
    exact hK.tubeLift_mem (hK.mul_mem_surfaceTests (fun z hz => by rw [hs z hz, ofReal_zero])
      (fun z _ _ => ofRealCLM.contDiff.comp_contMDiffAt (hρ z)) hf) fun z hz => by
        rw [hs z hz, ofReal_zero, zero_mul]
  mem' {f} hf := by
    simp only [Coefficient.ofMul_apply, tubeLift_mul]
    refine hK.tubeLift_mem (hK.mul_mem_surfaceTests
      (fun z hz => by rw [hs z hz, ofReal_zero, mul_zero]) (fun z hz hi => ?_) hf) fun z hz => by
        rw [hs z hz, ofReal_zero, mul_zero, zero_mul]
    exact contMDiffAt_mul (contMDiffAt_tubeFactor hX (hK.subset hz) hi
      ((hK.eq_iff hz).not.2 hi)).1 (ofRealCLM.contDiff.comp_contMDiffAt (hρ z))
  dbar_eq {f} hf q := by
    simp only [Coefficient.ofMul_apply, tubeLift_mul]
    have hρ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z => (ρ z : ℂ) :=
      ofRealCLM.contDiff.comp_contMDiff hρ
    have hF := hK.mul_mem_surfaceTests (a := fun z => (ρ z : ℂ))
      (fun z hz => by rw [hs z hz, ofReal_zero]) (fun z _ _ => hρ' z) hf
    by_cases h : annulus w (q.1 + q.2 * I) ∈ (chartAt ℂ z₀).target
    · rw [tubeLift_of_mem h, tubeLift_of_mem h]
      by_cases hi : tubePoint z₀ w q ∈ v.punctures
      · have h1 : (testSpace hX).dbar f (tubePoint z₀ w q) = 0 :=
          surfaceOperator_of_mem_punctures hi
        have h2 : f (tubePoint z₀ w q) = 0 := (hf.2 _ hi).self_of_nhds
        rw [h1, h2, mul_zero, mul_zero, add_zero]
        refine dbarField_tubeLift_eq_zero ?_
        filter_upwards [((chartAt ℂ z₀).continuousAt_symm h).eventually (hF.2 _ hi)] with y hy
        exact indicator_apply_eq_zero.2 fun _ => hy
      · have h1 := dbarField_comp_tubePoint hX h hi (contMDiff_of_mem_surfaceTests hF _)
        have h2 := surfaceOperator_mul (X := X) (T := 0)
          (fun z => mdifferentiableAt_of_contMDiffOn hf.1)
          (fun z _ => (hρ' z).mdifferentiableAt (by simp)) (tubePoint z₀ w q)
        have h3 : ∀ᶠ q' in 𝓝 q, tubeLift z₀ w (fun z => ρ z * f z) q' =
            ρ (tubePoint z₀ w q') * f (tubePoint z₀ w q') := by
          filter_upwards [(tendsto_annulus w q).eventually ((chartAt ℂ z₀).open_target.mem_nhds h)]
            with q' hq'
          exact tubeLift_of_mem hq'
        refine (dbarField_congr (f := fun s t => tubeLift z₀ w (fun z => ρ z * f z) (s, t))
          h3).trans (h1.trans ?_)
        rw [h2]
        change _ = _ * surfaceOperator v X 0 f _ + _
        ring
    · rw [tubeLift_of_notMem h, tubeLift_of_notMem h, add_zero]
      refine dbarField_tubeLift_eq_zero (hK.eventually_indicator
        (fun z hz => by rw [hs z hz, ofReal_zero, zero_mul]) ?_)
      rintro ⟨z, hz, h1⟩
      exact h (h1 ▸ (chartAt ℂ z₀).map_source (hK.subset hz))

omit [CompactSpace v.Domain] in
include hX in
/-- Functions on the cylinder near a point of a tube. -/
theorem contMDiffAt_comp_tubeCoordinate {g : ℝ × ℝ → ℂ} (hg : g ∈ cylinderSpace.tests)
    (hz : z ∈ (chartAt ℂ z₀).source) (hi : z ∈ v.interior) (hw : chartAt ℂ z₀ z ≠ w) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => g (tubeCoordinate z₀ w z)) z := by
  have h := isCoordinate_tube hX z₀ w
  have h1 := tubePoint_tubeCoordinate hz hw
  set q := tubeCoordinate z₀ w z
  have h2 : annulus w (q.1 + q.2 * I) ∈ (chartAt ℂ z₀).target :=
    (annulus_tubeCoordinate hw).symm ▸ (chartAt ℂ z₀).map_source hz
  have h3 : tubePoint z₀ w q ∈ v.interior := h1.symm ▸ hi
  have h4 : (q.1 + q.2 * I : ℂ) ∈ annulus w ⁻¹' ((chartAt ℂ z₀).target ∩
      (chartAt ℂ z₀).symm ⁻¹' v.interior) := ⟨h2, h3⟩
  have h5 := h.contMDiffAt (f := fun z => g (tubeCoordinate z₀ w z)) h4 ?_
  · exact h1 ▸ h5
  · refine ContDiffAt.congr_of_eventuallyEq
      (hg.1.smooth.contDiffAt.comp _ equivRealProdCLM.contDiff.contDiffAt) ?_
    filter_upwards [h.isOpen.mem_nhds h4] with ζ hζ
    obtain ⟨n, hn⟩ := exists_tubeCoordinate_tubePoint (z₀ := z₀) (w := w) (q := (ζ.re, ζ.im))
      (by rw [re_add_im]; exact hζ.1)
    rw [tubePoint, re_add_im] at hn
    have h6 : g (ζ.re, ζ.im + n) = g (ζ.re, ζ.im) := by
      simpa using (hg.1.periodic ζ.re).int_mul n ζ.im
    exact (congrArg g hn).trans h6

omit [CompactSpace v.Domain] in
include hX in
/-- The products of functions on the cylinder with a function on a tube. -/
theorem mul_comp_mem_surfaceTests (hK : IsTube v z₀ w K) {a : v.Domain → ℂ} (hs : ∀ z ∉ K, a z = 0)
    (h0 : ∀ p ∈ v.punctures, a p = 0)
    (ha : ∀ z ∈ K, z ∈ v.interior → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a z) {g : ℝ × ℝ → ℂ}
    (hg : g ∈ cylinderSpace.tests) :
    (fun z => a z * g (tubeCoordinate z₀ w z)) ∈ surfaceTests v := by
  have h1 : ∀ z ∉ K, (fun z => a z * g (tubeCoordinate z₀ w z)) =ᶠ[𝓝 z] 0 := fun z hz => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy
    rw [hs y hy, zero_mul, Pi.zero_apply]
  refine ⟨fun z hz => ContMDiffAt.contMDiffWithinAt ?_, fun p hp => ?_⟩
  · by_cases hzK : z ∈ K
    · exact contMDiffAt_mul (ha z hzK hz) (contMDiffAt_comp_tubeCoordinate hX hg (hK.subset hzK) hz
        ((hK.eq_iff hzK).not.2 hz))
    · exact (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (h1 z hzK)
  · by_cases hpK : p ∈ K
    · obtain rfl := hK.eq_of_mem hpK hp
      obtain rfl := (hK.eq_iff hpK).2 hp
      obtain ⟨R, hR⟩ := hg.2
      filter_upwards [eventually_nhdsWithin_iff.1
        ((tendsto_re_endCoordinate (v := v) p 1).eventually_gt_atTop R)] with z hz
      by_cases hzp : z = p
      · rw [hzp, h0 p hp, zero_mul, Pi.zero_apply]
      · have h2 : R < (tubeCoordinate p (chartAt ℂ p p) z).1 := by
          refine (hz hzp).trans_eq ?_
          simp [tubeCoordinate, endCoordinate]
        exact (congrArg (a z * ·) (hR _ _ (h2.trans_le (le_abs_self _)))).trans (mul_zero _)
    · exact h1 p hpK

omit [CompactSpace v.Domain] in
include hX in
theorem glue_mem (hK : IsTube v z₀ w K) (hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
    (hs : ∀ z ∉ K, ρ z = 0) {g : ℝ × ℝ → ℂ} (hg : g ∈ cylinderSpace.tests) :
    (fun z => v.interior.indicator (fun z => (ρ z : ℂ)) z * g (tubeCoordinate z₀ w z)) ∈
      surfaceTests v := by
  refine hK.mul_comp_mem_surfaceTests hX (fun z hz => ?_) (fun p hp => ?_) (fun z _ hz => ?_) hg
  · rw [indicator_apply_eq_zero]
    exact fun _ => by rw [hs z hz, ofReal_zero]
  · exact indicator_of_notMem (not_not.2 hp : p ∉ v.interior) _
  · refine (ofRealCLM.contDiff.comp_contMDiffAt (hρ z)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_punctured.mem_nhds hz] with y hy
    exact indicator_of_mem hy _

/-- **Gluing.** -/
def glue (hK : IsTube v z₀ w K) (hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hs : ∀ z ∉ K, ρ z = 0) :
    TestSpace.Transfer cylinderSpace (testSpace hX) where
  map := tubeCoordinate z₀ w
  m := .ofMul (v.interior.indicator fun z => (ρ z : ℂ)) (by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuous.continuousOn
    exact ⟨C, fun z => (norm_indicator_le_norm_self _ _).trans
      ((norm_real _).trans_le (hC z (mem_univ z)))⟩)
  n := .ofMul (fun z => (tubeFactor X z₀ w z)⁻¹ * ρ z) (by
    obtain ⟨C, -, h⟩ := exists_norm_mul_le hX hK (continuous_ofReal.comp hρ.continuous)
      fun z hz => by rw [Function.comp_apply, hs z hz, ofReal_zero]
    exact ⟨C, fun z => (h z).2⟩)
  q := .ofMul (surfaceOperator v X 0 fun z => (ρ z : ℂ)) (by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_surfaceOperator hX
      (ofRealCLM.contDiff.comp_contMDiff hρ)).continuousOn
    exact ⟨C, fun z => hC z (mem_univ z)⟩)
  mem {g} hg := glue_mem hX hK hρ hs hg
  mem' {g} hg := by
    refine hK.mul_comp_mem_surfaceTests hX (fun z hz => ?_) (fun p hp => ?_) (fun z hzK hz => ?_) hg
    · rw [hs z hz, ofReal_zero, mul_zero]
    · by_cases hpK : p ∈ K
      · rw [tubeFactor_eq_zero ((hK.eq_iff hpK).2 hp), inv_zero, zero_mul]
      · rw [hs p hpK, ofReal_zero, mul_zero]
    · obtain ⟨h1, h2⟩ := contMDiffAt_tubeFactor hX (hK.subset hzK) hz ((hK.eq_iff hzK).not.2 hz)
      exact contMDiffAt_mul ((contDiffAt_inv ℝ h2).comp_contMDiffAt h1)
        (ofRealCLM.contDiff.comp_contMDiffAt (hρ z))
  dbar_eq {g} hg z := by
    simp only [Coefficient.ofMul_apply]
    change surfaceOperator v X 0 _ z = _
    by_cases hz : z ∈ v.punctures
    · have h1 : (tubeFactor X z₀ w z)⁻¹ * (ρ z : ℂ) = 0 := by
        by_cases hzK : z ∈ K
        · rw [tubeFactor_eq_zero ((hK.eq_iff hzK).2 hz), inv_zero, zero_mul]
        · rw [hs z hzK, ofReal_zero, mul_zero]
      rw [surfaceOperator_of_mem_punctures hz, surfaceOperator_of_mem_punctures hz, h1, zero_mul,
        zero_mul, add_zero]
    by_cases hzK : z ∈ K
    · have hw := (hK.eq_iff hzK).not.2 hz
      have hρ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z => (ρ z : ℂ) :=
        ofRealCLM.contDiff.comp_contMDiff hρ
      have h1 := tubePoint_tubeCoordinate (hK.subset hzK) hw
      have h2 := annulus_tubeCoordinate hw
      have h3 := (contMDiffAt_tubeFactor hX (hK.subset hzK) hz hw).2
      set q := tubeCoordinate z₀ w z
      have h4 : annulus w (q.1 + q.2 * I) ∈ (chartAt ℂ z₀).target :=
        h2.symm ▸ (chartAt ℂ z₀).map_source (hK.subset hzK)
      have hi : tubePoint z₀ w q ∈ v.interior := h1.symm ▸ hz
      have h5 := dbarField_comp_tubePoint hX h4 hi
        (contMDiff_of_mem_surfaceTests (glue_mem hX hK hρ hs hg) _)
      have h6 := dbarField_comp_tubePoint hX h4 hi (hρ' _)
      have h7 : ∀ᶠ q' in 𝓝 q, v.interior.indicator (fun z => (ρ z : ℂ)) (tubePoint z₀ w q') *
          g (tubeCoordinate z₀ w (tubePoint z₀ w q')) = ρ (tubePoint z₀ w q') * g q' := by
        filter_upwards [(tendsto_annulus w q).eventually ((chartAt ℂ z₀).open_target.mem_nhds h4),
          (((chartAt ℂ z₀).continuousAt_symm h4).tendsto.comp (tendsto_annulus w q)).eventually
            (isOpen_punctured.mem_nhds hi)] with q' h8 h9
        obtain ⟨n, hn⟩ := exists_tubeCoordinate_tubePoint h8
        have h10 : g (q'.1, q'.2 + n) = g (q'.1, q'.2) := by
          simpa using (hg.1.periodic q'.1).int_mul n q'.2
        rw [hn, h10]
        exact congrArg (· * _) (indicator_of_mem (s := v.interior) h9 _)
      have h8 : DifferentiableAt ℝ (fun q' => (ρ (tubePoint z₀ w q') : ℂ)) q := by
        refine (contMDiffAt_iff_contDiffAt.1 ((hρ' _).comp q (((contMDiffOn_chart_symm
          (I := 𝓘(ℝ, ℂ))).contMDiffAt ((chartAt ℂ z₀).open_target.mem_nhds h4)).comp q
            (ContDiff.contMDiff ?_ q)))).differentiableAt (by simp)
        exact (contDiff_annulus w).comp ((ofRealCLM.contDiff.comp contDiff_fst).add
          ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
      have h9 : DifferentiableAt ℝ g q := hg.1.smooth.differentiable (by simp) q
      have h10 : DifferentiableAt ℝ (fun s : ℝ => (s, q.2)) q.1 := by fun_prop
      have h11 : DifferentiableAt ℝ (fun t : ℝ => (q.1, t)) q.2 := by fun_prop
      have h12 := GaugeAnalysis.dbarField_mul (f := fun s t => (ρ (tubePoint z₀ w (s, t)) : ℂ))
        (g := fun s t => g (s, t)) (s := q.1) (t := q.2) (h8.comp q.1 h10) (h8.comp q.2 h11)
        (h9.comp q.1 h10) (h9.comp q.2 h11)
      have h13 := (h5.symm.trans (dbarField_congr h7)).trans h12
      rw [h6, Prod.mk.eta, h1] at h13
      refine mul_left_cancel₀ h3 (h13.trans ?_)
      change _ = _ * (_ * dbarField (fun s t => g (s, t)) q.1 q.2 + _)
      field_simp
      ring
    · have h1 : ∀ᶠ y in 𝓝 z, (ρ y : ℂ) = 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
        rw [hs y hy, ofReal_zero]
      rw [surfaceOperator_eq_zero fun _ => h1, h1.self_of_nhds, mul_zero, zero_mul, zero_mul,
        add_zero]
      refine surfaceOperator_eq_zero fun _ => h1.mono fun y hy => ?_
      have h2 : v.interior.indicator (fun z => (ρ z : ℂ)) y = 0 :=
        indicator_apply_eq_zero.2 fun _ => hy
      exact (congrArg (· * _) h2).trans (zero_mul _)

end IsTube

end FarFloer.Taubes
