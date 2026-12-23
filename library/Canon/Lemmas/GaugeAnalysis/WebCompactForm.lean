/-
One-forms with compact support in one chart of a bifold, and integrals of densities over charts.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Separation.Hausdorff
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Canon.Lemmas.GaugeAnalysis.BifoldSigns

/-!
# One-forms supported in one chart

A smooth skew one-form with compact support in an open set of regular points on which a chart is
injective extends by zero to a one-form of the bundle.  The integral of the density of two
one-forms does not depend on the chart over whose compact set one of them is supported.

## Main results

* `GaugeAnalysis.isOneForm_add`, `GaugeAnalysis.isOneForm_smul`, `GaugeAnalysis.isOneForm_sum`.
* `GaugeAnalysis.exists_oneForm_of_chart`: the extension by zero.
* `GaugeAnalysis.setIntegral_innerDensity_eq`: the change of chart in the integral.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb MeasureTheory
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- The Jacobian matrix is that of the derivative. -/
theorem jacobian_eq_toMatrix (ψ : Coord n → Coord n) (r : Coord n) :
    jacobian ψ r = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ ψ r : Coord n →ₗ[ℝ] Coord n) := by
  ext ν μ
  simp [jacobian, LinearMap.toMatrix_apply]

/-- The determinant of the Jacobian is that of the derivative. -/
theorem det_jacobian_eq_det_fderiv (ψ : Coord n → Coord n) (r : Coord n) :
    (jacobian ψ r).det = (fderiv ℝ ψ r).det := by
  rw [jacobian_eq_toMatrix, LinearMap.det_toMatrix]

/-- The Jacobian depends on the germ. -/
theorem jacobian_congr_of_eventuallyEq {ψ φ : Coord n → Coord n} {r : Coord n} (h : ψ =ᶠ[𝓝 r] φ) :
    jacobian ψ r = jacobian φ r := by
  simp only [jacobian_eq_toMatrix, h.fderiv_eq]

/-- Zero is a one-form. -/
theorem isOneForm_zero : P.IsOneForm 0 :=
  ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => by simp,
    fun _ _ _ _ _ _ _ _ _ => by simp⟩

/-- The sum of two one-forms is a one-form. -/
theorem isOneForm_add {a b : FrameOneForm A} (ha : P.IsOneForm a) (hb : P.IsOneForm b) :
    P.IsOneForm (a + b) :=
  ⟨fun i μ => (ha.1 i μ).add (hb.1 i μ),
    fun i x hx => by simp [ha.2.1 i x hx, hb.2.1 i x hx],
    fun i x μ => by
      simp only [Pi.add_apply]
      rw [star_add (a i x μ) (b i x μ), ha.2.2.1 i x μ, hb.2.2.1 i x μ, neg_add],
    fun i j V ψ h r hr hf μ => by
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, add_mul, mul_add,
        ha.2.2.2 i j V ψ h r hr hf μ, hb.2.2.2 i j V ψ h r hr hf μ]⟩

/-- A multiple of a one-form is a one-form. -/
theorem isOneForm_smul {a : FrameOneForm A} (c : ℝ) (ha : P.IsOneForm a) :
    P.IsOneForm (c • a) :=
  ⟨fun i μ => (ha.1 i μ).const_smul c,
    fun i x hx => by simp [ha.2.1 i x hx],
    fun i x μ => by simp [ha.2.2.1 i x μ],
    fun i j V ψ h r hr hf μ => by
      simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, smul_mul_assoc, mul_smul_comm,
        ha.2.2.2 i j V ψ h r hr hf μ]⟩

/-- A finite sum of one-forms is a one-form. -/
theorem isOneForm_sum {ι : Type*} (s : Finset ι) {a : ι → FrameOneForm A}
    (ha : ∀ k ∈ s, P.IsOneForm (a k)) : P.IsOneForm (∑ k ∈ s, a k) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isOneForm_zero
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact isOneForm_add (ha k (Finset.mem_insert_self k s))
      (ih fun l hl => ha l (Finset.mem_insert_of_mem hl))

variable [T2Space M]

open Classical in
/-- The extension by zero of the components `f` in the chart `i₀` over `i₀ '' V`, with `τ` the
inverse of the chart there. -/
def chartExtension (P : BifoldBundle A) (i₀ : A.Index) (V : Set (Coord n)) (τ : M → Coord n)
    (f : Coord n → Fin n → End3) : FrameOneForm A := fun j x μ =>
  if x ∈ A.domain j ∧ A.chart j x ∈ A.chart i₀ '' V then
    star (P.transition j i₀ x (τ (A.chart j x))) *
      (∑ ν, jacobian (fun y => τ (A.chart j y)) x ν μ • f (τ (A.chart j x)) ν) *
      P.transition j i₀ x (τ (A.chart j x))
  else 0

/-- **The extension by zero.**  Smooth skew components with compact support in an open set of
regular points on which the chart has a smooth inverse come from one one-form of the bundle, zero
off the image of the support. -/
theorem exists_oneForm_of_chart (P : BifoldBundle A) {i₀ : A.Index} {V : Set (Coord n)}
    {τ : M → Coord n} (hVo : IsOpen V) (hVreg : V ⊆ {r | A.IsRegularPoint i₀ r})
    (himo : IsOpen (A.chart i₀ '' V)) (hτ : ∀ r ∈ V, τ (A.chart i₀ r) = r)
    (hτs : ContMDiffOn I 𝓘(ℝ, Coord n) ∞ τ (A.chart i₀ '' V))
    {f : Coord n → Fin n → End3} (hf : ∀ μ, ContDiffOn ℝ ∞ (fun x => f x μ) V)
    (hskew : ∀ x ∈ V, ∀ μ, star (f x μ) = -f x μ) {K : Set (Coord n)} (hK : IsCompact K)
    (hKV : K ⊆ V) (hf0 : ∀ x ∈ V, x ∉ K → f x = 0) :
    ∃ ν, P.IsOneForm ν ∧ (∀ y ∈ V, ν i₀ y = f y) ∧
      ∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i₀ '' K → ν j y = 0 := by
  refine ⟨chartExtension P i₀ V τ f, ?_⟩
  have hS : ∀ m ∈ A.chart i₀ '' V, m ∉ S := by
    rintro _ ⟨r, hr, rfl⟩
    exact (isRegularPoint_iff (hVreg hr).1).1 (hVreg hr)
  have hVτ : ∀ m ∈ A.chart i₀ '' V, τ m ∈ V ∧ A.chart i₀ (τ m) = m := by
    rintro _ ⟨r, hr, rfl⟩
    rw [hτ r hr]
    exact ⟨hr, rfl⟩
  have hreg : ∀ j x, x ∈ A.domain j → A.chart j x ∈ A.chart i₀ '' V → A.IsRegularPoint j x :=
    fun j x hx hm => (isRegularPoint_iff hx).2 (hS _ hm)
  have hKc : IsClosed (A.chart i₀ '' K) :=
    (hK.image_of_continuousOn ((A.continuousOn_chart i₀).mono fun r hr =>
      (hVreg (hKV hr)).1)).isClosed
  set O : A.Index → Set (Coord n) := fun j => A.domain j ∩ A.chart j ⁻¹' (A.chart i₀ '' V)
  have hOo : ∀ j, IsOpen (O j) := fun j =>
    (A.continuousOn_chart j).isOpen_inter_preimage (A.isOpen_domain j) himo
  have hlift : ∀ j, A.IsLift j i₀ (O j) fun y => τ (A.chart j y) := fun j => by
    refine ⟨hOo j, inter_subset_left, fun y hy => (hVreg (hVτ _ hy.2).1).1, fun y hy => ?_,
      fun y hy => (hVτ _ hy.2).2⟩
    refine (contMDiffAt_iff_contDiffAt.1 ?_).contDiffWithinAt
    exact (hτs.contMDiffAt (himo.mem_nhds hy.2)).comp y
      (A.contMDiffAt_chart j y hy.1 (hreg j y hy.1 hy.2).2)
  have hzero : ∀ j x, x ∈ A.domain j → A.chart j x ∉ A.chart i₀ '' K →
      chartExtension P i₀ V τ f j x = 0 := by
    intro j x hx hxK
    funext μ
    rw [chartExtension]
    split_ifs with h
    · have h0 : f (τ (A.chart j x)) = 0 := hf0 _ (hVτ _ h.2).1 fun hk =>
        hxK ⟨_, hk, (hVτ _ h.2).2⟩
      simp [h0]
    · rfl
  refine ⟨⟨fun j μ x hx => ?_, fun j x hx => funext fun μ => if_neg fun h => hx h.1,
    fun j x μ => ?_, fun j l W ψ hψ r hr hfree μ => ?_⟩, fun y hy => funext fun μ => ?_, hzero⟩
  · by_cases hm : A.chart j x ∈ A.chart i₀ '' V
    · obtain ⟨h, hh, he⟩ := P.exists_extension j i₀ (O j) _ (hlift j)
      have hn : O j ∈ 𝓝 x := (hOo j).mem_nhds ⟨hx, hm⟩
      have hψ' := (hlift j).2.2.2.1.contDiffAt hn
      have hJ : ∀ ν, ContDiffAt ℝ ∞ (fun y => jacobian (fun y => τ (A.chart j y)) y ν μ) x :=
        fun ν => by
          simp only [jacobian, Matrix.of_apply]
          exact (EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.contDiffAt.comp x
            ((hψ'.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
      have hfτ : ∀ ν, ContDiffAt ℝ ∞ (fun y => f (τ (A.chart j y)) ν) x := fun ν =>
        ((hf ν).contDiffAt (hVo.mem_nhds (hVτ _ hm).1)).comp (g := fun y => f y ν) x hψ'
      refine (ContDiffAt.congr_of_eventuallyEq (f := fun y => star (h y) *
        (∑ ν, jacobian (fun y => τ (A.chart j y)) y ν μ • f (τ (A.chart j y)) ν) * h y)
        ?_ ?_).contDiffWithinAt
      · have hhx : ContDiffAt ℝ ∞ h x := hh.contDiffAt hn
        exact (((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contDiffAt.comp x hhx).mul
          (ContDiffAt.sum fun ν _ => (hJ ν).smul (hfτ ν))).mul hhx
      · filter_upwards [hn] with y hy
        rw [chartExtension, if_pos ⟨hy.1, hy.2⟩, he y hy (hreg j y hy.1 hy.2).2]
    · have hn : A.domain j ∩ A.chart j ⁻¹' (A.chart i₀ '' K)ᶜ ∈ 𝓝 x :=
        ((A.continuousOn_chart j).isOpen_inter_preimage (A.isOpen_domain j)
          hKc.isOpen_compl).mem_nhds ⟨hx, fun hk => hm (image_mono hKV hk)⟩
      refine ((contDiffAt_const (c := (0 : End3))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hn] with y hy
      rw [hzero j y hy.1 hy.2]
      rfl
  · rw [chartExtension]
    split_ifs with h
    · rw [star_mul, star_mul, star_star]
      have hs : star (∑ ν, jacobian (fun y => τ (A.chart j y)) x ν μ • f (τ (A.chart j x)) ν) =
          -∑ ν, jacobian (fun y => τ (A.chart j y)) x ν μ • f (τ (A.chart j x)) ν := by
        rw [← Finset.sum_neg_distrib]
        refine (star_sum (R := End3) _ _).trans (Finset.sum_congr rfl fun ν _ => ?_)
        rw [star_smul, star_trivial, hskew _ (hVτ _ h.2).1 ν]
        exact smul_neg _ _
      simp only [hs, neg_mul, mul_neg, mul_assoc]
    · exact (star_zero End3).trans neg_zero.symm
  · have hrd := hψ.2.1 hr
    have hsd := hψ.2.2.1 hr
    have hc : A.chart l (ψ r) = A.chart j r := hψ.2.2.2.2 r hr
    have hregr : A.IsRegularPoint j r := ⟨hrd, hfree⟩
    have hregs := isRegularPoint_of_chart_eq hregr hsd hc.symm
    by_cases hm : A.chart j r ∈ A.chart i₀ '' V
    · have hregv := hVreg (hVτ _ hm).1
      have hvc : A.chart i₀ (τ (A.chart j r)) = A.chart j r := (hVτ _ hm).2
      have hcyc := P.transition_comp j l i₀ r (ψ r) (τ (A.chart j r)) hregr hregs hregv hc.symm
        (hc.trans hvc.symm)
      have hrot := P.isRotation l i₀ (ψ r) (τ (A.chart j r)) hregs hregv (hc.trans hvc.symm)
      have hrot' := P.isRotation j l r (ψ r) hregr hregs hc.symm
      have hJ : jacobian (fun y => τ (A.chart j y)) r =
          jacobian (fun y => τ (A.chart l y)) (ψ r) * jacobian ψ r := by
        rw [← jacobian_comp (φ := fun y => τ (A.chart l y))]
        · refine jacobian_congr_of_eventuallyEq ?_
          filter_upwards [hψ.1.mem_nhds hr] with y hy
          simp [hψ.2.2.2.2 y hy]
        · exact ((hlift l).2.2.2.1.contDiffAt ((hOo l).mem_nhds
            ⟨hsd, show A.chart l (ψ r) ∈ _ by rwa [hc]⟩)).differentiableAt (by simp)
        · exact (hψ.2.2.2.1.contDiffAt (hψ.1.mem_nhds hr)).differentiableAt (by simp)
      have hsum : ∑ ν, jacobian (fun y => τ (A.chart j y)) r ν μ • f (τ (A.chart j r)) ν =
          ∑ κ, jacobian ψ r κ μ • ∑ ν,
            jacobian (fun y => τ (A.chart l y)) (ψ r) ν κ • f (τ (A.chart j r)) ν := by
        simp only [hJ, Matrix.mul_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [← Finset.sum_smul]
        simp_rw [mul_comm]
      have hl' : ψ r ∈ A.domain l ∧ A.chart l (ψ r) ∈ A.chart i₀ '' V :=
        ⟨hsd, by rw [hc]; exact hm⟩
      simp only [chartExtension, if_pos hl', if_pos (⟨hrd, hm⟩ : _ ∧ _), hc]
      rw [hsum, ← hcyc, star_mul]
      simp only [← mul_assoc, mul_star_of_isRotation hrot', one_mul]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, smul_mul_assoc, mul_smul_comm,
        Finset.smul_sum]
    · simp [chartExtension, hc, hm]
  · have hreg' := hVreg hy
    rw [chartExtension, if_pos ⟨hreg'.1, y, hy, rfl⟩, hτ y hy, P.transition_self i₀ y hreg',
      jacobian_congr_of_eventuallyEq (φ := id) (eventually_of_mem (hVo.mem_nhds hy) hτ),
      jacobian_id]
    simp [Matrix.one_apply, ite_smul]

omit [T2Space M] in
/-- The density of two one-forms vanishes where the first does. -/
theorem innerDensity_eq_zero_left (g : BifoldMetric A) {a b : FrameOneForm A} {i : A.Index}
    {x : Coord n} (h : a i x = 0) : Perturbation.innerDensity g i a b x = 0 := by
  simp [Perturbation.innerDensity, h, innerEnd]

omit [T2Space M] in
/-- The density of two one-forms vanishes where the second does. -/
theorem innerDensity_eq_zero_right (g : BifoldMetric A) {a b : FrameOneForm A} {i : A.Index}
    {x : Coord n} (h : b i x = 0) : Perturbation.innerDensity g i a b x = 0 := by
  simp [Perturbation.innerDensity, h, innerEnd]

/-- **The change of chart in the integral.**  If `a` is supported over a compact subset of the
chart `i₀` and `b` over one of the chart `i`, the two integrals of their density agree. -/
theorem setIntegral_innerDensity_eq (g : BifoldMetric A) {a b : FrameOneForm A}
    (ha : P.IsOneForm a) (hb : P.IsOneForm b) {i₀ : A.Index} {V : Set (Coord n)}
    {τ : M → Coord n} (hVreg : V ⊆ {r | A.IsRegularPoint i₀ r})
    (himo : IsOpen (A.chart i₀ '' V)) (hτ : ∀ r ∈ V, τ (A.chart i₀ r) = r)
    (hτs : ContMDiffOn I 𝓘(ℝ, Coord n) ∞ τ (A.chart i₀ '' V))
    {K' : Set (Coord n)} (hK' : IsCompact K') (hK'V : K' ⊆ V)
    (ha0 : ∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i₀ '' K' → a j y = 0)
    {i : A.Index} {K : Set (Coord n)} (hK : IsCompact K) (hKreg : ∀ x ∈ K, A.IsRegularPoint i x)
    (hinj : InjOn (A.chart i) K)
    (hb0 : ∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) :
    ∫ x in K, Perturbation.innerDensity g i a b x =
      ∫ x in K', Perturbation.innerDensity g i₀ a b x := by
  set s := K ∩ A.chart i ⁻¹' (A.chart i₀ '' K') with hs
  set φ : Coord n → Coord n := fun y => τ (A.chart i y) with hφ
  have hsc : IsCompact s := hK.of_isClosed_subset
    (((A.continuousOn_chart i).mono fun x hx => (hKreg x hx).1).preimage_isClosed_of_isClosed
      hK.isClosed (hK'.image_of_continuousOn
        ((A.continuousOn_chart i₀).mono fun r hr => (hVreg (hK'V hr)).1)).isClosed)
    inter_subset_left
  have hφV : ∀ x ∈ s, φ x ∈ K' ∧ A.chart i₀ (φ x) = A.chart i x := by
    rintro x ⟨-, r, hr, hrx⟩
    simp only [hφ, ← hrx, hτ r (hK'V hr)]
    exact ⟨hr, trivial⟩
  have hlift : ∀ x ∈ s, ∃ W, A.IsLift i i₀ W φ ∧ x ∈ W := fun x hx => by
    refine ⟨{y | A.IsRegularPoint i y} ∩ A.chart i ⁻¹' (A.chart i₀ '' V),
      ⟨((A.continuousOn_chart i).mono fun y hy => hy.1).isOpen_inter_preimage
        (isOpen_isRegularPoint A i) himo, fun y hy => hy.1.1, ?_, fun y hy => ?_, ?_⟩,
      hKreg x hx.1, image_mono hK'V hx.2⟩
    · rintro y ⟨-, r, hr, hry⟩
      simp only [hφ, ← hry, hτ r hr]
      exact (hVreg hr).1
    · refine (contMDiffAt_iff_contDiffAt.1 ?_).contDiffWithinAt
      exact (hτs.contMDiffAt (himo.mem_nhds hy.2)).comp y
        (A.contMDiffAt_chart i y hy.1.1 hy.1.2)
    · rintro y ⟨-, r, hr, hry⟩
      simp only [hφ, ← hry, hτ r hr]
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt φ (fderiv ℝ φ x) s x := fun x hx => by
    obtain ⟨W, hW, hxW⟩ := hlift x hx
    exact ((hW.2.2.2.1.contDiffAt (hW.1.mem_nhds hxW)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hφinj : InjOn φ s := fun x hx y hy he => hinj hx.1 hy.1 (by
    rw [← (hφV x hx).2, ← (hφV y hy).2, he])
  have himage : ∀ y ∈ K' \ φ '' s, b i₀ y = 0 := fun y hy => by
    refine hb0 i₀ y (hVreg (hK'V hy.1)).1 ?_
    rintro ⟨x, hx, hxy⟩
    exact hy.2 ⟨x, ⟨hx, y, hy.1, hxy.symm⟩,
      by simp only [hφ, hxy, hτ y (hK'V hy.1)]⟩
  have hsub : φ '' s ⊆ K' := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hφV x hx).1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet
      (inter_subset_left : s ⊆ K) fun x hx => innerDensity_eq_zero_left g
        (ha0 i x (hKreg x hx.1).1 fun h => hx.2 ⟨hx.1, h⟩),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK'.measurableSet hsub fun y hy =>
      innerDensity_eq_zero_right g (himage y hy),
    integral_image_eq_integral_abs_det_fderiv_smul volume hsc.measurableSet hderiv hφinj]
  refine setIntegral_congr_fun hsc.measurableSet fun x hx => ?_
  obtain ⟨W, hW, hxW⟩ := hlift x hx
  rw [smul_eq_mul, ← det_jacobian_eq_det_fderiv]
  exact innerDensity_lift g ha hb hW hxW (hKreg x hx.1)

end GaugeAnalysis

end
