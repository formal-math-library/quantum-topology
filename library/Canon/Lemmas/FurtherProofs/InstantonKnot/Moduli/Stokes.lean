/-
Stokes' theorem on sets known through parametrisations.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Density

/-!
# Stokes' theorem on parametrised sets

Spaces of solutions are known through parametrisations by open sets of a vector space, which differ
by smooth maps. The integral of the exterior derivative of a form with small support vanishes.

## Main definition

* `FurtherProofs.InstantonKnot.IsFormFamily`: forms in the parametrisations that correspond to
  each other.

## Main result

* `FurtherProofs.InstantonKnot.integral_eq_zero_of_extDeriv`: the integral of an exterior
  derivative is zero.
-/

open MeasureTheory Set Filter Module
open scoped Topology ContDiff Manifold

namespace FurtherProofs.InstantonKnot

variable {E S ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The derivative of a form vanishes where the form vanishes near the point. -/
theorem extDeriv_eq_zero_of_eventuallyEq {b : E → E [⋀^Fin k]→L[ℝ] ℝ} {s : E}
    (h : ∀ᶠ u in 𝓝 s, b u = 0) : extDeriv b s = 0 := by
  rw [Filter.EventuallyEq.extDeriv_eq (h : b =ᶠ[𝓝 s] fun _ => 0)]
  ext v
  simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- Forms in the parametrisations `φ i` of a set that correspond to each other: the
parametrisations differ by `C²` maps with positive determinants, the densities `g i` by these
determinants. -/
structure IsFormFamily (V : ι → Set E) (φ : ι → E → S) (g : ι → E → ℝ)
    (b : ι → E → E [⋀^Fin k]→L[ℝ] ℝ) : Prop where
  contDiffOn (i : ι) : ContDiffOn ℝ 1 (b i) (V i)
  change (i j : ι) {s t : E} (hs : s ∈ V i) (ht : t ∈ V j) (h : φ i s = φ j t) :
    ∃ θ : E → E, θ s = t ∧ ContDiffAt ℝ 2 θ s ∧ 0 < (fderiv ℝ θ s).det ∧
      g i s = (fderiv ℝ θ s).det * g j t ∧ ∀ᶠ u in 𝓝 s, θ u ∈ V j ∧ φ j (θ u) = φ i u ∧
        b i u = (b j (θ u)).compContinuousLinearMap (fderiv ℝ θ u)

namespace IsFormFamily

variable {V : ι → Set E} {φ : ι → E → S} {g : ι → E → ℝ} {b : ι → E → E [⋀^Fin k]→L[ℝ] ℝ}

/-- The forms times a function. -/
theorem smul (hb : IsFormFamily V φ g b) {f : S → ℝ}
    (hf : ∀ i, ContDiffOn ℝ 1 (fun u => f (φ i u)) (V i)) :
    IsFormFamily V φ g fun i u => f (φ i u) • b i u where
  contDiffOn i := (hf i).smul (hb.contDiffOn i)
  change i j s t hs ht h := by
    obtain ⟨θ, h₁, h₂, h₃, h₄, h₅⟩ := hb.change i j hs ht h
    refine ⟨θ, h₁, h₂, h₃, h₄, h₅.mono fun u hu => ⟨hu.1, hu.2.1, ?_⟩⟩
    ext v
    simp [hu.2.1, hu.2.2]

/-- The top components of the derivatives change like the densities. -/
theorem extDeriv_div (hb : IsFormFamily V φ g b) (hV : ∀ i, IsOpen (V i))
    (e : Basis (Fin (k + 1)) ℝ E) {i j : ι} {s t : E} (hs : s ∈ V i) (ht : t ∈ V j)
    (h : φ i s = φ j t) :
    extDeriv (b i) s e / g i s = extDeriv (b j) t e / g j t := by
  obtain ⟨θ, rfl, h₂, h₃, h₄, h₅⟩ := hb.change i j hs ht h
  have h₆ : extDeriv (b i) s =
      (extDeriv (b j) (θ s)).compContinuousLinearMap (fderiv ℝ θ s) := by
    rw [Filter.EventuallyEq.extDeriv_eq (h₅.mono fun u hu => hu.2.2)]
    exact extDeriv_pullback
      (((hb.contDiffOn j).contDiffAt ((hV j).mem_nhds ht)).differentiableAt one_ne_zero) h₂
      (by simp)
  have h₇ : extDeriv (b i) s e = (fderiv ℝ θ s).det * extDeriv (b j) (θ s) e := by
    have h := congrArg (fun f : E [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ => f (fderiv ℝ θ s ∘ e))
      ((extDeriv (b j) (θ s)).toAlternatingMap.eq_smul_basis_det e)
    rw [h₆, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine h.trans ?_
    rw [AlternatingMap.smul_apply, smul_eq_mul, mul_comm]
    exact congrArg (· * _) ((e.det_comp _ _).trans (by rw [e.det_self, mul_one]))
  rw [h₇, h₄, mul_div_mul_left _ _ h₃.ne']

/-- The derivatives give one function on the set. -/
theorem exists_density (hb : IsFormFamily V φ g b) (hV : ∀ i, IsOpen (V i))
    (hg : ∀ i, ∀ s ∈ V i, 0 < g i s) (e : Basis (Fin (k + 1)) ℝ E) :
    ∃ h : S → ℝ, (∀ x, h x ≠ 0 → ∃ i, ∃ s ∈ V i, φ i s = x) ∧
      ∀ i, ∀ s ∈ V i, g i s * h (φ i s) = extDeriv (b i) s e := by
  classical
  refine ⟨fun x => if h : ∃ p : ι × E, p.2 ∈ V p.1 ∧ φ p.1 p.2 = x then
    extDeriv (b h.choose.1) h.choose.2 e / g h.choose.1 h.choose.2 else 0, fun x hx => ?_,
    fun i s hs => ?_⟩
  · obtain ⟨h, -⟩ := dite_ne_right_iff.1 hx
    exact ⟨h.choose.1, h.choose.2, h.choose_spec.1, h.choose_spec.2⟩
  · have h : ∃ p : ι × E, p.2 ∈ V p.1 ∧ φ p.1 p.2 = φ i s := ⟨(i, s), hs, rfl⟩
    beta_reduce
    rw [dif_pos h, hb.extDeriv_div hV e h.choose_spec.1 hs h.choose_spec.2,
      mul_div_cancel₀ _ (hg i s hs).ne']

variable [FiniteDimensional ℝ E]

/-- Cut-off functions on the set. -/
theorem exists_cutoff (hb : IsFormFamily V φ g b) (hV : ∀ i, IsOpen (V i)) {c : ι}
    (hc : InjOn (φ c) (V c))
    (closed : ∀ j, ∀ K ⊆ V c, IsCompact K → ∀ t ∈ V j, φ j t ∉ φ c '' K →
      ∀ᶠ u in 𝓝 t, φ j u ∉ φ c '' K) {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V c) :
    ∃ (f : S → ℝ) (L : Set E), IsCompact L ∧ L ⊆ V c ∧ (∀ s ∈ K, f (φ c s) = 1) ∧
      (∀ x, f x ≠ 0 → x ∈ φ c '' L) ∧ ∀ i, ContDiffOn ℝ 1 (fun u => f (φ i u)) (V i) := by
  classical
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK (hV c) hKV
  obtain ⟨ψ, hψ₀, hψ₁, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E) (n := 1)
    isOpen_interior.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKL)
  let f : S → ℝ := fun x => if h : ∃ s ∈ V c, φ c s = x then ψ h.choose else 0
  have hf : ∀ s ∈ V c, f (φ c s) = ψ s := fun s hs => by
    have h : ∃ t ∈ V c, φ c t = φ c s := ⟨s, hs, rfl⟩
    simp only [f]
    rw [dif_pos h, hc h.choose_spec.1 hs h.choose_spec.2]
  have hfL : ∀ x, f x ≠ 0 → x ∈ φ c '' L := fun x hx => by
    obtain ⟨h, h'⟩ := dite_ne_right_iff.1 hx
    refine ⟨h.choose, interior_subset ?_, h.choose_spec.2⟩
    by_contra h''
    exact h' (hψ₀ h'')
  refine ⟨f, L, hL, hLV, fun s hs => (hf s (hKV hs)).trans (hψ₁ hs), hfL, fun i s hs => ?_⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : ∃ t ∈ V c, φ c t = φ i s
  · obtain ⟨t, ht, hts⟩ := h
    obtain ⟨θ, -, h₂, -, -, h₅⟩ := hb.change i c hs ht hts.symm
    exact ((ψ.contMDiff.contDiff.contDiffAt).comp s (h₂.of_le one_le_two)).congr_of_eventuallyEq
      (h₅.mono fun u hu => (congrArg f hu.2.1.symm).trans (hf _ hu.1))
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ((closed i L hLV hL s hs
      fun ⟨t, ht, hts⟩ => h ⟨t, hLV ht, hts⟩).mono fun u hu => ?_)
    by_contra h'
    exact hu (hfL _ h')

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] {μ : Measure S} {ν : Measure E}
  [ν.IsAddHaarMeasure]

/-- Stokes' theorem for forms with support in one parametrised part. -/
theorem integral_eq_zero_of_image (hb : IsFormFamily V φ g b) (hV : ∀ i, IsOpen (V i))
    (hg : ∀ i, ∀ s ∈ V i, 0 < g i s) (e : Basis (Fin (k + 1)) ℝ E) {c : ι}
    (hφ : IsDensityChart μ ν (V c) (φ c) (g c))
    (closed : ∀ j, ∀ K ⊆ V c, IsCompact K → ∀ t ∈ V j, φ j t ∉ φ c '' K →
      ∀ᶠ u in 𝓝 t, φ j u ∉ φ c '' K) {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V c)
    (support : ∀ i, ∀ s ∈ V i, b i s ≠ 0 → φ i s ∈ φ c '' K) {h : S → ℝ}
    (hcov : ∀ x, h x ≠ 0 → ∃ i, ∃ s ∈ V i, φ i s = x)
    (hh : ∀ i, ∀ s ∈ V i, g i s * h (φ i s) = extDeriv (b i) s e) :
    Integrable h μ ∧ ∫ x, h x ∂μ = 0 := by
  have hinj : InjOn (φ c) (V c) := injOn_iff_injective.2 hφ.measurableEmbedding.injective
  -- the function vanishes off the image
  have h0 : ∀ x ∉ φ c '' V c, h x = 0 := fun x hx => by
    by_contra hne
    obtain ⟨i, s, hs, rfl⟩ := hcov x hne
    have hd : extDeriv (b i) s = 0 := by
      refine extDeriv_eq_zero_of_eventuallyEq ?_
      filter_upwards [closed i K hKV hK s hs fun h' => hx (image_mono hKV h'),
        (hV i).mem_nhds hs] with u hu hu'
      by_contra h'
      exact hu (support i u hu' h')
    exact hne ((mul_eq_zero.1 ((hh i s hs).trans (by rw [hd]; rfl))).resolve_left (hg i s hs).ne')
  -- the form extended by zero
  set γ := (V c).indicator (b c)
  have hγ0 : ∀ s ∉ K, γ s = 0 := fun s hs => by
    by_cases hsV : s ∈ V c
    · rw [show γ s = b c s from indicator_of_mem hsV _]
      by_contra h'
      obtain ⟨t, ht, hts⟩ := support c s hsV h'
      exact hs (hinj (hKV ht) hsV hts ▸ ht)
    · exact indicator_of_notMem hsV _
  have hγV : ∀ s ∈ V c, γ =ᶠ[𝓝 s] b c := fun s hs =>
    eventually_of_mem ((hV c).mem_nhds hs) fun u hu => indicator_of_mem hu _
  have hγ : ContDiff ℝ 1 γ := by
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    by_cases hs : s ∈ V c
    · exact ((hb.contDiffOn c).contDiffAt ((hV c).mem_nhds hs)).congr_of_eventuallyEq (hγV s hs)
    · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        (hK.isClosed.isOpen_compl.mem_nhds fun h => hs (hKV h)) hγ0)
  have hγs : HasCompactSupport γ := HasCompactSupport.intro hK hγ0
  have hd0 : ∀ s ∉ K, extDeriv γ s e = 0 := fun s hs => by
    rw [extDeriv_eq_zero_of_eventuallyEq
      (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hs) hγ0)]
    rfl
  have hdc : Continuous fun s => extDeriv γ s e :=
    (ContinuousAlternatingMap.apply ℝ E ℝ e).continuous.comp
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp
        (hγ.continuous_fderiv one_ne_zero))
  have hval : ∀ s ∈ V c, g c s * h (φ c s) = extDeriv γ s e := fun s hs => by
    rw [hh c s hs, (hγV s hs).extDeriv_eq]
  have hVm := hφ.measurableSet
  constructor
  · refine (integrableOn_iff_integrable_of_support_subset (s := φ c '' V c) fun x hx => ?_).1
      ((hφ.integrableOn_image_iff hVm subset_rfl h).2 (IntegrableOn.congr_fun
        (hdc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hd0)).integrableOn
        (fun s hs => (hval s hs).symm) hVm))
    by_contra h'
    exact hx (h0 x h')
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      hφ.setIntegral_image hVm subset_rfl h, setIntegral_congr_fun hVm hval,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => hd0 s fun h => hs (hKV h)]
    exact Manifold.integral_extDeriv_apply_eq_zero hγ hγs e

/-- Stokes' theorem for forms with support in finitely many parametrised parts. -/
theorem integral_eq_zero (hV : ∀ i, IsOpen (V i)) (hg : ∀ i, ∀ s ∈ V i, 0 < g i s)
    (e : Basis (Fin (k + 1)) ℝ E) (hφ : ∀ i, IsDensityChart μ ν (V i) (φ i) (g i))
    (closed : ∀ i j, ∀ K ⊆ V i, IsCompact K → ∀ t ∈ V j, φ j t ∉ φ i '' K →
      ∀ᶠ u in 𝓝 t, φ j u ∉ φ i '' K) {C : Finset ι} {K : ι → Set E}
    (hK : ∀ i ∈ C, IsCompact (K i) ∧ K i ⊆ V i) (hb : IsFormFamily V φ g b)
    (support : ∀ i, ∀ s ∈ V i, b i s ≠ 0 → φ i s ∈ ⋃ c ∈ C, φ c '' K c) {h : S → ℝ}
    (hcov : ∀ x, h x ≠ 0 → ∃ i, ∃ s ∈ V i, φ i s = x)
    (hh : ∀ i, ∀ s ∈ V i, g i s * h (φ i s) = extDeriv (b i) s e) :
    Integrable h μ ∧ ∫ x, h x ∂μ = 0 := by
  classical
  induction C using Finset.induction_on generalizing b h with
  | empty =>
    have h0 : h = 0 := by
      funext x
      by_contra hx
      obtain ⟨i, s, hs, rfl⟩ := hcov x hx
      refine hx ((mul_eq_zero.1 ((hh i s hs).trans ?_)).resolve_left (hg i s hs).ne')
      rw [extDeriv_eq_zero_of_eventuallyEq (eventually_of_mem ((hV i).mem_nhds hs) fun u hu => ?_)]
      · rfl
      · by_contra h'
        simpa using support i u hu h'
    subst h0
    exact ⟨integrable_zero _ _ _, by simp⟩
  | insert c C hc ih =>
    obtain ⟨hKc, hKV⟩ := hK c (Finset.mem_insert_self c C)
    have hinj : InjOn (φ c) (V c) := injOn_iff_injective.2 (hφ c).measurableEmbedding.injective
    obtain ⟨f, L, hL, hLV, hf1, hfL, hf⟩ := hb.exists_cutoff hV hinj (closed c) hKc hKV
    have hb₁ := hb.smul hf
    have hb₂ := hb.smul (f := fun x => 1 - f x) fun i => contDiffOn_const.sub (hf i)
    obtain ⟨h₁, hcov₁, hh₁⟩ := hb₁.exists_density hV hg e
    have hone := hb₁.integral_eq_zero_of_image hV hg e (hφ c) (closed c) hL hLV
      (fun i s hs hne => hfL _ fun h' => hne (by rw [h', zero_smul])) hcov₁ hh₁
    have hrest : Integrable (fun x => h x - h₁ x) μ ∧ ∫ x, (h x - h₁ x) ∂μ = 0 := by
      refine ih (fun i hi => hK i (Finset.mem_insert_of_mem hi)) hb₂ (fun i s hs hne => ?_)
        (fun x hx => ?_) fun i s hs => ?_
      · have hx := support i s hs fun h' => hne (by rw [h', smul_zero])
        rw [Finset.set_biUnion_insert] at hx
        refine hx.resolve_left fun ⟨t, ht, hts⟩ => hne ?_
        rw [← hts, hf1 t ht, sub_self, zero_smul]
      · by_cases h' : h x = 0
        · exact hcov₁ x fun h'' => hx (by rw [h', h'', sub_zero])
        · exact hcov x h'
      · rw [mul_sub, hh i s hs, hh₁ i s hs, sub_eq_iff_eq_add']
        have hd := fun {b : ι → E → E [⋀^Fin k]→L[ℝ] ℝ} (hb : IsFormFamily V φ g b) =>
          ((hb.contDiffOn i).contDiffAt ((hV i).mem_nhds hs)).differentiableAt one_ne_zero
        refine Eq.trans (congrArg (fun β => extDeriv β s e) (funext fun u => ?_))
          (congrArg (fun β : E [⋀^Fin (k + 1)]→L[ℝ] ℝ => β e) (extDeriv_add (hd hb₁) (hd hb₂)))
        rw [Pi.add_apply, ← add_smul, add_sub_cancel, one_smul]
    have hadd : h = fun x => h₁ x + (h x - h₁ x) := funext fun x => (add_sub_cancel _ _).symm
    rw [hadd]
    exact ⟨hone.1.add hrest.1, by
      rw [integral_add hone.1 hrest.1, hone.2, hrest.2, add_zero]⟩

end IsFormFamily

/-- **Stokes' theorem for forms with compact support on a parametrised set.** The parametrisations
`φ i` of `S` by open sets differ by `C²` maps with positive determinants, images of compact sets are
closed in each of them, and the forms `b i` of degree one less correspond to each other. If they
vanish outside finitely many images of compact sets, the integral of their derivative is zero. -/
theorem integral_eq_zero_of_extDeriv {E S ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] {μ : Measure S}
    {ν : Measure E} [ν.IsAddHaarMeasure] {k : ℕ} (e : Basis (Fin (k + 1)) ℝ E) {V : ι → Set E}
    {φ : ι → E → S} {g : ι → E → ℝ} (hV : ∀ i, IsOpen (V i))
    (hφ : ∀ i, IsDensityChart μ ν (V i) (φ i) (g i)) (hg : ∀ i, ∀ s ∈ V i, 0 < g i s)
    {b : ι → E → E [⋀^Fin k]→L[ℝ] ℝ} (hb : ∀ i, ContDiffOn ℝ 1 (b i) (V i))
    (change : ∀ i j, ∀ s ∈ V i, ∀ t ∈ V j, φ i s = φ j t → ∃ θ : E → E, θ s = t ∧
      ContDiffAt ℝ 2 θ s ∧ 0 < (fderiv ℝ θ s).det ∧ g i s = (fderiv ℝ θ s).det * g j t ∧
        ∀ᶠ u in 𝓝 s, θ u ∈ V j ∧ φ j (θ u) = φ i u ∧
          b i u = (b j (θ u)).compContinuousLinearMap (fderiv ℝ θ u))
    (closed : ∀ i j, ∀ K ⊆ V i, IsCompact K → ∀ t ∈ V j, φ j t ∉ φ i '' K →
      ∀ᶠ u in 𝓝 t, φ j u ∉ φ i '' K)
    {C : Finset ι} {K : ι → Set E} (hK : ∀ i ∈ C, IsCompact (K i) ∧ K i ⊆ V i)
    (support : ∀ i, ∀ s ∈ V i, b i s ≠ 0 → φ i s ∈ ⋃ c ∈ C, φ c '' K c) {h : S → ℝ}
    (hcov : ∀ x, h x ≠ 0 → ∃ i, ∃ s ∈ V i, φ i s = x)
    (hh : ∀ i, ∀ s ∈ V i, g i s * h (φ i s) = extDeriv (b i) s e) :
    Integrable h μ ∧ ∫ x, h x ∂μ = 0 :=
  IsFormFamily.integral_eq_zero hV hg e hφ closed hK
    ⟨hb, fun i j s t hs ht => change i j s hs t ht⟩ support hcov hh

end FurtherProofs.InstantonKnot
