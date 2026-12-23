/-
Stokes' theorem on metric spaces with smooth parametrisations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ClosedForms
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Stokes' theorem on metric spaces

A metric space has parametrisations by open parts of a vector space, with densities and with forms
of one degree less.  Where two parametrisations meet, one is near each point the other after a map
that has a derivative at this point, and the densities and the forms correspond to each other.  It
is not asked that these maps are smooth, so no partition of unity by smooth functions is at hand:
the proof takes Lipschitz functions and Rademacher's theorem.  If the forms vanish off a compact
set, then the integral of their exterior derivative is zero.

## Main definition

* `FurtherProofs.InstantonKnot.IsFormAtlas V φ g b`: parametrisations `φ i` of open sets `V i`
  with densities `g i` and forms `b i`.

## Main results

* `FurtherProofs.InstantonKnot.integral_mul_extDeriv`: integration by parts for a locally
  Lipschitz function and a form on a vector space.
* `FurtherProofs.InstantonKnot.IsFormAtlas.integral_eq_zero`: Stokes' theorem.
-/

open Set Filter Topology MeasureTheory Module
open scoped ContDiff Manifold NNReal ENNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The product of a covector and a form. -/
def mulForm (l : E →L[ℝ] ℝ) (b : E [⋀^Fin k]→L[ℝ] ℝ) : E [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  .alternatizeUncurryFin (l.smulRight b)

theorem mulForm_apply (l : E →L[ℝ] ℝ) (b : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin (k + 1) → E) :
    mulForm l b v = ∑ i, (-1) ^ i.val * (l (v i) * b (i.removeNth v)) := by
  simp [mulForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem mulForm_comp (l : E →L[ℝ] ℝ) (b : E [⋀^Fin k]→L[ℝ] ℝ) (L : E →L[ℝ] E) :
    mulForm (l ∘L L) (b.compContinuousLinearMap L) = (mulForm l b).compContinuousLinearMap L := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, mulForm_apply, mulForm_apply]
  rfl

/-- Forms of the top degree and linear maps. -/
theorem compContinuousLinearMap_basis (b : E [⋀^Fin k]→L[ℝ] ℝ) (L : E →L[ℝ] E)
    (e : Basis (Fin k) ℝ E) : b.compContinuousLinearMap L e = L.det * b e := by
  have h := congrArg (fun f : E [⋀^Fin k]→ₗ[ℝ] ℝ => f (L ∘ e))
    (b.toAlternatingMap.eq_smul_basis_det e)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine h.trans ?_
  rw [AlternatingMap.smul_apply, smul_eq_mul, mul_comm]
  exact congrArg (· * _) ((e.det_comp _ _).trans (by rw [e.det_self, mul_one]))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
  [ν.IsAddHaarMeasure]

/-- Integration by parts for a Lipschitz function and a form. -/
theorem integral_mul_extDeriv_of_lipschitzWith {ψ : E → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ)
    {b : E → E [⋀^Fin k]→L[ℝ] ℝ} (hb : ContDiff ℝ 1 b) (hs : HasCompactSupport b)
    (e : Basis (Fin (k + 1)) ℝ E) :
    Integrable (fun s => ψ s * extDeriv b s e) ν ∧
      Integrable (fun s => mulForm (fderiv ℝ ψ s) (b s) e) ν ∧
        ∫ s, ψ s * extDeriv b s e ∂ν = -∫ s, mulForm (fderiv ℝ ψ s) (b s) e ∂ν := by
  -- the components of the form
  let f (i : Fin (k + 1)) (s : E) : ℝ := b s (i.removeNth e)
  have hf (i : Fin (k + 1)) : ContDiff ℝ 1 (f i) :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth e)).contDiff.comp hb
  have hfs (i : Fin (k + 1)) : HasCompactSupport (f i) :=
    hs.comp_left (g := fun β : E [⋀^Fin k]→L[ℝ] ℝ => β (i.removeNth e)) rfl
  have h1 (i : Fin (k + 1)) : Integrable (fun s => ψ s * fderiv ℝ (f i) s (e i)) ν :=
    (hψ.continuous.mul (((hf i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      ((HasCompactSupport.fderiv_apply ℝ (hfs i) (e i)).mul_left)
  have h2 (i : Fin (k + 1)) : Integrable (fun s => lineDeriv ℝ ψ s (e i) * f i s) ν := by
    have h := hψ.locallyIntegrable_lineDeriv (μ := ν) (e i)
    simpa using h.integrable_smul_right_of_hasCompactSupport (hf i).continuous (hfs i)
  have h3 (i : Fin (k + 1)) : ∫ s, lineDeriv ℝ ψ s (e i) * f i s ∂ν =
      -∫ s, ψ s * fderiv ℝ (f i) s (e i) ∂ν := by
    obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hfs i) (hf i) one_ne_zero
    rw [hψ.integral_lineDeriv_mul_eq hD (hfs i), ← integral_neg]
    congr 1
    funext s
    rw [((hf i).differentiable one_ne_zero s).lineDeriv_eq_fderiv, map_neg]
    ring
  have h4 : (fun s => ψ s * extDeriv b s e) =
      fun s => ∑ i : Fin (k + 1), (-1) ^ i.val * (ψ s * fderiv ℝ (f i) s (e i)) := by
    funext s
    rw [extDeriv_apply (hb.differentiable one_ne_zero s), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f]
    ring
  have h5 : (fun s => mulForm (fderiv ℝ ψ s) (b s) e) =ᵐ[ν]
      fun s => ∑ i : Fin (k + 1), (-1) ^ i.val * (lineDeriv ℝ ψ s (e i) * f i s) := by
    filter_upwards [hψ.ae_differentiableAt (μ := ν)] with s hs
    rw [mulForm_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hs.lineDeriv_eq_fderiv]
  refine ⟨?_, ?_, ?_⟩
  · rw [h4]
    exact integrable_finsetSum _ fun i _ => (h1 i).const_mul _
  · exact (integrable_finsetSum _ fun i _ => (h2 i).const_mul _).congr h5.symm
  · rw [h4, integral_congr_ae h5, integral_finsetSum _ fun i _ => (h1 i).const_mul _,
      integral_finsetSum _ fun i _ => (h2 i).const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, h3]
    ring

/-- Integration by parts for a locally Lipschitz function and a form. -/
theorem integral_mul_extDeriv {ψ : E → ℝ} (hψ : LocallyLipschitz ψ)
    {b : E → E [⋀^Fin k]→L[ℝ] ℝ} (hb : ContDiff ℝ 1 b) (hs : HasCompactSupport b)
    (e : Basis (Fin (k + 1)) ℝ E) :
    Integrable (fun s => ψ s * extDeriv b s e) ν ∧
      Integrable (fun s => mulForm (fderiv ℝ ψ s) (b s) e) ν ∧
        ∫ s, ψ s * extDeriv b s e ∂ν = -∫ s, mulForm (fderiv ℝ ψ s) (b s) e ∂ν := by
  obtain ⟨L, hL, hbL⟩ := exists_compact_superset hs.isCompact
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hL hψ.locallyLipschitzOn
  obtain ⟨ψ', hψ', hL'⟩ := hC.extend_real
  have h := integral_mul_extDeriv_of_lipschitzWith (ν := ν) hψ' hb hs e
  have h1 (s : E) : ψ' s * extDeriv b s e = ψ s * extDeriv b s e := by
    by_cases hsb : s ∈ tsupport b
    · rw [hL' (interior_subset (hbL hsb))]
    · rw [extDeriv_eq_zero_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hsb)]
      simp
  have h2 (s : E) : mulForm (fderiv ℝ ψ' s) (b s) e = mulForm (fderiv ℝ ψ s) (b s) e := by
    by_cases hsb : s ∈ tsupport b
    · rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem (mem_interior_iff_mem_nhds.1 (hbL hsb))
        fun u hu => (hL' hu).symm)]
    · rw [image_eq_zero_of_notMem_tsupport hsb]
      simp [mulForm_apply]
  simpa only [h1, h2] using h

/-- Rademacher's theorem for locally Lipschitz functions on an open set. -/
theorem measure_not_differentiableAt {V : Set E} (hV : IsOpen V) {f : E → ℝ}
    (hf : LocallyLipschitzOn V f) : ν {s ∈ V | ¬DifferentiableAt ℝ f s} = 0 := by
  refine measure_null_of_locally_null _ fun s hs => ?_
  obtain ⟨C, t, ht, hC⟩ := hf hs.1
  rw [hV.nhdsWithin_eq hs.1] at ht
  have h1 := hC.mono interior_subset |>.ae_differentiableWithinAt_of_mem (μ := ν)
  refine ⟨interior t ∩ {s ∈ V | ¬DifferentiableAt ℝ f s}, inter_mem
    (mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 ht)) self_mem_nhdsWithin, ?_⟩
  refine measure_mono_null (fun u hu => ?_) (ae_iff.1 h1)
  exact fun h => hu.2.2 ((h hu.1).differentiableAt (isOpen_interior.mem_nhds hu.1))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Parametrisations of a metric space, with densities and forms that correspond to each other where
the parametrisations meet. -/
structure IsFormAtlas {S ι : Type*} [PseudoEMetricSpace S] (V : ι → Set E) (φ : ι → E → S)
    (g : ι → E → ℝ) (b : ι → E → E [⋀^Fin k]→L[ℝ] ℝ) : Prop where
  isOpen (i : ι) : IsOpen (V i)
  isOpenEmbedding (i : ι) : IsOpenEmbedding ((V i).domRestrict (φ i))
  locallyLipschitzOn (i : ι) : LocallyLipschitzOn (V i) (φ i)
  pos (i : ι) {s : E} (hs : s ∈ V i) : 0 < g i s
  contDiffOn (i : ι) : ContDiffOn ℝ 1 (b i) (V i)
  change (i j : ι) {s t : E} (hs : s ∈ V i) (ht : t ∈ V j) (h : φ i s = φ j t) :
    ∃ (θ : E → E) (θ' : E →L[ℝ] E), θ s = t ∧ HasFDerivAt θ θ' s ∧
      (∀ᶠ u in 𝓝 s, φ j (θ u) = φ i u) ∧ 0 < θ'.det ∧ g i s = θ'.det * g j t ∧
        b i s = (b j t).compContinuousLinearMap θ'

namespace IsFormAtlas

variable {S ι : Type*} [PseudoEMetricSpace S] {V : ι → Set E} {φ : ι → E → S} {g : ι → E → ℝ}
  {b : ι → E → E [⋀^Fin k]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Differentiability does not depend on the parametrisation. -/
theorem differentiableAt_comp (h : IsFormAtlas V φ g b) {χ : S → ℝ} {i j : ι} {s t : E}
    (hs : s ∈ V i) (ht : t ∈ V j) (hst : φ i s = φ j t) (hd : DifferentiableAt ℝ (χ ∘ φ j) t) :
    DifferentiableAt ℝ (χ ∘ φ i) s := by
  obtain ⟨θ, θ', rfl, hθ, hφ, -⟩ := h.change i j hs ht hst
  exact (hd.comp s hθ.differentiableAt).congr_of_eventuallyEq
    (hφ.mono fun u hu => congrArg χ hu.symm)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The product of the derivative of a function and of the forms changes like the densities. -/
theorem mulForm_div (h : IsFormAtlas V φ g b) (e : Basis (Fin (k + 1)) ℝ E) {χ : S → ℝ} {i j : ι}
    {s t : E} (hs : s ∈ V i) (ht : t ∈ V j) (hst : φ i s = φ j t) :
    mulForm (fderiv ℝ (χ ∘ φ i) s) (b i s) e / g i s =
      mulForm (fderiv ℝ (χ ∘ φ j) t) (b j t) e / g j t := by
  by_cases hd : DifferentiableAt ℝ (χ ∘ φ j) t
  · obtain ⟨θ, θ', rfl, hθ, hφ, hdet, hg, hb⟩ := h.change i j hs ht hst
    have h1 : fderiv ℝ (χ ∘ φ i) s = fderiv ℝ (χ ∘ φ j) (θ s) ∘L θ' :=
      ((hd.hasFDerivAt.comp s hθ).congr_of_eventuallyEq
        (hφ.mono fun u hu => congrArg χ hu.symm)).fderiv
    rw [h1, hb, mulForm_comp, compContinuousLinearMap_basis, hg, mul_div_mul_left _ _ hdet.ne']
  · rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt fun h' =>
      hd (h.differentiableAt_comp ht hs hst.symm h')]
    simp [mulForm_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The product of the derivative of a function and of the forms as a function on the space. -/
theorem exists_mulForm (h : IsFormAtlas V φ g b) (e : Basis (Fin (k + 1)) ℝ E) (χ : S → ℝ) :
    ∃ w : S → ℝ, (∀ x ∉ tsupport χ, w x = 0) ∧
      ∀ i, ∀ s ∈ V i, g i s * w (φ i s) = mulForm (fderiv ℝ (χ ∘ φ i) s) (b i s) e := by
  classical
  let w (x : S) : ℝ := if h : ∃ p : ι × E, p.2 ∈ V p.1 ∧ φ p.1 p.2 = x then
    mulForm (fderiv ℝ (χ ∘ φ h.choose.1) h.choose.2) (b h.choose.1 h.choose.2) e /
      g h.choose.1 h.choose.2 else 0
  have hw (i : ι) (s : E) (hs : s ∈ V i) :
      g i s * w (φ i s) = mulForm (fderiv ℝ (χ ∘ φ i) s) (b i s) e := by
    have h1 : ∃ p : ι × E, p.2 ∈ V p.1 ∧ φ p.1 p.2 = φ i s := ⟨(i, s), hs, rfl⟩
    simp only [w]
    rw [dif_pos h1, h.mulForm_div e h1.choose_spec.1 hs h1.choose_spec.2,
      mul_div_cancel₀ _ (h.pos i hs).ne']
  refine ⟨w, fun x hx => ?_, hw⟩
  by_cases h1 : ∃ p : ι × E, p.2 ∈ V p.1 ∧ φ p.1 p.2 = x
  · obtain ⟨⟨i, s⟩, hs, rfl⟩ := h1
    have h2 : χ ∘ φ i =ᶠ[𝓝 s] fun _ => 0 :=
      (((h.locallyLipschitzOn i).continuousOn.continuousAt ((h.isOpen i).mem_nhds hs)).eventually
        (notMem_tsupport_iff_eventuallyEq.1 hx))
    refine (mul_eq_zero.1 ((hw i s hs).trans ?_)).resolve_left (h.pos i hs).ne'
    rw [h2.fderiv_eq]
    simp [mulForm_apply]
  · exact dif_neg h1

variable [MeasurableSpace S] {μ : Measure S}

/-- Stokes' theorem for the product with a function that vanishes off one parametrised part. -/
theorem integral_mul_eq (h : IsFormAtlas V φ g b) (e : Basis (Fin (k + 1)) ℝ E) {c : ι}
    (hφ : IsDensityChart μ ν (V c) (φ c) (g c)) {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V c)
    {χ : S → ℝ} {C : ℝ≥0} (hχ : LipschitzWith C χ) (hs : tsupport χ ⊆ φ c '' K) {f w : S → ℝ}
    (hf : ∀ s ∈ V c, g c s * f (φ c s) = extDeriv (b c) s e) (hw0 : ∀ x ∉ tsupport χ, w x = 0)
    (hw : ∀ s ∈ V c, g c s * w (φ c s) = mulForm (fderiv ℝ (χ ∘ φ c) s) (b c s) e) :
    Integrable (fun x => χ x * f x) μ ∧ Integrable w μ ∧
      ∫ x, χ x * f x ∂μ = -∫ x, w x ∂μ := by
  classical
  have hV := h.isOpen c
  have hinj : InjOn (φ c) (V c) := injOn_iff_injective.2 (h.isOpenEmbedding c).injective
  have hχ0 {s : E} (hsV : s ∈ V c) (hsK : s ∉ K) : χ (φ c s) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => by
      obtain ⟨t, ht, hts⟩ := hs h'
      exact hsK (hinj (hKV ht) hsV hts ▸ ht)
  -- the function in the parametrisation
  set ψ := (V c).indicator (χ ∘ φ c)
  have hψV {s : E} (hsV : s ∈ V c) : ψ =ᶠ[𝓝 s] χ ∘ φ c :=
    eventually_of_mem (hV.mem_nhds hsV) fun u hu => indicator_of_mem hu _
  have hψ0 {s : E} (hsK : s ∉ K) : ψ s = 0 := by
    by_cases hsV : s ∈ V c
    · exact (indicator_of_mem hsV _).trans (hχ0 hsV hsK)
    · exact indicator_of_notMem hsV _
  have hψ : LocallyLipschitz ψ := fun s => by
    by_cases hsV : s ∈ V c
    · obtain ⟨D, t, ht, hD⟩ := h.locallyLipschitzOn c hsV
      rw [hV.nhdsWithin_eq hsV] at ht
      refine ⟨C * D, t ∩ V c, inter_mem ht (hV.mem_nhds hsV), fun u hu v hv => ?_⟩
      rw [show ψ u = χ (φ c u) from indicator_of_mem hu.2 _,
        show ψ v = χ (φ c v) from indicator_of_mem hv.2 _]
      exact hχ.comp_lipschitzOnWith hD hu.1 hv.1
    · exact ⟨0, Kᶜ, hK.isClosed.isOpen_compl.mem_nhds fun h' => hsV (hKV h'), fun u hu v hv => by
        simp [hψ0 hu, hψ0 hv]⟩
  -- the form cut off
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  obtain ⟨L', hL', hLL', hLV'⟩ := exists_compact_between hL hV hLV
  obtain ⟨η, hη₀, hη₁, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E) (n := 1)
    isOpen_interior.isClosed_compl hL.isClosed (disjoint_compl_left_iff_subset.2 hLL')
  set β : E → E [⋀^Fin k]→L[ℝ] ℝ := fun s => η s • b c s
  have hβ0 : ∀ s ∉ L', β s = 0 := fun s hsL => by
    rw [show β s = η s • b c s from rfl, show η s = 0 from hη₀ fun h' => hsL (interior_subset h'),
      zero_smul]
  have hβK {s : E} (hsK : s ∈ K) : β =ᶠ[𝓝 s] b c :=
    eventually_of_mem (mem_interior_iff_mem_nhds.1 (hKL hsK)) fun u hu => by
      rw [show β u = η u • b c u from rfl, show η u = 1 from hη₁ hu, one_smul]
  have hβ : ContDiff ℝ 1 β := by
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    by_cases hsV : s ∈ V c
    · exact η.contMDiff.contDiff.contDiffAt.smul ((h.contDiffOn c).contDiffAt (hV.mem_nhds hsV))
    · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        (hL'.isClosed.isOpen_compl.mem_nhds fun h => hsV (hLV' h)) hβ0)
  obtain ⟨h1, h2, h3⟩ := integral_mul_extDeriv (ν := ν) hψ hβ (.intro hL' hβ0) e
  have hψ' {s : E} (hsK : s ∉ K) : fderiv ℝ ψ s = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => 0)
      (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hsK) fun u hu => hψ0 hu)]
    simp
  have h4 := hφ.integral_eq h1 (f := fun x => χ x * f x)
    (fun s hsV => by rw [hψ0 fun h' => hsV (hKV h'), zero_mul])
    (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => hx (image_mono hKV (hs h')), zero_mul])
    fun s hsV => by
      rw [mul_left_comm, hf s hsV]
      by_cases hsK : s ∈ K
      · rw [(hβK hsK).extDeriv_eq, show ψ s = χ (φ c s) from indicator_of_mem hsV _]
      · rw [hψ0 hsK, hχ0 hsV hsK, zero_mul, zero_mul]
  have h5 := hφ.integral_eq h2 (f := w)
    (fun s hsV => by
      rw [hψ' fun h' => hsV (hKV h')]
      simp [mulForm_apply])
    (fun x hx => hw0 x fun h' => hx (image_mono hKV (hs h')))
    fun s hsV => by
      rw [hw s hsV, ← (hψV hsV).fderiv_eq]
      by_cases hsK : s ∈ K
      · rw [(hβK hsK).eq_of_nhds]
      · rw [hψ' hsK]
        simp [mulForm_apply]
  exact ⟨h4.1, h5.1, by rw [h4.2, h5.2, h3]⟩

omit [MeasurableSpace S] in
/-- Finitely many functions with values in `[0, 1]` give summands of a function which is `1` where
one of them is. -/
theorem exists_partition {α : Type*} (J : Finset α) {f : α → S → ℝ}
    (hf : ∀ a ∈ J, ∃ C, LipschitzWith C (f a)) (h0 : ∀ a x, 0 ≤ f a x) (h1 : ∀ a x, f a x ≤ 1) :
    ∃ χ : α → S → ℝ, (∀ a ∈ J, ∃ C, LipschitzWith C (χ a)) ∧ (∀ a x, f a x = 0 → χ a x = 0) ∧
      ∀ x, (∃ a ∈ J, f a x = 1) → ∑ a ∈ J, χ a x = 1 := by
  classical
  suffices h : ∃ χ : α → S → ℝ, (∀ a ∈ J, ∃ C, LipschitzWith C (χ a)) ∧
      (∀ a x, f a x = 0 → χ a x = 0) ∧ ∃ m : S → ℝ, (∃ C, LipschitzWith C m) ∧
        (∀ x, 0 ≤ m x ∧ m x ≤ 1 ∧ ((∃ a ∈ J, f a x = 1) → m x = 1)) ∧
          ∀ x, ∑ a ∈ J, χ a x = m x by
    obtain ⟨χ, h1, h2, m, -, h3, h4⟩ := h
    exact ⟨χ, h1, h2, fun x hx => (h4 x).trans ((h3 x).2.2 hx)⟩
  induction J using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, 0, ⟨0, LipschitzWith.const 0⟩, by simp, by simp⟩
  | insert a J ha ih =>
    obtain ⟨χ, hχ, hχ0, m, ⟨C, hC⟩, hm, hsum⟩ :=
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    obtain ⟨D, hD⟩ := hf a (Finset.mem_insert_self a J)
    have hmax := hD.max hC
    refine ⟨Function.update χ a fun x => max (f a x) (m x) - m x, fun b hb => ?_, fun b x hb => ?_,
      fun x => max (f a x) (m x), ⟨_, hmax⟩, fun x => ?_, fun x => ?_⟩
    · by_cases hba : b = a
      · subst hba
        rw [Function.update_self]
        exact ⟨_, hmax.sub hC⟩
      · rw [Function.update_of_ne hba]
        exact hχ b (Finset.mem_of_mem_insert_of_ne hb hba)
    · by_cases hba : b = a
      · subst hba
        rw [Function.update_self, hb, max_eq_right (hm x).1, sub_self]
      · rw [Function.update_of_ne hba, hχ0 b x hb]
    · refine ⟨le_max_of_le_left (h0 a x), max_le (h1 a x) (hm x).2.1, fun ⟨b, hb, hbx⟩ => ?_⟩
      beta_reduce
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [hbx, max_eq_left (hm x).2.1]
      · rw [(hm x).2.2 ⟨b, hb, hbx⟩, max_eq_right (h1 a x)]
    · have h2 : ∀ b ∈ J, Function.update χ a (fun x => max (f a x) (m x) - m x) b x = χ b x :=
        fun b hb => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hb ha)]
      rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl h2, hsum, sub_add_cancel]

/-- **Stokes' theorem** for forms with compact support on a metric space with parametrisations. -/
theorem integral_eq_zero (h : IsFormAtlas V φ g b) (e : Basis (Fin (k + 1)) ℝ E)
    (hφ : ∀ i, IsDensityChart μ ν (V i) (φ i) (g i)) {C : Set S} (hC : IsCompact C)
    (hcov : ∀ x ∈ C, ∃ i, ∃ s ∈ V i, φ i s = x) (h0 : ∀ i, ∀ s ∈ V i, φ i s ∉ C → b i s = 0)
    {f : S → ℝ} (hf0 : ∀ x ∉ C, f x = 0)
    (hf : ∀ i, ∀ s ∈ V i, g i s * f (φ i s) = extDeriv (b i) s e) :
    Integrable f μ ∧ ∫ x, f x ∂μ = 0 := by
  classical
  -- small parametrised balls
  have h1 (x : C) : ∃ (i : ι) (K : Set E) (r : ℝ), IsCompact K ∧ K ⊆ V i ∧ 0 < r ∧
      Metric.closedEBall (x : S) (ENNReal.ofReal (2 * r)) ⊆ φ i '' K := by
    obtain ⟨i, s, hs, hx⟩ := hcov x x.2
    obtain ⟨K, hK, hsK, hKV⟩ := exists_compact_subset (h.isOpen i) hs
    have h2 : φ i '' interior K ∈ 𝓝 (x : S) := by
      have h3 := (h.isOpenEmbedding i).isOpenMap (Subtype.val ⁻¹' interior K)
        (isOpen_interior.preimage continuous_subtype_val)
      rw [← hx]
      refine mem_of_superset (h3.mem_nhds ⟨⟨s, hs⟩, hsK, rfl⟩) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedEBall.mem_iff.1 h2
    have h4 : min r 1 ≠ ⊤ := (min_le_right r 1).trans_lt ENNReal.one_lt_top |>.ne
    refine ⟨i, K, (min r 1).toReal / 2, hK, hKV,
      half_pos (ENNReal.toReal_pos (lt_min hr one_pos).ne' h4), ?_⟩
    rw [mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal h4]
    exact (Metric.closedEBall_subset_closedEBall (min_le_left r 1)).trans
      (hball.trans (image_mono interior_subset))
  choose i K r hK hKV hr hball using h1
  -- functions that are `1` on balls
  let B (x : C) : Set S := Metric.eball x (ENNReal.ofReal (r x))
  let F (x : C) (y : S) : ℝ := thickenedIndicator (hr x) (B x) y
  have hF1 (x : C) (y : S) (hy : y ∈ B x) : F x y = 1 := by
    simp only [F]
    rw [thickenedIndicator_one (hr x) (B x) hy, NNReal.coe_one]
  have hF0 (x : C) : tsupport (F x) ⊆ φ (i x) '' K x := by
    refine (closure_minimal (fun y hy => ?_) Metric.isClosed_closedEBall).trans (hball x)
    by_contra h2
    refine hy ?_
    simp only [F]
    rw [thickenedIndicator_zero (hr x) (B x) fun h3 => h2 ?_, NNReal.coe_zero]
    obtain ⟨z, hz, hyz⟩ := (Metric.mem_thickening_iff_exists_edist_lt _ _).1 h3
    rw [two_mul, ENNReal.ofReal_add (hr x).le (hr x).le]
    exact (edist_triangle y z x).trans (add_le_add hyz.le (le_of_lt hz))
  have hFlip (x : C) : ∃ D, LipschitzWith D (F x) := ⟨_, NNReal.isometry_coe.lipschitz.comp
    (lipschitzWith_thickenedIndicator (hr x) (B x))⟩
  obtain ⟨J, hJ⟩ := hC.elim_finite_subcover B (fun x => Metric.isOpen_eball) fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_eball_self (ENNReal.ofReal_pos.2 (hr ⟨x, hx⟩))⟩
  obtain ⟨χ, hχ, hχ0, hχ1⟩ := exists_partition J (fun x _ => hFlip x)
    (fun x y => NNReal.coe_nonneg _) fun x y => by
      exact_mod_cast thickenedIndicator_le_one (hr x) (B x) y
  have hs (x : C) : tsupport (χ x) ⊆ φ (i x) '' K x :=
    (closure_mono (Function.support_subset_iff'.2 fun y hy =>
      hχ0 x y (Function.notMem_support.1 hy))).trans (hF0 x)
  choose w hw0 hw using fun x : C => h.exists_mulForm e (χ x)
  have h2 (x : C) (hx : x ∈ J) : Integrable (fun y => χ x y * f y) μ ∧ Integrable (w x) μ ∧
      ∫ y, χ x y * f y ∂μ = -∫ y, w x y ∂μ := by
    obtain ⟨D, hD⟩ := hχ x hx
    exact h.integral_mul_eq e (hφ (i x)) (hK x) (hKV x) hD (hs x) (hf (i x)) (hw0 x) (hw x (i x))
  -- the derivatives of the functions cancel
  let N (j : ι) : Set E := {s ∈ V j | ∃ x ∈ J, ¬DifferentiableAt ℝ (χ x ∘ φ j) s}
  have hN (j : ι) : μ (φ j '' N j) = 0 := by
    have h3 : ν (N j) = 0 := by
      refine measure_mono_null (t := ⋃ x ∈ J, {s ∈ V j | ¬DifferentiableAt ℝ (χ x ∘ φ j) s})
        (fun s ⟨hs, x, hx, hsx⟩ => mem_iUnion₂.2 ⟨x, hx, hs, hsx⟩)
        ((measure_biUnion_null_iff J.countable_toSet).2 fun x hx => ?_)
      obtain ⟨D, hD⟩ := hχ x hx
      refine measure_not_differentiableAt (h.isOpen j) fun s hs => ?_
      obtain ⟨D', t, ht, hD'⟩ := h.locallyLipschitzOn j hs
      exact ⟨D * D', t, ht, hD.comp_lipschitzOnWith hD'⟩
    have h4 : N j ⊆ toMeasurable ν (N j) ∩ V j :=
      subset_inter (subset_toMeasurable ν _) fun s hs => hs.1
    refine measure_mono_null (image_mono h4) ?_
    rw [(hφ j).measure_image ((measurableSet_toMeasurable ν _).inter (h.isOpen j).measurableSet)
      inter_subset_right]
    exact setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_left
      ((measure_toMeasurable _).trans h3))
  have h3 : ∀ᵐ y ∂μ, ∑ x ∈ J, w x y = 0 := by
    refine measure_mono_null (t := ⋃ x ∈ J, φ (i x) '' N (i x)) (fun y hy => ?_)
      ((measure_biUnion_null_iff J.countable_toSet).2 fun x _ => hN (i x))
    obtain ⟨x, hx, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨s, hsK, rfl⟩ := hs x (not_imp_comm.1 (hw0 x y) hxy)
    have hsV := hKV x hsK
    refine mem_iUnion₂.2 ⟨x, hx, s, ⟨hsV, ?_⟩, rfl⟩
    by_contra! hd
    refine hy ((mul_eq_zero.1 (?_ : g (i x) s * ∑ z ∈ J, w z (φ (i x) s) = 0)).resolve_left
      (h.pos _ hsV).ne')
    rw [Finset.mul_sum, Finset.sum_congr rfl fun z _ => hw z (i x) s hsV]
    by_cases hsC : φ (i x) s ∈ C
    · have h4 : ∑ z ∈ J, fderiv ℝ (χ z ∘ φ (i x)) s = 0 := by
        rw [← fderiv_fun_sum hd]
        have h5 : (fun u => ∑ z ∈ J, (χ z ∘ φ (i x)) u) =ᶠ[𝓝 s] fun _ => 1 := by
          have h6 : ⋃ z ∈ J, B z ∈ 𝓝 (φ (i x) s) :=
            (isOpen_biUnion fun z _ => Metric.isOpen_eball).mem_nhds (hJ hsC)
          filter_upwards [((h.locallyLipschitzOn (i x)).continuousOn.continuousAt
            ((h.isOpen (i x)).mem_nhds hsV)).eventually h6] with u hu
          obtain ⟨z, hz, huz⟩ := mem_iUnion₂.1 hu
          exact hχ1 _ ⟨z, hz, hF1 z _ huz⟩
        rw [h5.fderiv_eq]
        simp
      have h5 (v : E) : ∑ z ∈ J, fderiv ℝ (χ z ∘ φ (i x)) s v = 0 := by
        rw [← sum_apply, h4, zero_apply]
      simp only [mulForm_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, h5, zero_mul, mul_zero]
    · rw [h0 _ s hsV hsC]
      simp [mulForm_apply]
  -- the sum
  have h4 : f = fun y => ∑ x ∈ J, χ x y * f y := by
    funext y
    by_cases hy : y ∈ C
    · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hJ hy)
      rw [← Finset.sum_mul, hχ1 y ⟨z, hz, hF1 z y hyz⟩, one_mul]
    · simp [hf0 y hy]
  rw [h4]
  refine ⟨integrable_finsetSum _ fun x hx => (h2 x hx).1, ?_⟩
  rw [integral_finsetSum _ fun x hx => (h2 x hx).1, Finset.sum_congr rfl fun x hx => (h2 x hx).2.2,
    Finset.sum_neg_distrib, ← integral_finsetSum _ fun x hx => (h2 x hx).2.1,
    integral_eq_zero_of_ae h3, neg_zero]

end IsFormAtlas

end FurtherProofs.InstantonKnot
