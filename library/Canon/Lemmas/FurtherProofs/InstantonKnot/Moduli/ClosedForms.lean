/-
The integral of a closed form over a family of closed manifolds.
-/
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Stokes

/-!
# Closed forms on families of closed manifolds

Spaces of solutions `S s` depend on a real parameter `s`, and so do their parametrisations. The
integral over `S s` of a form on the whole family has as its derivative the integral of the exterior
derivative.

## Main results

* `FurtherProofs.InstantonKnot.hasDerivAt_integral_form`: the derivative of the integral of a form
  over the parallel copies of a vector space.
* `FurtherProofs.InstantonKnot.integral_eq_of_extDeriv_eq_zero`: the integral of a closed form
  does not change.
-/

open MeasureTheory Set Filter Module
open scoped Topology

namespace FurtherProofs.InstantonKnot

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The basis of `ℝ × E` with the direction of the line in front. -/
noncomputable def parameterBasis (e : Basis (Fin k) ℝ E) : Basis (Fin (k + 1)) ℝ (ℝ × E) :=
  ((Basis.singleton Unit ℝ).prod e).reindex
    ((Equiv.sumComm _ _).trans ((Equiv.optionEquivSumPUnit _).symm.trans (finSuccEquiv k).symm))

theorem coe_parameterBasis (e : Basis (Fin k) ℝ E) :
    ⇑(parameterBasis e) = Fin.cons (1, 0) fun m => (0, e m) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [parameterBasis]

variable [FiniteDimensional ℝ E]

/-- The determinant of a map which keeps the first coordinate. -/
private theorem det_fst_prod (L : ℝ × E →L[ℝ] E) :
    ((ContinuousLinearMap.fst ℝ ℝ E).prod L).det = (L ∘L .inr ℝ ℝ E).det := by
  classical
  let b := finBasis ℝ E
  let c := (Basis.singleton Unit ℝ).prod b
  have h : LinearMap.toMatrix c c ((ContinuousLinearMap.fst ℝ ℝ E).prod L) =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix (Basis.singleton Unit ℝ) b (L ∘L .inl ℝ ℝ E))
        (LinearMap.toMatrix b b (L ∘L .inr ℝ ℝ E)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [LinearMap.toMatrix_apply, c]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix c, h, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, LinearMap.det_toMatrix]

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private theorem hasCompactSupport_slice {F : Type*} [Zero F] {f : ℝ × E → F}
    (hs : HasCompactSupport f) (s : ℝ) : HasCompactSupport fun u => f (s, u) :=
  .intro (hs.isCompact.image continuous_snd) fun u hu => by
    by_contra h
    exact hu ⟨(s, u), subset_tsupport f h, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Differentiation under the integral sign. -/
private theorem hasDerivAt_integral {f : ℝ × E → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (s : ℝ) :
    HasDerivAt (fun s => ∫ u, f (s, u) ∂ν) (∫ u, fderiv ℝ f (s, u) (1, 0) ∂ν) s := by
  have hd : Continuous fun z => fderiv ℝ f z (1, 0) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hd.bounded_above_of_compact_support (hs.fderiv_apply ℝ _)
  have hK : IsCompact (Prod.snd '' tsupport f) := hs.isCompact.image continuous_snd
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s u => f (s, u))
    (F' := fun s u => fderiv ℝ f (s, u) (1, 0))
    (bound := (Prod.snd '' tsupport f).indicator fun _ => C) univ_mem
    (.of_forall fun s => (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
    ((hf.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
      (hasCompactSupport_slice hs s)) (hd.comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun u t _ => ?_) ((integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne)) (.of_forall fun u t _ => ?_)).2
  · by_cases hu : u ∈ Prod.snd '' tsupport f
    · rw [indicator_of_mem hu]
      exact hC _
    · have h0 : fderiv ℝ f (t, u) (1, 0) = 0 := by
        by_contra h
        exact hu ⟨(t, u), tsupport_fderiv_subset ℝ (subset_tsupport _ fun h' => h (by
          rw [h', zero_apply])), rfl⟩
      rw [indicator_of_notMem hu, h0, norm_zero]
  · exact (hf.differentiable one_ne_zero (t, u)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))

/-- The integral of a derivative. -/
private theorem integral_fderiv_eq_zero {f : ℝ × E → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (s : ℝ) (v : E) : ∫ u, fderiv ℝ f (s, u) (0, v) ∂ν = 0 := by
  refine (integral_congr_ae (.of_forall fun u => ?_)).trans
    (AngularForm.integral_fderiv_apply_eq_zero (μ := ν) (h := fun u => f (s, u))
      (hf.comp (by fun_prop)) (hasCompactSupport_slice hs s) v)
  have h := (hf.differentiable one_ne_zero (s, u)).hasFDerivAt.comp u
    ((hasFDerivAt_const s u).prodMk (hasFDerivAt_id u))
  exact (congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv).symm

/-- **The derivative of the integral of a form** over the parallel copies of a vector space. -/
theorem hasDerivAt_integral_form {γ : ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] ℝ} (hγ : ContDiff ℝ 1 γ)
    (hs : HasCompactSupport γ) (e : Basis (Fin k) ℝ E) (s : ℝ) :
    HasDerivAt (fun s => ∫ u, γ (s, u) (fun m => (0, e m)) ∂ν)
      (∫ u, extDeriv γ (s, u) (parameterBasis e) ∂ν) s := by
  have hf : ∀ w, ContDiff ℝ 1 fun z => γ z w := fun w =>
    (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ w).contDiff.comp hγ
  have hfs : ∀ w, HasCompactSupport fun z => γ z w := fun w =>
    hs.mono fun z hz h0 => hz (by simp [h0])
  have hi : ∀ w v, Integrable (fun u => fderiv ℝ (fun z => γ z w) (s, u) v) ν := fun w v =>
    (((hf w).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.comp
      (by fun_prop : Continuous fun u => (s, u))).integrable_of_hasCompactSupport
        (hasCompactSupport_slice ((hfs w).fderiv_apply ℝ v) s)
  convert hasDerivAt_integral (ν := ν) (hf fun m => (0, e m)) (hfs _) s using 1
  have hd : ∀ u, extDeriv γ (s, u) (parameterBasis e) =
      fderiv ℝ (fun z => γ z fun m => (0, e m)) (s, u) (1, 0) + ∑ i : Fin k, (-1) ^ (i.succ : ℕ) *
        fderiv ℝ (fun z => γ z (i.succ.removeNth (parameterBasis e))) (s, u) (0, e i) := fun u => by
    rw [extDeriv_apply (hγ.differentiable one_ne_zero _), Fin.sum_univ_succ, coe_parameterBasis]
    simp
  simp only [hd]
  rw [integral_add (hi _ _) (integrable_finsetSum _ fun i _ => (hi _ _).const_mul _),
    integral_finsetSum _ fun i _ => (hi _ _).const_mul _, add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_fderiv_eq_zero (hf _) (hfs _), mul_zero]

end Product

/-- The integral of a function which vanishes outside a parametrised part. -/
theorem IsDensityChart.integral_eq {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    {μ : Measure S} {ν : Measure E} {V : Set E} {φ : E → S} {g : E → ℝ}
    (hφ : IsDensityChart μ ν V φ g) {f : S → ℝ} {γ : E → ℝ} (hγ : Integrable γ ν)
    (hγ0 : ∀ u ∉ V, γ u = 0) (h0 : ∀ x ∉ φ '' V, f x = 0) (hf : ∀ u ∈ V, g u * f (φ u) = γ u) :
    Integrable f μ ∧ ∫ x, f x ∂μ = ∫ u, γ u ∂ν := by
  have hVm := hφ.measurableSet
  constructor
  · refine (integrableOn_iff_integrable_of_support_subset (s := φ '' V) fun x hx => ?_).1
      ((hφ.integrableOn_image_iff hVm subset_rfl f).2
        (hγ.integrableOn.congr_fun (fun u hu => (hf u hu).symm) hVm))
    by_contra h'
    exact hx (h0 x h')
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      hφ.setIntegral_image hVm subset_rfl f, setIntegral_congr_fun hVm hf,
      setIntegral_eq_integral_of_forall_compl_eq_zero hγ0]

section Total

variable {E ι : Type*} {S : ℝ → Type*} {φ : ι → ∀ s, E → S s}

/-- The parametrisations of all members of a family. -/
private def total (φ : ι → ∀ s, E → S s) (i : ι) (z : ℝ × E) : Σ s, S s := ⟨z.1, φ i z.1 z.2⟩

private theorem total_eq {i j : ι} {z w : ℝ × E} (h : total φ i z = total φ j w) :
    z.1 = w.1 ∧ φ i w.1 z.2 = φ j w.1 w.2 := by
  obtain ⟨s, u⟩ := z
  obtain ⟨t, v⟩ := w
  obtain rfl : s = t := congrArg Sigma.fst h
  exact ⟨rfl, eq_of_heq (Sigma.mk.inj h).2⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
  {V : ι → Set (ℝ × E)} {g : ι → ℝ × E → ℝ} {b : ι → ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] ℝ}

private theorem isFormFamily_total (hb : ∀ i, ContDiffOn ℝ 1 (b i) (V i))
    (change : ∀ i j s u u', (s, u) ∈ V i → (s, u') ∈ V j → φ i s u = φ j s u' → ∃ θ : ℝ × E → E,
      θ (s, u) = u' ∧ ContDiffAt ℝ 2 θ (s, u) ∧ 0 < (fderiv ℝ (fun v => θ (s, v)) u).det ∧
        g i (s, u) = (fderiv ℝ (fun v => θ (s, v)) u).det * g j (s, u') ∧
          ∀ᶠ z in 𝓝 (s, u), (z.1, θ z) ∈ V j ∧ φ j z.1 (θ z) = φ i z.1 z.2 ∧
            b i z = (b j (z.1, θ z)).compContinuousLinearMap (fderiv ℝ (fun z => (z.1, θ z)) z)) :
    IsFormFamily V (total φ) g b where
  contDiffOn := hb
  change i j s t hs ht h := by
    obtain ⟨s, u⟩ := s
    obtain ⟨t, u'⟩ := t
    obtain ⟨h0, h1⟩ := total_eq h
    obtain rfl : s = t := h0
    obtain ⟨θ, rfl, h2, h3, h4, h5⟩ := change i j s u u' hs ht h1
    have h6 : (fderiv ℝ (fun z : ℝ × E => (z.1, θ z)) (s, u)).det =
        (fderiv ℝ (fun v => θ (s, v)) u).det := by
      have h7 := (h2.differentiableAt two_ne_zero).hasFDerivAt
      rw [(hasFDerivAt_fst.prodMk h7).fderiv, det_fst_prod]
      exact congrArg _ (h7.comp u (hasFDerivAt_prodMk_right s u)).fderiv.symm
    exact ⟨fun z => (z.1, θ z), rfl, contDiffAt_fst.prodMk h2, h6 ▸ h3, h6 ▸ h4,
      h5.mono fun z hz => ⟨hz.1, Sigma.ext rfl (heq_of_eq hz.2.1), hz.2.2⟩⟩

variable [MeasurableSpace E] [BorelSpace E] [∀ s, MeasurableSpace (S s)]
  {μ : ∀ s, Measure (S s)} {ν : Measure E} [ν.IsAddHaarMeasure]

/-- The integral of `h` over the members of the family has the integral of the exterior derivative
of `b` as its derivative. -/
private def Varies (μ : ∀ s, Measure (S s)) (V : ι → Set (ℝ × E)) (φ : ι → ∀ s, E → S s)
    (g : ι → ℝ × E → ℝ) (e : Basis (Fin k) ℝ E) (b : ι → ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] ℝ)
    (h : (Σ s, S s) → ℝ) : Prop :=
  ∃ H : (Σ s, S s) → ℝ,
    (∀ i, ∀ z ∈ V i, g i z * H (total φ i z) = extDeriv (b i) z (parameterBasis e)) ∧
      ∀ s, Integrable (fun x => h ⟨s, x⟩) (μ s) ∧ Integrable (fun x => H ⟨s, x⟩) (μ s) ∧
        HasDerivAt (fun s => ∫ x, h ⟨s, x⟩ ∂μ s) (∫ x, H ⟨s, x⟩ ∂μ s) s

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem Varies.add {e : Basis (Fin k) ℝ E} {b b' : ι → ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] ℝ}
    {h h' : (Σ s, S s) → ℝ} (H : Varies μ V φ g e b h) (H' : Varies μ V φ g e b' h')
    (hb : ∀ i, ∀ z ∈ V i, DifferentiableAt ℝ (b i) z)
    (hb' : ∀ i, ∀ z ∈ V i, DifferentiableAt ℝ (b' i) z) :
    Varies μ V φ g e (fun i z => b i z + b' i z) fun x => h x + h' x := by
  obtain ⟨F, h1, h2⟩ := H
  obtain ⟨F', h1', h2'⟩ := H'
  refine ⟨fun x => F x + F' x, fun i z hz => ?_, fun s => ⟨(h2 s).1.add (h2' s).1,
    (h2 s).2.1.add (h2' s).2.1, ?_⟩⟩
  · rw [mul_add, h1 i z hz, h1' i z hz]
    exact (congrArg (fun β : (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℝ => β (parameterBasis e))
      (extDeriv_add (hb i z hz) (hb' i z hz))).symm
  · rw [integral_add (h2 s).2.1 (h2' s).2.1]
    exact ((h2 s).2.2.add (h2' s).2.2).congr_of_eventuallyEq
      (.of_forall fun t => integral_add (h2 t).1 (h2' t).1)

/-- The integral of a form with support in one parametrised part. -/
private theorem varies_of_image (hB : IsFormFamily V (total φ) g b) (hV : ∀ i, IsOpen (V i))
    (hg : ∀ i, ∀ z ∈ V i, 0 < g i z) (e : Basis (Fin k) ℝ E) {c : ι}
    (hφ : ∀ s, IsDensityChart (μ s) ν {u | (s, u) ∈ V c} (φ c s) fun u => g c (s, u))
    (hc : InjOn (total φ c) (V c))
    (closed : ∀ j, ∀ K ⊆ V c, IsCompact K → ∀ z ∈ V j, total φ j z ∉ total φ c '' K →
      ∀ᶠ w in 𝓝 z, total φ j w ∉ total φ c '' K)
    {K : Set (ℝ × E)} (hK : IsCompact K) (hKV : K ⊆ V c) {h : (Σ s, S s) → ℝ}
    (support : ∀ i, ∀ z ∈ V i, b i z ≠ 0 → total φ i z ∈ total φ c '' K)
    (h0 : ∀ x ∉ total φ c '' V c, h x = 0)
    (hh : ∀ i, ∀ z ∈ V i, g i z * h (total φ i z) = b i z fun m => (0, e m)) :
    Varies μ V φ g e b h := by
  obtain ⟨H, hcov, hH⟩ := hB.exists_density hV hg (parameterBasis e)
  -- the function vanishes off the image
  have hH0 : ∀ x ∉ total φ c '' V c, H x = 0 := fun x hx => by
    by_contra hne
    obtain ⟨i, z, hz, rfl⟩ := hcov x hne
    have hd : extDeriv (b i) z = 0 := by
      refine extDeriv_eq_zero_of_eventuallyEq ?_
      filter_upwards [closed i K hKV hK z hz fun h' => hx (image_mono hKV h'),
        (hV i).mem_nhds hz] with w hw hw'
      by_contra h'
      exact hw (support i w hw' h')
    exact hne ((mul_eq_zero.1 ((hH i z hz).trans (by rw [hd]; rfl))).resolve_left (hg i z hz).ne')
  -- the form extended by zero
  set γ := (V c).indicator (b c)
  have hγ0 : ∀ z ∉ K, γ z = 0 := fun z hz => by
    by_cases hzV : z ∈ V c
    · rw [show γ z = b c z from indicator_of_mem hzV _]
      by_contra h'
      obtain ⟨w, hw, hwz⟩ := support c z hzV h'
      exact hz (hc (hKV hw) hzV hwz ▸ hw)
    · exact indicator_of_notMem hzV _
  have hγV : ∀ z ∈ V c, γ =ᶠ[𝓝 z] b c := fun z hz =>
    eventually_of_mem ((hV c).mem_nhds hz) fun w hw => indicator_of_mem hw _
  have hγ : ContDiff ℝ 1 γ := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ V c
    · exact ((hB.contDiffOn c).contDiffAt ((hV c).mem_nhds hz)).congr_of_eventuallyEq (hγV z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        (hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKV h)) hγ0)
  have hd0 : ∀ z ∉ K, extDeriv γ z = 0 := fun z hz => extDeriv_eq_zero_of_eventuallyEq
    (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hz) hγ0)
  -- integrals over the members of the family
  have hint : ∀ {f : (Σ s, S s) → ℝ} {β : ℝ × E → ℝ} (_ : Continuous β) (_ : ∀ z ∉ K, β z = 0)
      (_ : ∀ x ∉ total φ c '' V c, f x = 0) (_ : ∀ z ∈ V c, g c z * f (total φ c z) = β z) (s : ℝ),
      Integrable (fun x => f ⟨s, x⟩) (μ s) ∧ ∫ x, f ⟨s, x⟩ ∂μ s = ∫ u, β (s, u) ∂ν :=
    fun {f β} hβ hβ0 hf0 hf s => (hφ s).integral_eq ((hβ.comp (by fun_prop :
      Continuous fun u => (s, u))).integrable_of_hasCompactSupport (.intro
        (hK.image continuous_snd) fun u hu => hβ0 _ fun h => hu ⟨_, h, rfl⟩))
      (fun u hu => hβ0 _ fun h => hu (hKV h))
      (fun x hx => hf0 _ fun ⟨z, hz, hzx⟩ => hx (by
        obtain ⟨t, u⟩ := z
        obtain rfl : t = s := congrArg Sigma.fst hzx
        exact ⟨u, hz, eq_of_heq (Sigma.mk.inj hzx).2⟩)) fun u hu => hf _ hu
  have h1 := hint (f := h) (β := fun z => γ z fun m => (0, e m))
    ((ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ _).continuous.comp hγ.continuous)
    (fun z hz => by rw [hγ0 z hz]; rfl) h0 fun z hz => by
      rw [hh c z hz, (hγV z hz).eq_of_nhds]
  have h2 := hint (f := H) (β := fun z => extDeriv γ z (parameterBasis e))
    ((ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ _).continuous.comp
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℝ × E) ℝ).continuous.comp
        (hγ.continuous_fderiv one_ne_zero)))
    (fun z hz => by rw [hd0 z hz]; rfl) hH0 fun z hz => by
      rw [hH c z hz, (hγV z hz).extDeriv_eq]
  refine ⟨H, hH, fun s => ⟨(h1 s).1, (h2 s).1, ?_⟩⟩
  rw [(h2 s).2]
  exact (hasDerivAt_integral_form hγ (.intro hK hγ0) e s).congr_of_eventuallyEq
    (.of_forall fun t => (h1 t).2)

end Total

/-- **The integral of a closed form over a family of closed manifolds** does not change. The
manifolds `S s` are known through parametrisations `φ i s` with densities `g i`, which depend on the
parameter `s`; for `s` between `0` and `1` finitely many compact sets cover them. -/
theorem integral_eq_of_extDeriv_eq_zero {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S : ℝ → Type*}
    [∀ s, MeasurableSpace (S s)] {μ : ∀ s, Measure (S s)} {ν : Measure E} [ν.IsAddHaarMeasure]
    {k : ℕ} (e : Basis (Fin k) ℝ E) {V : ι → Set (ℝ × E)} {φ : ι → ∀ s, E → S s} {g : ι → ℝ × E → ℝ}
    (hV : ∀ i, IsOpen (V i))
    (hφ : ∀ i s, IsDensityChart (μ s) ν {u | (s, u) ∈ V i} (φ i s) fun u => g i (s, u))
    (hg : ∀ i, ∀ z ∈ V i, 0 < g i z) {b : ι → ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] ℝ}
    (hb : ∀ i, ContDiffOn ℝ 1 (b i) (V i)) (hd : ∀ i, ∀ z ∈ V i, extDeriv (b i) z = 0)
    (change : ∀ i j s u u', (s, u) ∈ V i → (s, u') ∈ V j → φ i s u = φ j s u' → ∃ θ : ℝ × E → E,
      θ (s, u) = u' ∧ ContDiffAt ℝ 2 θ (s, u) ∧ 0 < (fderiv ℝ (fun v => θ (s, v)) u).det ∧
        g i (s, u) = (fderiv ℝ (fun v => θ (s, v)) u).det * g j (s, u') ∧
          ∀ᶠ z in 𝓝 (s, u), (z.1, θ z) ∈ V j ∧ φ j z.1 (θ z) = φ i z.1 z.2 ∧
            b i z = (b j (z.1, θ z)).compContinuousLinearMap (fderiv ℝ (fun z => (z.1, θ z)) z))
    (closed : ∀ i j, ∀ K ⊆ V i, IsCompact K → ∀ z ∈ V j,
      (∀ u, (z.1, u) ∈ K → φ i z.1 u ≠ φ j z.1 z.2) →
        ∀ᶠ w in 𝓝 z, ∀ u, (w.1, u) ∈ K → φ i w.1 u ≠ φ j w.1 w.2)
    {C : Finset ι} {K : ι → Set (ℝ × E)} (hK : ∀ i ∈ C, IsCompact (K i) ∧ K i ⊆ V i)
    (cover : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : S s, ∃ i ∈ C, ∃ u, (s, u) ∈ K i ∧ φ i s u = x)
    {h : ∀ s, S s → ℝ}
    (hh : ∀ i, ∀ z ∈ V i, g i z * h z.1 (φ i z.1 z.2) = b i z fun m => (0, e m)) :
    ∫ x, h 0 x ∂μ 0 = ∫ x, h 1 x ∂μ 1 := by
  classical
  have hB := isFormFamily_total hb change
  have hinj : ∀ c, InjOn (total φ c) (V c) := fun c z hz w hw h => by
    obtain ⟨s, u⟩ := z
    obtain ⟨t, v⟩ := w
    obtain ⟨h0, h1⟩ := total_eq h
    obtain rfl : s = t := h0
    exact congrArg _ (injOn_iff_injective.2 (hφ c s).measurableEmbedding.injective hz hw h1)
  have hcl : ∀ i j, ∀ K ⊆ V i, IsCompact K → ∀ z ∈ V j, total φ j z ∉ total φ i '' K →
      ∀ᶠ w in 𝓝 z, total φ j w ∉ total φ i '' K := fun i j K hK hKc z hz h => by
    refine (closed i j K hK hKc z hz fun u hu h' =>
      h ⟨_, hu, Sigma.ext rfl (heq_of_eq h')⟩).mono fun w hw => ?_
    rintro ⟨⟨t, u⟩, hv, hvw⟩
    obtain ⟨h0, h1⟩ := total_eq hvw
    obtain rfl : t = w.1 := h0
    exact hw u hv h1
  choose! f L hL hLV hf1 hfL hf using fun c (hc : c ∈ C) =>
    hB.exists_cutoff hV (hinj c) (hcl c) (hK c hc).1 (hK c hc).2
  have hr : ∀ D ⊆ C, ∀ i, ContDiffOn ℝ 1 (fun z => ∏ c ∈ D, (1 - f c (total φ i z))) (V i) :=
    fun D hD i => contDiffOn_prod fun c hc => contDiffOn_const.sub (hf c (hD hc) i)
  have key : ∀ D ⊆ C, Varies μ V φ g e
      (fun i z => (1 - ∏ c ∈ D, (1 - f c (total φ i z))) • b i z)
      fun x => (1 - ∏ c ∈ D, (1 - f c x)) * h x.1 x.2 := fun D => by
    induction D using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨0, fun i z _ => ?_, fun s => by simp [hasDerivAt_const]⟩
      rw [extDeriv_eq_zero_of_eventuallyEq (.of_forall fun w => by simp)]
      simp
    | insert c D hcD ih =>
      intro hD
      have hc := hD (Finset.mem_insert_self c D)
      have hD' := (Finset.subset_insert c D).trans hD
      have hB' := hB.smul (f := fun x => f c x * ∏ c ∈ D, (1 - f c x)) fun i =>
        (hf c hc i).mul (hr D hD' i)
      have h2 := varies_of_image (h := fun x => f c x * (∏ c ∈ D, (1 - f c x)) * h x.1 x.2)
        hB' hV hg e (hφ c) (hinj c) (hcl c) (hL c hc) (hLV c hc)
        (fun i z hz hne => hfL c hc _ fun h' => hne (by simp [h']))
        (fun x hx => by
          rw [show f c x = 0 from by_contra fun h' => hx (image_mono (hLV c hc) (hfL c hc x h')),
            zero_mul, zero_mul])
        fun i z hz => by
          rw [mul_left_comm]
          exact congrArg _ (hh i z hz)
      convert (ih hD').add h2 (fun i z hz => ?_) (fun i z hz => ?_) using 1
      · funext i z
        rw [Finset.prod_insert hcD, ← add_smul]
        ring_nf
      · funext x
        rw [Finset.prod_insert hcD]
        ring
      · exact (((contDiffOn_const.sub (hr D hD' i)).smul (hb i)).contDiffAt
          ((hV i).mem_nhds hz)).differentiableAt one_ne_zero
      · exact ((hB'.contDiffOn i).contDiffAt ((hV i).mem_nhds hz)).differentiableAt one_ne_zero
  obtain ⟨H, h1, h2⟩ := key C subset_rfl
  have hr0 : ∀ x : Σ s, S s, x.1 ∈ Icc (0 : ℝ) 1 → ∏ c ∈ C, (1 - f c x) = 0 := by
    rintro ⟨s, x⟩ hs
    obtain ⟨c, hc, u, hu, rfl⟩ := cover s hs x
    exact Finset.prod_eq_zero hc (sub_eq_zero.2 (hf1 c hc (s, u) hu).symm)
  have hI : ∀ s ∈ Icc (0 : ℝ) 1,
      ∫ x, (1 - ∏ c ∈ C, (1 - f c ⟨s, x⟩)) * h s x ∂μ s = ∫ x, h s x ∂μ s := fun s hs => by
    simp only [hr0 ⟨s, _⟩ hs, sub_zero, one_mul]
  obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope
    (fun s => ∫ x, (1 - ∏ c ∈ C, (1 - f c ⟨s, x⟩)) * h s x ∂μ s) (fun s => ∫ x, H ⟨s, x⟩ ∂μ s)
    one_pos (fun s _ => (h2 s).2.2.continuousAt.continuousWithinAt) fun s _ => (h2 s).2.2
  have hH : ∀ x, H ⟨s, x⟩ = 0 := fun x => by
    obtain ⟨c, hc, u, hu, rfl⟩ := cover s (Ioo_subset_Icc_self hs) x
    have hu := (hK c hc).2 hu
    refine (mul_eq_zero.1 ((h1 c (s, u) hu).trans ?_)).resolve_left (hg c _ hu).ne'
    rw [Filter.EventuallyEq.extDeriv_eq (ω₂ := b c) ?_, hd c _ hu]
    · rfl
    · filter_upwards [continuousAt_fst.eventually_mem (Icc_mem_nhds hs.1 hs.2)] with w hw
      rw [hr0 _ hw, sub_zero, one_smul]
  simp only [hH, integral_zero, hI 0 (by simp), hI 1 (by simp), sub_zero, div_one] at hs'
  exact (sub_eq_zero.1 hs'.symm).symm

end FurtherProofs.InstantonKnot
