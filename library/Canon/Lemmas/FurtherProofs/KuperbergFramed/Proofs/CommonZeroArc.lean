/-
A curve in the common zeros of two functions of three-space runs on a smooth arc.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Arcs of common zeros

Two functions on a three-dimensional manifold with independent differentials at a point have there
an arc of common zeros. A curve of common zeros which has a velocity off this point runs on the arc,
and the arc is smooth along it.

## Main results

* `FurtherProofs.KuperbergFramed.exists_manifold_arc`: the arc.
-/

open Set Filter Topology Function Module
open scoped ContDiff Manifold

namespace FurtherProofs.KuperbergFramed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v w : E}

/-- Two independent functionals of a three-dimensional space are coordinates of it. -/
theorem exists_third_coordinate (hE : finrank ℝ E = 3) {A B : E →L[ℝ] ℝ} (hv : B v ≠ 0)
    (hw : B w = 0) (hw' : A w ≠ 0) :
    ∃ (C : E →L[ℝ] ℝ) (T : E ≃L[ℝ] ℝ × ℝ × ℝ), ∀ x, T x = (A x, B x, C x) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := (A.prod B).toLinearMap) (by simp [hE]))
  obtain ⟨hAu, hBu⟩ : A u = 0 ∧ B u = 0 := Prod.ext_iff.1 (LinearMap.mem_ker.1 hu)
  have huu : inner ℝ u u ≠ 0 := inner_self_ne_zero.2 hu0
  let T : E →ₗ[ℝ] ℝ × ℝ × ℝ := (A.prod (B.prod (innerSL ℝ u))).toLinearMap
  have hT : ∀ x, T x = (A x, B x, inner ℝ u x) := fun x => rfl
  have hsurj : Surjective T := fun ⟨a, b, c⟩ => by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r * B v = b := ⟨b / B v, div_mul_cancel₀ _ hv⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s * A w = a - r * A v := ⟨_ / A w, div_mul_cancel₀ _ hw'⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t * inner ℝ u u = c - r * inner ℝ u v - s * inner ℝ u w :=
      ⟨_ / inner ℝ u u, div_mul_cancel₀ _ huu⟩
    refine ⟨r • v + s • w + t • u, ?_⟩
    rw [hT]
    simp only [map_add, map_smul, smul_eq_mul, inner_add_right, real_inner_smul_right, hAu, hBu, hw,
      hr, hs, ht]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hE])).2 hsurj
  exact ⟨innerSL ℝ u, (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).toContinuousLinearEquiv, hT⟩

/-- Near a point at which they are independent, two functions are coordinates. -/
theorem exists_coordinates (hE : finrank ℝ E = 3) {f h : E → ℝ} {a : E} (hf : ContDiffAt ℝ ∞ f a)
    (hh : ContDiffAt ℝ ∞ h a) (hv : fderiv ℝ h a v ≠ 0) (hw : fderiv ℝ h a w = 0)
    (hw' : fderiv ℝ f a w ≠ 0) :
    ∃ (C : E →L[ℝ] ℝ) (ψ : ℝ × ℝ × ℝ → E), ContDiffAt ℝ ∞ ψ (f a, h a, C a) ∧
      (∀ᶠ x in 𝓝 a, ψ (f x, h x, C x) = x) ∧ ∀ᶠ y in 𝓝 (f a, h a, C a), C (ψ y) = y.2.2 := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨C, T, hT⟩ := exists_third_coordinate hE hv hw hw'
  have hG : ContDiffAt ℝ ∞ (fun x => (f x, h x, C x)) a :=
    hf.prodMk (hh.prodMk C.contDiff.contDiffAt)
  have hG' : HasFDerivAt (fun x => (f x, h x, C x)) (T : E →L[ℝ] ℝ × ℝ × ℝ) a := by
    have h1 := (hf.differentiableAt (by simp)).hasFDerivAt.prodMk
      ((hh.differentiableAt (by simp)).hasFDerivAt.prodMk C.hasFDerivAt)
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun x => (hT x).symm)
  refine ⟨C, hG.localInverse hG' (by simp), hG.to_localInverse hG' (by simp),
    (hG.hasStrictFDerivAt' hG' (by simp)).eventually_left_inverse,
    (hG.hasStrictFDerivAt' hG' (by simp)).eventually_right_inverse.mono fun y hy => ?_⟩
  exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hy

/-- A map is smooth where its composition with a regular parameter is. -/
theorem contDiffAt_of_comp {ρ γ : ℝ → E} {t : ℝ → ℝ} {s : ℝ} (ht : ContDiffAt ℝ ∞ t s)
    (ht' : deriv t s ≠ 0) (hγ : ContDiffAt ℝ ∞ γ s) (h : ∀ᶠ s' in 𝓝 s, γ s' = ρ (t s')) :
    ContDiffAt ℝ ∞ ρ (t s) := by
  have hd : HasFDerivAt t (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ ht') : ℝ →L[ℝ] ℝ) s :=
    (ht.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext_ring (by simp))
  have h1 := ht.localInverse_apply_image hd (by simp)
  have h2 := ht.to_localInverse hd (by simp)
  have h3 := (ht.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  have h4 : Tendsto (ht.localInverse hd (by simp)) (𝓝 (t s)) (𝓝 s) := by
    simpa only [h1] using h2.continuousAt.tendsto
  refine ContDiffAt.congr_of_eventuallyEq (f := γ ∘ ht.localInverse hd (by simp))
    (ContDiffAt.comp (t s) (by rwa [h1]) h2) ?_
  filter_upwards [h3, h4.eventually h] with x hx hx'
  exact (congrArg ρ hx).symm.trans hx'.symm

/-- A curve of common zeros runs on a smooth arc. -/
theorem exists_arc (hE : finrank ℝ E = 3) {f h : E → ℝ} {γ : ℝ → E}
    (hf : ContDiffAt ℝ ∞ f (γ 0)) (hh : ContDiffAt ℝ ∞ h (γ 0)) (hv : fderiv ℝ h (γ 0) v ≠ 0)
    (hw : fderiv ℝ h (γ 0) w = 0) (hw' : fderiv ℝ f (γ 0) w ≠ 0)
    (hγ : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ γ s) (h0 : ∀ᶠ s in 𝓝 0, f (γ s) = 0 ∧ h (γ s) = 0)
    (hd : ∀ᶠ s in 𝓝[≠] 0, deriv γ s ≠ 0) :
    ∃ (ρ : ℝ → E) (t : ℝ → ℝ), ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ t s ∧ ContDiffAt ℝ ∞ ρ (t s) ∧
      deriv ρ (t s) ≠ 0 ∧ γ s = ρ (t s) := by
  obtain ⟨C, ψ, hψ, hψ1, hψ2⟩ := exists_coordinates hE hf hh hv hw hw'
  rw [h0.self_of_nhds.1, h0.self_of_nhds.2] at hψ hψ2
  have hγc : Tendsto γ (𝓝 0) (𝓝 (γ 0)) := hγ.self_of_nhds.continuousAt.tendsto
  let ι : ℝ → ℝ × ℝ × ℝ := fun x => (0, 0, x)
  have hι : ContDiff ℝ ∞ ι := contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have ht : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ (C ∘ γ) s := hγ.mono fun s hs =>
    C.contDiff.contDiffAt.comp s hs
  have ht0 : Tendsto (C ∘ γ) (𝓝 0) (𝓝 (C (γ 0))) := ht.self_of_nhds.continuousAt.tendsto
  have hρ0 : ContDiffAt ℝ ∞ (ψ ∘ ι) (C (γ 0)) := hψ.comp (C (γ 0)) hι.contDiffAt
  have hρ1 : ∀ᶠ x in 𝓝 (C (γ 0)), DifferentiableAt ℝ (ψ ∘ ι) x :=
    ((hρ0.of_le (m := 1) (by simp)).eventually (by simp)).mono fun x hx =>
      hx.differentiableAt (by simp)
  have hρC : ∀ᶠ x in 𝓝 (C (γ 0)), C ((ψ ∘ ι) x) = x :=
    (hι.continuous.tendsto (C (γ 0))).eventually hψ2
  have hρ' : ∀ᶠ x in 𝓝 (C (γ 0)), deriv (ψ ∘ ι) x ≠ 0 := by
    filter_upwards [hρ1, hρC.eventually_nhds] with x hx hx' h0
    have h1 := C.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt
    have h2 : HasDerivAt (C ∘ (ψ ∘ ι)) 1 x := (hasDerivAt_id x).congr_of_eventuallyEq hx'
    rw [h0, map_zero] at h1
    exact zero_ne_one (h1.unique h2)
  have hγρ : ∀ᶠ s in 𝓝 0, γ s = (ψ ∘ ι) ((C ∘ γ) s) := by
    filter_upwards [h0, hγc.eventually hψ1] with s hs hs'
    rw [hs.1, hs.2] at hs'
    exact hs'.symm
  refine ⟨ψ ∘ ι, C ∘ γ, ?_⟩
  filter_upwards [ht, ht0.eventually hρ', ht0.eventually hρ1, hγρ.eventually_nhds,
    eventually_nhdsWithin_iff.1 hd, hγ] with s h1 h2 h3 h4 h5 h6
  refine ⟨h1, ?_, h2, h4.self_of_nhds⟩
  by_cases hs : s = 0
  · rwa [hs]
  refine contDiffAt_of_comp h1 (fun h => h5 hs ?_) h6 h4
  have h7 := h3.hasDerivAt.scomp s (h1.differentiableAt (by simp)).hasDerivAt
  rw [h, zero_smul] at h7
  exact (h7.congr_of_eventuallyEq h4).deriv

/-- The image of a curve stands still where the curve does. -/
theorem mfderiv_eq_zero_of_eventuallyEq_comp {F F' A A' N N' : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace A]
    [TopologicalSpace A'] [TopologicalSpace N] [TopologicalSpace N'] [ChartedSpace A N]
    [ChartedSpace A' N'] {I : ModelWithCorners ℝ F A} {I' : ModelWithCorners ℝ F' A'} {γ : ℝ → N}
    {δ : ℝ → N'} {g : N → N'} {s : ℝ} (h : δ =ᶠ[𝓝 s] g ∘ γ) (hg : MDifferentiableAt I I' g (γ s))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s) (h0 : mfderiv 𝓘(ℝ, ℝ) I γ s = 0) :
    mfderiv 𝓘(ℝ, ℝ) I' δ s = 0 := by
  rw [h.mfderiv_eq, mfderiv_comp s hg hγ, h0]
  exact ContinuousLinearMap.comp_zero _

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f h : M → ℝ} {γ c : ℝ → M}

/-- A curve of common zeros in a manifold runs on a smooth arc. -/
theorem exists_manifold_arc (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (γ 0))
    (hh : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ h (γ 0)) (hh' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ 0) ≠ 0)
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c 0) (hc0 : c 0 = γ 0) (hhc : ∀ t, h (c t) = 0)
    (hfc : deriv (f ∘ c) 0 ≠ 0) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (h0 : ∀ᶠ s in 𝓝 0, f (γ s) = 0 ∧ h (γ s) = 0)
    (hd : ∀ᶠ s in 𝓝[≠] 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s ≠ 0) :
    ∃ (ρ : ℝ → M) (t : ℝ → ℝ) (r : ℝ), 0 < r ∧ ContDiffOn ℝ ∞ t (Ioo (-r) r) ∧
      ∀ s ∈ Ioo (-r) r, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ ρ (t s) ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ρ (t s) ≠ 0 ∧ γ s = ρ (t s) := by
  set φ := extChartAt (𝓡 3) (γ 0) with hφ
  have hφs : ∀ q ∈ φ.source, ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ q := fun q hq =>
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source (𝓡 3)])
  have hφt : ∀ y ∈ φ.target, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ φ.symm y :=
    fun y hy => (contMDiffOn_extChartAt_symm (γ 0)).contMDiffAt
      ((isOpen_extChartAt_target (γ 0)).mem_nhds hy)
  have hp : γ 0 ∈ φ.source := mem_extChartAt_source (γ 0)
  have hsrc : ∀ᶠ q in 𝓝 (γ 0), q ∈ φ.source := extChartAt_source_mem_nhds (γ 0)
  have hγs : ∀ᶠ s in 𝓝 0, γ s ∈ φ.source := (hγ.continuous.tendsto 0).eventually hsrc
  have hcs : ∀ᶠ t in 𝓝 0, c t ∈ φ.source := by
    have := hc.continuousAt.tendsto
    rw [hc0] at this
    exact this.eventually hsrc
  have hsymm : ∀ q ∈ φ.source, φ.symm (φ q) = q := fun q hq => φ.left_inv hq
  have hf' : ContDiffAt ℝ ∞ (f ∘ φ.symm) (φ (γ 0)) :=
    (ContMDiffAt.comp (φ (γ 0)) (by rwa [hsymm _ hp]) (hφt _ (φ.map_source hp))).contDiffAt
  have hh'' : ContDiffAt ℝ ∞ (h ∘ φ.symm) (φ (γ 0)) :=
    (ContMDiffAt.comp (φ (γ 0)) (by rwa [hsymm _ hp]) (hφt _ (φ.map_source hp))).contDiffAt
  have hcφ : ContDiffAt ℝ ∞ (φ ∘ c) 0 :=
    (ContMDiffAt.comp 0 (hφs _ (by rwa [hc0])) hc).contDiffAt
  have hv : fderiv ℝ (h ∘ φ.symm) (φ (γ 0)) ≠ 0 := fun h0 => by
    refine hh' ?_
    have h1 : h =ᶠ[𝓝 (γ 0)] (h ∘ φ.symm) ∘ φ := hsrc.mono fun q hq => congrArg h (hsymm q hq).symm
    rw [h1.mfderiv_eq, mfderiv_comp (γ 0) (hh''.differentiableAt (by simp)).mdifferentiableAt
      ((hφs _ hp).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, h0]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (h ∘ φ.symm) (φ (γ 0)) v ≠ 0 := by
    by_contra! h0
    exact hv (ContinuousLinearMap.ext h0)
  have hφc0 : (φ ∘ c) 0 = φ (γ 0) := congrArg φ hc0
  have hcomp : ∀ {u : M → ℝ}, ContDiffAt ℝ ∞ (u ∘ φ.symm) (φ (γ 0)) →
      fderiv ℝ (u ∘ φ.symm) (φ (γ 0)) (deriv (φ ∘ c) 0) = deriv (u ∘ c) 0 := fun {u} hu => by
    have h1 : u ∘ c =ᶠ[𝓝 0] (u ∘ φ.symm) ∘ (φ ∘ c) := hcs.mono fun t ht =>
      congrArg u (hsymm _ ht).symm
    rw [h1.deriv_eq, fderiv_comp_deriv 0 (by rw [hφc0]; exact hu.differentiableAt (by simp))
      (hcφ.differentiableAt (by simp)), hφc0]
  have hγφ : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ (φ ∘ γ) s := hγs.mono fun s hs =>
    (ContMDiffAt.comp s (hφs _ hs) hγ.contMDiffAt).contDiffAt
  obtain ⟨ρ, t, hρ⟩ := exists_arc (γ := φ ∘ γ) (by simp) hf' hh'' hv
    ((hcomp hh'').trans (by rw [show h ∘ c = fun _ => 0 from funext hhc, deriv_const]))
    (fun h0 => hfc ((hcomp hf').symm.trans h0)) hγφ
    (by
      filter_upwards [hγs, h0] with s hs hs'
      exact ⟨(congrArg f (hsymm _ hs)).trans hs'.1, (congrArg h (hsymm _ hs)).trans hs'.2⟩)
    (by
      rw [eventually_nhdsWithin_iff] at hd ⊢
      filter_upwards [hd, hγs.eventually_nhds, hγφ] with s hs hs' hs'' hs0 h0
      refine hs hs0 (mfderiv_eq_zero_of_eventuallyEq_comp (γ := φ ∘ γ) (g := φ.symm)
        (hs'.mono fun s' h' => (hsymm _ h').symm)
        ((hφt _ (φ.map_source hs'.self_of_nhds)).mdifferentiableAt (by simp))
        (hs''.differentiableAt (by simp)).mdifferentiableAt ?_)
      rw [mfderiv_eq_fderiv]
      exact ContinuousLinearMap.ext_ring h0)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (hρ.and hγs)
  replace hr' : ∀ s ∈ Ioo (-r) r, _ := fun s hs => hr' (by simpa [abs_lt] using hs)
  refine ⟨φ.symm ∘ ρ, t, r, hr, fun s hs => (hr' s hs).1.1.contDiffWithinAt, fun s hs => ?_⟩
  obtain ⟨⟨-, h1, h2, h3⟩, h4⟩ := hr' s hs
  have h5 : ρ (t s) ∈ φ.target := h3 ▸ φ.map_source h4
  have h6 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (φ.symm ∘ ρ) (t s) := (hφt _ h5).comp (t s) h1.contMDiffAt
  refine ⟨h6, fun h0 => h2 ?_, (hsymm _ h4).symm.trans (congrArg φ.symm h3)⟩
  have h7 := mfderiv_eq_zero_of_eventuallyEq_comp (γ := φ.symm ∘ ρ) (δ := ρ) (g := φ)
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    ((h1.continuousAt.eventually_mem ((isOpen_extChartAt_target (γ 0)).mem_nhds h5)).mono
      fun x hx => (φ.right_inv hx).symm)
    ((hφs _ (φ.map_target h5)).mdifferentiableAt (by simp)) (h6.mdifferentiableAt (by simp)) h0
  rw [mfderiv_eq_fderiv] at h7
  exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h7

end FurtherProofs.KuperbergFramed
