/-
Properties of families of loops that survive small perturbations.
-/
import Canon.Lemmas.Manifold.CircleExp
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Embedded loops stay embedded under small changes

A smooth family of closed curves in a manifold without boundary is read on the real line through
`Circle.exp`.  A curve which is regular at a time is regular and injective near it, uniformly in
the parameter of the family, so embedded curves form an open set of parameters.

## Main definitions

* `HandleCalculus.Wall.IsRegularAt`: a closed curve has velocity at a time.
* `HandleCalculus.Wall.IsEmbeddedLoop`: an injective regular closed curve.
* `HandleCalculus.Wall.IsStable`: a property of families kept by small perturbations.

## Main results

* `HandleCalculus.Wall.eventually_isEmbeddedLoop`: embedded curves form an open condition.
* `HandleCalculus.Wall.isStable_mapsTo` and the other instances of stability.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- A closed curve, read through the exponential, has injective differential at a time. -/
def IsRegularAt (c : Circle → M) (s : ℝ) : Prop :=
  Injective (mfderiv 𝓘(ℝ) I (fun u => c (Circle.exp u)) s)

variable (I) in
/-- An injective closed curve with velocity at every time. -/
def IsEmbeddedLoop (c : Circle → M) : Prop :=
  Injective c ∧ ∀ s, IsRegularAt I c s

/-- The differential of a path is injective exactly when the derivative in a chart is not zero. -/
theorem injective_mfderiv_iff_deriv_ne_zero {γ : ℝ → M} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ s) {z : M} (hz : γ s ∈ (extChartAt I z).source) :
    Injective (mfderiv 𝓘(ℝ) I γ s) ↔ deriv (fun u => extChartAt I z (γ u)) s ≠ 0 := by
  have hφ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I z) (γ s) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have hA : Injective (mfderiv I 𝓘(ℝ, E) (extChartAt I z) (γ s)) := by
    obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt hz
    rw [← hA]
    exact A.injective
  have hc : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun u => extChartAt I z (γ u)) s =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I z) (γ s)).comp (mfderiv 𝓘(ℝ) I γ s) :=
    mfderiv_comp s hφ hγ
  have h1 : Injective (mfderiv 𝓘(ℝ) I γ s) ↔
      Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun u => extChartAt I z (γ u)) s) := by
    rw [hc]
    exact ⟨fun h => hA.comp h,
      fun h x y hxy => h (congrArg (mfderiv I 𝓘(ℝ, E) (extChartAt I z) (γ s)) hxy)⟩
  rw [h1, mfderiv_eq_fderiv]
  set L : ℝ →L[ℝ] E := fderiv ℝ (fun u => extChartAt I z (γ u)) s with hL
  have h2 : ∀ r : ℝ, L r = r • deriv (fun u => extChartAt I z (γ u)) s := fun r => by
    rw [← fderiv_apply_one_eq_deriv, ← hL, ← map_smul, smul_eq_mul, mul_one]
  show Injective L ↔ _
  refine ⟨fun h h0 => one_ne_zero (α := ℝ) (h ?_), fun h x y hxy => ?_⟩
  · rw [h2, h2, h0, smul_zero, smul_zero]
  · rw [h2, h2] at hxy
    exact smul_left_injective ℝ h hxy

omit [IsManifold I ∞ M] in
/-- A smooth closed curve read through the exponential is smooth. -/
theorem contMDiff_comp_circleExp {c : Circle → M} (hc : ContMDiff (𝓡 1) I ∞ c) :
    ContMDiff 𝓘(ℝ) I ∞ fun u => c (Circle.exp u) :=
  hc.comp Manifold.isLocalDiffeomorph_circleExp.contMDiff

/-- Regularity of a closed curve is periodic in the time. -/
theorem isRegularAt_add_two_pi_mul {c : Circle → M} (hc : ContMDiff (𝓡 1) I ∞ c) (s : ℝ)
    (k : ℤ) : IsRegularAt I c (s + k * (2 * Real.pi)) ↔ IsRegularAt I c s := by
  have hd := contMDiff_comp_circleExp hc
  have hper : ∀ u : ℝ, Circle.exp (u + k * (2 * Real.pi)) = Circle.exp u := fun u => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hs : c (Circle.exp (s + k * (2 * Real.pi))) ∈
      (extChartAt I (c (Circle.exp s))).source := by
    rw [hper]
    exact mem_extChartAt_source _
  rw [IsRegularAt, IsRegularAt,
    injective_mfderiv_iff_deriv_ne_zero (hd.mdifferentiableAt (by simp)) hs,
    injective_mfderiv_iff_deriv_ne_zero (hd.mdifferentiableAt (by simp)) (mem_extChartAt_source _),
    ← deriv_comp_add_const]
  simp only [hper]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {G : P × Circle → M} {O : Set P}

omit [IsManifold I ∞ M] in
/-- A family read through the exponential is smooth. -/
theorem contMDiffOn_lift (hG : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 1)) I ∞ G (O ×ˢ univ)) :
    ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ (fun x : P × ℝ => G (x.1, Circle.exp x.2)) (O ×ˢ univ) := by
  exact hG.comp ((ContinuousLinearMap.fst ℝ P ℝ).contMDiff.prodMk
    (Manifold.isLocalDiffeomorph_circleExp.contMDiff.comp
      (ContinuousLinearMap.snd ℝ P ℝ).contMDiff)).contMDiffOn
    fun x hx => ⟨hx.1, trivial⟩

omit [IsManifold I ∞ M] in
/-- The slice of a smooth family at a parameter is smooth. -/
theorem contMDiff_slice (hG : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 1)) I ∞ G (O ×ˢ univ)) {p : P}
    (hp : p ∈ O) : ContMDiff (𝓡 1) I ∞ fun θ => G (p, θ) :=
  contMDiffOn_univ.1 (hG.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    fun _ _ => ⟨hp, trivial⟩)

/-- **Near a regular time** the curves of a family are regular and injective, uniformly in the
parameter. -/
theorem exists_nhds_regular_injOn (hO : IsOpen O)
    (hG : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 1)) I ∞ G (O ×ˢ univ)) {p : P} (hp : p ∈ O) {s : ℝ}
    (h : IsRegularAt I (fun θ => G (p, θ)) s) :
    ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ a > (0 : ℝ), ∀ q ∈ U,
      (∀ u ∈ Icc (s - a) (s + a), IsRegularAt I (fun θ => G (q, θ)) u) ∧
      InjOn (fun u => G (q, Circle.exp u)) (Icc (s - a) (s + a)) := by
  set L : P × ℝ → M := fun x => G (x.1, Circle.exp x.2) with hLdef
  have hL := contMDiffOn_lift hG
  set φ := extChartAt I (L (p, s)) with hφ
  set W : Set (P × ℝ) := (O ×ˢ univ) ∩ L ⁻¹' φ.source with hWdef
  have hW : IsOpen W := hL.continuousOn.isOpen_inter_preimage (hO.prod isOpen_univ)
    (isOpen_extChartAt_source _)
  have hsmooth : ContDiffOn ℝ ∞ (fun x => φ (L x)) W :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp (hL.mono inter_subset_left)
      fun x hx => by simpa [hφ, extChartAt_source] using hx.2)
  set g : P × ℝ → E := fun x => fderiv ℝ (fun x => φ (L x)) x (0, 1) with hgdef
  have hg : ContinuousOn g W :=
    (hsmooth.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const
  have hderiv : ∀ x ∈ W, HasDerivAt (fun u => φ (L (x.1, u))) (g x) x.2 := fun x hx => by
    have h1 : HasFDerivAt (fun x => φ (L x)) (fderiv ℝ (fun x => φ (L x)) x) (x.1, x.2) :=
      ((hsmooth.differentiableOn (by simp) x hx).differentiableAt (hW.mem_nhds hx)).hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => (x.1, u)) ((0 : P), (1 : ℝ)) x.2 :=
      (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
    exact h1.comp_hasDerivAt x.2 h2
  have hreg : ∀ x ∈ W, (IsRegularAt I (fun θ => G (x.1, θ)) x.2 ↔ g x ≠ 0) := fun x hx => by
    rw [IsRegularAt, injective_mfderiv_iff_deriv_ne_zero
      ((contMDiff_comp_circleExp (contMDiff_slice hG hx.1.1)).mdifferentiableAt (by simp)) hx.2,
      (hderiv x hx).deriv]
  have hps : (p, s) ∈ W := ⟨⟨hp, trivial⟩, mem_extChartAt_source _⟩
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) ((hreg (p, s) hps).1 h)
  have hpos : ∀ᶠ x in 𝓝 (p, s), x ∈ W ∧ 0 < ℓ (g x) :=
    Filter.Eventually.and (Filter.eventually_mem_set.2 (hW.mem_nhds hps))
      (((ℓ.continuous.comp_continuousOn hg).continuousAt (hW.mem_nhds hps)).eventually_const_lt
        (by rw [comp_apply, hℓ]; exact one_pos))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hpos
  obtain ⟨a, ha, haV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hV
  rw [Real.closedBall_eq_Icc] at haV
  refine ⟨U, hU, fun q hq => (hUV (mk_mem_prod hq (mem_of_mem_nhds hV))).1.1.1, a, ha,
    fun q hq => ?_⟩
  have hin : ∀ u ∈ Icc (s - a) (s + a), (q, u) ∈ W ∧ 0 < ℓ (g (q, u)) := fun u hu =>
    hUV ⟨hq, haV hu⟩
  refine ⟨fun u hu => (hreg _ (hin u hu).1).2 fun h0 => ?_, ?_⟩
  · have := (hin u hu).2
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  · have hmono : StrictMonoOn (fun u => ℓ (φ (L (q, u)))) (Icc (s - a) (s + a)) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun u => ℓ (g (q, u))) (convex_Icc _ _)
        (fun u hu => ?_) (fun u hu => ?_) fun u hu => ?_
      · exact (ℓ.hasFDerivAt.comp_hasDerivAt u
          (hderiv _ (hin u hu).1)).continuousAt.continuousWithinAt
      · exact (ℓ.hasFDerivAt.comp_hasDerivAt u
          (hderiv _ (hin u (interior_subset hu)).1)).hasDerivWithinAt
      · exact (hin u (interior_subset hu)).2
    intro u hu u' hu' huu'
    exact hmono.injOn hu hu' (congrArg (fun y => ℓ (φ y)) huu')

/-- Regularity on a compact set of times is an open condition. -/
theorem eventually_isRegularAt (hO : IsOpen O)
    (hG : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 1)) I ∞ G (O ×ˢ univ)) {p : P} (hp : p ∈ O) {K : Set ℝ}
    (hK : IsCompact K) (h : ∀ s ∈ K, IsRegularAt I (fun θ => G (p, θ)) s) :
    ∀ᶠ q in 𝓝 p, ∀ s ∈ K, IsRegularAt I (fun θ => G (q, θ)) s := by
  refine hK.eventually_forall_of_forall_eventually fun s hs => ?_
  obtain ⟨U, hU, -, a, ha, hUa⟩ := exists_nhds_regular_injOn hO hG hp (h s hs)
  filter_upwards [prod_mem_nhds hU
    (Icc_mem_nhds (a := s - a) (b := s + a) (sub_lt_self _ ha) (lt_add_of_pos_right _ ha))]
    with x hx using (hUa x.1 hx.1).1 x.2 hx.2

variable [T2Space M]

/-- Injectivity of regular curves on a compact part of the circle is an open condition. -/
theorem eventually_injOn (hO : IsOpen O)
    (hG : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 1)) I ∞ G (O ×ˢ univ)) {p : P} (hp : p ∈ O)
    (hreg : ∀ s, IsRegularAt I (fun θ => G (p, θ)) s) {A : Set Circle} (hA : IsCompact A)
    (h : InjOn (fun θ => G (p, θ)) A) :
    ∀ᶠ q in 𝓝 p, InjOn (fun θ => G (q, θ)) A := by
  have key : ∀ᶠ q in 𝓝 p, ∀ x ∈ A ×ˢ A, G (q, x.1) = G (q, x.2) → x.1 = x.2 := by
    refine (hA.prod hA).eventually_forall_of_forall_eventually fun x hx => ?_
    by_cases hne : x.1 = x.2
    · obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp s = x.1 := ⟨_, Circle.exp_arg x.1⟩
      obtain ⟨U, hU, -, a, ha, hUa⟩ := exists_nhds_regular_injOn hO hG hp (hreg s)
      set V : Set Circle := Circle.exp '' Ioo (s - a) (s + a) with hVdef
      have hV : IsOpen V := Manifold.isLocalDiffeomorph_circleExp.isOpenMap (n := ∞) _ isOpen_Ioo
      have hxV : x ∈ V ×ˢ V := ⟨⟨s, ⟨sub_lt_self _ ha, lt_add_of_pos_right _ ha⟩, hs⟩,
        ⟨s, ⟨sub_lt_self _ ha, lt_add_of_pos_right _ ha⟩, hs.trans hne⟩⟩
      filter_upwards [prod_mem_nhds hU ((hV.prod hV).mem_nhds hxV)]
      rintro ⟨q, θ, θ'⟩ ⟨hq, ⟨u, hu, hu'⟩, ⟨w, hw, hw'⟩⟩ heq
      show θ = θ'
      change Circle.exp u = θ at hu'
      change Circle.exp w = θ' at hw'
      have := (hUa q hq).2 (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hw)
        (show G (q, Circle.exp u) = G (q, Circle.exp w) by rw [hu', hw']; exact heq)
      rw [← hu', ← hw', this]
    · have hc : ∀ θ, ContinuousAt G (p, θ) := fun θ =>
        hG.continuousOn.continuousAt ((hO.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
      have h1 : ContinuousAt (fun z : P × Circle × Circle => (G (z.1, z.2.1), G (z.1, z.2.2)))
          (p, x) :=
        (ContinuousAt.comp (g := G) (f := fun z : P × Circle × Circle => (z.1, z.2.1)) (hc _)
          (by fun_prop)).prodMk
          (ContinuousAt.comp (g := G) (f := fun z : P × Circle × Circle => (z.1, z.2.2)) (hc _)
          (by fun_prop))
      filter_upwards [h1.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds
        (fun hd => hne (h hx.1 hx.2 hd)))] with z hz heq
      exact absurd heq hz
  filter_upwards [key] with q hq θ hθ θ' hθ' heq using hq (θ, θ') ⟨hθ, hθ'⟩ heq

/-- **Embedded curves form an open condition.** -/
theorem eventually_isEmbeddedLoop (hO : IsOpen O)
    (hG : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 1)) I ∞ G (O ×ˢ univ)) {p : P} (hp : p ∈ O)
    (h : IsEmbeddedLoop I fun θ => G (p, θ)) :
    ∀ᶠ q in 𝓝 p, IsEmbeddedLoop I fun θ => G (q, θ) := by
  filter_upwards [eventually_injOn hO hG hp h.2 isCompact_univ h.1.injOn,
    eventually_isRegularAt hO hG hp (isCompact_Icc (a := -Real.pi) (b := Real.pi))
      fun s _ => h.2 s, hO.mem_nhds hp] with q h1 h2 hq
  refine ⟨injOn_univ.1 h1, fun s => ?_⟩
  have hmem := toIcoMod_mem_Ico (mul_pos two_pos Real.pi_pos) (-Real.pi) s
  have hs : toIcoMod (mul_pos two_pos Real.pi_pos) (-Real.pi) s +
      (toIcoDiv (mul_pos two_pos Real.pi_pos) (-Real.pi) s : ℝ) * (2 * Real.pi) = s := by
    have := toIcoMod_add_toIcoDiv_zsmul (mul_pos two_pos Real.pi_pos) (-Real.pi) s
    rwa [zsmul_eq_mul] at this
  rw [← hs, isRegularAt_add_two_pi_mul (contMDiff_slice hG hq)]
  exact h2 _ ⟨hmem.1, by linarith [hmem.2]⟩

section Stable

omit [NormedAddCommGroup P] [NormedSpace ℝ P]

variable (I) in
/-- A property of families of closed curves is stable if every smooth perturbation by small
vectors of the model space keeps it. -/
def IsStable (C : (ℝ × Circle → M) → Prop) : Prop :=
  ∀ (G : E × (ℝ × Circle) → M) (O : Set E), IsOpen O → (0 : E) ∈ O →
    ContMDiffOn (𝓘(ℝ, E).prod (𝓘(ℝ).prod (𝓡 1))) I ∞ G (O ×ˢ univ) →
    C (fun p => G (0, p)) → ∀ᶠ v in 𝓝 0, C fun p => G (v, p)

omit [IsManifold I ∞ M] [T2Space M] in
/-- A perturbed family read with the time as a further parameter is smooth. -/
theorem contMDiffOn_reshape {G : E × (ℝ × Circle) → M} {O : Set E}
    (hG : ContMDiffOn (𝓘(ℝ, E).prod (𝓘(ℝ).prod (𝓡 1))) I ∞ G (O ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, E × ℝ).prod (𝓡 1)) I ∞
      (fun x : (E × ℝ) × Circle => G (x.1.1, (x.1.2, x.2))) ((O ×ˢ univ) ×ˢ univ) :=
  hG.comp (((ContinuousLinearMap.fst ℝ E ℝ).contMDiff.comp contMDiff_fst).prodMk
    (((ContinuousLinearMap.snd ℝ E ℝ).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)).contMDiffOn fun _ hx => ⟨hx.1.1, trivial⟩

omit [IsManifold I ∞ M] [T2Space M] in
/-- Two stable properties together are stable. -/
theorem IsStable.and {C C' : (ℝ × Circle → M) → Prop} (h : IsStable I C) (h' : IsStable I C') :
    IsStable I fun F : ℝ × Circle → M => C F ∧ C' F :=
  fun G O hO h0 hG hC => (h G O hO h0 hG hC.1).and (h' G O hO h0 hG hC.2)

omit [IsManifold I ∞ M] [T2Space M] in
/-- Finitely many stable properties together are stable. -/
theorem isStable_forall {ι : Type*} (t : Finset ι) {C : ι → (ℝ × Circle → M) → Prop}
    (h : ∀ i ∈ t, IsStable I (C i)) : IsStable I fun F : ℝ × Circle → M => ∀ i ∈ t, C i F :=
  fun G O hO h0 hG hC => (eventually_all_finset t).2 fun i hi => h i hi G O hO h0 hG (hC i hi)

omit [IsManifold I ∞ M] [T2Space M] in
/-- To map a compact set into an open set is stable. -/
theorem isStable_mapsTo {K : Set (ℝ × Circle)} (hK : IsCompact K) {U : Set M} (hU : IsOpen U) :
    IsStable I fun F : ℝ × Circle → M => MapsTo F K U := fun _ _ hO h0 hG hC =>
  hK.eventually_forall_of_forall_eventually fun _ hx =>
    (hG.continuousOn.continuousAt ((hO.prod isOpen_univ).mem_nhds ⟨h0, trivial⟩)).preimage_mem_nhds
      (hU.mem_nhds (hC hx))

omit [T2Space M] in
/-- Regularity on a compact set of parameters and times is stable. -/
theorem isStable_isRegularAt {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsStable I fun F : ℝ × Circle → M => ∀ x ∈ K, IsRegularAt I (fun θ => F (x.1, θ)) x.2 :=
  fun _ _ hO h0 hG hC => hK.eventually_forall_of_forall_eventually fun x hx => by
    obtain ⟨U, hU, -, a, ha, hUa⟩ := exists_nhds_regular_injOn (hO.prod isOpen_univ)
      (contMDiffOn_reshape (I := I) hG) (p := ((0 : E), x.1)) ⟨h0, trivial⟩ (hC x hx)
    have h1 : Tendsto (fun z : E × ℝ × ℝ => (z.1, z.2.1)) (𝓝 (0, x)) (𝓝 (0, x.1)) :=
      Continuous.tendsto (by fun_prop) _
    have h2 : Tendsto (fun z : E × ℝ × ℝ => z.2.2) (𝓝 (0, x)) (𝓝 x.2) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [h1 hU, h2 (Icc_mem_nhds (a := x.2 - a) (b := x.2 + a) (sub_lt_self _ ha)
      (lt_add_of_pos_right _ ha))] with z hz1 hz2 using (hUa _ hz1).1 _ hz2

/-- Embedded curves on a compact set of parameters are stable. -/
theorem isStable_isEmbeddedLoop {K : Set ℝ} (hK : IsCompact K) :
    IsStable I fun F : ℝ × Circle → M => ∀ t ∈ K, IsEmbeddedLoop I fun θ => F (t, θ) :=
  fun _ _ hO h0 hG hC => hK.eventually_forall_of_forall_eventually fun t ht =>
    eventually_isEmbeddedLoop (hO.prod isOpen_univ) (contMDiffOn_reshape (I := I) hG)
      (p := ((0 : E), t)) ⟨h0, trivial⟩ (hC t ht)

/-- Injectivity of regular curves on a compact part of the circle is stable. -/
theorem isStable_injOn {K : Set ℝ} (hK : IsCompact K) {A : Set Circle} (hA : IsCompact A) :
    IsStable I fun F : ℝ × Circle → M => (∀ x ∈ K ×ˢ Icc (-Real.pi) Real.pi,
      IsRegularAt I (fun θ => F (x.1, θ)) x.2) ∧ ∀ t ∈ K, InjOn (fun θ => F (t, θ)) A := by
  intro G O hO h0 hG hC
  refine (isStable_isRegularAt (hK.prod isCompact_Icc) G O hO h0 hG hC.1).and
    (hK.eventually_forall_of_forall_eventually fun t ht => ?_)
  refine eventually_injOn (hO.prod isOpen_univ) (contMDiffOn_reshape (I := I) hG)
    (p := ((0 : E), t)) ⟨h0, trivial⟩ (fun s => ?_) hA (hC.2 t ht)
  have hmem := toIcoMod_mem_Ico (mul_pos two_pos Real.pi_pos) (-Real.pi) s
  have hs := toIcoMod_add_toIcoDiv_zsmul (mul_pos two_pos Real.pi_pos) (-Real.pi) s
  rw [zsmul_eq_mul] at hs
  have h1 := (isRegularAt_add_two_pi_mul (c := fun θ => G (0, (t, θ)))
    (contMDiff_slice (p := ((0 : E), t)) (contMDiffOn_reshape (I := I) hG) ⟨h0, trivial⟩)
    (toIcoMod (mul_pos two_pos Real.pi_pos) (-Real.pi) s)
    (toIcoDiv (mul_pos two_pos Real.pi_pos) (-Real.pi) s)).2
    (hC.1 (t, toIcoMod (mul_pos two_pos Real.pi_pos) (-Real.pi) s)
      ⟨ht, hmem.1, (by linarith [hmem.2] : toIcoMod _ (-Real.pi) s ≤ Real.pi)⟩)
  rwa [hs] at h1

omit [IsManifold I ∞ M] in
/-- To have no double point over a compact set of parameters and pairs of points is stable. -/
theorem isStable_ne {K : Set (ℝ × Circle × Circle)} (hK : IsCompact K) :
    IsStable I fun F : ℝ × Circle → M => ∀ x ∈ K, F (x.1, x.2.1) ≠ F (x.1, x.2.2) :=
  fun G O hO h0 hG hC => hK.eventually_forall_of_forall_eventually fun x hx => by
    have hc : ∀ y, ContinuousAt G (0, y) := fun y =>
      hG.continuousOn.continuousAt ((hO.prod isOpen_univ).mem_nhds ⟨h0, trivial⟩)
    have h1 : ContinuousAt (fun z : E × ℝ × Circle × Circle =>
        (G (z.1, (z.2.1, z.2.2.1)), G (z.1, (z.2.1, z.2.2.2)))) (0, x) :=
      (ContinuousAt.comp (g := G) (f := fun z : E × ℝ × Circle × Circle => (z.1, (z.2.1, z.2.2.1)))
        (hc _) (by fun_prop)).prodMk
      (ContinuousAt.comp (g := G) (f := fun z : E × ℝ × Circle × Circle => (z.1, (z.2.1, z.2.2.2)))
        (hc _) (by fun_prop))
    exact h1.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds (hC x hx))

end Stable

end HandleCalculus.Wall
