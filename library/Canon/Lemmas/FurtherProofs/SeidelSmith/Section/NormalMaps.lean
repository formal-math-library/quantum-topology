/-
Solutions of the linearised equation along a submanifold cut out by holomorphic maps.
-/
import Canon.Lemmas.Manifold.ChartMixDeriv
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.HolomorphicVariation

/-!
# Normal maps of a submanifold

Let a submanifold be given locally by the vanishing of maps `f` that are holomorphic for a path `J`
of almost complex structures, and let a function `a` be a quadratic function of each `f`.  If `a` is
real on two subsets, and its second order definite on the normal vectors of one of them, every
solution of the linearised equation along a holomorphic strip in the submanifold is tangent to it:
the second order of `a` along the solution is a holomorphic function that is real on the edges, so
it vanishes.

## Main definitions and results

* `SeidelSmith.IsNormalMap m J j T B a f N`: the maps.
* `SeidelSmith.exists_mfderiv_eq_frame`: solutions are tangent to the submanifold.
-/

open Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : V →L[ℂ] V →L[ℂ] ℂ} {f : X → V}
  {a : X → ℂ} {x : X}

/-- If a function is a quadratic function of `f` and `f` vanishes at a point, the second order of
the function along a curve through the point is that of `f`. -/
theorem tendsto_quadratic {D : (Fin d → ℂ) →L[ℝ] V}
    (hf : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) f x D) (hfx : f x = 0)
    (ha : ∀ᶠ y in 𝓝 x, a y = B (f y) (f y)) {c : ℝ → X} {C : ℝ →L[ℝ] Fin d → ℂ} (hc0 : c 0 = x)
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0 C) :
    Tendsto (fun t : ℝ => ((t : ℂ) ^ 2)⁻¹ * a (c t)) (𝓝[≠] 0)
      (𝓝 (B (D (C 1)) (D (C 1)))) := by
  subst hc0
  have h0 : HasFDerivAt (f ∘ c) (D.comp C) 0 := (hf.comp 0 hc).hasFDerivAt
  have h1 := h0.hasDerivAt.tendsto_slope_zero
  have h2 : Continuous fun v : V => B v v := by fun_prop
  refine ((h2.tendsto _).comp h1).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually ha)] with t ht
  simp only [Function.comp_apply, zero_add, ht, hfx, sub_zero]
  rw [← Complex.coe_smul, map_smul, map_smul, smul_apply, smul_smul, smul_eq_mul]
  push_cast
  ring

variable (m) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (j : Z → X) (T : Set X)
  (B : V →L[ℂ] V →L[ℂ] ℂ) (a : X → ℂ) (f : X → V) (N : Set X)

/-- On the open set `N` the map `f` is holomorphic for all `J_s`, its zeros are the image of `j`, of
first order, the function `a` is the quadratic function `B (f, f)` of it, and this quadratic
function is definite on the tangent vectors of `T`. -/
structure IsNormalMap : Prop where
  isOpen : IsOpen N
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ f N
  isHolomorphicForOn : IsHolomorphicForOn J f N
  mem_range_iff : ∀ x ∈ N, x ∈ range j ↔ f x = 0
  apply_eq : ∀ x ∈ N, a x = B (f x) (f x)
  exists_mfderiv_eq : ∀ ζ, j ζ ∈ N → ∀ v : Fin d → ℂ, derivAt f (j ζ) v = 0 →
    ∃ w : Fin m → ℂ, mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ w = v
  eq_zero : ∀ x ∈ N ∩ range j, ∀ v ∈ tangentVectors (d := d) T x,
    B (derivAt f x v) (derivAt f x v) = 0 → derivAt f x v = 0

variable {m J j T B a f N}

namespace IsNormalMap

variable (h : IsNormalMap m J j T B a f N)
include h

theorem hasMFDerivAt (hx : x ∈ N) :
    HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) f x (derivAt f x) :=
  ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The tangent vectors of the submanifold are the zeros of the derivative. -/
theorem exists_mfderiv_eq_iff {ζ : Z} (hj : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ)
    (hζ : j ζ ∈ N) {v : Fin d → ℂ} :
    (∃ w : Fin m → ℂ, mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ w = v) ↔
      derivAt f (j ζ) v = 0 := by
  refine ⟨?_, h.exists_mfderiv_eq ζ hζ v⟩
  rintro ⟨w, rfl⟩
  have h1 : f ∘ j =ᶠ[𝓝 ζ] fun _ => 0 := by
    filter_upwards [hj.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hζ)] with ζ' hζ'
    exact (h.mem_range_iff _ hζ').1 (mem_range_self ζ')
  have h2 := hasMFDerivAt_unique (((h.hasMFDerivAt hζ).comp ζ hj.hasMFDerivAt).congr_of_eventuallyEq
    h1.symm) (hasMFDerivAt_const (0 : V) ζ)
  exact ContinuousLinearMap.ext_iff.1 h2 w

/-- The quadratic function of a tangent vector is the second order of `a`. -/
theorem tendsto (hx : x ∈ N) (hxj : x ∈ range j) {c : ℝ → X} {C : ℝ →L[ℝ] Fin d → ℂ}
    (hc0 : c 0 = x) (hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0 C) :
    Tendsto (fun t : ℝ => ((t : ℂ) ^ 2)⁻¹ * a (c t)) (𝓝[≠] 0)
      (𝓝 (B (derivAt f x (C 1)) (derivAt f x (C 1)))) :=
  tendsto_quadratic (h.hasMFDerivAt hx) ((h.mem_range_iff x hx).1 hxj)
    (eventually_of_mem (h.isOpen.mem_nhds hx) h.apply_eq) hc0 hc

/-- The quadratic function does not depend on the normal map. -/
theorem quadratic_congr {f' : X → V} {N' : Set X}
    (h' : IsNormalMap m J j T B a f' N') (hx : x ∈ N) (hx' : x ∈ N') (hxj : x ∈ range j)
    (v : Fin d → ℂ) :
    B (derivAt f x v) (derivAt f x v) = B (derivAt f' x v) (derivAt f' x v) := by
  obtain ⟨c, hc0, hc⟩ := Manifold.exists_curve_hasMFDerivAt (I := 𝓘(ℝ, Fin d → ℂ)) x v
  simpa using tendsto_nhds_unique (h.tendsto hx hxj hc0 hc) (h'.tendsto hx' hxj hc0 hc)

/-- The quadratic function is real on the tangent vectors of subsets where `a` is real. -/
theorem im_quadratic {T' : Set X} (ha : ∀ x ∈ T', (a x).im = 0) (hx : x ∈ N) (hxj : x ∈ range j)
    {v : Fin d → ℂ} (hv : v ∈ tangentVectors T' x) :
    (B (derivAt f x v) (derivAt f x v)).im = 0 := by
  obtain ⟨c, hc, hcT, hc0, rfl⟩ := hv
  have h1 := h.tendsto hx hxj hc0 ((hc.mdifferentiable (by simp)) 0).hasMFDerivAt
  refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp h1)
    (tendsto_const_nhds.congr fun t => ?_)
  rw [Function.comp_apply, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
    ha _ (hcT (mem_range_self t)), mul_zero]

end IsNormalMap

variable [CompleteSpace V] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {r : StripRep d X}
  {ξ : ℝ × ℝ → Fin d → ℂ} {Tα Tβ : Set X} {x y : Z} {φ : WhitneyClass Tα Tβ (j x) (j y)}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- **Solutions of the linearised equation are tangent to the submanifold.** -/
theorem exists_mfderiv_eq_frame {K : Set Z}
    (hloc : ∀ ζ ∈ K, ∃ (f : X → V) (N : Set X), j ζ ∈ N ∧ IsNormalMap m J j Tα B a f N)
    (hj : MDifferentiable 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j)
    (hα : ∀ x ∈ Tα, (a x).im = 0) (hβ : ∀ x ∈ Tβ, (a x).im = 0)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hr : r.IsOver φ) (hmap : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q))
    (hlin : r.IsLinearization J) (hx : x ∈ K) (hy : y ∈ K) {v : ℝ × ℝ → Z}
    (hv : ∀ q ∈ strip, v q ∈ K ∧ r.map q = j (v q)) (hξ : ξ ∈ stripSections d)
    (hk : r.operator J ξ = 0) {q : ℝ × ℝ} (hq : q ∈ strip) :
    ∃ w : Fin m → ℂ, mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (v q) w = r.frame q (ξ q) := by
  choose! F M hjM hM using hloc
  set η : Z → ℝ × ℝ → V := fun ζ => variation (F ζ) r ξ with hη
  set h : ℝ × ℝ → ℂ := fun q => B (η (v q) q) (η (v q) q) with hh
  have hmem : ∀ q ∈ strip, r.map q ∈ M (v q) := fun q hq => by
    rw [(hv q hq).2]
    exact hjM _ (hv q hq).1
  -- the function `h` does not depend on the normal map
  have hcongr : ∀ ζ ∈ K, ∀ q ∈ strip, r.map q ∈ M ζ → h q = B (η ζ q) (η ζ q) :=
    fun ζ hζ q hq hqM => (hM _ (hv q hq).1).quadratic_congr (hM ζ hζ) (hmem q hq) hqM
      ⟨v q, (hv q hq).2.symm⟩ _
  set E : ℂ → ℝ × ℝ := fun z => (z.re, z.im) with hE
  set S : Set ℂ := Complex.re ⁻¹' Ioo 0 1 with hS
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hcl : closure S = Complex.re ⁻¹' Icc 0 1 := by
    rw [hS, Complex.closure_preimage_re, closure_Ioo zero_ne_one]
  have hEc : Continuous E := Complex.continuous_re.prodMk Complex.continuous_im
  have hEs : ∀ z ∈ closure S, E z ∈ strip := fun z hz => ⟨hcl.subset hz, trivial⟩
  have hEt : ∀ z ∈ closure S, Tendsto E (𝓝[closure S] z) (𝓝[strip] (E z)) := fun z hz =>
    hEc.continuousWithinAt.tendsto_nhdsWithin hEs
  have hnear : ∀ ζ ∈ K, ∀ q ∈ strip, r.map q ∈ M ζ → ∀ᶠ q' in 𝓝[strip] q, r.map q' ∈ M ζ :=
    fun ζ hζ q hq hqM => ((Conjugation.contMDiffOn_map hr).continuousOn q hq)
      ((hM ζ hζ).isOpen.mem_nhds hqM)
  have hcont : ∀ ζ ∈ K, ∀ q ∈ strip, r.map q ∈ M ζ → ContinuousWithinAt (η ζ) strip q :=
    fun ζ hζ q hq hqM => continuousWithinAt_variation hr (hM ζ hζ).isOpen (hM ζ hζ).contMDiffOn hξ.1
      hq hqM
  have hdiff : ∀ ζ ∈ K, ∀ z ∈ S, r.map (E z) ∈ M ζ → DifferentiableAt ℂ (η ζ ∘ E) z :=
    fun ζ hζ z hz hzM => differentiableAt_variation hJ hu hr hmap hlin (hM ζ hζ).isOpen
      (hM ζ hζ).contMDiffOn (hM ζ hζ).isHolomorphicForOn hξ hk hz hzM
  have hBc : Continuous fun w : V => B w w := by fun_prop
  have hBd : Differentiable ℂ fun w : V => B w w := by fun_prop
  have hSn : ∀ z ∈ S, closure S ∈ 𝓝 z := fun z hz =>
    mem_of_superset (hSo.mem_nhds hz) subset_closure
  have hzero : ∀ z ∈ closure S, h (E z) = 0 := by
    refine fun z hz => eq_zero_of_im_eq_zero_on_edges (g := h ∘ E) ⟨fun z hz => ?_, fun z hz => ?_⟩
      (fun z hz => ?_) ?_ z (hcl.subset hz)
    · have hz' := subset_closure hz
      have hq := hEs z hz'
      refine (((hBd _).comp z (hdiff _ (hv _ hq).1 z hz (hmem _ hq))).congr_of_eventuallyEq
        ?_).differentiableWithinAt
      have h1 := hEt z hz' (hnear _ (hv _ hq).1 _ hq (hmem _ hq))
      rw [nhdsWithin_eq_nhds.2 (hSn z hz)] at h1
      filter_upwards [h1, hSn z hz] with w hw hwS
      exact hcongr _ (hv _ hq).1 _ (hEs w hwS) hw
    · have hq := hEs z hz
      refine (((hBc.tendsto _).comp (hcont _ (hv _ hq).1 _ hq (hmem _ hq))).comp (hEt z hz)).congr'
        ?_
      filter_upwards [hEt z hz (hnear _ (hv _ hq).1 _ hq (hmem _ hq)), self_mem_nhdsWithin]
        with w hw hwS using (hcongr _ (hv _ hq).1 _ (hEs w hwS) hw).symm
    · have hzc : z ∈ closure S := hcl.symm.subset (by rcases hz with h | h <;> simp [h])
      have hq := hEs z hzc
      obtain ⟨h1, h0⟩ := hr.2.2.2.2.1 z.im
      rcases hz with h | h
      · refine (hM _ (hv _ hq).1).im_quadratic hβ (hmem _ hq) ⟨_, (hv _ hq).2.symm⟩ ?_
        have hEz : E z = (0, z.im) := by simp [hE, h]
        rw [hEz, ← h0]
        exact mem_image_of_mem _ (hξ.2 _).1
      · refine (hM _ (hv _ hq).1).im_quadratic hα (hmem _ hq) ⟨_, (hv _ hq).2.symm⟩ ?_
        have hEz : E z = (1, z.im) := by simp [hE, h]
        rw [hEz, ← h1]
        exact mem_image_of_mem _ (hξ.2 _).2
    · obtain ⟨C₁, R₁, h₁⟩ := exists_norm_variation_le (hM x hx).isOpen (hM x hx).contMDiffOn
        hr.2.2.2.2.2.1 (hjM x hx)
      obtain ⟨C₂, R₂, h₂⟩ := exists_norm_variation_le (hM y hy).isOpen (hM y hy).contMDiffOn
        hr.2.2.2.2.2.2 (hjM y hy)
      obtain ⟨δ, hδ, C, hC⟩ := hξ.1.2.2 0
      set D := max C₁ C₂
      have hb : Tendsto (fun t : ℝ => ‖B‖ * (|D| * (C * Real.exp (-δ * t))) *
          (|D| * (C * Real.exp (-δ * t)))) atTop (𝓝 0) := by
        have h3 : Tendsto (fun t : ℝ => Real.exp (-δ * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))
        have h4 := (h3.const_mul C).const_mul |D|
        simpa using (h4.const_mul ‖B‖).mul h4
      refine squeeze_zero_norm' ?_ ((hb.comp tendsto_comap).mono_left inf_le_left)
      filter_upwards [mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop (max R₁ R₂))),
        mem_inf_of_right (mem_principal_self S)] with z hz hzS
      have hq := hEs z (subset_closure hzS)
      have hz' : max R₁ R₂ ≤ |z.im| := hz
      have hξz : ‖ξ (E z)‖ ≤ C * Real.exp (-δ * |z.im|) := by
        simpa using hC _ hq
      obtain ⟨ζ, hζ, hζM, hζη⟩ : ∃ ζ ∈ K, r.map (E z) ∈ M ζ ∧ ‖η ζ (E z)‖ ≤ |D| * ‖ξ (E z)‖ := by
        rcases le_total 0 z.im with h0 | h0
        · rw [abs_of_nonneg h0] at hz'
          obtain ⟨h5, h6⟩ := h₂ (E z) hq (by simpa using (le_max_right _ _).trans hz')
          exact ⟨y, hy, h5,
            (h6 ξ).trans (by gcongr; exact (le_max_right _ _).trans (le_abs_self _))⟩
        · rw [abs_of_nonpos h0] at hz'
          obtain ⟨h5, h6⟩ := h₁ (E z) hq (by simpa using (le_max_left _ _).trans hz')
          exact ⟨x, hx, h5,
            (h6 ξ).trans (by gcongr; exact (le_max_left _ _).trans (le_abs_self _))⟩
      rw [Function.comp_apply, hcongr ζ hζ _ hq hζM]
      have hle := hζη.trans (mul_le_mul_of_nonneg_left hξz (abs_nonneg D))
      refine (B.le_opNorm₂ _ _).trans ?_
      show _ ≤ ‖B‖ * (|D| * (C * Real.exp (-δ * |z.im|))) *
        (|D| * (C * Real.exp (-δ * |z.im|)))
      gcongr
      exact mul_nonneg B.opNorm_nonneg ((norm_nonneg _).trans hle)
  -- the property, by normal maps
  have hiff : ∀ ζ ∈ K, ∀ q ∈ strip, r.map q ∈ M ζ →
      ((∃ w : Fin m → ℂ, mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (v q) w = r.frame q (ξ q)) ↔
        η ζ q = 0) := fun ζ hζ q hq hqM => by
    have h1 := (hM ζ hζ).exists_mfderiv_eq_iff (hj (v q)) (by rwa [← (hv q hq).2])
      (v := r.frame q (ξ q))
    rwa [← (hv q hq).2] at h1
  -- near a point of an edge
  have h1 : (1 : ℂ) ∈ closure S := hcl.symm.subset (by simp)
  have hq1 := hEs 1 h1
  have hζ1 := (hv _ hq1).1
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhdsWithin_iff.1 (hEt 1 h1 (hnear _ hζ1 _ hq1 (hmem _ hq1)))
  have hmem1 : ∀ z ∈ ball (1 : ℂ) (min ρ 1), z.re ≤ 1 →
      0 < z.re ∧ z ∈ closure S ∧ r.map (E z) ∈ M (v (E 1)) := fun z hz hz1 => by
    have h2 := (Complex.abs_re_le_norm (z - 1)).trans_lt
      ((mem_ball_iff_norm.1 hz).trans_le (min_le_right _ _))
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
    have h3 : z ∈ closure S := hcl.symm.subset ⟨by linarith, hz1⟩
    exact ⟨by linarith, h3, hρ' ⟨ball_subset_ball (min_le_left _ _) hz, h3⟩⟩
  obtain ⟨z₀, hz₀, hz₀', hev⟩ := exists_eventually_eq_zero_of_edge (g := η (v (E 1)) ∘ E)
    Complex.one_re (lt_min hρ one_pos) (fun z hz => by
      obtain ⟨h2, h3, h4⟩ := hmem1 z hz.1 (show z.re < 1 from hz.2).le
      exact (hdiff _ hζ1 z ⟨h2, hz.2⟩ h4).differentiableWithinAt) (fun z hz => by
      obtain ⟨h2, h3, h4⟩ := hmem1 z hz.1 hz.2
      exact (hcont _ hζ1 _ (hEs z h3) h4).comp hEc.continuousWithinAt
        fun w hw => hEs w (hmem1 w hw.1 hw.2).2.1) (fun z hz hz1 => by
      obtain ⟨h2, h3, h4⟩ := hmem1 z hz hz1.le
      refine (hM _ hζ1).eq_zero _ ⟨h4, ⟨_, (hv _ (hEs z h3)).2.symm⟩⟩ _ ?_
        ((hcongr _ hζ1 _ (hEs z h3) h4).symm.trans (hzero z h3))
      have hEz : E z = (1, z.im) := by simp [hE, hz1]
      rw [hEz, ← (hr.2.2.2.2.1 z.im).1]
      exact mem_image_of_mem _ (hξ.2 _).2)
  have hz₀S : z₀ ∈ S := ⟨(hmem1 z₀ hz₀ hz₀'.le).1, hz₀'⟩
  have hcs := forall_of_eventually (V := V) (Ω := S) (P := fun z => ∃ w : Fin m → ℂ,
    mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (v (E z)) w = r.frame (E z) (ξ (E z)))
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).isPreconnected (fun z hz _ => by
      have hq := hEs z (subset_closure hz)
      have h2 := hEt z (subset_closure hz) (hnear _ (hv _ hq).1 _ hq (hmem _ hq))
      rw [nhdsWithin_eq_nhds.2 (hSn z hz)] at h2
      obtain ⟨r', hr', hr''⟩ := Metric.mem_nhds_iff.1 (inter_mem h2 (hSo.mem_nhds hz))
      exact ⟨r', hr', η (v (E z)) ∘ E, fun w hw => (hdiff _ (hv _ hq).1 w (hr'' hw).2
        (hr'' hw).1).differentiableWithinAt, fun w hw => hiff _ (hv _ hq).1 _
          (hEs w (subset_closure (hr'' hw).2)) (hr'' hw).1⟩) hz₀S (by
      filter_upwards [hev, hSo.mem_nhds hz₀S, isOpen_ball.mem_nhds hz₀] with w hw hwS hwb
      exact (hiff _ hζ1 _ (hEs w (subset_closure hwS)) (hmem1 w hwb hwS.2.le).2.2).2 hw)
  -- the edges
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ closure S, E z = q :=
    ⟨⟨q.1, q.2⟩, hcl.symm.subset hq.1, rfl⟩
  have hζ := (hv _ hq).1
  refine (hiff _ hζ _ hq (hmem _ hq)).2 ?_
  have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have h2 := (hEt z hz).mono_left (nhdsWithin_mono z subset_closure)
  refine tendsto_nhds_unique ((hcont _ hζ _ hq (hmem _ hq)).tendsto.comp h2)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [h2 (hnear _ hζ _ hq (hmem _ hq)), self_mem_nhdsWithin] with w hw hwS
  exact ((hiff _ hζ _ (hEs w (subset_closure hwS)) hw).1 (hcs w hwS)).symm

end SeidelSmith
