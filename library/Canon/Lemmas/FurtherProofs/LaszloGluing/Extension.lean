/-
Sections with poles extend to smooth families.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular
import Canon.Lemmas.FurtherProofs.LaszloGluing.Solution

/-!
# Extension of sections to smooth families

A section with poles at one orbit, of a flat bundle over a closed surface, extends to a smooth family
of sections of the bundles for the parameters nearby, if poles of sufficiently high order are allowed.

## Main results

* `LaszloRoute.exists_isPolarFamily`
-/

noncomputable section

open Set Filter Topology FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups ContDiff

namespace LaszloRoute

variable {Γ : Type*} [Group Γ] {E A κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] [Fintype κ] {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)}
  {μ : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A} {q : ℂ} {r : ℝ} {n : ℕ} {e : κ → ℕ} {b : κ → A}

/-- The difference of two families with poles. -/
theorem IsSmoothPolar.sub {F G F' G' : E → ℂ → A} (h : IsSmoothPolar R x₀ ι q r n F G)
    (h' : IsSmoothPolar R x₀ ι q r n F' G') :
    IsSmoothPolar R x₀ ι q r n (fun x z => F x z - F' x z) fun x s => G x s - G' x s where
  isSmoothNear z hz hne := (h.isSmoothNear z hz hne).sub (h'.isSmoothNear z hz hne)
  isSmoothNear_disc s hs := (h.isSmoothNear_disc s hs).sub (h'.isSmoothNear_disc s hs)
  eq_smul := by
    filter_upwards [h.eq_smul, h'.eq_smul] with x h1 h2 s hs h0
    rw [h1 s hs h0, h2 s hs h0, smul_sub]

/-- The averages of a test function over a family, for the coefficients of `dz̄`. -/
theorem isSmoothNear_average_bar [CompleteSpace A] (h : IsFactorFamily R x₀ ι μ j) {D : ℂ → A}
    (hD : IsTestFunction D) : (∀ z ∈ upperHalfPlaneSet, IsSmoothNear R x₀
      (fun x => average (ι x) (barFactor (ι x) fun γ => j γ x) D) z) ∧
    ∀ᶠ x in 𝓝[R] x₀,
      ContDiffOn ℝ ∞ (average (ι x) (barFactor (ι x) fun γ => j γ x) D) upperHalfPlaneSet ∧
      IsAutomorphic (ι x) (barFactor (ι x) fun γ => j γ x)
        (average (ι x) (barFactor (ι x) fun γ => j γ x) D) := by
  have hL := hD.hasCompactSupport.isCompact
  have hs := subset_tsupport D
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨K, hK, hKn, hKU⟩ := exists_compact_between (isCompact_singleton (x := z))
      isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hz)
    obtain ⟨S, hS⟩ := h.exists_finset hK hKU hL hD.tsupport_subset
    refine ⟨twistedSum μ (barFamily μ j) S fun _ => D, ?_, ?_⟩
    · filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
      exact h.contDiffAt_twistedSum hw (fun γ => h.contDiffAt_barFamily γ hw) (g := fun _ => D)
        (fun y => hD.contDiff.contDiffAt.comp (x₀, y) contDiffAt_snd) S
    · obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (hKn rfl))
      refine eventually_of_ball hδ ?_
      filter_upwards [hS, self_mem_nhdsWithin] with x hx hxR w hw
      exact (h.twistedSum_eq hxR (hKU (hδK hw)) (hx w (hδK hw)) (g := fun _ => D) hs).2.symm
  · obtain ⟨M, -, -, hM⟩ := h.exists_isCompact
    filter_upwards [hM, self_mem_nhdsWithin] with x hx hxR
    exact ⟨contDiffOn_average hx.1 hL hD.tsupport_subset hs
      (fun γ => (contDiffOn_barFactor (j := fun γ => j γ x) (h.differentiableOn x hxR γ)).2)
      hD.contDiff,
      (h.isFactor x hxR).barFactor.isAutomorphic_average hx.1 hL hD.tsupport_subset hs⟩

variable {ι₀ : Γ →* SL(2, ℝ)} {j₀ : Γ → ℂ → A} {f g : ℂ → A}

/-- A section is holomorphic near the points off the orbit of the pole. -/
theorem IsPolarSection.analyticAt [CompleteSpace A] (hf : IsPolarSection ι₀ j₀ q r n f g)
    (h : IsProperCocompact ι₀) (hq : q ∈ upperHalfPlaneSet) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hne : ∀ γ, moebius (ι₀ γ) z ≠ q) : AnalyticAt ℂ f z := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [eventually_nhdsWithin_iff.1 (eventually_moebius_ne h hq hz)] with y hy
  rcases eq_or_ne y z with rfl | h0
  · exact hf.differentiableAt y hz hne
  · exact hf.differentiableAt y (hy h0).1 (hy h0).2

/-- A section as a constant family. -/
theorem IsPolarSection.isSmoothPolar [CompleteSpace A] (hf : IsPolarSection ι₀ j₀ q r n f g)
    (h : IsProperCocompact ι₀) (hq : q ∈ upperHalfPlaneSet) :
    IsSmoothPolar (univ : Set ℝ) 0 (fun _ => ι₀) q r n (fun _ => f) fun _ => g where
  isSmoothNear _ hz hne := isSmoothNear_of_contDiffAt
    ((hf.analyticAt h hq hz hne).eventually_analyticAt.mono fun w hw =>
      (hw.contDiffAt.restrict_scalars ℝ).comp ((0 : ℝ), w) contDiffAt_snd)
  isSmoothNear_disc _ hs := isSmoothNear_of_contDiffAt
    (((hf.differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds hs)).eventually_analyticAt).mono
      fun w hw => (hw.contDiffAt.restrict_scalars ℝ).comp ((0 : ℝ), w) contDiffAt_snd)
  eq_smul := Eventually.of_forall fun _ => hf.eq_smul

/-- A function with poles that is smooth off the poles is a section if `∂̄` of it vanishes there. -/
theorem isPolarSection_of_dzbar [CompleteSpace A]
    (h : IsSmoothPolar (univ : Set ℝ) 0 (fun _ => ι₀) q r n (fun _ => f) fun _ => g)
    (hf : IsAutomorphic ι₀ j₀ f)
    (hd : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι₀ γ) z ≠ q) → dzbar f z = 0)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι₀ γ) w ∈ Metric.ball q r → γ = 1) :
    IsPolarSection ι₀ j₀ q r n f g := by
  have h1 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι₀ γ) z ≠ q) → DifferentiableAt ℂ f z :=
    fun z hz hne => differentiableAt_of_dzbar_eq_zero (((h.isSmoothNear z hz hne
      ).eventually_contDiffAt (mem_univ _)).self_of_nhds.differentiableAt (by simp)) (hd z hz hne)
  have h2 : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → g s = s ^ n • f (q + s) :=
    h.eq_smul.self_of_nhdsWithin (mem_univ _)
  refine ⟨hf, h1, ?_, h2⟩
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [Metric.ball_eq_empty.2 hr0]
    exact differentiableOn_empty
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (Metric.ball_mem_nhds 0 hr0)).1 ⟨fun s hs => ?_, ((h.isSmoothNear_disc 0
      (Metric.mem_ball_self hr0)).eventually_contDiffAt (mem_univ _)).self_of_nhds.continuousAt⟩
  have hw : q + s ∈ Metric.ball q r := by simpa using hs.1
  have h3 : DifferentiableAt ℂ f (q + s) := h1 _ (hrU hw)
    (moebius_ne_of_mem_ball hrU hr hw fun h0 => hs.2 (add_eq_left.1 h0))
  refine (DifferentiableAt.congr_of_eventuallyEq ((differentiableAt_id.pow n).smul
    (h3.comp s (f := fun s => q + s) (by fun_prop))) ?_).differentiableWithinAt
  filter_upwards [(Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hs] with t ht
    using h2 t ht.1 ht.2

/-- `∂̄` of a difference. -/
theorem dzbar_sub {f f' : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hf' : DifferentiableAt ℝ f' z) :
    dzbar (fun w => f w - f' w) z = dzbar f z - dzbar f' z := by
  rw [dzbar, fderiv_fun_sub hf hf', sub_apply, sub_apply, smul_sub, sub_add_sub_comm, smul_sub]
  rfl

/-- The difference of two functions with poles and the same `∂̄` is a section. -/
theorem isPolarSection_sub [CompleteSpace A] {f' g' : ℂ → A}
    (h : IsSmoothPolar (univ : Set ℝ) 0 (fun _ => ι₀) q r n (fun _ => f) fun _ => g)
    (h' : IsSmoothPolar (univ : Set ℝ) 0 (fun _ => ι₀) q r n (fun _ => f') fun _ => g')
    (hf : IsAutomorphic ι₀ j₀ f) (hf' : IsAutomorphic ι₀ j₀ f')
    (hd : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι₀ γ) z ≠ q) → dzbar f z = dzbar f' z)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι₀ γ) w ∈ Metric.ball q r → γ = 1) :
    IsPolarSection ι₀ j₀ q r n (fun z => f z - f' z) fun s => g s - g' s := by
  refine isPolarSection_of_dzbar (h.sub h') (fun γ z hz => ?_) (fun z hz hne => ?_) hrU hr
  · rw [mul_sub, hf γ z hz, hf' γ z hz]
  · have h2 := ((h.isSmoothNear z hz hne).eventually_contDiffAt (mem_univ _)).self_of_nhds
    have h3 := ((h'.isSmoothNear z hz hne).eventually_contDiffAt (mem_univ _)).self_of_nhds
    rw [dzbar_sub (h2.differentiableAt (by simp)) (h3.differentiableAt (by simp)), hd z hz hne,
      sub_self]

/-- **A section with poles is an average** of a function with compact support and one pole. -/
theorem exists_average_eq [CompleteSpace A] (h : IsProperCocompact ι₀) (hj : IsFactor ι₀ j₀)
    (hjh : ∀ γ, DifferentiableOn ℂ (j₀ γ) upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet)
    (hr0 : 0 < r) (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι₀ γ) w ∈ Metric.ball q r → γ = 1)
    (hf : IsPolarSection ι₀ j₀ q r n f g) :
    ∃ V H D : ℂ → A, (∃ L, IsCompact L ∧ L ⊆ upperHalfPlaneSet ∧ ∀ y ∉ L, V y = 0) ∧
      (∀ y ≠ q, ContDiffAt ℝ ∞ V y ∧ dzbar V y = D y) ∧ ContDiff ℝ ∞ H ∧
      (∀ s ≠ 0, H s = s ^ n • V (q + s)) ∧ IsTestFunction D ∧
      ∀ z ∈ upperHalfPlaneSet, average ι₀ j₀ V z = f z := by
  have hqr : q ∈ Metric.ball q r := Metric.mem_ball_self hr0
  -- points of the disc other than the centre are not in the orbit
  have hoff : ∀ w ∈ Metric.ball q r \ {q}, ∀ γ, moebius (ι₀ γ) w ≠ q := fun w hw =>
    moebius_ne_of_mem_ball hrU hr hw.1 hw.2
  have ho : IsOpen (Metric.ball q r \ {q}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hfd : DifferentiableOn ℂ f (Metric.ball q r \ {q}) := fun w hw =>
    (hf.differentiableAt w (hrU hw.1) (hoff w hw)).differentiableWithinAt
  have hfs : ContDiffOn ℝ ∞ f (Metric.ball q r \ {q}) := (hfd.contDiffOn ho).restrict_scalars ℝ
  obtain ⟨ψ, hψ, hψc, hψr, hψ1⟩ := exists_eventuallyEq_one (isCompact_singleton (x := q))
    Metric.isOpen_ball (singleton_subset_iff.2 hqr)
  have hψ0 : ∀ y ∉ Metric.ball q r, ψ =ᶠ[𝓝 y] 0 := fun y hy =>
    notMem_tsupport_iff_eventuallyEq.1 fun hm => hy (hψr hm)
  -- the part of the section near the pole
  have hV₁ : ∀ y ≠ q, ContDiffAt ℝ ∞ (fun y => ψ y • f y) y ∧
      dzbar (fun y => ψ y • f y) y = dzbar ψ y • f y := fun y hy => by
    by_cases hyr : y ∈ Metric.ball q r
    · have h1 := hfs.contDiffAt (ho.mem_nhds ⟨hyr, hy⟩)
      refine ⟨hψ.contDiffAt.smul h1, ?_⟩
      rw [dzbar_smul (hψ.differentiable (by simp) y) (h1.differentiableAt (by simp)),
        dzbar_eq_zero_of_differentiableAt (hfd.differentiableAt (ho.mem_nhds ⟨hyr, hy⟩)), smul_zero,
        add_zero]
    · have h1 : (fun y => ψ y • f y) =ᶠ[𝓝 y] fun _ => 0 := (hψ0 y hyr).mono fun w hw => by
        simp only [hw, Pi.zero_apply, zero_smul]
      refine ⟨contDiffAt_const.congr_of_eventuallyEq h1, ?_⟩
      rw [(dz_congr h1).2, (dz_congr (hψ0 y hyr)).2]
      simp [dzbar]
  have hH₁ : ContDiff ℝ ∞ fun s => ψ (q + s) • g s := contDiff_iff_contDiffAt.2 fun s => by
    by_cases hs : s ∈ Metric.ball 0 r
    · exact (hψ.contDiffAt.comp s (f := fun s => q + s) (by fun_prop)).smul
        (((hf.differentiableOn.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ).contDiffAt
          (Metric.isOpen_ball.mem_nhds hs))
    · refine (contDiffAt_const (c := (0 : A))).congr_of_eventuallyEq ?_
      have h1 : Tendsto (fun s => q + s) (𝓝 s) (𝓝 (q + s)) :=
        (continuous_const.add continuous_id).continuousAt
      filter_upwards [h1.eventually (hψ0 (q + s) (by simpa using hs))] with t ht
      rw [ht, Pi.zero_apply, zero_smul]
  have hL₁ : ∀ y ∉ tsupport ψ, ψ y • f y = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hs₁ : Function.support (fun y => ψ y • f y) ⊆ tsupport ψ := fun y hy =>
    by_contra fun hn => hy (hL₁ y hn)
  have e₁ : ∀ s ≠ 0, ψ (q + s) • g s = s ^ n • ψ (q + s) • f (q + s) := fun s hs => by
    by_cases hsr : s ∈ Metric.ball 0 r
    · rw [hf.eq_smul s hsr hs, smul_comm]
    · rw [(hψ0 (q + s) (by simpa using hsr)).self_of_nhds, Pi.zero_apply, zero_smul, zero_smul,
        smul_zero]
  have hp₁ := (isPolePart_const (x₀ := (0 : ℝ)) hψc (hψr.trans hrU) hL₁ (fun y hy => (hV₁ y hy).1)
    hH₁ e₁).isSmoothPolar_average (hj.isFactorFamily hjh h) hrU hr
  -- the rest vanishes near the orbit
  set u : ℂ → A := fun z => f z - average ι₀ j₀ (fun y => ψ y • f y) z with hu
  have hua : IsAutomorphic ι₀ j₀ u := fun γ z hz => by
    rw [hu]
    beta_reduce
    rw [mul_sub, hf.isAutomorphic γ z hz,
      hj.isAutomorphic_average h hψc (hψr.trans hrU) hs₁ γ z hz]
  have hu0 : ∀ᶠ w in 𝓝 q, u w = 0 := by
    filter_upwards [hψ1 q rfl, Metric.isOpen_ball.mem_nhds hqr] with w hw hwr
    have h1 : ∀ γ, moebius (ι₀ γ) w ∈ tsupport ψ → γ ∈ ({1} : Finset Γ) := fun γ hγ =>
      Finset.mem_singleton.2 (hr w hwr γ (hψr hγ))
    rw [hu]
    beta_reduce
    rw [average_eq_sum h1 hs₁, Finset.sum_singleton, hj.one_eq w (hrU hwr), map_one,
      moebius_one (hrU hwr), one_mul, hw, one_smul, sub_self]
  have hus : ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ u z := fun z hz => by
    by_cases hz' : ∀ γ, moebius (ι₀ γ) z ≠ q
    · exact ((hf.analyticAt h hq hz hz').contDiffAt.restrict_scalars ℝ).sub
        ((hp₁.isSmoothNear z hz hz').eventually_contDiffAt (mem_univ _)).self_of_nhds
    · push Not at hz'
      obtain ⟨γ, hγ⟩ := hz'
      refine (contDiffAt_const (c := (0 : A))).congr_of_eventuallyEq ?_
      have h1 : Tendsto (moebius (ι₀ γ)) (𝓝 z) (𝓝 q) :=
        hγ ▸ (differentiableAt_moebius (ι₀ γ) hz).continuousAt
      filter_upwards [h1.eventually hu0, isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw hwU
      rw [← hua γ w hwU, hw, mul_zero]
  obtain ⟨χ, hχ⟩ := exists_isCutoff h
  have hχ0 : ∀ y ∉ tsupport χ, (χ y : ℂ) • u y = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_smul]
  have hs₂ : Function.support (fun y => (χ y : ℂ) • u y) ⊆ tsupport χ := fun y hy =>
    by_contra fun hn => hy (hχ0 y hn)
  have ht₂ : tsupport (fun y => (χ y : ℂ) • u y) ⊆ tsupport χ :=
    closure_minimal hs₂ (isClosed_tsupport χ)
  have hV₂ : IsTestFunction fun y => (χ y : ℂ) • u y := by
    refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, hχ.hasCompactSupport.of_isClosed_subset
      (isClosed_tsupport _) ht₂, ht₂.trans hχ.tsupport_subset⟩
    by_cases hy : y ∈ upperHalfPlaneSet
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y hχ.contDiff.contDiffAt).smul (hus y hy)
    · refine (contDiffAt_const (c := (0 : A))).congr_of_eventuallyEq ?_
      exact notMem_tsupport_iff_eventuallyEq.1 fun hm => hy (hχ.tsupport_subset (ht₂ hm))
  have hD₁ : IsTestFunction fun y => dzbar ψ y • f y := by
    have h0 : ∀ y ∉ tsupport ψ, dzbar ψ y • f y = 0 := fun y hy => by
      rw [(dz_of_notMem_tsupport hy).2, zero_smul]
    have ht : tsupport (fun y => dzbar ψ y • f y) ⊆ tsupport ψ :=
      closure_minimal (fun y hy => by_contra fun hn => hy (h0 y hn)) (isClosed_tsupport ψ)
    refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, hψc.of_isClosed_subset (isClosed_tsupport _) ht,
      ht.trans (hψr.trans hrU)⟩
    by_cases hyr : y ∈ Metric.ball q r
    · rcases eq_or_ne y q with rfl | hy
      · refine (contDiffAt_const (c := (0 : A))).congr_of_eventuallyEq ?_
        filter_upwards [(hψ1 y rfl).eventually_nhds] with w hw
        rw [(dz_congr hw).2]
        simp [dzbar]
      · exact (contDiff_dzbar hψ).contDiffAt.smul (hfs.contDiffAt (ho.mem_nhds ⟨hyr, hy⟩))
    · refine (contDiffAt_const (c := (0 : A))).congr_of_eventuallyEq ?_
      exact notMem_tsupport_iff_eventuallyEq.1 fun hm => hyr (hψr (ht hm))
  have hD₂ := hV₂.dzbar
  refine ⟨fun y => ψ y • f y + (χ y : ℂ) • u y, fun s => ψ (q + s) • g s +
    s ^ n • (χ (q + s) : ℂ) • u (q + s), fun y => dzbar ψ y • f y +
      dzbar (fun y => (χ y : ℂ) • u y) y, ⟨tsupport ψ ∪ tsupport χ, hψc.union hχ.hasCompactSupport,
    union_subset (hψr.trans hrU) hχ.tsupport_subset, fun y hy => ?_⟩, fun y hy => ⟨?_, ?_⟩, ?_,
    fun s hs => ?_, ⟨?_, ?_, ?_⟩, fun z hz => ?_⟩
  · beta_reduce
    rw [hL₁ y fun hm => hy (Or.inl hm), hχ0 y fun hm => hy (Or.inr hm), add_zero]
  · exact (hV₁ y hy).1.add hV₂.contDiff.contDiffAt
  · exact (dz_add ((hV₁ y hy).1.differentiableAt (by simp))
      (hV₂.contDiff.differentiable (by simp) y)).2.trans (congrArg (· + _) (hV₁ y hy).2)
  · exact hH₁.add ((contDiff_id.pow n).smul (hV₂.contDiff.comp (contDiff_const.add contDiff_id)))
  · beta_reduce
    rw [smul_add, e₁ s hs]
  · exact hD₁.contDiff.add hD₂.contDiff
  · exact hD₁.hasCompactSupport.add hD₂.hasCompactSupport
  · exact (tsupport_add _ _).trans (union_subset hD₁.tsupport_subset hD₂.tsupport_subset)
  · rw [average_add h (hψc.union hχ.hasCompactSupport)
      (union_subset (hψr.trans hrU) hχ.tsupport_subset) (hs₁.trans subset_union_left)
      (hs₂.trans subset_union_right) hz, hua.average_smul hz ?_, hu]
    · exact add_sub_cancel _ _
    · simpa using hχ.finsum_smul (V := ℂ) h hz 1

/-- **Sections extend to smooth families**, if the cut-off poles of order at most `n` detect the
holomorphic forms of the dual factor. -/
theorem exists_isPolarFamily [CompleteSpace A] [ProperSpace A] (h : IsFactorFamily R x₀ ι μ j)
    (hq : q ∈ upperHalfPlaneSet) (hr0 : 0 < r) (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ Metric.ball q r, ∀ γ,
      moebius (ι x γ) w ∈ Metric.ball q r → γ = 1) (he : ∀ k, e k < n)
    (hdual : ∀ φ, IsDualForm (ι x₀) (fun γ => j γ x₀) φ →
      (∀ k, ∫ z in upperHalfPlaneSet, φ z (polarBar q (e k) z • b k) = 0) →
        ∀ z ∈ upperHalfPlaneSet, φ z = 0)
    (hf : IsPolarSection (ι x₀) (fun γ => j γ x₀) q r n f g) :
    ∃ F G : E → ℂ → A, IsPolarFamily R x₀ ι j q r n F G ∧
      ∀ z ∈ upperHalfPlaneSet, F x₀ z = f z := by
  obtain ⟨M, -, -, hM⟩ := h.exists_isCompact
  have hp := (hM.self_of_nhdsWithin h.mem).1
  have hr₀ := hr.self_of_nhdsWithin h.mem
  obtain ⟨V, H, D, ⟨L, hL, hLU, hVL⟩, hV, hH, hVH, hD, hVf⟩ := exists_average_eq hp
    (h.isFactor x₀ h.mem) (h.differentiableOn x₀ h.mem) hq hr0 hrU hr₀ hf
  have hsL : Function.support V ⊆ L := fun y hy => by_contra fun hn => hy (hVL y hn)
  have hV1 : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (x' : E'),
      IsPolePart x' q n (fun _ => V) fun _ => H := fun x' =>
    isPolePart_const hL hLU hVL (fun y hy => (hV y hy).1) hH hVH
  obtain ⟨hη, hηx⟩ := isSmoothNear_average_bar h hD
  set η : E → ℂ → A := fun x => average (ι x) (barFactor (ι x) fun γ => j γ x) D with hηd
  -- `∂̄` of the average
  have hdz : ∀ x ∈ R, IsProperCocompact (ι x) → ∀ z ∈ upperHalfPlaneSet,
      (∀ γ, moebius (ι x γ) z ≠ q) → dzbar (average (ι x) (fun γ => j γ x) V) z = η x z :=
    fun x hx hxp z hz hne => dzbar_average_eq hxp (h.differentiableOn x hx) hL hLU hVL
      (fun y hy => ⟨(hV y hy).1.differentiableAt (by simp), (hV y hy).2⟩) hz hne
  have hη0 : ∀ z ∈ upperHalfPlaneSet, η x₀ z = 0 := fun z hz => by
    have h1 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) z ≠ q) → η x₀ z = 0 :=
      fun z hz hne => by
        have h2 : average (ι x₀) (fun γ => j γ x₀) V =ᶠ[𝓝 z] f :=
          eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) hVf
        rw [← hdz x₀ h.mem hp z hz hne, (dz_congr h2).2,
          dzbar_eq_zero_of_differentiableAt (hf.differentiableAt z hz hne)]
    have h2 : ContinuousAt (η x₀) z := ((hηx.self_of_nhdsWithin h.mem).1.continuousOn).continuousAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
    refine tendsto_nhds_unique (h2.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ?_) (l := 𝓝[≠] z)
    filter_upwards [eventually_moebius_ne hp hq hz] with y hy using (h1 y hy.1 hy.2).symm
  obtain ⟨U, W, hU, hUx, hU0⟩ := exists_solution h hq hrU hr he hdual hη hηx
  obtain ⟨hU0, hW0⟩ := hU0 hη0
  have hF := ((hV1 x₀).isSmoothPolar_average h hrU hr₀).sub hU
  refine ⟨_, _, ⟨hF, ?_⟩, fun z hz => ?_⟩
  · filter_upwards [hM, hUx, hr, self_mem_nhdsWithin] with x hxM hxU hxr hxR
    have hj := h.isFactor x hxR
    have h1 := (hV1 (0 : ℝ)).isSmoothPolar_average (hj.isFactorFamily (h.differentiableOn x hxR)
      hxM.1) hrU hxr
    exact isPolarSection_sub h1 hxU.2.1 (hj.isAutomorphic_average hxM.1 hL hLU hsL) hxU.1
      (fun z hz hne => (hdz x hxR hxM.1 z hz hne).trans (hxU.2.2 z hz hne).symm) hrU hxr
  · rw [hU0, Pi.zero_apply, sub_zero, hVf z hz]

end LaszloRoute

end
