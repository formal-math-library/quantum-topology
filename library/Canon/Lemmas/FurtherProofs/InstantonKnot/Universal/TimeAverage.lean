/-
Forms on connections over the slices of a manifold, averaged over the times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FormAverage
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Sweep

/-!
# Averages over the times

A family of slices in a manifold gives for each time a form on the sections over the manifold.
These forms are averaged over the times with a smooth weight of compact support.  If the form on the
slices is closed, the average is a multiple of the form at one time, up to an exact form.

## Main definition

* `FurtherProofs.InstantonKnot.SectionForm.average`: the average over the times.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv.sweep_of_mem`: the homotopy formula for two
  times of an interval.
* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv.average`: the exterior derivative.
* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv.average_sub`: averages of closed forms.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The line is mapped smoothly to an open interval, and the points near the segments from `s` to
the points of the compact set `K` are fixed. -/
theorem exists_contDiff_forall_mem_eventually_eq {J K : Set ℝ} (hJ : IsOpen J) (hJ' : Convex ℝ J)
    (hK : IsCompact K) (hKJ : K ⊆ J) {s : ℝ} (hs : s ∈ K) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, g t ∈ J) ∧
      ∀ t ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, ∀ᶠ x in 𝓝 (s + r * (t - s)), g x = x := by
  have hKI : K ⊆ Icc (sInf K) (sSup K) := subset_Icc_csInf_csSup hK.bddBelow hK.bddAbove
  obtain ⟨χ, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ) (n := ⊤)
    hJ.isClosed_compl (isClosed_Icc (a := sInf K) (b := sSup K)) (disjoint_compl_left_iff_subset.2
      (hJ'.ordConnected.out (hKJ (hK.sInf_mem ⟨s, hs⟩)) (hKJ (hK.sSup_mem ⟨s, hs⟩))))
  refine ⟨fun t => s + χ t * (t - s), ?_, fun t => ?_, fun t ht r hr => ?_⟩
  · exact contDiff_const.add (χ.contMDiff.contDiff.mul (contDiff_id.sub contDiff_const))
  · by_cases ht : t ∈ J
    · exact hJ'.add_smul_sub_mem (hKJ hs) ht (h2 t)
    · show s + χ t * (t - s) ∈ J
      rw [h0.self_of_nhdsSet t ht, zero_mul, add_zero]
      exact hKJ hs
  · filter_upwards [eventually_nhdsSet_iff_forall.1 h1 _ ((convex_Icc _ _).add_smul_sub_mem (hKI hs)
      (hKI ht) hr)] with x hx
    rw [hx, one_mul, add_sub_cancel]

namespace SectionForm

variable {M V N W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {k : ℕ}

/-- The forms on the slices, averaged over the times with the weight `ρ`. -/
def average (φ : ℝ × N → M) (τ : V →ₗ[ℝ] W) (ρ : ℝ → ℝ)
    (Ω : SectionForm N W k) : SectionForm M V k :=
  .integral volume fun t => ρ t • Ω.comap (restriction (fun y => φ (t, y)) τ)

/-- The primitive only depends on the slices near the times between the two. -/
theorem sweep_comp {φ : ℝ × N → M} {g : ℝ → ℝ} {s c : ℝ} (h : ∀ r ∈ Icc (0 : ℝ) 1,
    ∀ᶠ t in 𝓝 (s + r * c), g t = t) (τ : V →ₗ[ℝ] W) (Ω : SectionForm N W (k + 1)) :
    Ω.sweep (fun p => φ (g p.1, p.2)) τ s c = Ω.sweep φ τ s c := by
  funext A
  refine AlternatingMap.ext fun a => linearIntegral_congr
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_))
  have h1 := h r (Ioc_subset_Icc_self hr)
  have h2 : (fun y => c • deriv (fun t => τ (A (φ (g t, y)))) (s + r * c)) =
      fun y => c • deriv (fun t => τ (A (φ (t, y)))) (s + r * c) := funext fun y =>
    congrArg (c • ·) (Filter.EventuallyEq.deriv_eq (h1.mono fun t ht => by
      show τ (A (φ (g t, y))) = τ (A (φ (t, y)))
      rw [ht]))
  show (Ω (restriction (fun y => φ (g (s + r * c), y)) τ A)).curryLeft _
    (fun i => restriction (fun y => φ (g (s + r * c), y)) τ (a i)) =
      (Ω (restriction (fun y => φ (s + r * c, y)) τ A)).curryLeft _
        fun i => restriction (fun y => φ (s + r * c, y)) τ (a i)
  rw [h2, h1.self_of_nhds]

end SectionForm

namespace MetricBundle

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {m : ℕ} {T : MetricFrame I M m}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T' : MetricFrame I' N n} {F : MetricBundle T V}
  {F' : MetricBundle T' W} {𝒟 : Set (M → V)} {𝒟' : Set (N → W)} {J : Set ℝ} {φ : ℝ × N → M}
  {τ : V →ₗ[ℝ] W} {k : ℕ} {ρ : ℝ → ℝ}

omit [FiniteDimensional ℝ V] in
/-- The slices at the times given by a smooth function. -/
theorem IsSliceFamily.comp (hφ : F.IsSliceFamily F' 𝒟 𝒟' J φ τ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgJ : ∀ t, g t ∈ J) :
    F.IsSliceFamily F' 𝒟 𝒟' univ (fun p => φ (g p.1, p.2)) τ where
  isOpen := isOpen_univ
  convex := convex_univ
  mem hA _ := hφ.mem hA (hgJ _)
  isSmoothFamily {P _ _ _ U B} hU hB := (hφ.isSmoothFamily hU hB).comp_param
    (φ := fun z : ℝ × P => (g z.1, z.2)) (by fun_prop) fun z hz => ⟨hgJ z.1, hz.2⟩

/-- **The homotopy formula** for two times in `J`. -/
theorem IsExtDeriv.sweep_of_mem {Ω : SectionForm N W (k + 1)} (h : F'.IsExtDeriv 𝒟' Ω 0)
    (hφ : F.IsSliceFamily F' 𝒟 𝒟' J φ τ) {s c : ℝ} (hs : s ∈ J) (hc : s + c ∈ J) :
    F.IsExtDeriv 𝒟 (Ω.sweep φ τ s c) (Ω.comap (restriction (fun y => φ (s + c, y)) τ) -
      Ω.comap (restriction (fun y => φ (s, y)) τ)) := by
  obtain ⟨g, hg, hgJ, h1⟩ := exists_contDiff_forall_mem_eventually_eq hφ.isOpen hφ.convex
    (isCompact_singleton.insert s) (insert_subset hs (singleton_subset_iff.2 hc))
      (mem_insert s {s + c})
  replace h1 (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ∀ᶠ x in 𝓝 (s + r * c), g x = x := by
    simpa using h1 (s + c) (by simp) r hr
  have h2 := h.sweep (hφ.comp hg hgJ) (mem_univ s) (c := c) fun _ _ => mem_univ _
  have h3 : g s = s := by simpa using (h1 0 (by simp)).self_of_nhds
  have h4 : g (s + c) = s + c := by simpa using (h1 1 (by simp)).self_of_nhds
  simpa only [SectionForm.sweep_comp h1, h3, h4] using h2

/-- The pull-backs of the forms on the slices depend smoothly on the time. -/
theorem IsExtDeriv.isSmoothForm_comap_slice {Ω : SectionForm N W k} {Ω' : SectionForm N W (k + 1)}
    (h : F'.IsExtDeriv 𝒟' Ω Ω') (hφ : F.IsSliceFamily F' 𝒟 𝒟' J φ τ) :
    F.IsSmoothForm 𝓘(ℝ) 𝒟 J fun t => Ω.comap (restriction (fun y => φ (t, y)) τ) := by
  intro P _ _ _ U B hU hB h𝒟 v
  have hB1 := hφ.isSmoothFamily hU hB
  have h1 := h.contDiffOn (hφ.isOpen.prod hU) hB1 fun z hz => hφ.mem (h𝒟 hz.2) hz.1
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn]
  have h2 : ContDiffOn ℝ ∞ (fun z : P × ℝ => (Ω.pullback fun (z : ℝ × P) y =>
      τ (B z.2 (φ (z.1, y)))) (z.2, z.1) fun i => (0, v i)) (U ×ˢ J) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × P) ℝ fun i => (0, v i)).contDiff.comp_contDiffOn
      (h1.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun z hz => ⟨hz.2, hz.1⟩)
  refine h2.congr fun z hz => congrArg (Ω _) (funext fun i => ?_)
  exact (SectionForm.variation_slice hφ.isOpen hU (fun x => (hB.contDiffOn x).differentiableOn
    (by simp)) (fun y => (hB1.contDiffOn y).differentiableOn (by simp)) hz.2 hz.1 (v i)).symm

/-- **The exterior derivative of an average.** -/
theorem IsExtDeriv.average {Ω : SectionForm N W k} {Ω' : SectionForm N W (k + 1)}
    (h : F'.IsExtDeriv 𝒟' Ω Ω') (hφ : F.IsSliceFamily F' 𝒟 𝒟' J φ τ) (hρ : ContDiff ℝ ∞ ρ)
    (hρ' : HasCompactSupport ρ) (hJ : tsupport ρ ⊆ J) :
    F.IsExtDeriv 𝒟 (Ω.average φ τ ρ) (Ω'.average φ τ ρ) :=
  IsExtDeriv.integral (fun _ ht => h.comap_slice hφ ht) (h.isSmoothForm_comap_slice hφ) hφ.isOpen
    hρ.contMDiff hρ' hJ

/-- The pull-backs of the primitives depend smoothly on the second time. -/
theorem IsExtDeriv.isSmoothForm_sweep {Ω : SectionForm N W (k + 1)} {Ω' : SectionForm N W (k + 2)}
    (h : F'.IsExtDeriv 𝒟' Ω Ω') (hφ : F.IsSliceFamily F' 𝒟 𝒟' univ φ τ) (s : ℝ) :
    F.IsSmoothForm 𝓘(ℝ) 𝒟 univ fun t => Ω.sweep φ τ s (t - s) := by
  intro P _ _ _ U B hU hB h𝒟 v
  have hB1 := hφ.isSmoothFamily hU hB
  set β := Ω.pullback fun (z : ℝ × P) y => τ (B z.2 (φ (z.1, y)))
  have hβ : ContDiffOn ℝ ∞ β (univ ×ˢ U) :=
    h.contDiffOn (isOpen_univ.prod hU) hB1 fun z hz => hφ.mem (h𝒟 hz.2) hz.1
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn]
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z.1 hz.1
  have hS : Convex ℝ (Metric.ball z.1 r ×ˢ (univ : Set ℝ)) := (convex_ball _ _).prod convex_univ
  have hSo : IsOpen (Metric.ball z.1 r ×ˢ (univ : Set ℝ)) := Metric.isOpen_ball.prod isOpen_univ
  have h1 : ContDiffOn ℝ ∞ (fun q : (P × ℝ) × ℝ => (β ((s, q.1.1) + q.2 • (q.1.2 - s, (0 : P)))
      ).curryLeft (q.1.2 - s, 0)) ((Metric.ball z.1 r ×ˢ univ) ×ˢ Icc 0 1) := by
    refine ContDiffOn.clm_apply ?_ (by fun_prop)
    refine (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := ℝ × P) (F := ℝ)
      (n := k)).toContinuousLinearMap.contDiff.comp_contDiffOn
        (hβ.comp (by fun_prop) fun q hq => ⟨mem_univ _, hball ?_⟩)
    simpa using hq.1.1
  have h2 := (ConvexPrimitive.contDiffOn_parametric_integral hS hSo.uniqueDiffOn
    ((ContinuousAlternatingMap.apply ℝ (ℝ × P) ℝ fun i => ContinuousLinearMap.inr ℝ ℝ P
      (v i)).contDiff.comp_contDiffOn h1)).contDiffAt
        (hSo.mem_nhds ⟨Metric.mem_ball_self hr, mem_univ z.2⟩)
  refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hSo.mem_nhds ⟨Metric.mem_ball_self hr, mem_univ z.2⟩] with q hq
  have h3 : (univ : Set ℝ) ×ˢ {q.1} ⊆ univ ×ˢ U :=
    prod_mono Subset.rfl (singleton_subset_iff.2 (hball hq.1))
  rw [SectionForm.pullback_sweep isOpen_univ convex_univ hU
    (fun x => (hB.contDiffOn x).differentiableOn (by simp))
    (fun y => (hB1.contDiffOn y).differentiableOn (by simp)) hβ (mem_univ s) (fun _ _ => mem_univ _)
    (hball hq.1)]
  exact ConvexPrimitive.translationPrimitive_apply (w := (q.2 - s, (0 : P)))
    (convex_univ.prod (convex_singleton q.1)) (fun x hx => ⟨mem_univ _, by simpa using hx.2⟩)
      (hβ.mono h3) (x := (s, q.1)) ⟨mem_univ s, rfl⟩ _

/-- **The average of a closed form** is a multiple of the form at one time, up to an exact form. -/
theorem IsExtDeriv.average_sub {Ω : SectionForm N W (k + 1)} (h : F'.IsExtDeriv 𝒟' Ω 0)
    (hφ : F.IsSliceFamily F' 𝒟 𝒟' J φ τ) (hρ : ContDiff ℝ ∞ ρ) (hρ' : HasCompactSupport ρ)
    (hJ : tsupport ρ ⊆ J) {s : ℝ} (hs : s ∈ J) :
    F.IsExtDeriv 𝒟 (.integral volume fun t => ρ t • Ω.sweep φ τ s (t - s))
      (Ω.average φ τ ρ - (∫ t, ρ t) • Ω.comap (restriction (fun y => φ (s, y)) τ)) := by
  obtain ⟨g, hg, hgJ, h1⟩ := exists_contDiff_forall_mem_eventually_eq hφ.isOpen hφ.convex
    (hρ'.isCompact.insert s) (insert_subset hs hJ) (mem_insert s (tsupport ρ))
  have h2 := IsExtDeriv.integral (μ := volume) (O := univ) (fun t _ => h.sweep (hφ.comp hg hgJ)
    (mem_univ s) (c := t - s) fun _ _ => mem_univ _) (h.isSmoothForm_sweep (hφ.comp hg hgJ) s)
      isOpen_univ hρ.contMDiff hρ' (subset_univ _)
  have h3 (t : ℝ) (ht : t ∉ tsupport ρ) : ρ t = 0 := image_eq_zero_of_notMem_tsupport ht
  have h4 : (fun t => ρ t • Ω.sweep (fun p => φ (g p.1, p.2)) τ s (t - s)) =
      fun t => ρ t • Ω.sweep φ τ s (t - s) := funext fun t => by
    by_cases ht : t ∈ tsupport ρ
    · rw [SectionForm.sweep_comp (h1 t (mem_insert_of_mem _ ht))]
    · rw [h3 t ht, zero_smul, zero_smul]
  rw [h4] at h2
  convert h2 using 1
  refine funext fun A => AlternatingMap.ext fun a => ?_
  set f : ℝ → ℝ := fun t => Ω.comap (restriction (fun y => φ (t, y)) τ) A a
  have hs' : g s = s := by
    simpa using (h1 s (mem_insert s _) 0 (left_mem_Icc.2 zero_le_one)).self_of_nhds
  have h5 : (fun t => ρ t * f t) - (fun t => ρ t * f s) =
      fun t => ρ t * (f (g (s + (t - s))) - f (g s)) := funext fun t => by
    by_cases ht : t ∈ tsupport ρ
    · have ht' : g t = t := by
        simpa using (h1 t (mem_insert_of_mem _ ht) 1 (right_mem_Icc.2 zero_le_one)).self_of_nhds
      rw [add_sub_cancel, ht', hs', mul_sub]
      rfl
    · simp [h3 t ht]
  refine Eq.trans ?_ (congrArg (linearIntegral volume) h5)
  rw [map_sub, linearIntegral_apply ((hρ.continuous.integrable_of_hasCompactSupport
    hρ').mul_const _), integral_mul_const]
  rfl

end MetricBundle

end FurtherProofs.InstantonKnot
