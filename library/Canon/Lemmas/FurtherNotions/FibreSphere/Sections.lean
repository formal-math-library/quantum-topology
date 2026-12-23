/-
Fibres of functions with simple poles.
-/
import Canon.Lemmas.FurtherNotions.FibreSphere.Extension
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Ramification
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Infinitesimal

/-!
# The fibres of a function with simple poles

Let a function on a compact connected surface be holomorphic but for finitely many simple poles.
Near a point where its derivative does not vanish, and near a pole, it has a holomorphic section;
and over a value without critical points it has as many points as there are poles.

## Main results

* `FurtherNotions.exists_section`, `FurtherNotions.exists_section_of_pole`: the sections.
* `FurtherNotions.finite_and_ncard_fibre`: the number of points.
-/

open Set Function Filter Topology StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {f : X → ℂ}
  {P : Finset X}

/-- A local inverse in a chart is one of the surface. -/
theorem mdifferentiableAt_symm_comp {x : X} {h : ℂ → ℂ} {w : ℂ} (hh : DifferentiableAt ℂ h w)
    (hw : h w ∈ (chartAt ℂ x).target) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => (chartAt ℂ x).symm (h w)) w :=
  MDifferentiableAt.comp (I' := 𝓘(ℂ)) w (g := (chartAt ℂ x).symm)
    (((contMDiffOn_symm_of_mem_maximalAtlas (n := ω)
      (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt
        ((chartAt ℂ x).open_target.mem_nhds hw)).mdifferentiableAt (by simp))
    (mdifferentiableAt_iff_differentiableAt.2 hh)

/-- At a point where the increment has order one a function holomorphic off finitely many poles has
a holomorphic section. -/
theorem exists_section (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0) {x : X} (hx : x ∉ P)
    (h1 : RiemannSurface.order (fun y => f y - f x) x = 1) :
    ∃ s : ℂ → X, s (f x) = x ∧
      ∀ᶠ w in 𝓝 (f x), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s w ∧ f (s w) = w := by
  have ha : AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    analyticAt_chart (mem_chart_source ℂ x) <| eventually_of_mem
      (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hhol y hy
  have hval : (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = f x := by
    rw [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  have hd : deriv (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
    have h := formOrder_deriv_add_one hhol hneg x
    rw [h1, formOrder] at h
    have h0 : meromorphicOrderAt (deriv (f ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) = 0 := by
      generalize hk : meromorphicOrderAt (deriv (f ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) = k
      have h' : k + 1 = 1 := hk ▸ h
      cases k with
      | top => simp at h'
      | coe k =>
        have : (k : ℤ) + 1 = 1 := by exact_mod_cast h'
        simp [show k = 0 by omega]
    rw [ha.deriv.meromorphicOrderAt_eq] at h0
    refine ha.deriv.analyticOrderAt_eq_zero.1 ?_
    generalize analyticOrderAt (deriv (f ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) = k at h0
    cases k with
    | top => simp at h0
    | coe k => simpa using h0
  obtain ⟨h, hh0, hh⟩ := exists_localInverse ha hd
  rw [hval] at hh0 hh
  have hcont : ContinuousAt h (f x) := hh.self_of_nhds.1.continuousAt
  refine ⟨fun w => (chartAt ℂ x).symm (h w), ?_, ?_⟩
  · simp only [hh0, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  · filter_upwards [hh, hcont.eventually ((chartAt ℂ x).open_target.mem_nhds
      (by rw [hh0]; exact mem_chart_target ℂ x))] with w hw hwt
    exact ⟨mdifferentiableAt_symm_comp hw.1 hwt, hw.2⟩

/-- At a simple pole the reciprocal of a function has a holomorphic section. -/
theorem exists_section_of_pole {p : X} (hp : RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)) :
    ∃ s : ℂ → X, s 0 = p ∧
      ∀ᶠ z in 𝓝 0, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s z ∧ (z ≠ 0 → s z ≠ p ∧ f (s z) = z⁻¹) := by
  set c := chartAt ℂ p p with hc
  have hm : MeromorphicAt (f ∘ (chartAt ℂ p).symm) c :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by
      rw [show meromorphicOrderAt (f ∘ (chartAt ℂ p).symm) c = _ from hp]
      exact_mod_cast (by norm_num : (-1 : ℤ) ≠ 0))
  obtain ⟨k, hk, hk0, hev⟩ := (meromorphicOrderAt_eq_int_iff hm).1 hp
  set g : ℂ → ℂ := fun w => (w - c) * (k w)⁻¹ with hg
  have hga : AnalyticAt ℂ g c := (analyticAt_id.sub analyticAt_const).mul (hk.inv hk0)
  have hgc : g c = 0 := by simp [hg]
  have hgd : deriv g c ≠ 0 := by
    have h : HasDerivAt g (1 * (k c)⁻¹ + (c - c) * deriv (fun w => (k w)⁻¹) c) c :=
      ((hasDerivAt_id c).sub_const c).mul (hk.inv hk0).differentiableAt.hasDerivAt
    rw [h.deriv]
    simpa using hk0
  obtain ⟨h, hh0, hh⟩ := exists_localInverse hga hgd
  rw [hgc] at hh0 hh
  have hcont : ContinuousAt h 0 := hh.self_of_nhds.1.continuousAt
  have hev' := hcont.eventually ((eventually_nhdsWithin_iff.1 hev).filter_mono (by rw [hh0]))
  refine ⟨fun z => (chartAt ℂ p).symm (h z), ?_, ?_⟩
  · simp only [hh0, hc, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  · filter_upwards [hh, hev', hcont.eventually ((chartAt ℂ p).open_target.mem_nhds
      (by rw [hh0]; exact mem_chart_target ℂ p))] with z hz hz' hzt
    refine ⟨mdifferentiableAt_symm_comp hz.1 hzt, fun hne => ?_⟩
    have hhc : h z ≠ c := fun h' => hne (by rw [← hz.2, h', hgc])
    refine ⟨fun h' => hhc ?_, ?_⟩
    · exact ((chartAt ℂ p).right_inv hzt).symm.trans (congrArg (chartAt ℂ p) h')
    · refine (hz' hhc).trans ?_
      rw [zpow_neg_one, smul_eq_mul, eq_comm, inv_eq_iff_eq_inv, mul_inv, inv_inv]
      exact hz.2.symm

variable [CompactSpace X] [PreconnectedSpace X]

omit [CompactSpace X] in
/-- A function with a pole is nowhere locally constant. -/
theorem order_sub_ne_top (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0) (hP : P.Nonempty) (w : ℂ) (x : X) :
    RiemannSurface.order (fun y => f y - w) x ≠ ⊤ := fun hx => by
  have hgm : RiemannSurface.MeromorphicOn (fun y => f y - w) univ := fun x hx =>
    (meromorphicOn_of_finset hhol hneg x hx).sub (MeromorphicAt.const w _)
  obtain ⟨p, hp⟩ := hP
  have h1 := ((isClopen_setOf_order_eq_top hgm).eq_univ ⟨x, hx⟩).ge (mem_univ p)
  have h2 : RiemannSurface.order (fun y => f y - w) p = RiemannSurface.order f p := by
    show meromorphicOrderAt ((f ∘ (chartAt ℂ p).symm) + fun _ => -w) _ = _
    exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _)
      (lt_of_lt_of_le (hneg p hp) analyticAt_const.meromorphicOrderAt_nonneg)
  exact (hneg p hp).ne_top (h2.symm.trans h1)

/-- **The fibres over regular values** of a function with simple poles have as many points as there
are poles. -/
theorem finite_and_ncard_fibre (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hpole : ∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)) (hP : P.Nonempty)
    (w : ℂ) : {x | x ∉ P ∧ f x = w}.Finite ∧
      ((∀ x ∉ P, f x = w → RiemannSurface.order (fun y => f y - f x) x = 1) →
        {x | x ∉ P ∧ f x = w}.ncard = P.card) := by
  classical
  have hneg : ∀ p ∈ P, RiemannSurface.order f p < 0 := fun p hp => by
    rw [hpole p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  set g : X → ℂ := fun x => f x - w with hg
  have hgm : RiemannSurface.MeromorphicOn g univ := fun x hx =>
    (meromorphicOn_of_finset hhol hneg x hx).sub (MeromorphicAt.const w _)
  have hgp : ∀ p ∈ P, RiemannSurface.order g p = ((-1 : ℤ) : WithTop ℤ) := fun p hp => by
    rw [← hpole p hp]
    show meromorphicOrderAt ((f ∘ (chartAt ℂ p).symm) + fun _ => -w) _ = _
    exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _)
      (lt_of_lt_of_le (hneg p hp) analyticAt_const.meromorphicOrderAt_nonneg)
  have hne : ∀ x, RiemannSurface.order g x ≠ ⊤ := order_sub_ne_top hhol hneg hP w
  have hzero : ∀ x ∉ P, f x = w ↔ RiemannSurface.order g x ≠ 0 := fun x hx => by
    have ha : AnalyticAt ℂ (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
      refine AnalyticAt.sub ?_ analyticAt_const
      exact analyticAt_chart (mem_chart_source ℂ x) (eventually_of_mem
        (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hhol y hy)
    have hval : (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = f x - w := by
      simp [g, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    rw [← sub_eq_zero, ← hval, ← not_iff_not, not_not, ← ne_eq, ← ha.analyticOrderAt_eq_zero]
    show _ ↔ meromorphicOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = 0
    rw [ha.meromorphicOrderAt_eq]
    generalize analyticOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = o
    cases o with
    | top => simp
    | coe a => simp
  have hfin : {x | x ∉ P ∧ f x = w}.Finite := (finite_setOf_order_ne_zero hgm hne).subset
    fun x hx => (hzero x hx.1).1 hx.2
  refine ⟨hfin, fun hreg => ?_⟩
  have h := finsum_order_eq_zero hgm hne
  have hdis : Disjoint hfin.toFinset P := Finset.disjoint_left.2 fun x hx =>
    ((Finite.mem_toFinset hfin).1 hx).1
  have h1 : ∑ x ∈ hfin.toFinset, (RiemannSurface.order g x).untop₀ = hfin.toFinset.card := by
    rw [Finset.cast_card]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hxP, rfl⟩ := (Finite.mem_toFinset hfin).1 hx
    rw [hg, hreg x hxP rfl]
    rfl
  have h2 : ∑ x ∈ P, (RiemannSurface.order g x).untop₀ = -P.card := by
    rw [Finset.cast_card, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => by rw [hgp x hx, WithTop.untop₀_coe]
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset ∪ P) _ fun x hx => ?_,
    Finset.sum_union hdis, h1, h2] at h
  · rw [ncard_eq_toFinset_card _ hfin]
    omega
  · rw [Finset.coe_union, hfin.coe_toFinset]
    by_cases hxP : x ∈ P
    · exact Or.inr hxP
    · refine Or.inl ⟨hxP, (hzero x hxP).2 fun h0 => hx ?_⟩
      simp [h0]

end FurtherNotions
