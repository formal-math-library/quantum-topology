/-
A stable map is determined by its domain with three marked fibres.
-/
import Canon.Lemmas.GromovWitten.Functions.Basic
import Canon.Lemmas.GromovWitten.VirtualClass.FibreBranch

/-!
# The domain marked by three fibres determines the map

Two maps of positive degree of a stable curve to the sphere are equal when they have the same fibres
over three points and these fibres are as large as the degree.  So the class of a stable map is
determined by its domain, marked by three fibres.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsFibreMap.eq`: there is at most one map.
* `GromovWitten.FixedMaps.StableMap.IsFibreCurve.toModuli_eq`: the marked domain determines the
  class of the stable map.
-/

open Filter Function Set OnePoint StableMappingClass.Moduli Topology
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

section Extension

open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {f : X → ℂ}

/-- A meromorphic function without poles is holomorphic, up to its values at the points where it is
not continuous. -/
theorem exists_mdifferentiable_eq (hf : RiemannSurface.MeromorphicOn f univ)
    (h0 : ∀ x, 0 ≤ RiemannSurface.order f x) :
    ∃ g : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ ∀ x, ContinuousAt f x → g x = f x := by
  set g : X → ℂ := fun x => limUnder (𝓝[≠] (chartAt ℂ x x)) (f ∘ (chartAt ℂ x).symm) with hg
  have hgf : ∀ x, ContinuousAt f x → g x = f x := fun x hx => by
    refine Tendsto.limUnder_eq ?_
    have hs := (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
    rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hs
    exact (hx.tendsto.comp hs).mono_left nhdsWithin_le_nhds
  have hnext : ∀ x, ∀ᶠ w in 𝓝[≠] (chartAt ℂ x x),
      (g ∘ (chartAt ℂ x).symm) w = (f ∘ (chartAt ℂ x).symm) w := fun x => by
    filter_upwards [(hf x trivial).eventually_analyticAt, mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))]
      with w hw hwt
    refine hgf _ ?_
    have hus : (chartAt ℂ x).symm w ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hwt
    have h := hw.continuousAt
    rw [← (chartAt ℂ x).right_inv hwt] at h
    refine (h.comp ((chartAt ℂ x).continuousAt hus)).congr ?_
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds hus] with v hv
    simp [(chartAt ℂ x).left_inv hv]
  refine ⟨g, fun x => ?_, hgf⟩
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hf x trivial) (h0 x)
  have ha : AnalyticAt ℂ (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    refine ((hf x trivial).congr ((hnext x).mono fun w hw => hw.symm)).analyticAt
      (continuousAt_iff_punctured_nhds.2 ?_)
    rw [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x), show g x = c from hc.limUnder_eq]
    exact hc.congr' ((hnext x).mono fun w hw => hw.symm)
  have hxc := mem_chart_source ℂ x
  refine ((mdifferentiableAt_iff_differentiableAt.2 ha.differentiableAt).comp x
    ((contMDiffAt_of_mem_maximalAtlas (n := ω) (IsManifold.chart_mem_maximalAtlas x) hxc
      ).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds hxc] with w hw
  simp [(chartAt ℂ x).left_inv hw]

end Extension

variable {g n : ℕ} {C : StableNodalCurve g n} {φ φ' : C.carrier → OnePoint ℂ}

/-- Two maps of a stable curve to the sphere with the same zeros and poles, none of them at a node,
are equal when they are so, and neither `0` nor `∞`, at one point. -/
theorem eq_of_order_eq (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hφ' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ')
    (hn : ∀ k, φ (C.node k).1 = φ (C.node k).2) (hn' : ∀ k, φ' (C.node k).1 = φ' (C.node k).2)
    (htop : ∀ x, RiemannSurface.order (fun y => coordinate (φ y)) x ≠ ⊤)
    (hord : ∀ x, RiemannSurface.order (fun y => coordinate (φ y)) x =
      RiemannSurface.order (fun y => coordinate (φ' y)) x)
    (hinf : ∀ x, φ x = ∞ ↔ φ' x = ∞) (hnode : ∀ k, coordinate (φ (C.node k).1) ≠ 0)
    {x₀ : C.carrier} (h₀ : φ x₀ = φ' x₀) (h₀' : coordinate (φ x₀) ≠ 0) : φ = φ' := by
  have htop' : ∀ x, RiemannSurface.order (fun y => coordinate (φ' y)) x ≠ ⊤ := fun x =>
    hord x ▸ htop x
  -- both vanish at the same points
  have hz : ∀ x, coordinate (φ x) = 0 ↔ coordinate (φ' x) = 0 := fun x => by
    rw [← order_coordinate_ne_zero_iff hφ (htop x), ← order_coordinate_ne_zero_iff hφ' (htop' x),
      hord x]
  set r : C.carrier → ℂ := fun x => coordinate (φ x) / coordinate (φ' x) with hr
  have hmer : RiemannSurface.MeromorphicOn r univ := fun x _ =>
    (order_coordinate hφ x).1.div (order_coordinate hφ' x).1
  have h0 : ∀ x, 0 ≤ RiemannSurface.order r x := fun x => by
    have h := meromorphicOrderAt_mul (order_coordinate hφ x).1 (order_coordinate hφ' x).1.inv
    rw [meromorphicOrderAt_inv] at h
    have hx := hord x
    have ht := htop' x
    rw [RiemannSurface.order] at hx ht
    rw [hx, RiemannSurface.order] at h
    refine (le_of_eq ?_).trans_eq ((h.symm).trans (congrArg (meromorphicOrderAt · _) ?_))
    · lift meromorphicOrderAt ((fun y => coordinate (φ' y)) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)
        to ℤ using ht with a
      exact_mod_cast (add_neg_cancel a).symm
    · funext w
      simp [hr, div_eq_mul_inv]
  obtain ⟨R, hR, hRr⟩ := exists_mdifferentiable_eq hmer h0
  have hcont : ∀ x, coordinate (φ x) ≠ 0 → ContinuousAt r x := fun x hx => by
    have hx' := (hz x).not.1 hx
    have hi : φ x ≠ ∞ := fun h => hx (by rw [h, coordinate_infty])
    have hi' : φ' x ≠ ∞ := fun h => hx' (by rw [h, coordinate_infty])
    exact (mdifferentiableAt_coordinate (hφ x) hi).continuousAt.div
      (mdifferentiableAt_coordinate (hφ' x) hi').continuousAt hx'
  have hc := eq_of_mdifferentiable C hR fun k => by
    rw [hRr _ (hcont _ (hnode k)), hRr _ (hcont _ (hn k ▸ hnode k)), hr]
    simp only [hn k, hn' k]
  funext x
  by_cases hx : coordinate (φ x) = 0
  · by_cases hi : φ x = ∞
    · rw [hi, (hinf x).1 hi]
    · rw [← coe_coordinate hi, ← coe_coordinate ((hinf x).not.1 hi), hx, (hz x).1 hx]
  · have hx' := (hz x).not.1 hx
    have h1 : r x = r x₀ := by rw [← hRr x (hcont x hx), ← hRr x₀ (hcont x₀ h₀'), hc x x₀]
    have h2 : r x₀ = 1 := by rw [hr]; simp only [← h₀]; exact div_self h₀'
    rw [h2, hr, div_eq_one_iff_eq hx'] at h1
    have hi : φ x ≠ ∞ := fun h => hx (by rw [h, coordinate_infty])
    have hi' : φ' x ≠ ∞ := fun h => hx' (by rw [h, coordinate_infty])
    rw [← coe_coordinate hi, ← coe_coordinate hi', h1]

/-- The coordinate is zero at `0` and, by convention, at `∞`. -/
theorem coordinate_eq_zero_iff {q : OnePoint ℂ} :
    coordinate q = 0 ↔ q = ∞ ∨ q = ((0 : ℂ) : OnePoint ℂ) := by
  induction q using OnePoint.rec <;> simp [coordinate_infty, coordinate_coe]

namespace StableMap

variable {g n d : ℕ} {C C' : StableNodalCurve g (n + 3 * d)} {q : Fin 3 → OnePoint ℂ}
  {φ φ' : C.carrier → OnePoint ℂ}

/-- A map with the last marked points as its fibres over `∞` and `0` has its zeros and poles there,
and they are simple. -/
theorem IsFibreMap.order_coordinate (h : IsFibreMap C q φ) (h0 : q 0 = ∞)
    (h1 : q 1 = ((0 : ℂ) : OnePoint ℂ)) (x : C.carrier) :
    (φ x = ∞ → RiemannSurface.order (fun y => coordinate (φ y)) x = -1) ∧
      (φ x = ((0 : ℂ) : OnePoint ℂ) → RiemannSurface.order (fun y => coordinate (φ y)) x = 1) ∧
        (coordinate (φ x) ≠ 0 → RiemannSurface.order (fun y => coordinate (φ y)) x = 0) := by
  refine ⟨h.order_eq_neg_one h0, h.order_eq_one h1, fun hx => ?_⟩
  refine not_not.1 fun hne => hx ((order_coordinate_ne_zero_iff h.mdifferentiable fun ht => hx ?_).1
    hne)
  have hc := (mdifferentiableAt_coordinate (h.mdifferentiable x) fun h => hx (by
    rw [h, coordinate_infty])).continuousAt
  have hs := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hs
  exact tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto.comp hs).mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds (meromorphicOrderAt_eq_top_iff.1 ht)

/-- Maps of isomorphic curves correspond to each other when they do so over two of the points and at
one point over the third. -/
theorem IsFibreMap.eq_comp (hq : Injective q) (h : IsFibreMap C q φ) {ψ : C'.carrier → OnePoint ℂ}
    (h' : IsFibreMap C' q ψ) {e : RiemannSurface.Biholomorph C.carrier C'.carrier}
    (he : Sym2.map e.toEquiv '' C.nodePairs = C'.nodePairs)
    (h0 : ∀ x, φ x = q 0 ↔ ψ (e.toEquiv x) = q 0) (h1 : ∀ x, φ x = q 1 ↔ ψ (e.toEquiv x) = q 1)
    {x₀ : C.carrier} (hx₀ : φ x₀ = q 2) (hx₀' : ψ (e.toEquiv x₀) = q 2) : φ = ψ ∘ e.toEquiv := by
  obtain ⟨A, hA0, hA1, hA2⟩ := exists_gl_smul_eq hq
  suffices heq : (fun x => A • φ x) = fun x => A • ψ (e.toEquiv x) from
    funext fun x => smul_left_cancel A (congrFun heq x)
  have hA := h.gl_smul A
  have hA' := h'.gl_smul A
  replace h0 : ∀ x, A • φ x = ∞ ↔ A • ψ (e.toEquiv x) = ∞ := by
    simpa only [← hA0, smul_left_cancel_iff] using h0
  replace h1 : ∀ x, A • φ x = ((0 : ℂ) : OnePoint ℂ) ↔
      A • ψ (e.toEquiv x) = ((0 : ℂ) : OnePoint ℂ) := by
    simpa only [← hA1, smul_left_cancel_iff] using h1
  have horder : ∀ x, RiemannSurface.order (fun y => coordinate (A • φ y)) x ≠ ⊤ ∧
      RiemannSurface.order (fun y => coordinate (A • φ y)) x =
        RiemannSurface.order (fun y => coordinate (A • ψ (e.toEquiv y))) x := fun x => by
    rw [order_comp_biholomorph e fun y => coordinate (A • ψ y)]
    have ho := hA.order_coordinate hA0 hA1 x
    have ho' := hA'.order_coordinate hA0 hA1 (e.toEquiv x)
    by_cases hx : coordinate (A • φ x) = 0
    · rcases coordinate_eq_zero_iff.1 hx with hx | hx
      · rw [ho.1 hx, ho'.1 ((h0 x).1 hx)]
        exact ⟨by decide, rfl⟩
      · rw [ho.2.1 hx, ho'.2.1 ((h1 x).1 hx)]
        exact ⟨by decide, rfl⟩
    · rw [ho.2.2 hx, ho'.2.2 fun hx' => hx (coordinate_eq_zero_iff.2
        ((coordinate_eq_zero_iff.1 hx').imp (h0 x).2 (h1 x).2))]
      exact ⟨by decide, rfl⟩
  refine eq_of_order_eq (C := C) (x₀ := x₀) hA.mdifferentiable
    (hA'.mdifferentiable.comp e.mdifferentiable_toFun) hA.node_eq (fun k => ?_)
    (fun x => (horder x).1) (fun x => (horder x).2) h0 (fun k hk => ?_) (by rw [hx₀, hx₀'])
    (by rw [hx₀, hA2, coordinate_coe]; exact one_ne_zero)
  · obtain ⟨k', hk'⟩ : s(e.toEquiv (C.node k).1, e.toEquiv (C.node k).2) ∈ C'.nodePairs :=
      he ▸ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact apply_eq_of_mk_eq (F := fun x => A • ψ x) hk' (hA'.node_eq k')
  · obtain ⟨i, hi⟩ : ∃ i, A • φ (C.node k).1 = (A • q) i :=
      (coordinate_eq_zero_iff.1 hk).elim (fun h => ⟨0, h.trans hA0.symm⟩)
        fun h => ⟨1, h.trans hA1.symm⟩
    obtain ⟨j, hj⟩ := (hA.preimage_eq i).subset hi
    exact C.mark_ne_branch _ (k, false) hj

/-- **A stable curve has at most one map** that has the last marked points as its fibres over three
given points. -/
theorem IsFibreMap.eq (hq : Injective q) (hd : 0 < d) (h : IsFibreMap C q φ)
    (h' : IsFibreMap C q φ') : φ = φ' := by
  have hmem : ∀ i x, φ x = q i ↔ φ' x = q i := fun i x => by
    change x ∈ φ ⁻¹' {q i} ↔ x ∈ φ' ⁻¹' {q i}
    rw [h.preimage_eq, h'.preimage_eq]
  have h2 : φ (C.mark (Fin.natAdd n (finProdFinEquiv (2, ⟨0, hd⟩)))) = q 2 :=
    (h.preimage_eq 2).ge (mem_range_self _)
  exact h.eq_comp (e := biholRefl _) hq h' (isNodalIso_refl C).1 (hmem 0) (hmem 1) h2
    ((hmem 2 _).1 h2)

variable {f f' : StableMap g n d}

/-- **The domain marked by the fibres over three points determines the stable map.** -/
theorem IsFibreCurve.toModuli_eq (hq : Injective q) (hd : 0 < d) (h : IsFibreCurve f q C)
    (h' : IsFibreCurve f' q C')
    (hC : StableNodalCurve.Moduli.mk C = StableNodalCurve.Moduli.mk C') :
    f.toModuli = f'.toModuli := by
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 hC
  obtain ⟨e, h1, h2, h3⟩ := h.exists_isFibreMap
  obtain ⟨e', h1', h2', h3'⟩ := h'.exists_isFibreMap
  have heq := h3.eq hq hd (h3'.comp ha)
  refine toModuli_eq_iff.2
    ⟨biholTrans (biholSymm e) (biholTrans a e'), ?_, fun i => ?_, fun x => ?_⟩
  · rw [← h1, ← h1', ← ha.1, ← image_comp, ← image_comp]
    simp [biholTrans, biholSymm, Sym2.map_map, comp_def]
  · rw [← h2, ← h2', ha.2]
    simp [biholTrans, biholSymm]
  · simpa [biholTrans, biholSymm] using (congrFun heq (e.toEquiv.symm x)).symm

/-- Isomorphic stable maps have the same fibre curves. -/
theorem IsFibreCurve.of_toModuli_eq (h : IsFibreCurve f q C) (hf : f.toModuli = f'.toModuli) :
    IsFibreCurve f' q C := by
  obtain ⟨a, h1, h2, h3⟩ := toModuli_eq_iff.1 hf
  obtain ⟨e, e1, e2, e3⟩ := h
  refine ⟨biholTrans e a, ?_, fun i => ?_, fun i => ?_⟩
  · rw [← h1, ← e1, ← image_comp]
    simp [biholTrans, Sym2.map_map, comp_def]
  · rw [← h2, ← e2]
    rfl
  · rw [show f'.toFun = f.toFun ∘ a.toEquiv.symm from funext fun x => by
      rw [comp_apply, ← h3, Equiv.apply_symm_apply], preimage_comp, e3,
      ← Equiv.image_eq_preimage_symm, ← range_comp]
    rfl

/-- Curves isomorphic to a fibre curve are fibre curves. -/
theorem IsFibreCurve.of_mk_eq (h : IsFibreCurve f q C)
    (hC : StableNodalCurve.Moduli.mk C' = StableNodalCurve.Moduli.mk C) : IsFibreCurve f q C' := by
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 hC
  obtain ⟨e, e1, e2, e3⟩ := h
  refine ⟨biholTrans a e, ?_, fun i => ?_, fun i => ?_⟩
  · rw [← e1, ← ha.1, ← image_comp]
    simp [biholTrans, Sym2.map_map, comp_def]
  · rw [← e2, ha.2]
    rfl
  · simp only [e3, ha.2]
    rfl

end StableMap

end GromovWitten.FixedMaps
