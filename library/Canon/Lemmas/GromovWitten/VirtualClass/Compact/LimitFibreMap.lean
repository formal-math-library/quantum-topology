/-
The limit of stable maps for which three points stay away from the branch values.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.SphereMap
import Canon.Lemmas.GromovWitten.VirtualClass.FibreLimit
import Canon.Lemmas.GromovWitten.VirtualClass.LimitMap
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Identity

/-!
# Limits of stable maps

Let stable maps have fibres over three points `q i`, and let the model curves `D(w)` marked by these
fibres tend to `D(w₀)`.  If the values near the points `q i` are regular, then `D(w₀)` is the domain
of a stable map, marked by its fibres over the same points.  For after Möbius transformations that
send one of the `q i` to `∞` the maps are functions with simple poles and bounded branch values, so
they converge; and the three limits are one map to the sphere.

## Main results

* `GromovWitten.HasMarkPoles.exists_sphereMap`: functions with poles are maps to the sphere.
* `GromovWitten.eq_of_eq_ofCore`: maps of model curves that agree on the core are equal.
* `GromovWitten.FixedMaps.StableMap.exists_isFibreCurve_of_tendsto`: the limit.
-/

open Filter Function OnePoint Set Topology StableMappingClass.Moduli
open StableMappingClass.Moduli.CoverDiscs
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open FixedMaps

variable {g n d : ℕ}

/-- **A function with poles at marks is a map to the sphere**, with the value `∞` at the poles. -/
theorem HasMarkPoles.exists_sphereMap {C : StableNodalCurve g n} {μ : Fin n → ℕ} {u : Fin n → ℂ}
    {f : C.carrier → ℂ} (h : HasMarkPoles C μ u f) :
    ∃ T : C.carrier → OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T ∧
      (∀ i, u i ≠ 0 → T (C.mark i) = ∞) ∧ ∀ x, (∀ i, u i ≠ 0 → C.mark i ≠ x) → T x = f x := by
  classical
  set T : C.carrier → OnePoint ℂ := fun x => if ∃ i, u i ≠ 0 ∧ C.mark i = x then ∞ else f x
  have hoff : ∀ x, (∀ i, u i ≠ 0 → C.mark i ≠ x) → T x = f x := fun x hx =>
    if_neg fun ⟨i, hi, hix⟩ => hx i hi hix
  refine ⟨T, mdifferentiable_of_order_neg (P := C.mark '' {i | u i ≠ 0}) (toFinite _)
    (fun x hx => h.mdifferentiableAt x fun i hi hix => hx ⟨i, hi, hix⟩) ?_
    (fun x hx => if_pos hx) (fun x hx => if_neg hx), fun i hi => if_pos ⟨i, hi, rfl⟩, hoff⟩
  rintro _ ⟨i, hi, rfl⟩
  have h1 := h.pos i
  exact (h.order_mark i hi).trans_lt (by exact_mod_cast (by omega : -(μ i : ℤ) < 0))

/-- **A map to the sphere is not ramified** in a fibre, not that over `∞`, with as many points as
the general fibres. -/
theorem FixedMaps.order_coordinate_sub_eq_one {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [CompactSpace Y] {f : Y → OnePoint ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (h0 : d ≠ 0) (hd : {q | (f ⁻¹' {q}).ncard ≠ d}.Finite) {x : Y} (hx : f x ≠ ∞)
    (h : (f ⁻¹' {f x}).ncard = d) :
    RiemannSurface.order (fun y => coordinate (f y) - coordinate (f x)) x = 1 := by
  set b := coordinate (f x) with hb
  set A : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -b] (by simp) with hA
  have h1 : ∀ z : ℂ, coordinate (A • (z : OnePoint ℂ)) = (z - b)⁻¹ := fun z => by
    rw [OnePoint.gl_smul_coe_eq_ite]
    by_cases hz : z = b <;> simp [hA, hz, ← sub_eq_add_neg, sub_eq_zero]
  have h2 : A • f x = ∞ := by
    rw [← coe_coordinate hx, ← hb, OnePoint.gl_smul_coe_eq_ite]
    simp [hA]
  have h3 := order_coordinate_eq_neg_one (f := fun y => A • f y) (x := x)
    ((mdifferentiable_smul A).comp hf) h0 ((hd.image (A • ·)).subset fun p hp =>
      ⟨A⁻¹ • p, fun h' => hp ((congrArg ncard (ext fun x =>
        (eq_inv_smul_iff.symm : A • f x = p ↔ f x = A⁻¹ • p))).trans h'), smul_inv_smul A p⟩)
      ((congrArg ncard (ext fun y => by
        rw [mem_preimage, mem_singleton_iff, ← h2, smul_left_cancel_iff]; rfl)).trans h) h2
  have h4 : RiemannSurface.order (fun y => coordinate (A • f y)) x =
      -RiemannSurface.order (fun y => coordinate (f y) - b) x := by
    rw [RiemannSurface.order, RiemannSurface.order, ← meromorphicOrderAt_inv]
    refine meromorphicOrderAt_congr (nhdsWithin_le_nhds ?_)
    have hc := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
    rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hc
    filter_upwards [hc ((hf x).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hx))] with w hw
    rw [comp_apply, ← coe_coordinate hw, h1]
    rfl
  rw [h4] at h3
  generalize RiemannSurface.order (fun y => coordinate (f y) - b) x = k at h3
  cases k with
  | top => exact absurd h3 (by decide)
  | coe k =>
    have h5 : -k = -1 := WithTop.coe_injective h3
    rw [neg_inj.1 h5]
    rfl

variable {C : StableNodalCurve g n} {F : CoverDiscs C}

/-- **Holomorphic maps of a model curve that agree on the core off the marks are equal.** -/
theorem eq_of_eq_ofCore {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {w : Param F.crit C.nodes n} {hw : ‖w‖ < 1 / 8}
    {hN : ∃ f P r, F.Normalises f P r} {S T : (F.curve w hN hw).carrier → Y}
    (hS : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) S) (hT : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T)
    (h : ∀ x : F.core, (∀ i, markCore F w hw i ≠ x) →
      S (F.ofCore w hw x) = T (F.ofCore w hw x)) : S = T := by
  funext q
  obtain ⟨Φ, hΦ, hΦcore, -⟩ := F.exists_componentMap w hw
  obtain ⟨v, hv⟩ := hΦ (ConnectedComponents.mk q)
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe v
  obtain ⟨x, hx⟩ := (F.isConnected_component_inter_core a).nonempty
  have hq := ConnectedComponents.coe_eq_coe'.1 (hv.symm.trans
    ((congrArg Φ (ConnectedComponents.coe_eq_coe'.2 hx).symm).trans (hΦcore x).symm))
  set x' : (F.curve w hN hw).carrier := F.ofCore w hw x
  have : (𝓝[≠] x').NeBot := (tendsto_chartAt_symm_punctured x').neBot
  refine apply_eq_of_eventuallyEq hS hT (x₀ := x')
    ((hS.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hT.continuous.continuousAt).1 ?_) hq
  filter_upwards [eventually_ne_mark_and_ne_node (F.curve w hN hw) x', nhdsWithin_le_nhds
    ((F.model w hw).isOpenEmbedding_inl.isOpen_range.mem_nhds (mem_range_self x))] with y hy hyr
  obtain ⟨z, rfl⟩ := hyr
  exact h z fun i hi => hy.1 i (congrArg (F.ofCore w hw) hi)

namespace FixedMaps.StableMap

variable {C : StableNodalCurve g (n + 3 * d)} {F : CoverDiscs C} {α : Type*} {U : Ultrafilter α}
  {w : α → Param F.crit C.nodes (n + 3 * d)} {hw : ∀ a, ‖w a‖ < 1 / 8}
  {w₀ : Param F.crit C.nodes (n + 3 * d)} {hN : ∃ f P r, F.Normalises f P r}
  {q : Fin 3 → OnePoint ℂ}

/-- **The limit of maps with marked fibres**, with one of the three points in the role of `∞`. -/
theorem exists_limit_of_regular (hlim : Tendsto w U (𝓝 w₀)) (hw₀ : ‖w₀‖ < 1 / 8) (hq : Injective q)
    (hd : 0 < d) {φ : ∀ a, (F.curve (w a) hN (hw a)).carrier → OnePoint ℂ}
    (hφ : ∀ᶠ a in U, IsFibreMap (F.curve (w a) hN (hw a)) q (φ a)) (j : Fin 3)
    {V : Set (OnePoint ℂ)} (hV : V ∈ 𝓝 (q j))
    (hreg : ∀ᶠ a in U, ∀ x, φ a x ∈ V → (φ a ⁻¹' {φ a x}).ncard = d ∧
      x ∉ (F.curve (w a) hN (hw a)).branchSet ∧
        ∀ i : Fin n, (F.curve (w a) hN (hw a)).mark (Fin.castAdd (3 * d) i) ≠ x) :
    ∃ T : (F.curve w₀ hN hw₀).carrier → OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T ∧
      (∀ k, T ((F.curve w₀ hN hw₀).node k).1 = T ((F.curve w₀ hN hw₀).node k).2) ∧
      (∀ x : F.core, (∀ i, markCore F w₀ hw₀ i ≠ x) →
        Tendsto (fun a => φ a (F.ofCore (w a) (hw a) x)) U (𝓝 (T (F.ofCore w₀ hw₀ x)))) ∧
      (∀ i ≠ j, ∀ l, T ((F.curve w₀ hN hw₀).mark (Fin.natAdd n (finProdFinEquiv (i, l)))) = q i) ∧
      ∃ A : GL (Fin 2) ℂ, A • q j = ∞ ∧ ∀ x, T x = q j →
        x ∈ range (fun l => (F.curve w₀ hN hw₀).mark (Fin.natAdd n (finProdFinEquiv (j, l)))) ∧
          RiemannSurface.order (fun y => coordinate (A • T y)) x = -1 := by
  classical
  obtain ⟨A, hA, -⟩ := exists_gl_smul_eq (hq.comp (Equiv.swap 0 j).injective)
  rw [comp_apply, Equiv.swap_apply_left] at hA
  have hA' : ∀ i ≠ j, A • q i ≠ ∞ := fun i hi h => hi (hq (smul_left_cancel A (h.trans hA.symm)))
  set v : Fin (n + 3 * d) → ℂ := fun m =>
    if m ∈ range fun l => Fin.natAdd n (finProdFinEquiv (j, l)) then 1 else 0 with hv
  have hv0 : ∀ m, v m = 0 ↔ m ∉ range fun l => Fin.natAdd n (finProdFinEquiv (j, l)) :=
    fun m => by simp [hv]
  have hvi : ∀ i ≠ j, ∀ l, v (Fin.natAdd n (finProdFinEquiv (i, l))) = 0 := fun i hi l =>
    (hv0 _).2 fun ⟨l', h⟩ => hi (congrArg Prod.fst (finProdFinEquiv.injective
      (Fin.natAdd_injective _ _ h))).symm
  -- large values are regular
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ z : ℂ, R₀ ≤ ‖z‖ → A⁻¹ • (z : OnePoint ℂ) ∈ V := by
    have h1 : Tendsto (fun z : ℂ => A⁻¹ • (z : OnePoint ℂ)) (Bornology.cobounded ℂ) (𝓝 (q j)) := by
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact,
        ← inv_smul_eq_iff.2 hA.symm]
      exact ((continuous_gl_smul A⁻¹).tendsto _).comp tendsto_coe_infty
    obtain ⟨R₀, -, h⟩ := hasBasis_cobounded_norm.eventually_iff.1 (h1.eventually_mem hV)
    exact ⟨R₀, fun z hz => h hz⟩
  set R := |R₀| + ∑ i, ‖coordinate (A • q i)‖
  have hΦ : ∀ᶠ a in U, HasMarkPoles (F.curve (w a) hN (hw a)) (fun _ => 1) v
      fun x => coordinate (A • φ a x) := hφ.mono fun a h =>
    (h.gl_smul A).hasMarkPoles (i := j) hA fun m => by
      rw [hv0, ← h.apply_mark_eq_iff, ne_eq, ← hA, smul_left_cancel_iff]
  have hR : ∀ᶠ a in U, ∀ P, (∀ i, v i ≠ 0 → F.markPoint (w a) (hw a) i ≠ P) →
      P ∈ finiteSpecial (F.curve (w a) hN (hw a)) v ∨ RiemannSurface.order
        (X := (F.curve (w a) hN (hw a)).carrier)
          (fun Q => coordinate (A • φ a Q) - coordinate (A • φ a P)) P ≠ 1 →
            ‖coordinate (A • φ a P)‖ ≤ R := by
    filter_upwards [hφ, hreg] with a h hr
    intro P _ hP
    by_contra! hlt
    have hne : A • φ a P ≠ ∞ := fun h => by
      rw [h, coordinate_infty, norm_zero] at hlt
      exact absurd hlt (not_lt.2 (by positivity))
    obtain ⟨h1, h2, h3⟩ := hr P (by
      have := hR₀ (coordinate (A • φ a P)) ((le_abs_self _).trans
        ((le_add_of_nonneg_right (by positivity)).trans hlt.le))
      rwa [coe_coordinate hne, inv_smul_smul] at this)
    obtain (hP | ⟨m, hm, rfl⟩) | hP := hP
    · exact h2 hP
    · induction m using Fin.addCases with
      | left i => exact h3 i rfl
      | right i =>
        obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective i
        rw [h.apply_mark_eq_iff.2 (mem_range_self l)] at hlt
        exact absurd hlt (not_lt.2 ((Finset.single_le_sum (f := fun i => ‖coordinate (A • q i)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
            (le_add_of_nonneg_left (abs_nonneg _))))
    · have := (F.curve (w a) hN (hw a)).compactSpace
      exact hP (order_coordinate_sub_eq_one (f := fun x => A • φ a x) (h.gl_smul A).mdifferentiable
        hd.ne' (h.gl_smul A).finite_ncard_ne hne ((congrArg ncard (ext fun x =>
          smul_left_cancel_iff A)).trans h1))
  obtain ⟨k₁, k₂, h₁, h₂, h₁₂⟩ :=
    (by decide : ∀ j : Fin 3, ∃ k₁ k₂, k₁ ≠ j ∧ k₂ ≠ j ∧ k₁ ≠ k₂) j
  obtain ⟨s, Φ₀, hΦ₀, hs, hcore, hmark⟩ := exists_limit_of_norm_le hlim hw₀
    (k := Fin.natAdd n (finProdFinEquiv (j, ⟨0, hd⟩))) (by simp [hv]) hΦ hR
    (hvi k₁ h₁ ⟨0, hd⟩) (hvi k₂ h₂ ⟨0, hd⟩) (c := coordinate (A • q k₁))
    (c' := coordinate (A • q k₂)) (fun h => h₁₂ (hq (smul_left_cancel A (by
      rw [← coe_coordinate (hA' k₁ h₁), h, coe_coordinate (hA' k₂ h₂)]))))
    (hφ.mono fun a h => congrArg (fun p => coordinate (A • p))
      (h.apply_mark_eq_iff.2 (mem_range_self _)))
    (hφ.mono fun a h => congrArg (fun p => coordinate (A • p))
      (h.apply_mark_eq_iff.2 (mem_range_self _)))
  obtain ⟨T, hT, hpole, hoff⟩ := hΦ₀.exists_sphereMap
  refine ⟨fun x => A⁻¹ • T x, (mdifferentiable_smul A⁻¹).comp hT, fun k => ?_, fun x hx => ?_,
    fun i hi l => ?_, A, hA, fun x hx => ?_⟩
  · exact congrArg (A⁻¹ • ·) ((hoff _ fun i _ => (F.curve w₀ hN hw₀).mark_ne_branch i
      (k, false)).trans ((congrArg _ (hΦ₀.node_eq k)).trans (hoff _ fun i _ =>
        (F.curve w₀ hN hw₀).mark_ne_branch i (k, true)).symm))
  · have h0 : T (F.ofCore w₀ hw₀ x) = Φ₀ (F.ofCore w₀ hw₀ x) :=
      hoff _ fun i _ h => hx i ((F.model w₀ hw₀).inl_injective h)
    change Tendsto _ _ (𝓝 (A⁻¹ • T (F.ofCore w₀ hw₀ x)))
    rw [h0]
    refine (((continuous_gl_smul A⁻¹).comp continuous_coe).continuousAt.tendsto.comp
      (hcore x hx)).congr' ?_
    filter_upwards [hφ, eventually_all.2 fun i =>
      (tendsto_markCore (hw := hw) hlim i).eventually_ne (hx i)] with a h h'
    rw [comp_apply, comp_apply, coe_coordinate fun h1 => ?_, inv_smul_smul]
    obtain ⟨l, hl⟩ := (h.preimage_eq j).le (smul_left_cancel A (h1.trans hA.symm))
    exact h' _ ((F.model (w a) (hw a)).inl_injective hl)
  · have h1 := hmark _ (hvi i hi l)
    have h2 : Φ₀ (F.markPoint w₀ hw₀ (Fin.natAdd n (finProdFinEquiv (i, l)))) =
        coordinate (A • q i) := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (hφ.mono
          fun a h => congrArg (fun p => coordinate (A • p))
            (h.apply_mark_eq_iff.2 (mem_range_self _)).symm))
    rw [inv_smul_eq_iff, hoff _ fun m hm h => hm (hs m ?_)]
    · exact (congrArg _ h2).trans (coe_coordinate (hA' i hi))
    · rw [(F.curve w₀ hN hw₀).injective_mark h]
      exact hvi i hi l
  · rw [inv_smul_eq_iff, hA] at hx
    obtain ⟨m, hm, rfl⟩ : ∃ m, s m ≠ 0 ∧ (F.curve w₀ hN hw₀).mark m = x := by
      by_contra! h
      exact coe_ne_infty _ ((hoff x h).symm.trans hx)
    obtain ⟨l, rfl⟩ := not_not.1 ((hv0 m).not.1 fun h => hm (hs m h))
    refine ⟨mem_range_self l, Eq.trans (meromorphicOrderAt_congr ?_) (hΦ₀.order_mark _ hm)⟩
    filter_upwards [(tendsto_chartAt_symm_punctured _).eventually
      (eventually_ne_mark_and_ne_node (F.curve w₀ hN hw₀) _)] with ζ hζ
    rw [comp_apply, smul_inv_smul, hoff _ fun i _ => hζ.1 i]
    rfl

/-- **The limit curve is a fibre curve.** -/
theorem exists_isFibreCurve_of_regular (hlim : Tendsto w U (𝓝 w₀)) (hw₀ : ‖w₀‖ < 1 / 8)
    (hq : Injective q) (hd : 0 < d) {φ : ∀ a, (F.curve (w a) hN (hw a)).carrier → OnePoint ℂ}
    (hφ : ∀ᶠ a in U, IsFibreMap (F.curve (w a) hN (hw a)) q (φ a)) {V : Fin 3 → Set (OnePoint ℂ)}
    (hV : ∀ j, V j ∈ 𝓝 (q j))
    (hreg : ∀ᶠ a in U, ∀ j, ∀ x, φ a x ∈ V j → (φ a ⁻¹' {φ a x}).ncard = d ∧
      x ∉ (F.curve (w a) hN (hw a)).branchSet ∧
        ∀ i : Fin n, (F.curve (w a) hN (hw a)).mark (Fin.castAdd (3 * d) i) ≠ x) :
    ∃ f : StableMap g n d, IsFibreCurve f q (F.curve w₀ hN hw₀) := by
  choose T hT hnode hcore hmark hpole using fun j =>
    exists_limit_of_regular hlim hw₀ hq hd hφ j (hV j) (hreg.mono fun a h => h j)
  have heq : ∀ j, T j = T 0 := fun j => eq_of_eq_ofCore (hT j) (hT 0) fun x hx =>
    tendsto_nhds_unique (hcore j x hx) (hcore 0 x hx)
  obtain ⟨A, hA, hord⟩ := hpole 0
  have hfib : ∀ i, T 0 ⁻¹' {q i} =
      range fun l => (F.curve w₀ hN hw₀).mark (Fin.natAdd n (finProdFinEquiv (i, l))) := fun i => by
    refine Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 fun l => ?_)
    · obtain ⟨_, _, h⟩ := hpole i
      exact (h x ((congrFun (heq i) x).trans hx)).1
    · obtain ⟨j, hj⟩ := exists_ne i
      exact (congrFun (heq j) _).symm.trans (hmark j i hj.symm l)
  exact exists_isFibreCurve_of_order _ (hT 0) (hnode 0) hfib hA fun l =>
    (hord _ ((hfib 0).ge (mem_range_self l))).2

/-- The map of a fibre curve, and its points over regular values. -/
theorem IsFibreCurve.exists_isFibreMap_regular {D : StableNodalCurve g (n + 3 * d)}
    {f : StableMap g n d} (h : IsFibreCurve f q D) :
    ∃ φ : D.carrier → OnePoint ℂ, IsFibreMap D q φ ∧ ∀ x, f.IsRegularValue (φ x) →
      (φ ⁻¹' {φ x}).ncard = d ∧ x ∉ D.branchSet ∧
        ∀ i : Fin n, D.mark (Fin.castAdd (3 * d) i) ≠ x := by
  obtain ⟨e, he, hm, hφ⟩ := h.exists_isFibreMap
  refine ⟨_, hφ, fun x ⟨h1, h2⟩ => ⟨?_, fun hx => disjoint_left.1 h2 rfl (Or.inl ?_), ?_⟩⟩
  · rwa [preimage_comp, ← Equiv.image_symm_eq_preimage,
      ncard_image_of_injective _ e.toEquiv.symm.injective]
  · rw [← toNodalCurve_branchSet, NodalCurve.mem_branchSet_iff_exists_pair] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    exact (f.curve.mem_branchSet_iff_exists_pair).2
      ⟨_, he.le ⟨p, hp, rfl⟩, Sym2.mem_map.2 ⟨x, hxp, rfl⟩⟩
  · rintro i rfl
    exact disjoint_left.1 h2 rfl (Or.inr ⟨i, (hm i).symm⟩)

/-- **The limit of stable maps** `f a`: if the values near three points `q i` are regular for them
and the model curves marked by the fibres converge, then the limit curve is marked by the fibres of
a stable map. -/
theorem exists_isFibreCurve_of_tendsto (hlim : Tendsto w U (𝓝 w₀)) (hw₀ : ‖w₀‖ < 1 / 8)
    {f : α → StableMap g n d} (hq : Injective q) (hd : 0 < d)
    (hf : ∀ᶠ a in U, IsFibreCurve (f a) q (F.curve (w a) hN (hw a))) {V : Fin 3 → Set (OnePoint ℂ)}
    (hV : ∀ i, V i ∈ 𝓝 (q i)) (hreg : ∀ᶠ a in U, ∀ i, ∀ p ∈ V i, (f a).IsRegularValue p) :
    ∃ f₀ : StableMap g n d, IsFibreCurve f₀ q (F.curve w₀ hN hw₀) := by
  have hex : ∀ a, ∃ φ : (F.curve (w a) hN (hw a)).carrier → OnePoint ℂ,
      IsFibreCurve (f a) q (F.curve (w a) hN (hw a)) → IsFibreMap (F.curve (w a) hN (hw a)) q φ ∧
        ∀ x, (f a).IsRegularValue (φ x) → (φ ⁻¹' {φ x}).ncard = d ∧
          x ∉ (F.curve (w a) hN (hw a)).branchSet ∧
            ∀ i : Fin n, (F.curve (w a) hN (hw a)).mark (Fin.castAdd (3 * d) i) ≠ x := fun a => by
    by_cases h : IsFibreCurve (f a) q (F.curve (w a) hN (hw a))
    · obtain ⟨φ, hφ⟩ := h.exists_isFibreMap_regular
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨fun _ => ∞, fun h' => absurd h' h⟩
  choose φ hφ using hex
  exact exists_isFibreCurve_of_regular hlim hw₀ hq hd (hf.mono fun a h => (hφ a h).1) hV
    ((hf.and hreg).mono fun a h i x hx => (hφ a h.1).2 x (h.2 i _ hx))

end FixedMaps.StableMap

end GromovWitten
