/-
Stable maps on the fibres of a family converge.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.CommonValues
import Canon.Lemmas.GromovWitten.VirtualClass.FibreCurveVector
import Canon.Lemmas.GromovWitten.VirtualClass.FibreTopology
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.Converge
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.FibreCharts

/-!
# Stable maps on the fibres of a family

A continuous map of a space `E` to the sphere is a stable map on the fibres of a projection of `E`,
which has fibre charts and node charts.  Then the stable map on a fibre depends continuously on the
fibre: the domains converge, marked by the fibres over three points.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.IsMapFibre`: a stable map on a fibre.

## Main results

* `GromovWitten.FixedMaps.StableMap.exists_tendsto_numbersFibres`: the fibres over points converge.
* `GromovWitten.FixedMaps.StableMap.IsMapFibre.tendsto_toModuli`,
  `GromovWitten.FixedMaps.StableMap.IsMapFibre.exists_isNearLimit`: the maps and their domains do.
-/

open Filter Function OnePoint Set Topology Metric StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g d : ℕ}

/-- There are three points, off a finite set, with `d` points over each of them. -/
theorem exists_numbersFibres (f : StableMap g 0 d) (hd : 0 < d) {S : Set (OnePoint ℂ)}
    (hS : S.Finite) : ∃ u x, f.NumbersFibres u x ∧ ∀ c, u c ∉ S := by
  obtain ⟨u, hu, h⟩ := f.exists_three_isRegularValue hS
  obtain ⟨x, hx, hxs, hxu⟩ := f.exists_fibre_eq_range hd hu fun c => (h c).1
  exact ⟨u, x ∘ finProdFinEquiv.symm, ⟨hu, hx.comp finProdFinEquiv.symm.injective, fun k => hxs _,
    fun c => by simp [hxu]⟩, fun c => (h c).2⟩

/-- A stable map is not constant near the points of a finite fibre. -/
theorem NumbersFibres.exists_ne {f : StableMap g 0 d} {u : Fin 3 → OnePoint ℂ}
    {x : Fin (3 * d) → f.curve.carrier} (h : f.NumbersFibres u x) (m : Fin (3 * d)) :
    ∃ y ∈ connectedComponent (x m), f.toFun y ≠ f.toFun (x m) := by
  have := ChartedSpace.locallyConnectedSpace ℂ f.curve.carrier
  have : (𝓝[≠] (x m)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (dense_compl_of_finite (finite_singleton _) _)
  by_contra! hc
  obtain ⟨⟨c, k⟩, rfl⟩ := finProdFinEquiv.surjective m
  refine infinite_of_mem_nhds (x (finProdFinEquiv (c, k)))
    (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
    ((finite_range fun k => x (finProdFinEquiv (c, k))).subset fun y hy => ?_)
  rw [← h.preimage_eq]
  exact (hc y hy).trans ((h.preimage_eq c).ge (mem_range_self k))

variable {E B : Type*} [TopologicalSpace E] {π : E → B} {φ : E → OnePoint ℂ} {p : B}
  {f : StableMap g 0 d} {i : f.curve.carrier → E}

/-- The stable map `f` **is the map `φ` on the fibre** of `π` at `p`: the map `i` of the
normalisation of its domain is onto the fibre and identifies just the two branches of each node. -/
structure IsMapFibre (π : E → B) (φ : E → OnePoint ℂ) (p : B) (f : StableMap g 0 d)
    (i : f.curve.carrier → E) : Prop where
  continuous : Continuous i
  apply_eq_iff : ∀ x y, i x = i y ↔ x = y ∨ s(x, y) ∈ f.curve.nodePairs
  range_eq : range i = π ⁻¹' {p}
  map_apply : ∀ x, φ (i x) = f.toFun x

/-- The marked domain of the map is the fibre. -/
theorem IsMapFibre.isNodalFibre (h : IsMapFibre π φ p f i) {u : Fin 3 → OnePoint ℂ}
    {x : Fin (3 * d) → f.curve.carrier} (hx : f.NumbersFibres u x) :
    IsNodalFibre (C := hx.curve) π p i where
  continuous := h.continuous
  apply_eq_iff x y := (h.apply_eq_iff x y).trans toGlued_eq_iff.symm
  range_eq := h.range_eq

variable [TopologicalSpace B] [T2Space E] {α : Type*} {l : Filter α} {F : α → StableMap g 0 d}
  {b : α → B} {j : ∀ a, (F a).curve.carrier → E}

/-- **The fibres over points converge**: if `d` points of the limit lie over each of three points,
then so it is for the maps far out, and their points tend to those of the limit. -/
theorem exists_tendsto_numbersFibres (hd : 0 < d) (hb : Tendsto b l (𝓝 p))
    (hi : IsMapFibre π φ p f i) (hj : ∀ a, IsMapFibre π φ (b a) (F a) (j a)) (hφ : Continuous φ)
    (h : ∀ x, π x = p → HasFibreChart l i j π x ∨ HasNodeChart l i j π x) {u : Fin 3 → OnePoint ℂ}
    {x : Fin (3 * d) → f.curve.carrier} (hx : f.NumbersFibres u x) (hu : ∀ c, u c ≠ ∞) :
    ∃ X : ∀ a, Fin (3 * d) → (F a).curve.carrier,
      (∀ m, Tendsto (fun a => j a (X a m)) l (𝓝 (i (x m)))) ∧
        ∀ᶠ a in l, (F a).NumbersFibres u (X a) := by
  choose u' X' H' _ using fun a => (F a).exists_numbersFibres hd finite_empty
  obtain ⟨hchart, -⟩ := exists_isCommonSystem (D := fun a => (H' a).curve) (hi.isNodalFibre hx) hb
    (.of_forall fun a => (hj a).isNodalFibre (H' a)) h
  have hxb : ∀ m, x m ∉ hx.curve.branchSet := fun m hm => hx.notMem_specialSet m
    (.inl ((toNodalCurve_branchSet hx.curve).superset hm))
  have hxu : ∀ c k, φ (i (x (finProdFinEquiv (c, k)))) = u c := fun c k =>
    (hi.map_apply _).trans ((hx.preimage_eq c).ge (mem_range_self k))
  have hjd : ∀ a, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun y => φ (j a y) := fun a => by
    simpa only [(hj a).map_apply] using (F a).mdifferentiable
  -- solutions near the points of the fibres
  have key : ∀ m, ∃ y : ∀ a, (F a).curve.carrier, Tendsto (fun a => j a (y a)) l (𝓝 (i (x m))) ∧
      ∀ᶠ a in l, (y a ∉ (H' a).curve.branchSet) ∧ φ (j a (y a)) = φ (i (x m)) ∧
        ∃ y' ∈ connectedComponent (y a), φ (j a y') ≠ φ (j a (y a)) := fun m => by
    obtain ⟨O, v, z, ψ, hc, hz⟩ := hchart (x m) (hxb m)
    obtain ⟨⟨c, k⟩, rfl⟩ := finProdFinEquiv.surjective m
    obtain ⟨y, hy, hyu⟩ := exists_tendsto_eq_of_isCommonChart hc hφ
      (by simpa only [hi.map_apply] using f.mdifferentiable) hjd hz (by rw [hxu]; exact hu c)
      (by simpa only [hi.map_apply] using hx.exists_ne _)
    refine ⟨y, hy, ?_⟩
    filter_upwards [hyu, hy (hc.isOpen.mem_nhds (hc.mem_of_mem _ hz)),
      IsCommonChart.eventually_notMem_branchSet (C := hx.curve) (D := fun a => (H' a).curve) hc
        (.of_forall fun a => ((hj a).isNodalFibre (H' a)).apply_eq_iff)] with a h1 h2 h3
    exact ⟨h3 _ h2, h1⟩
  choose y hy hyu using key
  refine ⟨fun a m => y m a, hy, ?_⟩
  have hinj : Injective fun m => i (x m) := fun m m' he => hx.injective
    (((hi.apply_eq_iff _ _).1 he).resolve_right fun hs =>
      hxb m (mem_branchSet_iff.2 ⟨_, hs, Sym2.mem_mk_left _ _⟩))
  filter_upwards [eventually_all.2 hyu, eventually_injective_of_tendsto hinj hy] with a ha hia
  have hia' : Injective fun m => y m a := hia.of_comp (f := j a)
  refine ⟨hx.injective_value, hia', fun m hm => ?_, fun c => ?_⟩
  · rcases hm with hm | ⟨k, -⟩
    exacts [(ha m).1 ((toNodalCurve_branchSet (H' a).curve).subset hm), k.elim0]
  · refine preimage_eq_range (H' a).curve (F a).mdifferentiable (F a).toFun_node hd.ne'
      (F a).finite_ncard_ne (hu c) (fun k k' he => ?_) (fun k => (ha _).1) fun k => ?_
    · exact congrArg Prod.snd (finProdFinEquiv.injective (hia' he))
    · have h1 := (ha (finProdFinEquiv (c, k))).2
      simp only [(hj a).map_apply, hxu] at h1
      exact h1

/-- **The domains on the fibres converge**, marked by the fibres of the maps over three points, by
maps that tend to the inclusion. -/
theorem exists_isNearlyWithinBy_fibre (hd : 0 < d) (hπ : IsClosedMap π) (hb : Tendsto b l (𝓝 p))
    (hi : IsMapFibre π φ p f i) (hj : ∀ a, IsMapFibre π φ (b a) (F a) (j a)) (hφ : Continuous φ)
    (h : ∀ x, π x = p → HasFibreChart l i j π x ∨ HasNodeChart l i j π x) {u : Fin 3 → OnePoint ℂ}
    {x : Fin (3 * d) → f.curve.carrier} (hx : f.NumbersFibres u x) (hu : ∀ c, u c ≠ ∞) :
    ∃ (v : α → Fin 3 → OnePoint ℂ) (X : ∀ a, Fin (3 * d) → (F a).curve.carrier)
      (H : ∀ a, (F a).NumbersFibres (v a) (X a)) (k : ∀ a, f.curve.carrier → (F a).curve.carrier),
      (∀ᶠ a in l, v a = u) ∧ (∀ y ∉ range (specialPoint hx.curve), TendsToInclusion l i j k y) ∧
      ∃ z, IsCoordinateSystem (specialPoint hx.curve) z ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0,
        ∀ᶠ a in l, IsNearlyWithinBy z r ε (H a).curve (k a) := by
  obtain ⟨X, hX, hXu⟩ := exists_tendsto_numbersFibres hd hb hi hj hφ h hx hu
  have key : ∀ a, ∃ v X', (F a).NumbersFibres v X' ∧
      ((F a).NumbersFibres u (X a) → v = u ∧ X' = X a) := fun a => by
    by_cases hu : (F a).NumbersFibres u (X a)
    · exact ⟨u, X a, hu, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨v, X', h', -⟩ := (F a).exists_numbersFibres hd finite_empty
      exact ⟨v, X', h', fun h => (hu h).elim⟩
  choose v X' H hv using key
  have hi' := hi.isNodalFibre hx
  have hj' := fun a => (hj a).isNodalFibre (H a)
  obtain ⟨hchart, z, O, w, t, P, w', ψ, hS⟩ :=
    exists_isCommonSystem (D := fun a => (H a).curve) hi' hb (.of_forall hj') h
  have hnear : ∀ V ∈ 𝓝ˢ (range i), ∀ᶠ a in l, ∀ y, j a y ∈ V := fun V hV => by
    rw [hi.range_eq] at hV
    filter_upwards [hb.eventually (hπ.eventually_nhds_fiber (p := (· ∈ V)) p fun e he =>
      nhds_le_nhdsSet he hV)] with a ha y using ha _ ((hj a).range_eq.subset (mem_range_self y))
  have hmark : ∀ m, Tendsto (fun a => j a ((H a).curve.mark m)) l (𝓝 (i (hx.curve.mark m))) := by
    refine Fin.addCases (fun m => m.elim0) fun m => ?_
    rw [hx.mark_natAdd]
    exact (hX m).congr' (hXu.mono fun a ha =>
      congrArg (j a) (((H a).mark_natAdd m).trans (congrFun (hv a ha).2 m)).symm)
  obtain ⟨k, hk, hr⟩ := hS.exists_isNearlyWithinBy hchart hi.continuous hi'.apply_eq_iff
    (.of_forall fun a => (hj' a).apply_eq_iff) hnear hmark
  exact ⟨v, X', H, k, hXu.mono fun a ha => (hv a ha).1, hk, z, hS.isCoordinateSystem, hr⟩

/-- **The stable maps on the fibres converge** when the fibres do. -/
theorem IsMapFibre.tendsto_toModuli (hd : 0 < d) (hπ : IsClosedMap π) (hb : Tendsto b l (𝓝 p))
    (hi : IsMapFibre π φ p f i) (hj : ∀ a, IsMapFibre π φ (b a) (F a) (j a)) (hφ : Continuous φ)
    (h : ∀ x, π x = p → HasFibreChart l i j π x ∨ HasNodeChart l i j π x) :
    Tendsto (fun a => (F a).toModuli) l (𝓝 f.toModuli) := by
  obtain ⟨u, x, hx, hu⟩ := f.exists_numbersFibres hd (finite_singleton ∞)
  obtain ⟨v, X, H, k, hv, -, z, hz, hr⟩ :=
    exists_isNearlyWithinBy_fibre hd hπ hb hi hj hφ h hx hu
  exact StableMap.tendsto_toModuli hx.injective_value hd (isFibreCurve_iff.2 ⟨_, hx.isFibreIso⟩)
    (hv.mono fun a ha => ha ▸ isFibreCurve_iff.2 ⟨_, (H a).isFibreIso⟩)
    (tendsto_mk_of_isNearlyWithin hx.curve z hz (l.map fun a => (H a).curve) fun r hr' ε hε =>
      (hr r hr' ε hε).mono fun a ha => ⟨k a, ha⟩)

/-- **The domains on a sequence of fibres converge by maps**, marked by the fibres of the maps over
three points, from some index on. -/
theorem IsMapFibre.exists_isNearLimit (hd : 0 < d) (hπ : IsClosedMap π) {F : ℕ → StableMap g 0 d}
    {b : ℕ → B} {j : ∀ k, (F k).curve.carrier → E} (hb : Tendsto b atTop (𝓝 p))
    (hi : IsMapFibre π φ p f i) (hj : ∀ k, IsMapFibre π φ (b k) (F k) (j k)) (hφ : Continuous φ)
    (h : ∀ x, π x = p → HasFibreChart atTop i j π x ∨ HasNodeChart atTop i j π x)
    {u : Fin 3 → OnePoint ℂ} {x : Fin (3 * d) → f.curve.carrier} (hx : f.NumbersFibres u x)
    (hu : ∀ c, u c ≠ ∞) :
    ∃ (N : ℕ) (X : ∀ k, Fin (3 * d) → (F (k + N)).curve.carrier)
      (H : ∀ k, (F (k + N)).NumbersFibres u (X k))
      (h : ∀ k, f.curve.carrier → (F (k + N)).curve.carrier),
      IsNearLimit hx.curve (fun k => (H k).curve) h ∧
        ∀ y ∉ range (specialPoint hx.curve), TendsToInclusion atTop i (fun k => j (k + N)) h y := by
  obtain ⟨v, X, H, h', hv, hk, z, hz, hr⟩ :=
    exists_isNearlyWithinBy_fibre hd hπ hb hi hj hφ h hx hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 hv
  have hs := tendsto_add_atTop_nat N
  exact ⟨N, fun k => X (k + N), fun k => hN (k + N) (Nat.le_add_left N k) ▸ H (k + N),
    fun k => h' (k + N), ⟨z, hz, fun r hr' ε hε => hs.eventually (hr r hr' ε hε)⟩,
    fun y hy => (hk y hy).comp hs⟩

end GromovWitten.FixedMaps.StableMap
