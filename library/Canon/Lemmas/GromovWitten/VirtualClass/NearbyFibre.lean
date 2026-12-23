/-
The fibres of converging maps of stable curves to the sphere converge.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FibreMap
import Canon.Lemmas.GromovWitten.VirtualClass.FibreMultiplicity
import Canon.Lemmas.GromovWitten.VirtualClass.Hurwitz
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Closed
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation

/-!
# Fibres of nearby maps

Maps of degree `d` of model curves `D(w)` to the sphere converge, on the core, to a map with `d`
points over a point `p₀`.  Then the fibres over points that tend to `p₀` converge to these `d`
points.  For Hurwitz's theorem gives `d` solutions near them, and there are no others.

## Main results

* `GromovWitten.preimage_eq_range`: `d` points of a fibre that lie on no node and on no
  contracted component are the whole fibre.
* `GromovWitten.exists_tendsto_fibre`, `GromovWitten.exists_tendsto_fibres`: the convergence of the
  fibres.
-/

open Filter Function OnePoint Set Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint GromovWitten.FixedMaps
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {f : X → OnePoint ℂ}

/-- A holomorphic map to the sphere that is not constant on the component of `x` takes the value at
`x` at no other point near `x`. -/
theorem eventually_ne_of_not_const (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {x : X}
    (hx : ∃ y ∈ connectedComponent x, f y ≠ f x) :
    ∀ᶠ y in 𝓝[≠] x, coordinate (f y) ≠ coordinate (f x) := by
  have hm : MeromorphicAt ((fun y => coordinate (f y) - coordinate (f x)) ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x x) := (order_coordinate hf x).1.sub (MeromorphicAt.const _ _)
  have ht := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).1 fun h => by
    obtain ⟨y, hy, hne⟩ := hx
    exact hne (eq_of_order_sub_eq_top hf h y hy)
  have h1 : Tendsto (chartAt ℂ x) (𝓝[≠] x) (𝓝[≠] (chartAt ℂ x x)) := tendsto_nhdsWithin_iff.2
    ⟨((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (chart_source_mem_nhds ℂ x)]
        with y hy hys h
      exact hy ((chartAt ℂ x).injOn hys (mem_chart_source ℂ x) h)⟩
  filter_upwards [h1.eventually ht, nhdsWithin_le_nhds (chart_source_mem_nhds ℂ x)] with y hy hys
  simpa [(chartAt ℂ x).left_inv hys, sub_eq_zero] using hy

/-- Near a point where a holomorphic map to the sphere is not constant it takes all values near the
value there. -/
theorem exists_tendsto_preimage (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {x : X} (hx : f x ≠ ∞)
    (hne : ∃ y ∈ connectedComponent x, f y ≠ f x) :
    ∃ y : ℂ → X, Tendsto y (𝓝 (coordinate (f x))) (𝓝 x) ∧
      ∀ᶠ c in 𝓝 (coordinate (f x)), f (y c) = c := by
  have hK : f ⁻¹' {∞}ᶜ ∈ 𝓝 x := hf.continuous.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hx)
  have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => coordinate (f y)) (f ⁻¹' {∞}ᶜ) := fun y hy =>
    (mdifferentiableAt_coordinate (hf y) hy).mdifferentiableWithinAt
  obtain ⟨y, hy, h⟩ := exists_tendsto_eq (l := 𝓝 (coordinate (f x)))
    (G := fun _ y => coordinate (f y)) hK (Eventually.of_forall fun _ => hd) hd.continuousOn
      (fun _ hU => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hU)
        (eventually_ne_of_not_const hf hne) tendsto_id
  refine ⟨y, hy, ?_⟩
  filter_upwards [h, hy.eventually hK] with c hc hcK
  rw [← coe_coordinate hcK, hc.1]
  rfl

/-- **The number of points of a fibre**: if all but finitely many fibres have `d > 0` points, then
at most `d` points of a fibre lie on components that are not contracted. -/
theorem ncard_le_of_not_const (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {d : ℕ} (hd : d ≠ 0)
    (hfin : {p | (f ⁻¹' {p}).ncard ≠ d}.Finite) {p : OnePoint ℂ} (hp : p ≠ ∞) (S : Finset X)
    (hS : ∀ x ∈ S, f x = p ∧ ∃ y ∈ connectedComponent x, f y ≠ f x) : S.card ≤ d := by
  classical
  have hval : ∀ x ∈ S, coordinate (f x) = coordinate p := fun x hx => by rw [(hS x hx).1]
  choose! y hy hyf using fun x (hx : x ∈ S) =>
    exists_tendsto_preimage hf ((hS x hx).1.trans_ne hp) (hS x hx).2
  have h1 : ∀ᶠ c in 𝓝 (coordinate p), ∀ x ∈ S, f (y x c) = c :=
    (Finset.eventually_all S).2 fun x hx => hval x hx ▸ hyf x hx
  have h2 : ∀ᶠ c in 𝓝 (coordinate p), ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → y x c ≠ y x' c :=
    (Finset.eventually_all S).2 fun x hx => (Finset.eventually_all S).2 fun x' hx' => by
      by_cases h : x = x'
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (((hval x hx ▸ hy x hx).prodMk_nhds (hval x' hx' ▸ hy x' hx')).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds h)).mono fun _ hc _ => hc
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := ((infinite_of_mem_nhds _ (h1.and h2)).sdiff
    (hfin.preimage (f := ((↑) : ℂ → OnePoint ℂ)) coe_injective.injOn)).nonempty
  have hc' : (f ⁻¹' {(c : OnePoint ℂ)}).ncard = d := not_not.1 hc
  rw [← Finset.card_image_of_injOn (f := fun x => y x c) fun x hx x' hx' h =>
    by_contra fun hne => hc2 x hx x' hx' hne h, ← hc', ← ncard_coe_finset]
  refine ncard_le_ncard (fun z hz => ?_) (finite_of_ncard_ne_zero (hc'.trans_ne hd))
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  exact hc1 x hx

end Surface

/-- Points that tend to different points are different in the end. -/
theorem eventually_injective_of_tendsto {ι α X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    {l : Filter α} {x : ι → X} (hx : Injective x) {y : ι → α → X}
    (hy : ∀ i, Tendsto (y i) l (𝓝 (x i))) : ∀ᶠ a in l, Injective fun i => y i a := by
  have h : ∀ᶠ a in l, ∀ i j, i ≠ j → y i a ≠ y j a := eventually_all.2 fun i =>
    eventually_all.2 fun j => by
      by_cases h : i = j
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (((hy i).prodMk_nhds (hy j)).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds (hx.ne h))).mono fun _ hc _ => hc
  exact h.mono fun a ha i j hij => by_contra fun hne => ha i j hne hij

variable {g n : ℕ}

/-- **The whole fibre**: let all but finitely many fibres of a map of a stable curve to the sphere
have `d > 0` points.  If `d` points of a fibre lie on components that are not contracted, and none
is a branch of a node, then there are no other points in the fibre. -/
theorem preimage_eq_range (C : StableNodalCurve g n) {f : C.carrier → OnePoint ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hn : ∀ k, f (C.node k).1 = f (C.node k).2) {d : ℕ}
    (hd : d ≠ 0) (hfin : {p | (f ⁻¹' {p}).ncard ≠ d}.Finite) {p : OnePoint ℂ} (hp : p ≠ ∞)
    {x : Fin d → C.carrier} (hx : Injective x) (hxb : ∀ j, x j ∉ C.branchSet)
    (hxp : ∀ j, f (x j) = p ∧ ∃ y ∈ connectedComponent (x j), f y ≠ f (x j)) :
    f ⁻¹' {p} = range x := by
  classical
  have hmem : ∀ y, f y = p → (∃ z ∈ connectedComponent y, f z ≠ f y) → y ∈ range x :=
    fun y hy hyc => by
      by_contra h
      have h0 : y ∉ Finset.univ.image x := by simpa using h
      have h1 := ncard_le_of_not_const hf hd hfin hp (insert y (Finset.univ.image x)) (by
        simpa only [Finset.forall_mem_insert, Finset.forall_mem_image, Finset.mem_univ,
          true_implies] using ⟨⟨hy, hyc⟩, hxp⟩)
      rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ hx, Finset.card_univ,
        Fintype.card_fin] at h1
      omega
  refine Subset.antisymm (fun y hy => ?_) (range_subset_iff.2 fun j => (hxp j).1)
  by_contra hyS
  -- the contracted components over the point
  set P : Set C.carrier := {y | ∀ z ∈ connectedComponent y, f z = p} with hP
  have hPc : IsClopen P := by
    have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
    have h : P = ConnectedComponents.mk ⁻¹' (ConnectedComponents.mk '' P) := by
      refine (subset_preimage_image _ _).antisymm ?_
      rintro y ⟨z, hz, hzy⟩
      rw [ConnectedComponents.coe_eq_coe] at hzy
      exact fun w hw => hz w (hzy ▸ hw)
    rw [h]
    exact (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
  have hPS : ∀ y, f y = p → y ∉ range x → y ∈ P := fun y hy hyS z hz => by
    by_contra h
    exact hyS (hmem y hy ⟨z, hz, fun h' => h (h'.trans hy)⟩)
  have huniv := eq_univ_of_nodePairs_subset C hPc ⟨y, hPS y hy hyS⟩ fun z hz a ha haP b hb => by
    obtain ⟨k, rfl⟩ := hz
    have hfb : f b = p := by
      rw [← haP a mem_connectedComponent]
      simp only [Sym2.mem_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hn]
    refine hPS b hfb ?_
    rintro ⟨j, rfl⟩
    simp only [Sym2.mem_iff] at hb
    exact hxb j (hb.imp (fun h => ⟨k, h.symm⟩) fun h => ⟨k, h.symm⟩)
  obtain ⟨h1, z, hz, hne⟩ := hxp ⟨0, Nat.pos_of_ne_zero hd⟩
  have hP0 : x ⟨0, Nat.pos_of_ne_zero hd⟩ ∈ P := huniv ▸ mem_univ _
  exact hne ((hP0 z hz).trans h1.symm)

variable {d : ℕ} {C : StableNodalCurve g (n + 3 * d)} {F : CoverDiscs C} {α : Type*} {l : Filter α}
  {w : α → Param F.crit C.nodes (n + 3 * d)} {hw : ∀ a, ‖w a‖ < 1 / 8}
  {w₀ : Param F.crit C.nodes (n + 3 * d)} {hw₀ : ‖w₀‖ < 1 / 8} {hN : ∃ f P r, F.Normalises f P r}
  {q : Fin 3 → OnePoint ℂ} {φ : ∀ a, F.Carrier (w a) (hw a) → OnePoint ℂ}
  {φ₀ : F.Carrier w₀ hw₀ → OnePoint ℂ}

/-- A map with the fibre over `∞` marked is finite on the core off the discs. -/
theorem FixedMaps.StableMap.IsFibreMap.ofCore_ne_infty
    (h₀ : StableMap.IsFibreMap (F.curve w₀ hN hw₀) q φ₀) (hq : q 0 = ∞) {x : F.core}
    (hx : (x : C.carrier) ∈ F.testSet (3 / 2)) : φ₀ (F.ofCore w₀ hw₀ x) ≠ ∞ := fun h => by
  obtain ⟨j, hj⟩ := (h₀.preimage_eq 0).subset (h.trans hq.symm)
  exact F.ofCore_notMem_special hw₀ hN hx x.2 (Or.inr ⟨_, hj⟩)

/-- **The fibres of nearby maps converge**: let maps `φ a` of degree `d` on model curves converge
to `φ₀` on the core, and let the fibre of `φ₀` over `p₀` consist of `d` points `x j` off all discs.
Then the fibres over points `p a` that tend to `p₀` consist of points that tend to the `x j`. -/
theorem exists_tendsto_fibre (hd : d ≠ 0) (hq : q 0 = ∞)
    (hφ : ∀ᶠ a in l, StableMap.IsFibreMap (F.curve (w a) hN (hw a)) q (φ a))
    (h₀ : StableMap.IsFibreMap (F.curve w₀ hN hw₀) q φ₀)
    (hlim : ∀ K : Set F.core, IsCompact K → (∀ x ∈ K, (x : C.carrier) ∈ F.testSet (3 / 2)) →
      TendstoUniformlyOn (fun a x => coordinate (φ a (F.ofCore (w a) (hw a) x)))
        (fun x => coordinate (φ₀ (F.ofCore w₀ hw₀ x))) l K)
    {x : Fin d → F.core} (hx : Injective x) (hxt : ∀ j, (x j : C.carrier) ∈ F.testSet (3 / 2))
    {p₀ : OnePoint ℂ} (hp₀ : φ₀ ⁻¹' {p₀} = range fun j => F.ofCore w₀ hw₀ (x j))
    {p : α → OnePoint ℂ} (hp : Tendsto p l (𝓝 p₀)) :
    ∃ y : α → Fin d → F.core, (∀ j, Tendsto (fun a => y a j) l (𝓝 (x j))) ∧
      ∀ᶠ a in l, φ a ⁻¹' {p a} = range fun j => F.ofCore (w a) (hw a) (y a j) := by
  classical
  have := F.riemannSurface_carrier w₀ hw₀
  have hc₀ : Continuous fun y : F.core => φ₀ (F.ofCore w₀ hw₀ y) :=
    h₀.mdifferentiable.continuous.comp (F.model w₀ hw₀).isOpenEmbedding_inl.continuous
  have hopen : IsOpen {y : F.core | (y : C.carrier) ∈ F.testSet (3 / 2)} :=
    (F.isOpen_testSet (by norm_num)).preimage continuous_subtype_val
  have hval : ∀ j, φ₀ (F.ofCore w₀ hw₀ (x j)) = p₀ := fun j => hp₀.ge (mem_range_self j)
  have hp₀' : p₀ ≠ ∞ := hval ⟨0, Nat.pos_of_ne_zero hd⟩ ▸ h₀.ofCore_ne_infty hq (hxt _)
  have hcont : ∀ z : OnePoint ℂ, z ≠ ∞ → ContinuousAt coordinate z := fun z hz =>
    (mdifferentiableAt_coordinate (f := id) mdifferentiableAt_id hz).continuousAt
  -- the solutions near one point
  have key : ∀ j, ∃ y : α → F.core, Tendsto y l (𝓝 (x j)) ∧ ∀ᶠ a in l,
      φ a (F.ofCore (w a) (hw a) (y a)) = p a ∧
        ∃ z ∈ connectedComponent (F.ofCore (w a) (hw a) (y a)),
          φ a z ≠ φ a (F.ofCore (w a) (hw a) (y a)) := fun j => by
    have := ChartedSpace.locallyCompactSpace ℂ F.core
    obtain ⟨K, hK, hKt, hKc⟩ := local_compact_nhds (hopen.mem_nhds (hxt j))
    have hG : ∀ᶠ a in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
        (fun y => coordinate (φ a (F.ofCore (w a) (hw a) y))) K := hφ.mono fun a ha y hy =>
      ((mdifferentiableAt_coordinate (f := φ a ∘ F.ofCore (w a) (hw a))
        ((ha.mdifferentiable _).comp y (((F.isLocalDiffeomorph_ofCore_ofPiece (w a)
          (hw a)).1.contMDiff.mdifferentiable (by simp)) y))
          (ha.ofCore_ne_infty hq (hKt hy))).mdifferentiableWithinAt)
    have hg : ContinuousOn (fun y => coordinate (φ₀ (F.ofCore w₀ hw₀ y))) K := fun y hy =>
      (ContinuousAt.comp (f := fun y => φ₀ (F.ofCore w₀ hw₀ y)) (g := coordinate) (x := y)
        (hcont _ (h₀.ofCore_ne_infty hq (hKt hy))) hc₀.continuousAt).continuousWithinAt
    have hne : ∀ᶠ y in 𝓝[≠] x j,
        coordinate (φ₀ (F.ofCore w₀ hw₀ y)) ≠ coordinate (φ₀ (F.ofCore w₀ hw₀ (x j))) := by
      filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin, nhdsWithin_le_nhds
        (((finite_range x).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
          (show x j ∉ range x \ {x j} by simp))] with y hyK hyx hyr h
      have h1 : φ₀ (F.ofCore w₀ hw₀ y) = p₀ := by
        rw [← coe_coordinate (h₀.ofCore_ne_infty hq (hKt hyK)), h, hval j, coe_coordinate hp₀']
      obtain ⟨j', hj'⟩ := hp₀.le h1
      exact hyr ⟨⟨j', (F.model w₀ hw₀).inl_injective hj'⟩, hyx⟩
    obtain ⟨y, hy, hyφ⟩ := exists_tendsto_eq hK hG hg (hlim K hKc hKt) hne
      (p := fun a => coordinate (p a)) (by rw [hval j]; exact (hcont _ hp₀').tendsto.comp hp)
    refine ⟨y, hy, ?_⟩
    filter_upwards [hyφ, hφ, hy.eventually hK, hp.eventually (isOpen_ne.mem_nhds hp₀')]
      with a ⟨h1, z, hz, hne⟩ ha hyK hpa
    have h2 : φ a (F.ofCore (w a) (hw a) (y a)) = p a := by
      rw [← coe_coordinate (ha.ofCore_ne_infty hq (hKt hyK)), h1, coe_coordinate hpa]
    exact ⟨h2, F.ofCore (w a) (hw a) z, (F.model (w a) (hw a)).isOpenEmbedding_inl.continuous
      |>.image_connectedComponent_subset _ ⟨z, hz, rfl⟩, fun h => hne (by rw [h, h2])⟩
  choose y hy hyφ using key
  refine ⟨fun a j => y j a, hy, ?_⟩
  filter_upwards [hφ, eventually_all.2 hyφ, eventually_injective_of_tendsto hx hy,
    hp.eventually (isOpen_ne.mem_nhds hp₀'),
    eventually_all.2 fun j => (hy j).eventually (hopen.mem_nhds (hxt j))] with a ha hya hia hpa hta
  exact preimage_eq_range (F.curve (w a) hN (hw a)) ha.mdifferentiable ha.node_eq hd
    ha.finite_ncard_ne hpa
      ((F.model (w a) (hw a)).inl_injective.comp hia)
      (fun j hj => F.ofCore_notMem_special (hw a) hN (hta j) (y j a).2 (Or.inl hj)) hya

/-- **Three fibres of nearby maps converge**, and their points can be added as marked points. -/
theorem exists_tendsto_fibres (hd : d ≠ 0) (hq : q 0 = ∞)
    (hφ : ∀ᶠ a in l, StableMap.IsFibreMap (F.curve (w a) hN (hw a)) q (φ a))
    (h₀ : StableMap.IsFibreMap (F.curve w₀ hN hw₀) q φ₀)
    (hlim : ∀ K : Set F.core, IsCompact K → (∀ x ∈ K, (x : C.carrier) ∈ F.testSet (3 / 2)) →
      TendstoUniformlyOn (fun a x => coordinate (φ a (F.ofCore (w a) (hw a) x)))
        (fun x => coordinate (φ₀ (F.ofCore w₀ hw₀ x))) l K)
    {x : Fin (3 * d) → F.core} (hx : Injective x)
    (hxt : ∀ k, (x k : C.carrier) ∈ F.testSet (3 / 2)) {q' : Fin 3 → OnePoint ℂ}
    (hq' : ∀ i, φ₀ ⁻¹' {q' i} = range fun j => F.ofCore w₀ hw₀ (x (finProdFinEquiv (i, j))))
    {p : α → Fin 3 → OnePoint ℂ} (hp : Tendsto p l (𝓝 q')) :
    ∃ y : α → Fin (3 * d) → F.core, (∀ k, Tendsto (fun a => y a k) l (𝓝 (x k))) ∧
      ∀ᶠ a in l, Injective (y a) ∧ (∀ k, (y a k : C.carrier) ∈ F.testSet (3 / 2)) ∧
        ∀ i, φ a ⁻¹' {p a i} =
          range fun j => F.ofCore (w a) (hw a) (y a (finProdFinEquiv (i, j))) := by
  choose y hy hyφ using fun i => exists_tendsto_fibre hd hq hφ h₀ hlim
    (hx.comp (finProdFinEquiv.injective.comp (Prod.mk_right_injective i))) (fun j => hxt _) (hq' i)
    (tendsto_pi_nhds.1 hp i)
  have hy' : ∀ k, Tendsto (fun a => y (finProdFinEquiv.symm k).1 a (finProdFinEquiv.symm k).2) l
      (𝓝 (x k)) := fun k => by
    have h := hy (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    rwa [comp_apply, comp_apply, Equiv.apply_symm_apply] at h
  refine ⟨fun a k => y (finProdFinEquiv.symm k).1 a (finProdFinEquiv.symm k).2, hy', ?_⟩
  have hopen : IsOpen {y : F.core | (y : C.carrier) ∈ F.testSet (3 / 2)} :=
    (F.isOpen_testSet (by norm_num)).preimage continuous_subtype_val
  filter_upwards [eventually_injective_of_tendsto hx hy', eventually_all.2 hyφ,
    eventually_all.2 fun k => (hy' k).eventually (hopen.mem_nhds (hxt k))] with a hia hφa hta
  exact ⟨hia, hta, fun i => by simpa using hφa i⟩

end GromovWitten
