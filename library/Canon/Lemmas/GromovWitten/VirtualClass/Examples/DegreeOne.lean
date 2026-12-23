/-
The space of stable maps of genus one and degree one.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.AttachedCurve
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Critical

/-!
# Stable maps of genus one and degree one

A stable map of degree one to the sphere is the identity on one component of its domain, and it is
constant on the others.  In genus one, without marked points, these make up one curve of genus one
that is joined to the sphere at a point.  So the space of these maps is the product of the space of
stable curves of genus one with one marked point and the sphere.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.attachHomeomorph`: `M_{1,1} × ℙ¹ ≃ₜ M_1(ℙ¹, 1)`.

## Main results

* `GromovWitten.FixedMaps.StableMap.exists_isAttached_of_genus_one`: each map is of this kind.
* `GromovWitten.FixedMaps.StableMap.attachHomeomorph_eq`: the values of the homeomorphism.
-/

open Filter Function Set Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {f : Y → OnePoint ℂ} {x y : Y}

/-- **The open mapping theorem** for maps to the sphere. -/
theorem nhds_le_map_nhds (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hx : ¬ ∀ z ∈ connectedComponent x, f z = f x) : 𝓝 (f x) ≤ map f (𝓝 x) := by
  set χ := chartAt ℂ (f x)
  have hχ : f x ∈ χ.source := mem_chart_source ℂ (f x)
  have hev : ∀ᶠ y in 𝓝 x, f y ∈ χ.source :=
    hf.continuous.continuousAt.eventually_mem (χ.open_source.mem_nhds hχ)
  rcases eventually_eq_or_nhds_le_map (u := χ ∘ f) (hev.mono fun y hy =>
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hy).comp y (hf y)) with h | h
  · refine absurd (fun z hz => ?_) hx
    exact apply_eq_of_eventuallyEq hf mdifferentiable_const
      ((h.and hev).mono fun y hy => χ.injOn hy.2 hχ hy.1) hz
  · calc 𝓝 (f x) = map χ.symm (𝓝 (χ (f x))) := (χ.symm_map_nhds_eq hχ).symm
      _ ≤ map χ.symm (map (χ ∘ f) (𝓝 x)) := map_mono h
      _ = map f (𝓝 x) := by
        rw [map_map]
        exact map_congr (hev.mono fun y hy => χ.left_inv hy)

/-- **A map of degree one is injective** off the components on which it is constant. -/
theorem eq_of_ncard_eq_one (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hd : {q | (f ⁻¹' {q}).ncard ≠ 1}.Finite) (hx : ¬ ∀ z ∈ connectedComponent x, f z = f x)
    (hy : ¬ ∀ z ∈ connectedComponent y, f z = f y) (h : f x = f y) : x = y := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  have hU' := nhds_le_map_nhds hf hx (image_mem_map (hU.mem_nhds hxU))
  have hV' := nhds_le_map_nhds hf hy (image_mem_map (hV.mem_nhds hyV))
  rw [← h] at hV'
  obtain ⟨r, ⟨⟨u, huU, hu⟩, v, hvV, hv⟩, hr⟩ :=
    ((infinite_of_mem_nhds _ (inter_mem hU' hV')).sdiff hd).nonempty
  obtain ⟨w, hw⟩ := ncard_eq_one.1 (not_not.1 hr)
  exact disjoint_left.1 hUV huU ((hw.le hu).trans (hw.le hv).symm ▸ hvV)

namespace StableMap

variable {C : StableNodalCurve 1 (0 + 3 * 1)} {q : Fin 3 → OnePoint ℂ} {φ : C.carrier → OnePoint ℂ}

/-- The marked fibres are not on a component on which the map is constant. -/
theorem IsFibreMap.not_const_mark (h : IsFibreMap C q φ) (j : Fin (0 + 3 * 1)) :
    ¬ ∀ y ∈ connectedComponent (C.mark j), φ y = φ (C.mark j) := by
  have := C.compactSpace
  induction j using Fin.addCases with
  | left j => exact j.elim0
  | right j =>
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
    exact not_const_of_finite (q := q i) (by rw [h.preimage_eq]; exact finite_range _)
      ((h.preimage_eq i).ge (mem_range_self j))

/-- **A map of degree one of a curve of genus one is constant on some component.** -/
theorem IsFibreMap.exists_const (h : IsFibreMap C q φ) :
    ∃ x, ∀ y ∈ connectedComponent x, φ y = φ x := by
  have := C.compactSpace
  by_contra! hne
  have hinj : Injective φ := fun x y hxy => eq_of_ncard_eq_one h.mdifferentiable h.finite_ncard_ne
    (by push Not; exact hne x) (by push Not; exact hne y) hxy
  have h0 : C.nodes = 0 := by
    by_contra h0
    exact (toNodalCurve C).node_fst_ne_snd ⟨0, Nat.pos_of_ne_zero h0⟩ (hinj (h.node_eq _))
  have := connectedSpace_carrier_of_nodes_eq_zero C h0
  have hsurj : Surjective φ := fun r =>
    have ⟨y, hy, hyx⟩ := hne (C.mark 0)
    have ⟨z, _, hz⟩ := exists_mem_connectedComponent_eq h.mdifferentiable ⟨y, hy, hyx⟩ r
    ⟨z, hz⟩
  exact one_ne_zero ((genus_carrier_of_nodes_eq_zero h0).symm.trans (genus_eq_zero_of_homeomorph
    (h.mdifferentiable.continuous.homeoOfEquivCompactToT2 (f := .ofBijective φ ⟨hinj, hsurj⟩))))

/-- **Such a curve has a node that separates** a part without marked points. -/
theorem IsFibreMap.isSeparated (h : IsFibreMap C q φ) :
    IsSeparated C.nodePairs C.mark fun j => decide (0 ≤ (j : ℕ)) := by
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  obtain ⟨x₀, hx₀⟩ := h.exists_const
  -- the components on which the map has the same constant value
  let A : Set C.carrier := {x | ¬ ∀ y ∈ connectedComponent x, φ y = φ x}ᶜ ∩ φ ⁻¹' {φ x₀}
  have hA : IsClopen A := by
    refine ⟨(isClopen_setOf_not_const φ).compl.1.inter
      (isClosed_singleton.preimage h.mdifferentiable.continuous), isOpen_iff_mem_nhds.2 fun x hx =>
        mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun y hy => ?_⟩
    have hx' := not_not.1 hx.1
    refine ⟨not_not.2 fun z hz => ?_, (hx' y hy).trans hx.2⟩
    rw [hx' y hy]
    exact hx' z (connectedComponent_eq hy ▸ hz)
  have hmark (j) : C.mark j ∉ A := fun hj => hj.1 (h.not_const_mark j)
  have hnode {a b : C.carrier} (hab : s(a, b) ∈ C.nodePairs) : φ a = φ b := by
    obtain ⟨k, hk⟩ := hab
    exact apply_eq_of_mk_eq hk (h.node_eq k)
  -- a node joins this part to a point where the map is not constant, and there is one such point
  have hout {a b : C.carrier} (hab : s(a, b) ∈ C.nodePairs) (ha : a ∈ A) (hb : b ∉ A) :
      φ b = φ x₀ ∧ ¬ ∀ y ∈ connectedComponent b, φ y = φ b := by
    have hφ := (hnode hab).symm.trans ha.2
    exact ⟨hφ, fun hc => hb ⟨not_not.2 hc, hφ⟩⟩
  obtain ⟨z, hz, a, haz, haA, b, hbz, hbA⟩ :
      ∃ z ∈ C.nodePairs, ∃ a ∈ z, a ∈ A ∧ ∃ b ∈ z, b ∉ A := by
    by_contra! hno
    exact hmark 0 ((eq_univ_of_nodePairs_subset C hA ⟨x₀, not_not.2 hx₀, rfl⟩ hno).ge (mem_univ _))
  obtain rfl : z = s(a, b) := ((Sym2.mem_and_mem_iff (ne_of_mem_of_not_mem haA hbA)).1 ⟨haz, hbz⟩)
  classical
  refine ⟨Aᶜ.boolIndicator, a, b, (continuous_boolIndicator_iff_isClopen _).2 hA.compl, hz,
    (notMem_iff_boolIndicator _ _).1 (not_not.2 haA), (mem_iff_boolIndicator _ _).1 hbA, ?_,
      fun j => ?_⟩
  · rintro w ⟨hw, hne⟩ x hx y hy
    have key {x y} (hx : x ∈ w) (hy : y ∈ w) (hxA : x ∈ A) : y ∈ A := by
      by_contra hyA
      obtain rfl : w = s(x, y) :=
        ((Sym2.mem_and_mem_iff (ne_of_mem_of_not_mem hxA hyA)).1 ⟨hx, hy⟩)
      obtain ⟨h1, h2⟩ := hout hw hxA hyA
      obtain ⟨h3, h4⟩ := hout hz haA hbA
      obtain rfl := eq_of_ncard_eq_one h.mdifferentiable h.finite_ncard_ne h2 h4 (h1.trans h3.symm)
      exact hne (eq_of_mem_nodePairs hw hz (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _))
    rw [Bool.eq_iff_iff, ← mem_iff_boolIndicator, ← mem_iff_boolIndicator]
    exact not_congr ⟨key hx hy, key hy hx⟩
  · rw [(mem_iff_boolIndicator _ _).1 (hmark j)]
    simp

/-- **A curve with four marked points on which the map has degree one** is a sphere. -/
theorem IsFibreMap.exists_isPresented {E : StableNodalCurve 1 1} {B : StableNodalCurve 0 4}
    (hq : Injective q) (h : IsFibreMap C q φ)
    (hC : glueSepMap (n₁ := 0) (n₂ := 3) (Nat.add_zero 1) rfl (.mk E, .mk B) = .mk C) :
    ∃ p ∉ range q, IsPresented B (∅ : Set (Sym2 (OnePoint ℂ))) (Fin.snoc q p) := by
  have := B.compactSpace
  obtain ⟨D, e', hD, -, hm⟩ := exists_glueSepMap_eq E (isPresented_self B)
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 (hD.symm.trans hC)
  obtain ⟨e, he⟩ : ∃ e, e = biholTrans e' a := ⟨_, rfl⟩
  have hmark (i) (j) : C.mark (Fin.natAdd 0 (finProdFinEquiv (i, j))) =
      e.toEquiv (Sum.inr (B.mark i.castSucc)) := by
    rw [ha.2, hm, he]
    rfl
  -- the map takes each of the three values once, so the three points are on one component
  obtain ⟨ψ, hψ⟩ : ∃ ψ : B.carrier → OnePoint ℂ, ψ = φ ∘ e.toEquiv ∘ Sum.inr := ⟨_, rfl⟩
  have hψd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ := hψ ▸ h.mdifferentiable.comp
    (e.mdifferentiable_toFun.comp ((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero))
  have hfib (i) : ψ ⁻¹' {q i} = {B.mark i.castSucc} := by
    rw [hψ, preimage_comp, h.preimage_eq]
    simp only [hmark, range_const]
    ext x
    simp
  have hcc (i j : Fin 3) : B.mark j.castSucc ∈ connectedComponent (B.mark i.castSucc) := by
    have hne := not_const_of_finite (f := ψ) (q := q i) (by rw [hfib]; exact finite_singleton _)
      ((hfib i).ge rfl)
    push Not at hne
    obtain ⟨y, hy, hyj⟩ := exists_mem_connectedComponent_eq hψd hne (q j)
    rwa [← (hfib j).le hyj]
  obtain ⟨S, ε, hS, hSm⟩ := exists_smooth_of_connected (X := OnePoint ℂ) (g := 0)
    (genus_eq_zero_of_homeomorph (Homeomorph.refl (OnePoint ℂ))) (by norm_num) q hq
  have := subsingleton_moduli_zero_three
  obtain ⟨x, hx⟩ := exists_extraMarkClass_eq hS (by norm_num) (z := .mk B) (Subsingleton.elim _ _)
  obtain ⟨p, rfl⟩ := ε.toEquiv.surjective x
  suffices hp : p ∉ range q from ⟨p, hp, isPresented_snoc hS hSm hp hx⟩
  -- otherwise the last point and one of the three are on a component with two marked points
  rintro ⟨j, rfl⟩
  rw [← hSm, extraMarkClass_mark S j (.mk S)] at hx
  obtain ⟨h1, -, h3⟩ := (mk_mem_range_moduliSection_iff (by norm_num) j _ B).1 ⟨_, hx⟩
  have hsub : range B.mark ⊆
      specialPoints B.nodePairs B.mark ∩ connectedComponent (B.mark (Fin.last 3)) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨.inl ⟨k, rfl⟩, ?_⟩
    induction k using Fin.lastCases with
    | last => exact mem_connectedComponent
    | cast k =>
      rw [connectedComponent_eq h1]
      exact hcc j k
  have := ncard_le_ncard hsub (finite_of_ncard_ne_zero (h3.trans_ne (by norm_num)))
  rw [h3, ncard_range_of_injective B.injective_mark, Nat.card_fin] at this
  omega

/-- **Every stable map of genus one and degree one** is the sphere with a curve attached. -/
theorem exists_isAttached_of_genus_one (f : StableMap 1 0 1) : ∃ E p, IsAttached f E p := by
  obtain ⟨q, hq, hreg⟩ := exists_injective_notMem f.finite_not_isRegularValue
  obtain ⟨C, hC⟩ := f.exists_isFibreCurve one_pos hq fun i => not_not.1 (hreg i)
  obtain ⟨_, -, -, h⟩ := hC.exists_isFibreMap
  -- the curve is glued from a curve of genus one and one of genus zero with four marked points
  obtain ⟨⟨x, y⟩, hxy⟩ := exists_glueSepMap_eq_of_isSeparated (n₁ := 0) (n₂ := 3) rfl
    (by norm_num) C h.isSeparated
  obtain ⟨E, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨p, hp, hB⟩ := h.exists_isPresented hq hxy
  obtain ⟨D, e, hD, he, hm⟩ := exists_glueSepMap_eq_of_snoc E hB
  obtain ⟨f', hf', hD'⟩ := exists_isAttached_isFibreCurve hq hp he hm
  exact ⟨E, p, hf'.of_toModuli_eq (hD'.toModuli_eq hq one_pos hC (hD.symm.trans hxy))⟩

/-- **The space of stable maps of genus one and degree one** is the product of the space of stable
curves of genus one with one marked point and the sphere: the curve is attached at a point. -/
def attachHomeomorph : StableNodalCurve.Moduli 1 1 × OnePoint ℂ ≃ₜ Moduli 1 0 1 :=
  isClosedEmbedding_attach.isEmbedding.toHomeomorphOfSurjective <| Quotient.ind fun f => by
    obtain ⟨E, p, h⟩ := exists_isAttached_of_genus_one f
    exact ⟨_, attach_eq h⟩

theorem attachHomeomorph_eq {f : StableMap 1 0 1} {E : StableNodalCurve 1 1} {p : OnePoint ℂ}
    (h : IsAttached f E p) : attachHomeomorph (.mk E, p) = f.toModuli :=
  attach_eq h

end StableMap

end GromovWitten.FixedMaps
