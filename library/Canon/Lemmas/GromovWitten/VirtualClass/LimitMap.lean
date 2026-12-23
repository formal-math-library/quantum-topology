/-
A holomorphic map on a stable curve that has marked fibres over three points is a stable map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Coordinate
import Canon.Lemmas.GromovWitten.VirtualClass.Moebius
import Canon.Lemmas.RiemannSurface.FibreCount
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension

/-!
# Stable maps from stable curves with marked fibres

Let a holomorphic map to the sphere be given on a stable curve of genus `g` with `n + 3 d` marked
points.  If the last `3 d` of them are the fibres over three points and the map is injective near
the points over the first one, then it is a stable map of degree `d`, and the curve is its domain,
marked by the three fibres.

## Main results

* `GromovWitten.FixedMaps.StableMap.exists_isFibreCurve_of_map`.
* `GromovWitten.FixedMaps.StableMap.exists_isFibreCurve_of_order`: the same with simple poles.
-/

open Function OnePoint Set Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- A function is injective near a simple pole where it has the value `0`. -/
theorem exists_injOn_of_meromorphicOrderAt {h : ℂ → ℂ} {w : ℂ} (hw : h w = 0)
    (ho : meromorphicOrderAt h w = -1) : ∃ U ∈ 𝓝 w, InjOn h U := by
  have hm : MeromorphicAt h w := by
    by_contra hm
    rw [meromorphicOrderAt_of_not_meromorphicAt hm] at ho
    exact absurd ho (by decide)
  have ho' : meromorphicOrderAt h⁻¹ w = 1 := by rw [meromorphicOrderAt_inv, ho]; rfl
  have hk : AnalyticAt ℂ h⁻¹ w := by
    refine hm.inv.analyticAt ?_
    have h0 : h⁻¹ w = 0 := by rw [Pi.inv_apply, hw, inv_zero]
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, h0]
    exact tendsto_zero_of_meromorphicOrderAt_pos (by rw [ho']; exact zero_lt_one)
  have hd : deriv h⁻¹ w ≠ 0 := by
    rw [← hk.deriv.analyticOrderAt_eq_zero]
    refine analyticOrderAt_deriv_of_pos hk (n := 0) ?_
    rw [hk.meromorphicOrderAt_eq] at ho'
    generalize analyticOrderAt h⁻¹ w = k at ho' ⊢
    cases k with
    | top => exact absurd ho' (by simp)
    | coe k =>
      rw [ENat.map_natCast] at ho'
      exact_mod_cast ho'
  have hs := hk.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  exact ⟨_, (hs.toOpenPartialHomeomorph _).open_source.mem_nhds
    hs.mem_toOpenPartialHomeomorph_source, fun a ha b hb hab =>
      (hs.toOpenPartialHomeomorph _).injOn ha hb (congrArg Inv.inv hab)⟩

/-- A holomorphic map to the sphere is injective near a simple pole. -/
theorem exists_injOn_of_order_coordinate {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {f : Y → OnePoint ℂ} {y : Y} (hy : f y = ∞)
    (h : RiemannSurface.order (fun x => coordinate (f x)) y = -1) : ∃ U ∈ 𝓝 y, InjOn f U := by
  obtain ⟨U, hU, hinj⟩ := exists_injOn_of_meromorphicOrderAt (by
    simp [(chartAt ℂ y).left_inv (mem_chart_source ℂ y), hy]) h
  refine ⟨_, Filter.inter_mem (chart_source_mem_nhds ℂ y)
    (((chartAt ℂ y).continuousAt (mem_chart_source ℂ y)).preimage_mem_nhds hU), ?_⟩
  rintro a ⟨ha, haU⟩ b ⟨hb, hbU⟩ hab
  refine (chartAt ℂ y).injOn ha hb (hinj haU hbU ?_)
  simp only [comp_apply, (chartAt ℂ y).left_inv ha, (chartAt ℂ y).left_inv hb, hab]

namespace StableMap

variable {g n d : ℕ}

/-- **A holomorphic map with marked fibres over three points is a stable map** whose fibre curve is
the given curve. -/
theorem exists_isFibreCurve_of_map (C : StableNodalCurve g (n + 3 * d)) {q : Fin 3 → OnePoint ℂ}
    {Φ : C.carrier → OnePoint ℂ} (hΦ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Φ)
    (hnode : ∀ k, Φ (C.node k).1 = Φ (C.node k).2)
    (hfib : ∀ i, Φ ⁻¹' {q i} = range fun j => C.mark (Fin.natAdd n (finProdFinEquiv (i, j))))
    (hinj : ∀ j, ∃ U ∈ 𝓝 (C.mark (Fin.natAdd n (finProdFinEquiv (0, j)))), InjOn Φ U) :
    ∃ f : StableMap g n d, IsFibreCurve f q C := by
  have := C.compactSpace
  have hcard : (Φ ⁻¹' {q 0}).ncard = d := by
    rw [hfib 0, ← image_univ, ncard_image_of_injective _ fun j k h => ?_, ncard_univ, Nat.card_fin]
    simpa using C.injective_mark h
  -- a component where the map is constant contains none of the points of the three fibres
  have hmem : ∀ x, (∀ y ∈ connectedComponent x, Φ y = Φ x) → ∀ k : Fin (3 * d),
      C.mark (Fin.natAdd n k) ∉ connectedComponent x := fun x hx k hk => by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨y, hy, hyS⟩ := exists_mem_connectedComponent_notMem (S := Φ ⁻¹' {q i})
      (hfib i ▸ finite_range _) x
    have h : C.mark (Fin.natAdd n (finProdFinEquiv (i, j))) ∈ Φ ⁻¹' {q i} :=
      (hfib i).symm ▸ mem_range_self j
    exact hyS ((hx y hy).trans ((hx _ hk).symm.trans h))
  have hfin := RiemannSurfaceFibre.finite_ncard_preimage_ne hΦ (q := q 0) fun x hx => by
    obtain ⟨j, rfl⟩ := (hfib 0).subset hx
    exact hinj j
  rw [hcard] at hfin
  let N : NodalCurve n :=
    { carrier := C.carrier
      nodes := C.nodes
      node := C.node
      mark := fun i => C.mark (Fin.castAdd (3 * d) i)
      injective_branch := C.injective_branch
      injective_mark := C.injective_mark.comp (Fin.castAdd_injective _ _)
      mark_ne_branch := fun i => C.mark_ne_branch _ }
  refine ⟨⟨N, Φ, C.connected, C.genus_eq, hΦ, hnode, hfin, fun x hx => ?_⟩, biholRefl C.carrier,
    by rw [show Sym2.map (biholRefl C.carrier).toEquiv = id from Sym2.map_id, image_id]; rfl,
    fun _ => rfl, hfib⟩
  by_cases hg : Surface.genus (connectedComponent x) ≤ 1
  · have h := C.stable x hg
    have hle : Nat.card {i // C.mark i ∈ connectedComponent x} +
        Nat.card {p // N.branch p ∈ connectedComponent x} ≤
          (N.specialSet ∩ connectedComponent x).ncard := by
      rw [← Nat.card_sum, ← Nat.card_coe_set_eq]
      have := (N.finite_specialSet.inter_of_left (connectedComponent x)).to_subtype
      refine Nat.card_le_card_of_injective (Sum.elim (fun i => ⟨C.mark i, ?_, i.2⟩)
        fun p => ⟨N.branch p, .inl (mem_range_self _), p.2⟩) (Injective.sumElim ?_ ?_ ?_)
      · obtain ⟨i, hi⟩ := i
        induction i using Fin.addCases with
        | left i => exact .inr ⟨i, rfl⟩
        | right k => exact (hmem x hx k hi).elim
      · exact fun i j hij => Subtype.ext (C.injective_mark (congrArg Subtype.val hij))
      · exact fun p r hpr => Subtype.ext (C.injective_branch (congrArg Subtype.val hpr))
      · exact fun i p hip => C.mark_ne_branch i p (congrArg Subtype.val hip)
    have := h.trans hle
    omega
  · omega

/-- A holomorphic map with marked fibres over three points is a stable map when, after a Möbius
transformation, the points over the first of the three are simple poles. -/
theorem exists_isFibreCurve_of_order (C : StableNodalCurve g (n + 3 * d)) {q : Fin 3 → OnePoint ℂ}
    {Φ : C.carrier → OnePoint ℂ} (hΦ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Φ)
    (hnode : ∀ k, Φ (C.node k).1 = Φ (C.node k).2)
    (hfib : ∀ i, Φ ⁻¹' {q i} = range fun j => C.mark (Fin.natAdd n (finProdFinEquiv (i, j))))
    {A : GL (Fin 2) ℂ} (hA : A • q 0 = ∞)
    (hord : ∀ j, RiemannSurface.order (fun y => coordinate (A • Φ y))
      (C.mark (Fin.natAdd n (finProdFinEquiv (0, j)))) = -1) :
    ∃ f : StableMap g n d, IsFibreCurve f q C :=
  exists_isFibreCurve_of_map C hΦ hnode hfib fun j => by
    have h0 : C.mark (Fin.natAdd n (finProdFinEquiv (0, j))) ∈ Φ ⁻¹' {q 0} :=
      (hfib 0).symm ▸ mem_range_self j
    obtain ⟨U, hU, h⟩ := exists_injOn_of_order_coordinate (f := fun y => A • Φ y)
      ((congrArg (A • ·) h0).trans hA) (hord j)
    exact ⟨U, hU, fun a ha b hb hab => h ha hb (congrArg (A • ·) hab)⟩

end StableMap

end GromovWitten.FixedMaps
