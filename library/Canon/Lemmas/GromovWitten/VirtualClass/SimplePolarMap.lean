/-
Stable maps to the sphere without branch point at infinity, as polar maps with simple poles.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.NodalLimit
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinBranch
import Canon.Lemmas.GromovWitten.VirtualClass.Roots
import Canon.Lemmas.GromovWitten.VirtualClass.Unramified

/-!
# Polar maps with simple poles

A connected stable polar map with `d` simple poles is a stable map of degree `d` to the sphere for
which `∞` is no branch point.  All such stable maps arise.

## Main definitions

* `GromovWitten.PolarMap.toStableMap`: the stable map.

## Main results

* `GromovWitten.PolarMap.infty_notMem_branchPoints`: `∞` is no branch point.
* `GromovWitten.FixedMaps.StableMap.exists_polarMap`: all stable maps without branch point at `∞`
  arise.
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open FixedMaps

namespace PolarMap

section General

variable {n : ℕ} {μ : Fin n → ℕ} (P : PolarMap μ)

/-- The number of critical points at a pole. -/
theorem mapRamification_mark (k : Fin n) :
    mapRamification P.toFun (P.curve.mark k) = μ k - 1 := by
  have h : P.toFun (P.curve.mark k) = ∞ := (P.toFun_eq_infty_iff _).2 (mem_range_self k)
  have h0 : chartInfty ∞ = 0 := by rw [chartInfty_apply, sphereInv_infty, chartZero_coe]
  have h1 := P.order_mark k
  rw [mapRamification, ramification, h]
  have h2 : (fun y => chartAt ℂ ∞ (P.toFun y) - chartAt ℂ ∞ ∞) =
      fun y => chartInfty (P.toFun y) :=
    funext fun y => (congrArg (_ - ·) h0).trans (sub_zero _)
  rw [h2, h1]
  simp

end General

variable {g d : ℕ} (P : PolarMap fun _ : Fin d => 1)

/-- A map with simple poles is injective near them. -/
theorem exists_injOn_of_eq_infty {x : P.curve.carrier} (hx : P.toFun x = ∞) :
    ∃ U ∈ 𝓝 x, InjOn P.toFun U := by
  obtain ⟨k, rfl⟩ := (P.toFun_eq_infty_iff x).1 hx
  exact exists_injOn_of_mapRamification_eq_zero P.mdifferentiable (P.mapRamification_mark k)
    fun h => P.not_eventually_eq hx (h.mono fun y hy => congrArg _ hy)

/-- The degree of a map with simple poles. -/
theorem finite_ncard_preimage_ne : {q | (P.toFun ⁻¹' {q}).ncard ≠ d}.Finite := by
  have h : (P.toFun ⁻¹' {∞}).ncard = d := by
    rw [show P.toFun ⁻¹' {∞} = range P.curve.mark from Set.ext P.toFun_eq_infty_iff,
      ← Nat.card_coe_set_eq, Nat.card_range_of_injective P.curve.injective_mark, Nat.card_fin]
  have h1 := RiemannSurfaceFibre.finite_ncard_preimage_ne P.mdifferentiable (q := ∞)
    fun x => P.exists_injOn_of_eq_infty
  rwa [h] at h1

/-- A connected stable polar map with `d` simple poles is a **stable map** of degree `d`. -/
def toStableMap (hP : P.IsStable g) : StableMap g 0 d where
  curve := P.curve.unmarked
  toFun := P.toFun
  connected := hP.connected
  genus_eq := hP.genus_eq
  mdifferentiable := P.mdifferentiable
  toFun_node := P.toFun_node
  finite_ncard_ne := P.finite_ncard_preimage_ne
  stable _ hx := (hP.two_lt hx).trans_le (Nat.add_le_add_left (ncard_le_ncard
    (inter_subset_inter_left _ subset_union_left)
      (P.curve.unmarked.finite_specialSet.inter_of_left _)) _)

open scoped Classical in
/-- The stable map has no branch point at `∞`. -/
theorem infty_notMem_branchPoints : ∞ ∉ branchPoints P.curve P.toFun := by
  rw [← Multiset.count_eq_zero, count_branchPoints P.mdifferentiable, Nat.add_eq_zero_iff]
  constructor
  · refine finsum_mem_eq_zero_of_forall_eq_zero ?_
    rintro _ ⟨x, hx, rfl⟩
    exact absurd (fun y hy => (hx y hy).trans (hx x mem_connectedComponent).symm)
      (P.not_const (hx x mem_connectedComponent))
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_
    obtain ⟨k, rfl⟩ := (P.toFun_eq_infty_iff x).1 hx.1
    rw [P.mapRamification_mark, if_neg fun ⟨p, hp⟩ => P.curve.mark_ne_branch k p hp.symm, add_zero,
      Nat.sub_self]

end PolarMap

namespace FixedMaps.StableMap

variable {g d : ℕ} (F : StableMap g 0 d)

/-- Points without branch point are regular values. -/
theorem isRegularValue_of_notMem_branchPoints {q : OnePoint ℂ}
    (hq : q ∉ F.toModuli.branchPoints) : F.IsRegularValue q := by
  have h := fun x (hx : F.toFun x = q) => F.exists_injOn_of_notMem_branchPoints (x := x)
    (by rw [hx]; exact hq)
  refine ⟨?_, disjoint_left.2 fun x hx => ?_⟩
  · have h1 := RiemannSurfaceFibre.finite_ncard_preimage_ne F.mdifferentiable fun x hx => (h x hx).2
    obtain ⟨p, hp⟩ := (h1.union F.finite_ncard_ne).infinite_compl.nonempty
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_not] at hp
    rw [← hp.1, hp.2]
  · rintro (hb | ⟨k, -⟩)
    exacts [(h x hx).1 hb, k.elim0]

/-- **Every stable map without branch point at `∞`** is a polar map, with the points over `∞` in any
order as poles. -/
theorem exists_polarMap (h : ∞ ∉ F.toModuli.branchPoints) {x : Fin d → F.curve.carrier}
    (hx : Injective x) (hr : F.toFun ⁻¹' {∞} = range x) :
    ∃ (P : PolarMap fun _ : Fin d => 1) (hP : P.IsStable g)
      (e : RiemannSurface.Biholomorph P.curve.carrier F.curve.carrier),
      IsIso (P.toStableMap hP) F e ∧ ∀ k, e.toEquiv (P.curve.mark k) = x k := by
  have hx' : ∀ k, F.toFun (x k) = ∞ := fun k => hr.ge (mem_range_self k)
  have hb : ∀ k, x k ∉ F.curve.branchSet ∧ ∃ U ∈ 𝓝 (x k), InjOn F.toFun U := fun k =>
    F.exists_injOn_of_notMem_branchPoints (by rw [hx']; exact h)
  let P : PolarMap fun _ : Fin d => 1 :=
    { curve := { F.curve with
        mark := x
        injective_mark := hx
        mark_ne_branch := fun k p hp => (hb k).1 ⟨p, hp.symm⟩ }
      toFun := F.toFun
      mdifferentiable := F.mdifferentiable
      toFun_node := F.toFun_node
      toFun_eq_infty_iff := fun y => Set.ext_iff.1 hr y
      order_mark := fun k => by
        obtain ⟨U, hU, hUi⟩ := (hb k).2
        have h1 := order_comp_isLocalDiffeomorphAt (isLocalDiffeomorphAt_of_injOn isOpen_interior
          F.mdifferentiable.mdifferentiableOn (hUi.mono interior_subset)
            (mem_interior_iff_mem_nhds.2 hU)) chartInfty
        have h2 := order_sub_eq_one_of_isLocalDiffeomorphAt
          (isLocalDiffeomorphAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
            chartInfty_mem_atlas) infty_mem_chartInfty_source)
        have h0 : chartInfty ∞ = 0 := by rw [chartInfty_apply, sphereInv_infty, chartZero_coe]
        simp only [h0, sub_zero] at h2
        rw [hx', h2] at h1
        exact h1 }
  have hs : F.curve.specialSet ⊆ P.curve.specialSet :=
    fun z hz => hz.imp_right fun ⟨k, _⟩ => k.elim0
  have hP : P.IsStable g := ⟨F.connected, F.genus_eq, fun y hy => (F.stable y hy).trans_le <|
    Nat.add_le_add_left (ncard_le_ncard (inter_subset_inter_left _ hs)
      (P.curve.finite_specialSet.inter_of_left _)) _⟩
  refine ⟨P, hP, biholRefl F.curve.carrier, ⟨?_, fun k => k.elim0, fun _ => rfl⟩, fun _ => rfl⟩
  exact (image_congr' fun z => congrFun Sym2.map_id z).trans (image_id _)

end FixedMaps.StableMap

end GromovWitten
