/-
The branch divisor of a map with marked fibres.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPoints
import Canon.Lemmas.GromovWitten.VirtualClass.FibreMap
import Canon.Lemmas.GromovWitten.VirtualClass.FibreMultiplicity
import Canon.Lemmas.GromovWitten.VirtualClass.RegularValue

/-!
# The branch points of a map with marked fibres

Let a stable curve carry a map to the sphere whose fibres over three points, one of them `∞`, are
the marked points.  The coordinate of this map is a function with simple poles at marked points.
Its branch divisor consists of the branch points of the map and twice the values at the other marked
points.  So a stable map of genus `g` and degree `d` has `2 g - 2 + 2 d` branch points.

## Main definitions

* `GromovWitten.FixedMaps.unmarked`: a stable curve without its marked points.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsFibreMap.hasMarkPoles`: the poles.
* `GromovWitten.FixedMaps.StableMap.IsFibreMap.branchDivisor_eq`: the branch divisor.
* `GromovWitten.FixedMaps.StableMap.card_branchPoints`: the number of branch points.
-/

open Filter Function Set OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Topology

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

section Surface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {f : Y → OnePoint ℂ} {y : Y}

/-- The critical points of a map to the sphere off `∞` are those of its coordinate. -/
theorem mapRamification_eq (hf : ContinuousAt f y) (hy : f y ≠ ∞) :
    mapRamification f y = ramification (fun z => coordinate (f z)) y := by
  have hchart : ∀ q : OnePoint ℂ, q ≠ ∞ → chartAt ℂ (f y) q = coordinate q := fun q hq => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hy
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq
    rw [← hw]
    exact chartZero_coe z
  have hc := (chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
  rw [ContinuousAt, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at hc
  rw [mapRamification, ramification, ramification]
  congr 3
  refine meromorphicOrderAt_congr (nhdsWithin_le_nhds ?_)
  filter_upwards [hc (hf.preimage_mem_nhds (isOpen_ne.mem_nhds hy))] with w hw
  simp only [comp_apply]
  rw [hchart _ hw, hchart _ hy]

/-- At a simple pole a map to the sphere is not ramified. -/
theorem mapRamification_eq_zero (hf : ContinuousAt f y) (hy : f y = ∞)
    (h : RiemannSurface.order (fun z => coordinate (f z)) y = -1) : mapRamification f y = 0 := by
  have hchart : ∀ q : OnePoint ℂ, q ≠ (0 : ℂ) → chartAt ℂ (f y) q = (coordinate q)⁻¹ := by
    intro q hq
    rw [hy]
    change chartZero (sphereInv q) = _
    induction q using OnePoint.rec with
    | infty => simp
    | coe z => rw [sphereInv_coe_of_ne fun hz => hq (congrArg _ hz), chartZero_coe, coordinate_coe]
  have h0 : f y ≠ (0 : ℂ) := hy.trans_ne (infty_ne_coe 0)
  have hc := (chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
  rw [ContinuousAt, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at hc
  have h1 :
      RiemannSurface.order (fun z => chartAt ℂ (f y) (f z) - chartAt ℂ (f y) (f y)) y = 1 := by
    rw [RiemannSurface.order, meromorphicOrderAt_congr (f₂ := ((fun z => coordinate (f z)) ∘
      (chartAt ℂ y).symm)⁻¹) (nhdsWithin_le_nhds ?_), meromorphicOrderAt_inv]
    · exact congrArg Neg.neg h
    · filter_upwards [hc (hf.preimage_mem_nhds (isOpen_ne.mem_nhds h0))] with w hw
      rw [comp_apply, hchart _ hw, hchart _ h0, hy, coordinate_infty, inv_zero, sub_zero]
      rfl
  rw [mapRamification, ramification, h1]
  rfl

end Surface

variable {g n d : ℕ}

/-- The nodal curve of a stable curve **without its marked points**. -/
abbrev unmarked (C : StableNodalCurve g n) : NodalCurve 0 :=
  { toNodalCurve C with
    mark := Fin.elim0
    injective_mark := fun i => i.elim0
    mark_ne_branch := fun i => i.elim0 }

/-- The branches do not change when the marked points are forgotten. -/
theorem branchSet_unmarked (C : StableNodalCurve g n) : (unmarked C).branchSet = C.branchSet :=
  toNodalCurve_branchSet C

namespace StableMap.IsFibreMap

variable {C : StableNodalCurve g (n + 3 * d)} {q : Fin 3 → OnePoint ℂ} {φ : C.carrier → OnePoint ℂ}
  (h : IsFibreMap C q φ)
include h

/-- The fibres are finite. -/
theorem finite_preimage (i : Fin 3) : (φ ⁻¹' {q i}).Finite := by
  rw [h.preimage_eq]
  exact finite_range _

/-- The fibres have `d` points. -/
theorem ncard_preimage (i : Fin 3) : (φ ⁻¹' {q i}).ncard = d := by
  rw [h.preimage_eq, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_fin]
  exact C.injective_mark.comp ((Fin.natAdd_injective _ _).comp
    (finProdFinEquiv.injective.comp (Prod.mk_right_injective i)))

/-- The points over `∞` are simple poles. -/
theorem order_eq_neg_one {i : Fin 3} (hq : q i = ∞) {x : C.carrier} (hx : φ x = ∞) :
    RiemannSurface.order (fun y => coordinate (φ y)) x = -1 := by
  have := C.compactSpace
  have h1 := h.ncard_preimage i
  rw [hq] at h1
  refine order_coordinate_eq_neg_one h.mdifferentiable (fun h0 => ?_) h.finite_ncard_ne h1 hx
  have h2 := h.finite_preimage i
  rw [hq] at h2
  exact ncard_ne_zero_of_mem (show x ∈ φ ⁻¹' {∞} from hx) h2 (h1.trans h0)

/-- A Möbius transformation moves the points under the fibres. -/
theorem gl_smul (A : GL (Fin 2) ℂ) : IsFibreMap C (A • q) fun x => A • φ x where
  mdifferentiable := (mdifferentiable_smul A).comp h.mdifferentiable
  node_eq k := congrArg (A • ·) (h.node_eq k)
  finite_ncard_ne := (h.finite_ncard_ne.image (A • ·)).subset fun p hp =>
    ⟨A⁻¹ • p, fun h' => hp ((congrArg ncard (ext fun x =>
      (eq_inv_smul_iff.symm : A • φ x = p ↔ φ x = A⁻¹ • p))).trans h'), smul_inv_smul A p⟩
  preimage_eq i := (ext fun _ => smul_left_cancel_iff A).trans (h.preimage_eq i)

/-- The points over `0` are simple zeros. -/
theorem order_eq_one {i : Fin 3} (hq : q i = (0 : ℂ)) {x : C.carrier} (hx : φ x = (0 : ℂ)) :
    RiemannSurface.order (fun y => coordinate (φ y)) x = 1 := by
  set A : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp) with hA
  have h1 : ∀ p : OnePoint ℂ, coordinate (A • p) = (coordinate p)⁻¹ := fun p => by
    induction p using OnePoint.rec with
    | infty => simp [smul_infty_eq_ite, hA]
    | coe z =>
      rw [OnePoint.gl_smul_coe_eq_ite]
      by_cases hz : z = 0 <;> simp [hA, hz]
  have h0 : A • ((0 : ℂ) : OnePoint ℂ) = ∞ := by
    rw [OnePoint.gl_smul_coe_eq_ite]
    simp [hA]
  have h2 := (h.gl_smul A).order_eq_neg_one (i := i) ((congrArg (A • ·) hq).trans h0)
    (x := x) (by rw [hx, h0])
  simp only [h1] at h2
  have h3 : RiemannSurface.order (fun y => (coordinate (φ y))⁻¹) x =
      -RiemannSurface.order (fun y => coordinate (φ y)) x := meromorphicOrderAt_inv
  rw [h3] at h2
  generalize RiemannSurface.order (fun y => coordinate (φ y)) x = k at h2
  cases k with
  | top => exact absurd h2 (by decide)
  | coe k =>
    have h4 : -k = -1 := WithTop.coe_injective h2
    rw [neg_inj.1 h4]
    rfl

/-- The map is not ramified in the fibres. -/
theorem order_sub_eq_one {i : Fin 3} {x : C.carrier} (hq : φ x = q i) (hx : φ x ≠ ∞) :
    RiemannSurface.order (fun y => coordinate (φ y) - coordinate (φ x)) x = 1 := by
  set a := coordinate (φ x)
  set A : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, -a; 0, 1] (by simp) with hA
  have h1 : ∀ z : ℂ, A • (z : OnePoint ℂ) = ((z - a : ℂ) : OnePoint ℂ) := fun z => by
    rw [OnePoint.gl_smul_coe_eq_ite]
    simp [hA, sub_eq_add_neg]
  have h2 : A • φ x = (0 : ℂ) := by rw [← coe_coordinate hx, h1, sub_self]
  rw [← (h.gl_smul A).order_eq_one (i := i) ((congrArg (A • ·) hq).symm.trans h2) h2]
  have hc := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hc
  refine meromorphicOrderAt_congr (nhdsWithin_le_nhds ?_)
  filter_upwards [hc ((h.mdifferentiable x).continuousAt.preimage_mem_nhds
    (isOpen_ne.mem_nhds hx))] with w hw
  rw [comp_apply, comp_apply, ← coe_coordinate hw, h1]
  rfl

/-- The coordinate has simple poles at the marked points over `∞`. -/
theorem hasMarkPoles {i : Fin 3} (hq : q i = ∞) {u : Fin (n + 3 * d) → ℂ}
    (hu : ∀ j, u j = 0 ↔ φ (C.mark j) ≠ ∞) :
    HasMarkPoles C (fun _ => 1) u fun x => coordinate (φ x) where
  pos _ := one_pos
  mdifferentiableAt x hx := mdifferentiableAt_coordinate (h.mdifferentiable x) fun hφ => by
    obtain ⟨j, rfl⟩ := (h.preimage_eq i).le (hφ.trans hq.symm)
    exact hx _ (fun h0 => (hu _).1 h0 hφ) rfl
  order_mark j hj := h.order_eq_neg_one hq (not_not.1 fun h' => hj ((hu j).2 h'))
  node_eq k := congrArg coordinate (h.node_eq k)

end StableMap.IsFibreMap

namespace StableMap.IsFibreMap

variable {C : StableNodalCurve g (0 + 3 * d)} {q : Fin 3 → OnePoint ℂ} {φ : C.carrier → OnePoint ℂ}
  (h : IsFibreMap C q φ)
include h

/-- Every marked point lies over one of the points `q i`. -/
theorem exists_apply_mark (j : Fin (0 + 3 * d)) : ∃ i, φ (C.mark j) = q i := by
  induction j using Fin.addCases with
  | left j => exact j.elim0
  | right j =>
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
    exact ⟨i, (h.preimage_eq i).ge ⟨k, rfl⟩⟩

/-- The map is not constant on a component with a marked point. -/
theorem not_const_of_mark {j : Fin (0 + 3 * d)} {x : C.carrier}
    (hj : C.mark j ∈ connectedComponent x) : ¬ ∀ y ∈ connectedComponent x, φ y = φ x := fun hx => by
  have := C.compactSpace
  obtain ⟨i, hi⟩ := h.exists_apply_mark j
  refine not_const_of_finite (h.finite_preimage i) hi fun y hy => ?_
  rw [← connectedComponent_eq hj] at hy
  rw [hx y hy, hx _ hj]

open scoped Classical in
/-- The part of a component: the branch points of the map, and the values at the marked points. -/
theorem componentBranch_eq {i : Fin 3} (hq : q i = ∞) {u : Fin (0 + 3 * d) → ℂ}
    (hu : ∀ j, u j = 0 ↔ φ (C.mark j) ≠ ∞) (x : C.carrier) :
    componentBranch C u (fun x => coordinate (φ x)) x =
      (componentBranchPoints (unmarked C) φ x).map coordinate +
        ∑ j with u j = 0 ∧ C.mark j ∈ connectedComponent x, {coordinate (φ (C.mark j))} := by
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  by_cases hx : ∀ y ∈ connectedComponent x, φ y = φ x
  · have htop : RiemannSurface.order (fun y => coordinate (φ y) - coordinate (φ x)) x = ⊤ := by
      have hc := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
      rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hc
      refine meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds ?_)
      filter_upwards [hc (isOpen_connectedComponent.mem_nhds mem_connectedComponent)] with w hw
      rw [comp_apply, hx _ hw, sub_self]
    rw [componentBranch, if_pos htop, componentBranchPoints, if_pos hx, Multiset.map_replicate,
      Finset.sum_eq_zero fun j hj => absurd hx (h.not_const_of_mark (Finset.mem_filter.1 hj).2.2),
      add_zero, branchSet_unmarked, union_inter_distrib_right, eq_empty_of_forall_notMem
        (s := range C.mark ∩ connectedComponent x), empty_union]
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    exact h.not_const_of_mark hj hx
  · have hP := h.hasMarkPoles hq hu
    have hnt : RiemannSurface.order (fun y => coordinate (φ y) - coordinate (φ x)) x ≠ ⊤ :=
      fun ht => hx (eq_of_order_sub_eq_top h.mdifferentiable ht)
    have hfin := hP.finite_branchWeight hnt
    set M := C.mark '' {j | u j = 0} with hM
    have hw : ∀ y, branchWeight C u (fun y => coordinate (φ y)) y =
        (mapRamification φ y + if y ∈ (unmarked C).branchSet then 1 else 0) +
          if y ∈ M then 1 else 0 := fun y => by
      have hr : ramification (fun y => coordinate (φ y)) y = mapRamification φ y := by
        have hc := (h.mdifferentiable y).continuousAt
        by_cases hy : φ y = ∞
        · have h1 := h.order_eq_neg_one hq hy
          rw [mapRamification_eq_zero hc hy h1, ramification_eq_zero (by rw [h1]; decide)]
        · rw [mapRamification_eq hc hy]
      have hd : y ∈ M → y ∉ C.branchSet := by
        rintro ⟨j, -, rfl⟩
        exact mark_notMem_branchSet C j
      rw [branchWeight, hr, add_assoc, branchSet_unmarked]
      congr 1
      by_cases h1 : y ∈ M
      · simp [finiteSpecial, ← hM, h1, hd h1]
      · simp [finiteSpecial, ← hM, h1]
    have h1 : ∑ j with u j = 0 ∧ C.mark j ∈ connectedComponent x, {coordinate (φ (C.mark j))} =
        ∑ᶠ y ∈ connectedComponent x,
          Multiset.replicate (if y ∈ M then 1 else 0) (coordinate (φ y)) := by
      rw [finsum_mem_eq_sum_of_inter_support_eq (t := (Finset.univ.filter fun j =>
        u j = 0 ∧ C.mark j ∈ connectedComponent x).image C.mark) _ ?_,
        Finset.sum_image C.injective_mark.injOn]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_pos ⟨j, (Finset.mem_filter.1 hj).2.1, rfl⟩, Multiset.replicate_one]
      · ext y
        simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_left fun hy => ?_
        have hyM : y ∈ M := by_contra fun hyM => hy (by rw [if_neg hyM, Multiset.replicate_zero])
        obtain ⟨j, hj, rfl⟩ := hyM
        exact ⟨fun hK => ⟨j, ⟨hj, hK⟩, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk.2⟩
    rw [componentBranch, if_neg hnt, componentBranchPoints, if_neg hx, h1]
    simp only [map_finsum_multiset, Multiset.map_replicate]
    rw [← finsum_mem_add_distrib' ?_ ?_]
    · exact finsum_mem_congr rfl fun y _ => by rw [hw, Multiset.replicate_add]
    · refine hfin.subset fun y hy => ⟨hy.1, fun h0 => hy.2 ?_⟩
      rw [hw, Nat.add_eq_zero_iff] at h0
      simp only [h0.1, Multiset.replicate_zero]
    · refine hfin.subset fun y hy => ⟨hy.1, fun h0 => hy.2 ?_⟩
      rw [hw, Nat.add_eq_zero_iff] at h0
      simp only [h0.2, Multiset.replicate_zero]

open scoped Classical in
/-- **The branch divisor** of the coordinate: the branch points of the map, and twice the values at
the marked points that are no poles. -/
theorem branchDivisor_eq {i : Fin 3} (hq : q i = ∞) {u : Fin (0 + 3 * d) → ℂ}
    (hu : ∀ j, u j = 0 ↔ φ (C.mark j) ≠ ∞) :
    branchDivisor C (fun _ => Polynomial.X) u (fun x => coordinate (φ x)) =
      (branchPoints (unmarked C) φ).map coordinate +
        2 • ∑ j with u j = 0, {coordinate (φ (C.mark j))} := by
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  have h1 : ∀ (K : ConnectedComponents C.carrier) (x : C.carrier),
      x ∈ connectedComponent (componentPoint K) ↔ ConnectedComponents.mk x = K := fun K x => by
    rw [← ConnectedComponents.coe_eq_coe', HasMarkPoles.mk_componentPoint]
  have h2 : ∑ K : ConnectedComponents C.carrier,
      ∑ j with u j = 0 ∧ ConnectedComponents.mk (C.mark j) = K,
        ({coordinate (φ (C.mark j))} : Multiset ℂ) =
          ∑ j with u j = 0, {coordinate (φ (C.mark j))} := by
    simp_rw [← Finset.filter_filter]
    exact Finset.sum_fiberwise _ _ _
  rw [branchDivisor, branchPoints, map_finsum_multiset, two_nsmul, ← add_assoc]
  simp only [h.componentBranch_eq hq hu, finsum_eq_sum_of_fintype, h1, Finset.sum_add_distrib,
    Polynomial.derivative_X, Polynomial.roots_one, h2]
  rfl

/-- The points over `∞` are no branch points. -/
theorem infty_notMem_branchPoints {i : Fin 3} (hq : q i = ∞) :
    ∞ ∉ branchPoints (unmarked C) φ := by
  have := C.compactSpace
  refine finsum_induction (fun S : Multiset (OnePoint ℂ) => ∞ ∉ S) (Multiset.notMem_zero _)
    (fun S T hS hT hST => (Multiset.mem_add.1 hST).elim hS hT) fun K => ?_
  have hfin := h.finite_preimage i
  rw [hq] at hfin
  unfold componentBranchPoints
  split_ifs with hx
  · exact fun hm => not_const_of_finite hfin (Multiset.eq_of_mem_replicate hm).symm hx
  · refine finsum_mem_induction (fun S : Multiset (OnePoint ℂ) => ∞ ∉ S) (Multiset.notMem_zero _)
      (fun S T hS hT hST => (Multiset.mem_add.1 hST).elim hS hT) fun y _ hm => ?_
    have hy : φ y = ∞ := (Multiset.eq_of_mem_replicate hm).symm
    obtain ⟨k, rfl⟩ := (h.preimage_eq i).le (hy.trans hq.symm)
    rw [mapRamification_eq_zero (h.mdifferentiable _).continuousAt hy (h.order_eq_neg_one hq hy),
      branchSet_unmarked, if_neg (mark_notMem_branchSet C _)] at hm
    exact Multiset.notMem_zero _ hm

/-- The points `q i` are no branch points. -/
theorem apply_notMem_branchPoints (hq : Injective q) (i : Fin 3) :
    q i ∉ branchPoints (unmarked C) φ := fun hm => by
  obtain ⟨A, hA, -⟩ := exists_gl_smul_eq (hq.comp (Equiv.swap 0 i).injective)
  rw [comp_apply, Equiv.swap_apply_left] at hA
  refine (h.gl_smul A).infty_notMem_branchPoints (i := i) hA ?_
  have h1 := branchPoints_comp_left (C := unmarked C)
    ⟨MulAction.toPerm A, mdifferentiable_smul A, mdifferentiable_smul A⁻¹⟩ h.mdifferentiable
  exact h1 ▸ hA ▸ Multiset.mem_map_of_mem _ hm

open scoped Classical in
/-- The number of branch points of a map with marked fibres. -/
theorem card_branchPoints (hq : Injective q) :
    Multiset.card (branchPoints (unmarked C) φ) + 2 = 2 * g + 2 * d := by
  obtain ⟨A, hA, -⟩ := exists_gl_smul_eq hq
  have hcard : Multiset.card (branchPoints (unmarked C) fun x => A • φ x) =
      Multiset.card (branchPoints (unmarked C) φ) := by
    have h1 := branchPoints_comp_left (C := unmarked C)
      ⟨MulAction.toPerm A, mdifferentiable_smul A, mdifferentiable_smul A⁻¹⟩ h.mdifferentiable
    exact (congrArg _ h1).trans (Multiset.card_map _ _)
  have hh := h.gl_smul A
  set u : Fin (0 + 3 * d) → ℂ := fun j => if A • φ (C.mark j) = ∞ then 1 else 0 with hu
  have hu' : ∀ j, u j = 0 ↔ A • φ (C.mark j) ≠ ∞ := fun j => by simp [hu]
  have h1 := (hh.hasMarkPoles hA hu').card_branchDivisor (Q := fun _ => Polynomial.X)
    fun j _ => Polynomial.natDegree_X
  rw [hh.branchDivisor_eq hA hu', Multiset.card_add, Multiset.card_map, hcard, Multiset.card_nsmul,
    Multiset.card_sum] at h1
  have h2 : (Finset.univ.filter fun j => u j = 0).card = 2 * d := by
    have h3 : (Finset.univ.filter fun j => ¬ u j = 0).card = d := by
      refine Eq.trans ?_ (hh.ncard_preimage 0)
      rw [← Finset.card_image_of_injective _ C.injective_mark, ← ncard_coe_finset]
      congr 1
      ext x
      simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, hu', not_not]
      refine ⟨fun ⟨j, hj, hjx⟩ => hjx ▸ hj.trans hA.symm, fun hx => ?_⟩
      obtain ⟨j, rfl⟩ := (hh.preimage_eq 0).le hx
      exact ⟨_, hx.trans hA, rfl⟩
    have h4 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun j => u j = 0
    rw [h3, Finset.card_univ, Fintype.card_fin] at h4
    omega
  simp only [Multiset.card_singleton, Finset.sum_const, h2, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  omega

end StableMap.IsFibreMap

/-- **The degree of the branch divisor** of a stable map of genus `g` and degree `d` is
`2 g - 2 + 2 d`. -/
theorem StableMap.card_branchPoints (f : StableMap g 0 d) (hd : 0 < d) :
    Multiset.card (branchPoints f.curve f.toFun) + 2 = 2 * g + 2 * d := by
  have hinf : {q | f.IsRegularValue q}.Infinite := fun h => infinite_univ
    ((h.union f.finite_not_isRegularValue).subset fun q _ => em _)
  set E := hinf.natEmbedding
  have hq : Injective fun i : Fin 3 => (E i : OnePoint ℂ) :=
    Subtype.val_injective.comp (E.injective.comp Fin.val_injective)
  obtain ⟨C, hC⟩ := f.exists_isFibreCurve hd hq fun i => (E i).2
  obtain ⟨e, he, -, h⟩ := hC.exists_isFibreMap
  rw [← h.card_branchPoints hq]
  exact congrArg (Multiset.card · + 2) (branchPoints_comp_right (C := unmarked C) he f.toFun).symm

end GromovWitten.FixedMaps
