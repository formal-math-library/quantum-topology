/-
Stable maps to the sphere with different branch points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchCount
import Canon.Lemmas.GromovWitten.VirtualClass.FibreBranch

/-!
# Stable maps with different branch points

A stable map of positive degree without marked points whose branch points are different is a simple
cover: its domain is smooth and connected, it has one simple critical point over each branch point
and no others.

## Main results

* `GromovWitten.FixedMaps.StableMap.branchPoints_eq_iff`: the simple covers.
* `GromovWitten.FixedMaps.StableMap.ncard_preimage_infty`: the poles, when `∞` is no branch point.
-/

open Function Set Filter OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- Some of the summands. -/
private theorem sum_le_finsum_mem {α : Type*} {S : Set α} {w : α → ℕ}
    (hS : (S ∩ support w).Finite) {T : Finset α} (hT : ↑T ⊆ S) :
    ∑ x ∈ T, w x ≤ ∑ᶠ x ∈ S, w x := by
  classical
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := hS.toFinset ∪ T) w ?_]
  · exact Finset.sum_le_sum_of_subset Finset.subset_union_right
  · ext x
    simp only [mem_inter_iff, Finset.coe_union, Finite.coe_toFinset, mem_union, Finset.mem_coe]
    exact ⟨fun h => ⟨.inl h, h.2⟩, fun h => ⟨h.1.elim (·.1) (hT ·), h.2⟩⟩

/-- A pole at which a map to the sphere is not ramified is simple. -/
theorem order_coordinate_of_mapRamification {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {f : Y → OnePoint ℂ} {y : Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hy : f y = ∞) (ht : RiemannSurface.order (fun z => coordinate (f z)) y ≠ ⊤)
    (h : mapRamification f y = 0) : RiemannSurface.order (fun z => coordinate (f z)) y = -1 := by
  set A : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp) with hA
  have h1 : ∀ p : OnePoint ℂ, coordinate (A • p) = (coordinate p)⁻¹ := fun p => by
    induction p using OnePoint.rec with
    | infty => simp [smul_infty_eq_ite, hA]
    | coe z =>
      rw [OnePoint.gl_smul_coe_eq_ite]
      by_cases hz : z = 0 <;> simp [hA, hz]
  have h2 : A • f y ≠ ∞ := by
    rw [hy, ne_eq, smul_infty_eq_self_iff]
    simp [hA]
  rw [← mapRamification_comp_left ⟨MulAction.toPerm A, mdifferentiable_smul A,
    mdifferentiable_smul A⁻¹⟩ (Eventually.of_forall hf)] at h
  have h3 := (mapRamification_eq (f := fun z => A • f z)
    ((mdifferentiable_smul A).comp hf y).continuousAt h2).symm.trans h
  simp only [h1, ramification, hy, coordinate_infty, inv_zero, sub_zero] at h3
  have h4 : RiemannSurface.order (fun z => (coordinate (f z))⁻¹) y =
      -RiemannSurface.order (fun z => coordinate (f z)) y := meromorphicOrderAt_inv
  rw [h4] at h3
  have h5 := (order_coordinate hf y).2 hy ht
  generalize RiemannSurface.order (fun z => coordinate (f z)) y = k at h3 h5 ht
  cases k with
  | top => exact absurd rfl ht
  | coe k =>
    have h6 : k < 0 := WithTop.coe_lt_coe.1 h5
    have h7 : (-k - 1).toNat = 0 := h3
    obtain rfl : k = -1 := by omega
    rfl

variable {g d r : ℕ} {f : StableMap g 0 d}

namespace StableMap

open scoped Classical in
/-- The critical points and the branches of nodes are finitely many. -/
private theorem finite_weight (f : StableMap g 0 d) : (support fun x =>
    mapRamification f.toFun x + if x ∈ f.curve.branchSet then 1 else 0).Finite := by
  refine ((finite_mapRamification f.mdifferentiable).union (finite_range f.curve.branch)).subset
    fun x hx => ?_
  by_contra h
  simp only [mem_union, mem_ofPred, not_or, not_not] at h
  refine hx ?_
  simp only [h.1, if_neg (show x ∉ f.curve.branchSet from h.2), add_zero]

/-- A stable map of positive degree has more than one value. -/
theorem exists_toFun_ne (f : StableMap g 0 d) (hd : 0 < d) (q : OnePoint ℂ) :
    ∃ x, f.toFun x ≠ q := by
  obtain ⟨p, hp⟩ := (f.finite_ncard_ne.union (finite_singleton q)).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_union, mem_ofPred, not_or, not_not, mem_singleton_iff] at hp
  obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (hp.1.trans_ne hd.ne')
  exact ⟨x, fun h => hp.2 (Eq.trans (mem_singleton_iff.1 hx).symm h)⟩

/-- A stable map with different branch points is constant on no component. -/
theorem not_const_of_nodup (hd : 0 < d) (h : (branchPoints f.curve f.toFun).Nodup)
    (x : f.curve.carrier) : ¬ ∀ y ∈ connectedComponent x, f.toFun y = f.toFun x := fun hx => by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ f.curve.carrier
  have := f.connected
  set q := f.toFun x
  let F : f.curve.carrier → Bool := fun z => decide (∀ y ∈ connectedComponent z, f.toFun y = q)
  have hF : Continuous F := ((IsLocallyConstant.iff_exists_open _).2 fun z =>
    ⟨connectedComponent z, isOpen_connectedComponent, mem_connectedComponent, fun y hy => by
      simp only [F, connectedComponent_eq hy]⟩).continuous
  have hcount := Multiset.nodup_iff_count_le_one.1 h q
  rw [count_branchPoints f.mdifferentiable] at hcount
  have key : ∀ k b, F (f.curve.branch (k, b)) = true → F (f.curve.branch (k, !b)) = true :=
    fun k b hp => by
    by_contra hp'
    simp only [F, decide_eq_true_eq] at hp hp'
    have h1 : f.toFun (f.curve.branch (k, b)) = q := hp _ mem_connectedComponent
    have h2 : f.toFun (f.curve.branch (k, !b)) = q := by
      rw [← h1]
      cases b
      exacts [(f.toFun_node k).symm, f.toFun_node k]
    have h3 := sum_le_finsum_mem (w := fun K : Set f.curve.carrier =>
      2 * Surface.genus K + (f.curve.branchSet ∩ K).ncard - 2)
      (S := connectedComponent '' {x | ∀ y ∈ connectedComponent x, f.toFun y = q})
      (T := {connectedComponent (f.curve.branch (k, b))}) (((finite_range fun K =>
        connectedComponent (componentPoint (X := f.curve.carrier) K)).subset ?_).inter_of_left _)
        (by simpa using ⟨_, hp, rfl⟩)
    · have h4 := sum_le_finsum_mem (w := fun x =>
        mapRamification f.toFun x + if x ∈ f.curve.branchSet then 1 else 0)
        (S := {x | f.toFun x = q ∧ ¬ ∀ y ∈ connectedComponent x, f.toFun y = f.toFun x})
        (T := {f.curve.branch (k, !b)}) (f.finite_weight.inter_of_right _)
        (by simpa [h2] using hp')
      have h5 := f.stable (f.curve.branch (k, b)) fun y hy => (hp y hy).trans h1.symm
      have h6 : f.curve.specialSet = f.curve.branchSet := by
        rw [NodalCurve.specialSet, range_eq_empty, union_empty]
      have h7 : f.curve.branch (k, !b) ∈ f.curve.branchSet := mem_range_self _
      rw [Finset.sum_singleton] at h3 h4
      rw [if_pos h7] at h4
      rw [h6] at h5
      omega
    · rintro _ ⟨y, -, rfl⟩
      exact ⟨ConnectedComponents.mk y, connectedComponent_eq (ConnectedComponents.coe_eq_coe'.1
        (surjInv_eq ConnectedComponents.surjective_coe _).symm)⟩
  have hall : ∀ z, F z = F x := fun z => f.curve.constant_of_eq_on_nodes hF (fun k => by
    have h1 := key k false
    have h2 := key k true
    rw [Bool.eq_iff_iff]
    exact ⟨h1, h2⟩) z x
  obtain ⟨z, hz⟩ := f.exists_toFun_ne hd q
  have h1 := hall z
  simp only [F, decide_eq_decide] at h1
  exact hz (h1.2 hx z mem_connectedComponent)

/-- The domain of a stable map with different branch points is smooth. -/
theorem nodes_eq_zero_of_nodup (hd : 0 < d) (h : (branchPoints f.curve f.toFun).Nodup) :
    f.curve.nodes = 0 := by
  classical
  by_contra hn
  let k : Fin f.curve.nodes := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hcount := Multiset.nodup_iff_count_le_one.1 h (f.toFun (f.curve.node k).1)
  rw [count_branchPoints f.mdifferentiable] at hcount
  have h4 := sum_le_finsum_mem (w := fun x =>
    mapRamification f.toFun x + if x ∈ f.curve.branchSet then 1 else 0)
    (S := {x | f.toFun x = f.toFun (f.curve.node k).1 ∧
      ¬ ∀ y ∈ connectedComponent x, f.toFun y = f.toFun x})
    (T := {(f.curve.node k).1, (f.curve.node k).2}) (f.finite_weight.inter_of_right _)
    fun x hx => by
      refine ⟨?_, not_const_of_nodup hd h x⟩
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
      · rfl
      · rw [Finset.mem_singleton.1 hx, f.toFun_node]
  have h1 : (f.curve.node k).1 ∈ f.curve.branchSet := ⟨(k, false), rfl⟩
  have h2 : (f.curve.node k).2 ∈ f.curve.branchSet := ⟨(k, true), rfl⟩
  rw [Finset.sum_pair (f.curve.node_fst_ne_snd k), if_pos h1, if_pos h2] at h4
  omega

/-- The surface of a stable map without nodes is connected. -/
theorem connectedSpace_carrier {n : ℕ} (f : StableMap g n d) (h : f.curve.nodes = 0) :
    ConnectedSpace f.curve.carrier := by
  have := f.connected
  have : IsEmpty (Fin f.curve.nodes) := by rw [h]; infer_instance
  exact { toPreconnectedSpace := preconnectedSpace_of_forall_constant fun F hF x y =>
            f.curve.constant_of_eq_on_nodes hF isEmptyElim x y
          toNonempty := f.connected.toNonempty.elim fun x => ⟨x.out⟩ }

open scoped Classical in
/-- How often a point is a branch point of a map with different branch points. -/
theorem count_branchPoints_of_nodup (hd : 0 < d) (h : (branchPoints f.curve f.toFun).Nodup)
    (q : OnePoint ℂ) : (branchPoints f.curve f.toFun).count q =
      ∑ᶠ x ∈ {x | f.toFun x = q}, mapRamification f.toFun x := by
  have hn := nodes_eq_zero_of_nodup hd h
  have : IsEmpty (Fin f.curve.nodes) := by rw [hn]; infer_instance
  have hc := not_const_of_nodup hd h
  have h1 : {x | ∀ y ∈ connectedComponent x, f.toFun y = q} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => hc x fun y hy =>
      (hx y hy).trans (hx x mem_connectedComponent).symm
  have h2 : f.curve.branchSet = ∅ := range_eq_empty _
  rw [count_branchPoints f.mdifferentiable, h1, image_empty, finsum_mem_empty, zero_add]
  simp only [h2, mem_empty_iff_false, if_false, add_zero, hc, not_false_eq_true, and_true]

/-- **The simple critical points** of a stable map with different branch points: one over each of
them and no others. -/
private theorem exists_crit (hd : 0 < d) {b : Fin r → OnePoint ℂ} (hb : Injective b)
    (h : branchPoints f.curve f.toFun = Finset.univ.val.map b) :
    ∃ c : Fin r → f.curve.carrier, (∀ j, f.toFun (c j) = b j) ∧
      (∀ j, mapRamification f.toFun (c j) = 1) ∧
        ∀ x ∉ range c, mapRamification f.toFun x = 0 := by
  classical
  have hn : (branchPoints f.curve f.toFun).Nodup := by
    rw [h]
    exact Finset.univ.nodup.map hb
  have hcount := count_branchPoints_of_nodup hd hn
  have hfin := finite_mapRamification f.mdifferentiable
  have hle : ∀ x y, f.toFun x = f.toFun y → x ≠ y →
      mapRamification f.toFun x + mapRamification f.toFun y ≤ 1 := fun x y hxy hne => by
    have h1 := sum_le_finsum_mem (w := mapRamification f.toFun) (S := {z | f.toFun z = f.toFun y})
      (T := {x, y}) (hfin.inter_of_right _) (by
        intro z hz
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz
        exacts [hxy, congrArg f.toFun (Finset.mem_singleton.1 hz)])
    rw [Finset.sum_pair hne, ← hcount] at h1
    exact h1.trans (Multiset.nodup_iff_count_le_one.1 hn _)
  have hex : ∀ j, ∃ x, f.toFun x = b j ∧ mapRamification f.toFun x = 1 := fun j => by
    have h1 := hcount (b j)
    rw [Multiset.count_eq_one_of_mem hn
      (h.symm ▸ Multiset.mem_map_of_mem b (Finset.mem_univ_val j))] at h1
    obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_finsum_mem_ne_zero (h1.symm.trans_ne one_ne_zero)
    refine ⟨x, hx, le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 hx0)⟩
    have h2 := sum_le_finsum_mem (w := mapRamification f.toFun) (S := {z | f.toFun z = b j})
      (T := {x}) (hfin.inter_of_right _) (by simpa using hx)
    rwa [Finset.sum_singleton, ← h1] at h2
  choose c hc hc1 using hex
  refine ⟨c, hc, hc1, fun x hx => by_contra fun h0 => ?_⟩
  have h1 : f.toFun x ∈ branchPoints f.curve f.toFun := by
    rw [← Multiset.count_pos, hcount]
    have h2 := sum_le_finsum_mem (w := mapRamification f.toFun) (S := {z | f.toFun z = f.toFun x})
      (T := {x}) (hfin.inter_of_right _) (by simp)
    rw [Finset.sum_singleton] at h2
    omega
  rw [h] at h1
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 h1
  have h2 := hle x (c j) (by rw [hc, hj]) fun h => hx ⟨j, h.symm⟩
  rw [hc1] at h2
  omega

/-- The branch points of a map of a smooth curve with these simple critical points and no others. -/
private theorem branchPoints_eq_of_crit (hd : 0 < d) (hn : f.curve.nodes = 0)
    {c : Fin r → f.curve.carrier} (hc : Injective c) (h1 : ∀ j, mapRamification f.toFun (c j) = 1)
    (h0 : ∀ x ∉ range c, mapRamification f.toFun x = 0) :
    branchPoints f.curve f.toFun = Finset.univ.val.map fun j => f.toFun (c j) := by
  classical
  have := f.connectedSpace_carrier hn
  have : IsEmpty (Fin f.curve.nodes) := by rw [hn]; infer_instance
  have hb : f.curve.branchSet = ∅ := range_eq_empty _
  obtain ⟨x₀⟩ : Nonempty f.curve.carrier := inferInstance
  have hconst : ¬ ∀ y ∈ connectedComponent (componentPoint (ConnectedComponents.mk x₀)),
      f.toFun y = f.toFun (componentPoint (ConnectedComponents.mk x₀)) := fun h => by
    obtain ⟨y, hy⟩ := f.exists_toFun_ne hd (f.toFun (componentPoint (ConnectedComponents.mk x₀)))
    rw [PreconnectedSpace.connectedComponent_eq_univ] at h
    exact hy (h y trivial)
  rw [branchPoints, finsum_eq_single _ (ConnectedComponents.mk x₀) fun K hK =>
    absurd (Subsingleton.elim _ _) hK, componentBranchPoints, if_neg hconst,
    PreconnectedSpace.connectedComponent_eq_univ, finsum_mem_univ,
    finsum_eq_sum_of_support_subset (s := Finset.univ.image c) _ fun x hx => ?_,
    Finset.sum_image hc.injOn]
  · simp only [hb, mem_empty_iff_false, if_false, add_zero, h1, Multiset.replicate_one]
    have h2 := Multiset.sum_map_singleton (Finset.univ.val.map fun j => f.toFun (c j))
    rwa [Multiset.map_map] at h2
  · by_contra h
    refine hx ?_
    have h2 := h0 x fun ⟨j, hj⟩ =>
      h (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩))
    simp only [h2, hb, mem_empty_iff_false, if_false, add_zero, Multiset.replicate_zero]

/-- **The stable maps with given different branch points** are the maps of smooth curves with one
simple critical point over each of them and no others. -/
theorem branchPoints_eq_iff (hd : 0 < d) {b : Fin r → OnePoint ℂ} (hb : Injective b) :
    branchPoints f.curve f.toFun = Finset.univ.val.map b ↔ f.curve.nodes = 0 ∧
      ∃ c : Fin r → f.curve.carrier, (∀ j, f.toFun (c j) = b j) ∧
        (∀ j, mapRamification f.toFun (c j) = 1) ∧
          ∀ x ∉ range c, mapRamification f.toFun x = 0 := by
  refine ⟨fun h => ⟨nodes_eq_zero_of_nodup hd (h ▸ Finset.univ.nodup.map hb), exists_crit hd hb h⟩,
    fun ⟨hn, c, hc, h1, h0⟩ => ?_⟩
  rw [branchPoints_eq_of_crit hd hn (fun i j hij => hb (by rw [← hc, ← hc, hij])) h1 h0]
  exact congrArg (Multiset.map · _) (funext hc)

/-- A stable map with different branch points in the plane has `d` simple poles. -/
theorem ncard_preimage_infty (hd : 0 < d) {b : Fin r → ℂ} (hb : Injective b)
    (h : branchPoints f.curve f.toFun = Finset.univ.val.map fun j => (b j : OnePoint ℂ)) :
    (f.toFun ⁻¹' {∞}).ncard = d ∧
      ∀ x, f.toFun x = ∞ → RiemannSurface.order (fun y => coordinate (f.toFun y)) x = -1 := by
  obtain ⟨hn, c, hc, -, hc0⟩ := (branchPoints_eq_iff hd (coe_injective.comp hb)).1 h
  have := f.connectedSpace_carrier hn
  have hne : ∃ x y, f.toFun x ≠ f.toFun y := by
    obtain ⟨y⟩ : Nonempty f.curve.carrier := inferInstance
    obtain ⟨x, hx⟩ := f.exists_toFun_ne hd (f.toFun y)
    exact ⟨x, y, hx⟩
  have ht := order_coordinate_ne_top f.mdifferentiable hne
  have hfin : (f.toFun ⁻¹' {∞}).Finite := (finite_setOf_order_ne_zero
    (fun x _ => (order_coordinate f.mdifferentiable x).1) ht).subset fun x hx =>
      ((order_coordinate f.mdifferentiable x).2 hx (ht x)).ne
  have h1 : ∀ x, f.toFun x = ∞ → RiemannSurface.order (fun y => coordinate (f.toFun y)) x = -1 :=
    fun x hx => order_coordinate_of_mapRamification f.mdifferentiable hx (ht x) (hc0 x (by
      rintro ⟨j, rfl⟩
      exact coe_ne_infty (b j) ((hc j).symm.trans hx)))
  refine ⟨?_, h1⟩
  have h2 := sum_order_coordinate f.mdifferentiable f.finite_ncard_ne hfin
  rw [Finset.sum_congr rfl fun x hx => congrArg WithTop.untop₀ (h1 x (hfin.mem_toFinset.1 hx)),
    Finset.sum_const, ← ncard_eq_toFinset_card _ hfin] at h2
  have h3 : (f.toFun ⁻¹' {∞}).ncard • (-1 : ℤ) = -d := h2
  rw [nsmul_eq_mul, mul_neg_one, neg_inj] at h3
  exact_mod_cast h3

end StableMap

end GromovWitten.FixedMaps
