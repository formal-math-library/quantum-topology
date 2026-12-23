/-
Functions on a stable curve whose branch values are all zero, or all different.
-/
import Canon.Lemmas.GromovWitten.BranchMap.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.DivisorDegree
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation

/-!
# Special branch divisors

If all branch values of a function on a stable curve are zero, then the function is zero, there are
no poles and the polynomials at the marks are powers.  For on a component where the function is not
constant the formula of Riemann and Hurwitz would give `2 - 2 h` zeros and poles, and all special
points are among them.  If the branch values are all different, then the curve is smooth, there is a
pole at every mark and all critical points are simple, as a node counts twice at least.

## Main results

* `GromovWitten.HasMarkPoles.eq_zero_of_branchDivisor`.
* `GromovWitten.HasMarkPoles.of_nodup`.
-/

open Set Filter Topology Polynomial
open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- A monic polynomial without constant term whose critical values are all zero is a power. -/
theorem eq_X_pow_of_eval_roots_derivative {Q : ℂ[X]} (hQ : Q.Monic) (h0 : Q.eval 0 = 0)
    (h : ∀ w ∈ Q.derivative.roots, Q.eval w = 0) : Q = X ^ Q.natDegree := by
  classical
  have hne : Q ≠ 0 := hQ.ne_zero
  have hdeg : 0 < Q.natDegree := by
    refine Nat.pos_of_ne_zero fun hd => ?_
    rw [hQ.natDegree_eq_zero.1 hd] at h0
    simp at h0
  have hcount : ∀ w, Q.derivative.roots.count w ≤ Q.roots.count w - 1 := fun w => by
    by_cases hw : w ∈ Q.derivative.roots
    · rw [count_roots, count_roots, derivative_rootMultiplicity_of_root (h w hw)]
    · rw [Multiset.count_eq_zero_of_notMem hw]
      exact Nat.zero_le _
  have hsub : Q.derivative.roots.toFinset ⊆ Q.roots.toFinset := fun w hw => by
    rw [Multiset.mem_toFinset] at hw ⊢
    exact (mem_roots hne).2 (h w hw)
  have h1 : Q.natDegree - 1 ≤ ∑ w ∈ Q.roots.toFinset, (Q.roots.count w - 1) := by
    rw [← natDegree_derivative, ← IsAlgClosed.card_roots_eq_natDegree,
      ← Multiset.toFinset_sum_count_eq]
    exact (Finset.sum_le_sum fun w _ => hcount w).trans (Finset.sum_le_sum_of_subset hsub)
  have h2 : ∑ w ∈ Q.roots.toFinset, (Q.roots.count w - 1) + Q.roots.toFinset.card =
      Q.natDegree := by
    rw [← IsAlgClosed.card_roots_eq_natDegree (p := Q), ← Multiset.toFinset_sum_count_eq Q.roots,
      Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => Nat.sub_add_cancel ?_
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1 hw)
  have h0mem : (0 : ℂ) ∈ Q.roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots hne).2 h0)
  have hone : ∀ w ∈ Q.roots, w = 0 := fun w hw =>
    Finset.card_le_one.1 (by omega) w (Multiset.mem_toFinset.2 hw) 0 h0mem
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQ
    (IsAlgClosed.card_roots_eq_natDegree)
  rw [Multiset.eq_replicate_card.2 hone] at hprod
  rw [← hprod]
  simp [IsAlgClosed.card_roots_eq_natDegree]

variable {g n : ℕ}

namespace HasMarkPoles

variable {C : StableNodalCurve g n} {μ : Fin n → ℕ} {u : Fin n → ℂ} {f : C.carrier → ℂ}
  {Q : Fin n → ℂ[X]} (hf : HasMarkPoles C μ u f)
include hf

/-- The values at points of a component where the function is not constant. -/
theorem sum_replicate_le_componentBranch {x₀ : C.carrier}
    (h : RiemannSurface.order (fun y => f y - f x₀) x₀ ≠ ⊤) {s : Finset C.carrier}
    (hs : ∀ y ∈ s, y ∈ connectedComponent x₀) :
    ∑ y ∈ s, Multiset.replicate (branchWeight C u f y) (f y) ≤ componentBranch C u f x₀ := by
  classical
  have hfin := hf.finite_branchWeight h
  rw [componentBranch, if_neg h, finsum_mem_eq_sum_of_inter_support_eq (t := hfin.toFinset)]
  · refine (Finset.sum_le_sum_of_ne_zero fun y hy h0 => ?_)
    exact hfin.mem_toFinset.2 ⟨hs y hy, fun h => h0 (by simp [h])⟩
  · ext z
    simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hfin.mem_toFinset,
      mem_ofPred_eq]
    exact ⟨fun hz => ⟨⟨hz.1, fun h0 => hz.2 (by simp [h0])⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩

/-- The value at one point of a component where the function is not constant. -/
theorem replicate_le_componentBranch {x₀ y : C.carrier}
    (h : RiemannSurface.order (fun y => f y - f x₀) x₀ ≠ ⊤) (hy : y ∈ connectedComponent x₀) :
    Multiset.replicate (branchWeight C u f y) (f y) ≤ componentBranch C u f x₀ := by
  simpa using hf.sum_replicate_le_componentBranch h (s := {y}) (by simpa using hy)

omit hf in
/-- On a component where the function is constant its value is in the branch divisor. -/
theorem mem_componentBranch_of_eq_top {x₀ : C.carrier}
    (h : RiemannSurface.order (fun y => f y - f x₀) x₀ = ⊤) :
    f x₀ ∈ componentBranch C u f x₀ := by
  have hst := three_le_genus_add_ncard C x₀
  rw [componentBranch, if_pos h, Multiset.mem_replicate]
  exact ⟨by omega, rfl⟩

/-- The value at a special point without a pole is in the branch divisor. -/
theorem mem_componentBranch {x₀ y : C.carrier} (hy : y ∈ finiteSpecial C u)
    (hyK : y ∈ connectedComponent x₀) : f y ∈ componentBranch C u f x₀ := by
  by_cases h : RiemannSurface.order (fun y => f y - f x₀) x₀ = ⊤
  · rw [(apply_eq_of_order_eq_top hf.mdifferentiableAt_of_notMem hf.order_neg h hyK).2.1]
    exact mem_componentBranch_of_eq_top h
  · refine Multiset.mem_of_le (hf.replicate_le_componentBranch h hyK) ?_
    exact Multiset.mem_replicate.2 ⟨by simp [branchWeight, hy], rfl⟩

/-- **A component on which the function is not constant has a branch value besides zero**: else
the zeros and the poles would be two less the genus twice, and all special points are among them. -/
theorem exists_ne_zero_of_ne_top {x₀ : C.carrier}
    (h : RiemannSurface.order (fun y => f y - f x₀) x₀ ≠ ⊤) :
    ∃ b ∈ componentBranch C u f x₀, b ≠ 0 := by
  classical
  have := C.compactSpace
  by_contra! hall
  set K := connectedComponent x₀
  have hhol := hf.mdifferentiableAt_of_notMem
  have hne := fun y hy => order_sub_ne_top_of_mem hhol hf.order_neg h (x := y) hy
  have hzero : ∀ y ∈ K, branchWeight C u f y ≠ 0 → f y = 0 := fun y hy hw => hall _ <|
    Multiset.mem_of_le (hf.replicate_le_componentBranch h hy) (Multiset.mem_replicate.2 ⟨hw, rfl⟩)
  -- the order of the function at a point
  have hordne : ∀ y, y ∉ poles C u → f y ≠ 0 → RiemannSurface.order f y = 0 := fun y hP hy => by
    have ha := analyticAt_chart (f := f) (mem_chart_source ℂ y) <| eventually_of_mem
      ((poles C u).finite_toSet.isClosed.isOpen_compl.mem_nhds hP) fun z hz => hhol z hz
    rw [RiemannSurface.order, ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.2]
    · simp
    · simpa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)] using hy
  have hord : ∀ y ∈ K, y ∉ poles C u → f y = 0 →
      RiemannSurface.order f y = ((ramification f y + 1 : ℤ) : WithTop ℤ) := fun y hy hP h0 => by
    have h1 := order_sub_untop₀_sub_one hhol hP (hne y hy)
    have h2 := hne y hy
    simp only [h0, sub_zero] at h1 h2
    rw [← h1, sub_add_cancel, WithTop.coe_untop₀_of_ne_top h2]
  have hordtop : ∀ y ∈ K, RiemannSurface.order f y ≠ ⊤ := fun y hy => by
    by_cases hP : y ∈ poles C u
    · exact (hf.order_neg y hP).ne_top
    · by_cases h0 : f y = 0
      · rw [hord y hy hP h0]
        exact WithTop.coe_ne_top
      · simp [hordne y hP h0]
  have hmer := meromorphicOn_of_finset hhol hf.order_neg
  have hfin := finite_order_ne_zero hmer (hordtop x₀ mem_connectedComponent)
  set T := hfin.toFinset
  have hT : ∀ y, y ∈ T ↔ y ∈ K ∧ RiemannSurface.order f y ≠ 0 := fun y => hfin.mem_toFinset
  have hTz : ∀ y ∈ K, y ∉ poles C u → f y = 0 → y ∈ T := fun y hy hP h0 => (hT y).2 ⟨hy, by
    rw [hord y hy hP h0]
    exact_mod_cast (by omega : (ramification f y + 1 : ℤ) ≠ 0)⟩
  have hTp : ∀ y ∈ K, y ∈ poles C u → y ∈ T := fun y hy hP =>
    (hT y).2 ⟨hy, (hf.order_neg y hP).ne⟩
  have hram : ∀ y ∈ K, ramification f y ≠ 0 → y ∈ T := fun y hy hr => by
    have hP : y ∉ poles C u := fun hP => hr (ramification_eq_zero (hf.order_neg y hP))
    exact hTz y hy hP (hzero y hy fun h0 => hr (add_eq_zero.1 h0).1)
  -- the two formulas
  have h1 := finsum_ramification hhol hf.order_neg h
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have h2 := finsum_mem_order_eq_zero (K := K) ⟨isClosed_connectedComponent,
    isOpen_connectedComponent⟩ hmer hordtop
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := T)] at h1 h2
  · have hterm : ∀ y ∈ T, (RiemannSurface.order f y).untop₀ = (ramification f y : ℤ) + 1 -
        if y ∈ poles C u then 1 - (RiemannSurface.order f y).untop₀ else 0 := fun y hy => by
      obtain ⟨hyK, hy0⟩ := (hT y).1 hy
      by_cases hP : y ∈ poles C u
      · rw [ramification_eq_zero (hf.order_neg y hP), if_pos hP]
        simp
      · have h0 : f y = 0 := by
          by_contra h0
          exact hy0 (hordne y hP h0)
        rw [if_neg hP, sub_zero, hord y hyK hP h0, WithTop.untop₀_coe]
    have hTP : T.filter (· ∈ poles C u) = (poles C u).filter (· ∈ K) := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun hy => ⟨hy.2, ((hT y).1 hy.1).1⟩, fun hy => ⟨hTp y hy.2 hy.1, hy.1⟩⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1,
      ← Finset.sum_filter, hTP, Finset.sum_const, nsmul_one] at h2
    -- all special points are zeros or poles
    have hsub : (range C.mark ∪ C.branchSet) ∩ K ⊆ T := fun y hy => by
      rw [← finiteSpecial_union_poles (u := u)] at hy
      rcases hy.1 with hs | hP
      · by_cases hP : y ∈ poles C u
        · exact hTp y hy.2 hP
        · exact hTz y hy.2 hP (hzero y hy.2 (by simp [branchWeight, hs]))
      · exact hTp y hy.2 hP
    have hle := ncard_le_ncard hsub T.finite_toSet
    rw [ncard_coe_finset] at hle
    have hst : 3 ≤ 2 * Surface.genus K + ((range C.mark ∪ C.branchSet) ∩ K).ncard :=
      three_le_genus_add_ncard C x₀
    have h3 : (2 * Surface.genus K + T.card : ℤ) = 2 := by linarith
    omega
  · ext y
    simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe]
    exact ⟨fun hy => ⟨(hT y).2 ⟨hy.1, fun h0 => hy.2 (by simp [h0])⟩, hy.2⟩,
      fun hy => ⟨((hT y).1 hy.1).1, hy.2⟩⟩
  · ext y
    simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe]
    exact ⟨fun hy => ⟨hram y hy.1 (by simpa using hy.2), hy.2⟩,
      fun hy => ⟨((hT y).1 hy.1).1, hy.2⟩⟩

omit hf in
/-- The components, and the marks without a pole, are parts of the branch divisor. -/
theorem branchDivisor_eq [Fintype (ConnectedComponents C.carrier)] :
    branchDivisor C Q u f =
      ∑ K : ConnectedComponents C.carrier, componentBranch C u f (componentPoint K) +
        ∑ i with u i = 0, (f (C.mark i) ::ₘ
          (Q i).derivative.roots.map fun w => f (C.mark i) + (Q i).eval w) := by
  rw [branchDivisor, finsum_eq_sum_of_fintype]

omit hf in
/-- A point lies on the component of the point chosen on it. -/
theorem mem_component_componentPoint (x : C.carrier) :
    x ∈ connectedComponent (componentPoint (ConnectedComponents.mk x)) := by
  rw [← ConnectedComponents.coe_eq_coe', mk_componentPoint]

omit hf in
/-- The part of a component in the branch divisor. -/
theorem componentBranch_le (K : ConnectedComponents C.carrier) :
    componentBranch C u f (componentPoint K) ≤ branchDivisor C Q u f := by
  have := C.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  rw [branchDivisor_eq]
  exact (Finset.single_le_sum (f := fun K => componentBranch C u f (componentPoint K))
    (fun _ _ => Multiset.zero_le _) (Finset.mem_univ K)).trans (Multiset.le_add_right _ _)

omit hf in
/-- The values that belong to a mark with `u i = 0`. -/
theorem cons_le_branchDivisor {i : Fin n} (hi : u i = 0) :
    (f (C.mark i) ::ₘ (Q i).derivative.roots.map fun w => f (C.mark i) + (Q i).eval w) ≤
      branchDivisor C Q u f := by
  classical
  exact (Finset.single_le_sum (f := fun i => f (C.mark i) ::ₘ (Q i).derivative.roots.map
    fun w => f (C.mark i) + (Q i).eval w) (fun _ _ => Multiset.zero_le _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)).trans (Multiset.le_add_left _ _)

/-- **Only at zero are all branch values zero**: then the function is zero, all `u i` are zero and
the polynomials are powers. -/
theorem eq_zero_of_branchDivisor (hQ : ∀ i, (Q i).Monic ∧ (Q i).eval 0 = 0)
    (h : ∀ b ∈ branchDivisor C Q u f, b = 0) :
    (∀ x, f x = 0) ∧ ∀ i, u i = 0 ∧ Q i = X ^ (Q i).natDegree := by
  have htop : ∀ K : ConnectedComponents C.carrier,
      RiemannSurface.order (fun y => f y - f (componentPoint K)) (componentPoint K) = ⊤ := by
    intro K
    by_contra hK
    obtain ⟨b, hb, hb0⟩ := hf.exists_ne_zero_of_ne_top hK
    exact hb0 (h b (Multiset.mem_of_le (componentBranch_le K) hb))
  have hx := fun x => apply_eq_of_order_eq_top hf.mdifferentiableAt_of_notMem hf.order_neg
    (htop _) (mem_component_componentPoint x)
  have hf0 : ∀ x, f x = 0 := fun x => (hx x).2.1.trans <| h _ <|
    Multiset.mem_of_le (componentBranch_le _) (mem_componentBranch_of_eq_top (htop _))
  have hu : ∀ i, u i = 0 := fun i => by
    by_contra hi
    exact (hx (C.mark i)).1 (mem_poles.2 ⟨i, hi, rfl⟩)
  refine ⟨hf0, fun i => ⟨hu i, eq_X_pow_of_eval_roots_derivative (hQ i).1 (hQ i).2 fun w hw => ?_⟩⟩
  have hmem := h (f (C.mark i) + (Q i).eval w) <|
    Multiset.mem_of_le (cons_le_branchDivisor (hu i)) <|
      Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hw)
  rwa [hf0, zero_add] at hmem

/-- If the branch values are all different, there is a pole at every mark. -/
theorem ne_zero_of_nodup (h : (branchDivisor C Q u f).Nodup) (i : Fin n) : u i ≠ 0 := by
  classical
  intro hi
  have := C.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  rw [branchDivisor_eq] at h
  refine Multiset.disjoint_left.1 (Multiset.disjoint_of_nodup_add h)
    (Multiset.mem_of_le (Finset.single_le_sum
      (f := fun K => componentBranch C u f (componentPoint K)) (fun _ _ => Multiset.zero_le _)
      (Finset.mem_univ (ConnectedComponents.mk (C.mark i))))
      (hf.mem_componentBranch (Or.inr ⟨i, hi, rfl⟩) (mem_component_componentPoint _)))
    (Multiset.mem_of_le (Finset.single_le_sum (f := fun i => f (C.mark i) ::ₘ
      (Q i).derivative.roots.map fun w => f (C.mark i) + (Q i).eval w)
      (fun _ _ => Multiset.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))
      (Multiset.mem_cons_self _ _))

/-- If the branch values are all different, the branches of each node are on one component. -/
theorem mk_node_eq_of_nodup (h : (branchDivisor C Q u f).Nodup) (k : Fin C.nodes) :
    ConnectedComponents.mk (C.node k).1 = ConnectedComponents.mk (C.node k).2 := by
  classical
  by_contra hne
  have := C.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  rw [branchDivisor_eq] at h
  have hle := Finset.sum_le_sum_of_subset (f := fun K => componentBranch C u f (componentPoint K))
    (Finset.subset_univ {ConnectedComponents.mk (C.node k).1, ConnectedComponents.mk (C.node k).2})
  rw [Finset.sum_pair hne] at hle
  refine Multiset.disjoint_left.1 (Multiset.disjoint_of_nodup_add
    (Multiset.nodup_of_le hle (Multiset.nodup_add.1 h).1))
    (hf.mem_componentBranch (Or.inl (Or.inl ⟨k, rfl⟩)) (mem_component_componentPoint _)) ?_
  rw [hf.node_eq k]
  exact hf.mem_componentBranch (Or.inl (Or.inr ⟨k, rfl⟩)) (mem_component_componentPoint _)

/-- If the branch values are all different, there is one component. -/
theorem connectedComponent_eq_univ_of_nodup (h : (branchDivisor C Q u f).Nodup) (x₀ : C.carrier) :
    connectedComponent x₀ = univ := by
  refine eq_univ_of_nodePairs_subset C (isClopen_component C x₀) connectedComponent_nonempty ?_
  rintro _ ⟨k, rfl⟩ x hx hxP y hy
  rw [← ConnectedComponents.coe_eq_coe'] at hxP ⊢
  have hk := hf.mk_node_eq_of_nodup h k
  simp only [Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [hxP, hk.symm.trans hxP, hk.trans hxP, hxP]

/-- **Different branch values** belong to a function with simple critical points on a smooth curve,
with a pole at every mark. -/
theorem of_nodup (h : (branchDivisor C Q u f).Nodup) :
    C.nodes = 0 ∧ ConnectedSpace C.carrier ∧ (∀ i, u i ≠ 0) ∧
      (∀ x, RiemannSurface.order (fun y => f y - f x) x ≠ ⊤) ∧ (∀ x, ramification f x ≤ 1) ∧
        InjOn f {x | ramification f x ≠ 0} := by
  classical
  obtain ⟨x₀⟩ : Nonempty C.carrier := C.connected.toNonempty.elim fun z => ⟨z.out⟩
  have hu := hf.ne_zero_of_nodup h
  have huniv := hf.connectedComponent_eq_univ_of_nodup h
  set K := ConnectedComponents.mk x₀
  have hK := Multiset.nodup_of_le (componentBranch_le (Q := Q) (u := u) (f := f) K) h
  have hmem : ∀ x, x ∈ connectedComponent (componentPoint K) := fun x => huniv _ ▸ mem_univ x
  -- the function is not constant
  have hne : RiemannSurface.order (fun y => f y - f (componentPoint K)) (componentPoint K) ≠ ⊤ := by
    intro htop
    have hn : IsEmpty (Fin n) := ⟨fun i => (apply_eq_of_order_eq_top hf.mdifferentiableAt_of_notMem
      hf.order_neg htop (hmem (C.mark i))).1 (mem_poles.2 ⟨i, hu i, rfl⟩)⟩
    have := C.compactSpace
    have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
    let := Fintype.ofFinite (ConnectedComponents C.carrier)
    have hsub : Subsingleton (ConnectedComponents C.carrier) := ⟨fun A B => by
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe A
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe B
      exact ConnectedComponents.coe_eq_coe'.2 (huniv b ▸ mem_univ a)⟩
    have hB : branchDivisor C Q u f = componentBranch C u f (componentPoint K) := by
      rw [branchDivisor_eq, Fintype.sum_subsingleton _ K, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.sum_empty, add_zero]
    have hcard := hf.card_branchDivisor (Q := Q) fun i => isEmptyElim i
    have hn0 : n = 0 := by
      by_contra h0
      exact hn.elim ⟨0, Nat.pos_of_ne_zero h0⟩
    have hst := three_le_genus_add_ncard C (componentPoint K)
    have h1 := Multiset.nodup_iff_count_le_one.1 hK (f (componentPoint K))
    rw [Finset.univ_eq_empty, Finset.sum_empty, hB, componentBranch, if_pos htop,
      Multiset.card_replicate] at hcard
    rw [componentBranch, if_pos htop, Multiset.count_replicate_self] at h1
    omega
  have hall := fun x => order_sub_ne_top_of_mem hf.mdifferentiableAt_of_notMem hf.order_neg hne
    (hmem x)
  have hpair : ∀ x y, x ≠ y → branchWeight C u f x ≠ 0 → branchWeight C u f y ≠ 0 → f x ≠ f y := by
    intro x y hxy hx hy hfxy
    have hle := hf.sum_replicate_le_componentBranch hne (s := {x, y}) fun z _ => hmem z
    rw [Finset.sum_pair hxy] at hle
    exact Multiset.disjoint_left.1 (Multiset.disjoint_of_nodup_add (Multiset.nodup_of_le hle hK))
      (Multiset.mem_replicate.2 ⟨hx, rfl⟩) (Multiset.mem_replicate.2 ⟨hy, hfxy⟩)
  have hram : ∀ x, ramification f x ≠ 0 → branchWeight C u f x ≠ 0 := fun x hx h0 =>
    hx (add_eq_zero.1 h0).1
  refine ⟨?_, ?_, hu, hall, fun x => ?_, fun x hx y hy hxy => ?_⟩
  · by_contra hk
    let k : Fin C.nodes := ⟨0, Nat.pos_of_ne_zero hk⟩
    refine hpair (C.node k).1 (C.node k).2 (fun he => ?_) ?_ ?_ (hf.node_eq k)
    · have := @C.injective_branch (k, true) (k, false) he.symm
      simp at this
    · simp [branchWeight, finiteSpecial, StableNodalCurve.branchSet]
    · simp [branchWeight, finiteSpecial, StableNodalCurve.branchSet]
  · exact
      { isPreconnected_univ := huniv x₀ ▸ isPreconnected_connectedComponent
        toNonempty := ⟨x₀⟩ }
  · have hle := Multiset.nodup_of_le (hf.replicate_le_componentBranch hne (hmem x)) hK
    have h1 := Multiset.nodup_iff_count_le_one.1 hle (f x)
    rw [Multiset.count_replicate_self] at h1
    exact (Nat.le_add_right _ _).trans h1
  · by_contra hne'
    exact hpair x y hne' (hram x hx) (hram y hy) hxy

end HasMarkPoles

end GromovWitten
