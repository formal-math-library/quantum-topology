/-
The stable maps of genus zero and degree two to the sphere.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Components
import Canon.Lemmas.GromovWitten.FixedMaps.Existence
import Canon.Lemmas.GromovWitten.VirtualClass.FibreMultiplicity
import Canon.Lemmas.GromovWitten.VirtualClass.RegularValue
import Canon.Lemmas.GromovWitten.VirtualClass.Unramified

/-!
# The stable maps of genus zero and degree two

A stable map of genus `0` and degree `2` to the sphere without marked points is a double cover
`z ↦ z ^ 2`, with two branch points, or it is a pair of spheres joined over one point, which counts
as a branch point twice.

## Main results

* `GromovWitten.FixedMaps.StableMap.exists_covers`: the components of the domain.
* `GromovWitten.FixedMaps.StableMap.toModuli_eq_of_branchPoints_eq`: the branch points determine the
  map, when they are `0` and `∞`.
-/

open Function Set OnePoint StableMappingClass.Moduli Topology
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sigmaChartedSpace riemannSurface_sigma in
/-- Surfaces that are disjoint unions of images of the same surface are isomorphic. -/
theorem exists_biholomorph_of_parts {ι : Type} {X Y Z : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z] {j : ι → Z → X} {k : ι → Z → Y}
    (hj : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j i) ∧ IsOpenEmbedding (j i))
    (hk : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (k i) ∧ IsOpenEmbedding (k i))
    (hj' : Bijective fun p : ι × Z => j p.1 p.2) (hk' : Bijective fun p : ι × Z => k p.1 p.2) :
    ∃ e : RiemannSurface.Biholomorph X Y, ∀ i z, e.toEquiv (j i z) = k i z := by
  have hσ := (Equiv.sigmaEquivProd ι Z).bijective
  obtain ⟨a, ha⟩ := exists_biholomorph_of_bijective (f := fun p : Σ _ : ι, Z => j p.1 p.2)
    (mdifferentiable_of_comp_sigmaMk fun i => (hj i).1)
    (isOpenEmbedding_of_partition (fun i => (hj i).2) (hj'.comp hσ).1) (hj'.comp hσ)
  obtain ⟨b, hb⟩ := exists_biholomorph_of_bijective (f := fun p : Σ _ : ι, Z => k p.1 p.2)
    (mdifferentiable_of_comp_sigmaMk fun i => (hk i).1)
    (isOpenEmbedding_of_partition (fun i => (hk i).2) (hk'.comp hσ).1) (hk'.comp hσ)
  refine ⟨biholTrans (biholSymm a) b, fun i z => ?_⟩
  exact (congrArg b.toEquiv (a.toEquiv.symm_apply_eq.2 (congrFun ha ⟨i, z⟩).symm)).trans
    (congrFun hb ⟨i, z⟩)

/-- The first power of the coordinate. -/
theorem map_pow_one (q : OnePoint ℂ) : q.map (· ^ 1) = q := by
  induction q using OnePoint.rec <;> simp

namespace StableMap

/-- Over a point that is no branch point lie as many points as the degree says. -/
theorem ncard_preimage_of_notMem_branchPoints {g d : ℕ} (f : StableMap g 0 d) {q : OnePoint ℂ}
    (hq : q ∉ branchPoints f.curve f.toFun) : (f.toFun ⁻¹' {q}).ncard = d := by
  have h := RiemannSurfaceFibre.finite_ncard_preimage_ne f.mdifferentiable (q := q) fun x hx =>
    (f.exists_injOn_of_notMem_branchPoints (hx ▸ hq)).2
  obtain ⟨p, hp⟩ := (h.union f.finite_ncard_ne).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_not] at hp
  exact hp.1.symm.trans hp.2

variable (f : StableMap 0 0 2)

/-- The domain of a map of genus `0` and degree `2` has at most one node, and no component is
contracted. -/
theorem card_connectedComponents :
    Nat.card (ConnectedComponents f.curve.carrier) = f.curve.nodes + 1 ∧ f.curve.nodes ≤ 1 ∧
      ∀ x, ∃ y ∈ connectedComponent x, f.toFun y ≠ f.toFun x := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ f.curve.carrier
  have := f.connected
  have : Finite (ConnectedComponents f.curve.carrier) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents f.curve.carrier)
  have hfin : f.curve.branchSet.Finite := finite_range _
  -- the branches on the components
  set s : ConnectedComponents f.curve.carrier → ℕ := fun K =>
    (f.curve.branchSet ∩ ConnectedComponents.mk ⁻¹' {K}).ncard
  have hsum : ∑ K, s K = 2 * f.curve.nodes := by
    have h1 : f.curve.branchSet.ncard = 2 * f.curve.nodes :=
      (ncard_range_of_injective f.curve.injective_branch).trans (by simp [mul_comm])
    rw [← h1, ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise
      (f := ConnectedComponents.mk) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun K _ => ?_
    exact (ncard_eq_toFinset_card (f.curve.branchSet ∩ ConnectedComponents.mk ⁻¹' {K})
      (hfin.inter_of_left _)).trans (congrArg Finset.card (Finset.ext fun y => by simp))
  -- a component with points outside it has a branch
  have hbranch {x y} (hy : y ∉ connectedComponent x) : 1 ≤ s (ConnectedComponents.mk x) := by
    by_contra! h
    have h0 := (ncard_eq_zero (hfin.inter_of_left _)).1 (Nat.lt_one_iff.1 h)
    rw [connectedComponents_preimage_singleton] at h0
    have hF : Continuous (connectedComponent x).boolIndicator :=
      (continuous_boolIndicator_iff_isClopen _).2
        ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hn (p) : (connectedComponent x).boolIndicator (f.curve.branch p) = false :=
      (Set.notMem_iff_boolIndicator _ _).1 fun hp => (h0.le ⟨mem_range_self p, hp⟩).elim
    have h1 := f.curve.constant_of_eq_on_nodes hF
      (fun k => (hn (k, false)).trans (hn (k, true)).symm) x y
    rw [(Set.mem_iff_boolIndicator _ _).1 mem_connectedComponent,
      (Set.notMem_iff_boolIndicator _ _).1 hy] at h1
    exact Bool.noConfusion h1
  have hmany (h0 : f.curve.nodes ≠ 0) (K) : 1 ≤ s K := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    by_cases hp : f.curve.branch (⟨0, Nat.pos_of_ne_zero h0⟩, false) ∈ connectedComponent x
    · exact (ncard_pos (hfin.inter_of_left _)).2
        ⟨_, mem_range_self _, ConnectedComponents.coe_eq_coe'.2 hp⟩
    · exact hbranch hp
  have hone (h0 : f.curve.nodes = 0) :
      (Finset.univ : Finset (ConnectedComponents f.curve.carrier)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun K _ L _ => by_contra fun hKL => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
    have h1 := hbranch fun hy => hKL (ConnectedComponents.coe_eq_coe'.2 hy).symm
    have h2 := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (ConnectedComponents.mk x))
    omega
  -- the contracted components
  set P : ConnectedComponents f.curve.carrier → Prop := fun K =>
    ∀ x y, ConnectedComponents.mk x = K → ConnectedComponents.mk y = K → f.toFun x = f.toFun y
  have hP (x) : P (ConnectedComponents.mk x) ↔ ∀ y ∈ connectedComponent x, f.toFun y = f.toFun x :=
    ⟨fun h y hy => h y x (ConnectedComponents.coe_eq_coe'.2 hy) rfl, fun h y z hy hz =>
      (h y (ConnectedComponents.coe_eq_coe'.1 hy)).trans
        (h z (ConnectedComponents.coe_eq_coe'.1 hz)).symm⟩
  have hcon (K) (hK : P K) : 3 ≤ 2 * Surface.genus {x // ConnectedComponents.mk x = K} + s K := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    have h1 := f.stable x ((hP x).1 hK)
    rwa [NodalCurve.specialSet, range_eq_empty, union_empty, ← genus_component,
      ← connectedComponents_preimage_singleton] at h1
  -- the others have points over a general point
  obtain ⟨r, hr⟩ := f.finite_ncard_ne.infinite_compl.nonempty
  rw [mem_compl_iff, mem_ofPred_eq, not_not] at hr
  have hrf : (f.toFun ⁻¹' {r}).Finite := finite_of_ncard_ne_zero (by omega)
  obtain ⟨x₀, hx₀⟩ := nonempty_of_ncard_ne_zero (s := f.toFun ⁻¹' {r}) (by omega)
  have hover (K) (hK : ¬ P K) : ∃ y, ConnectedComponents.mk y = K ∧ f.toFun y = r := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    rw [hP] at hK
    push Not at hK
    obtain ⟨y, hy, hyr⟩ := exists_mem_connectedComponent_eq f.mdifferentiable hK r
    exact ⟨y, ConnectedComponents.coe_eq_coe'.2 hy, hyr⟩
  have hle : (Finset.univ.filter fun K => ¬ P K).card ≤ 2 := by
    have : Nonempty f.curve.carrier := ⟨x₀⟩
    choose! y hy using hover
    refine le_trans (Finset.card_le_card_of_injOn (t := hrf.toFinset) y (fun K hK => ?_)
      fun K hK L hL h => ?_) ((ncard_eq_toFinset_card _ hrf).symm.trans hr).le
    · exact hrf.mem_toFinset.2 (hy K (Finset.mem_filter.1 hK).2).2
    · rw [← (hy K (Finset.mem_filter.1 hK).2).1, ← (hy L (Finset.mem_filter.1 hL).2).1, h]
  have hpos : 1 ≤ (Finset.univ.filter fun K => ¬ P K).card :=
    Finset.card_pos.2 ⟨ConnectedComponents.mk x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hP x₀).not.2 (not_const_of_finite hrf hx₀)⟩⟩
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  have hg := f.genus_eq
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ] at hg
  set t : ConnectedComponents f.curve.carrier → ℕ := fun K =>
    2 * Surface.genus {x // ConnectedComponents.mk x = K} + s K
  have htotal : ∑ K with P K, t K + ∑ K with ¬ P K, t K =
      2 * ∑ K : ConnectedComponents f.curve.carrier,
        Surface.genus {x // ConnectedComponents.mk x = K} + 2 * f.curve.nodes := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  have h3 : (Finset.univ.filter P).card * 3 ≤ ∑ K with P K, t K :=
    Finset.card_nsmul_le_sum _ t 3 fun K hK => hcon K (Finset.mem_filter.1 hK).2
  have h4 (h0 : f.curve.nodes ≠ 0) :
      (Finset.univ.filter fun K => ¬ P K).card * 1 ≤ ∑ K with ¬ P K, t K :=
    Finset.card_nsmul_le_sum _ t 1 fun K _ => (hmany h0 K).trans (Nat.le_add_left _ _)
  have hP0 : (Finset.univ.filter P).card = 0 := by
    by_cases h0 : f.curve.nodes = 0
    · have := hone h0
      omega
    · have := h4 h0
      omega
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    by_cases h0 : f.curve.nodes = 0
    · have := hone h0
      omega
    · have := h4 h0
      omega
  · by_contra! h0
    have := h4 (by omega)
    omega
  · by_contra! h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hP0
    exact hP0 (Finset.mem_univ (ConnectedComponents.mk x)) ((hP x).2 h)

/-- Without branch points off `0` and `∞` the components of the domain are covers of the sphere: of
degree two if there is only one, and of degree one if there are two. -/
theorem exists_covers (hB : ∀ q ∈ branchPoints f.curve f.toFun, coordinate q = 0) :
    ∃ j : ConnectedComponents f.curve.carrier → OnePoint ℂ → f.curve.carrier,
      (∀ K, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j K) ∧ IsOpenEmbedding (j K)) ∧
      Bijective (fun p : ConnectedComponents f.curve.carrier × OnePoint ℂ => j p.1 p.2) ∧
      ∀ K q, f.toFun (j K q) = q.map (· ^ (2 - f.curve.nodes)) := by
  classical
  obtain ⟨hN, hn, hne⟩ := f.card_connectedComponents
  have := ChartedSpace.locallyConnectedSpace ℂ f.curve.carrier
  have : Finite (ConnectedComponents f.curve.carrier) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents f.curve.carrier)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at hN
  have hex (K : ConnectedComponents f.curve.carrier) := FixedMaps.exists_cover f.mdifferentiable
    (fun x hx => (f.exists_injOn_of_notMem_branchPoints fun h => hx (hB _ h)).2)
      (hne (componentPoint K))
  choose k hk j hj hjo hjr hjf using hex
  have hmk (K : ConnectedComponents f.curve.carrier) :
      ConnectedComponents.mk (componentPoint K) = K :=
    surjInv_eq ConnectedComponents.surjective_coe K
  have hjK (K q) : ConnectedComponents.mk (j K q) = K :=
    (ConnectedComponents.coe_eq_coe'.2 ((hjr K).le (mem_range_self q))).trans (hmk K)
  have hb : Bijective fun p : ConnectedComponents f.curve.carrier × OnePoint ℂ => j p.1 p.2 := by
    refine ⟨fun ⟨K, z⟩ ⟨L, w⟩ h => ?_, fun x => ?_⟩
    · obtain rfl : K = L := (hjK K z).symm.trans ((congrArg _ h).trans (hjK L w))
      exact congrArg (Prod.mk K) ((hjo K).injective h)
    · obtain ⟨z, hz⟩ := (hjr (ConnectedComponents.mk x)).ge
        (ConnectedComponents.coe_eq_coe'.1 (hmk (ConnectedComponents.mk x)).symm)
      exact ⟨(_, z), hz⟩
  have hsum : ∑ K, k K = 2 := by
    refine (ncard_preimage_eq hk hb.1 hjf one_ne_zero fun x _ => ?_).symm.trans
      (f.ncard_preimage_of_notMem_branchPoints fun h => one_ne_zero (hB _ h))
    obtain ⟨p, hp⟩ := hb.2 x
    exact ⟨p.1, p.2, hp⟩
  refine ⟨j, fun K => ⟨hj K, hjo K⟩, hb, fun K q => ?_⟩
  have h1 : k K + ∑ L ∈ Finset.univ.erase K, k L = 2 :=
    (Finset.add_sum_erase Finset.univ k (Finset.mem_univ K)).trans hsum
  have h2 := Finset.card_erase_of_mem (Finset.mem_univ K)
  have h3 : (Finset.univ.erase K).card * 1 ≤ ∑ L ∈ Finset.univ.erase K, k L :=
    Finset.card_nsmul_le_sum _ k 1 fun L _ => hk L
  have h4 (h0 : f.curve.nodes = 0) : ∑ L ∈ Finset.univ.erase K, k L = 0 := by
    rw [Finset.card_eq_zero.1 (by omega : (Finset.univ.erase K).card = 0), Finset.sum_empty]
  have h5 := hk K
  rw [hjf, show k K = 2 - f.curve.nodes by
    by_cases h0 : f.curve.nodes = 0
    · have := h4 h0
      omega
    · omega]

/-- The branches of the node lie over one point. -/
theorem toFun_eq_of_mem_branchSet {x y : f.curve.carrier} (hx : x ∈ f.curve.branchSet)
    (hy : y ∈ f.curve.branchSet) : f.toFun x = f.toFun y := by
  have hn := f.card_connectedComponents.2.1
  have h (p) : f.toFun (f.curve.branch p) = f.toFun (f.curve.node p.1).1 := by
    obtain ⟨k, b⟩ := p
    cases b
    exacts [rfl, (f.toFun_node k).symm]
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨p', rfl⟩ := hy
  rw [h, h, show p.1 = p'.1 from Fin.ext (by omega)]

/-- **One component**: a map without branch points off `0` and `∞` has these two branch points. -/
theorem mem_branchPoints_of_nodes_eq_zero
    (hB : ∀ q ∈ branchPoints f.curve f.toFun, coordinate q = 0) (hn : f.curve.nodes = 0)
    {q : OnePoint ℂ} (hq : coordinate q = 0) : q ∈ branchPoints f.curve f.toFun := by
  obtain ⟨j, -, hb, hf⟩ := f.exists_covers hB
  by_contra h
  obtain ⟨x, y, hx, hy, hxy⟩ := (one_lt_ncard_iff (finite_of_ncard_ne_zero (by
    rw [f.ncard_preimage_of_notMem_branchPoints h]
    exact two_ne_zero))).1 (by rw [f.ncard_preimage_of_notMem_branchPoints h]; exact one_lt_two)
  obtain ⟨⟨K, z⟩, rfl⟩ := hb.2 x
  obtain ⟨⟨L, w⟩, rfl⟩ := hb.2 y
  have hsub : Subsingleton (ConnectedComponents f.curve.carrier) :=
    (Nat.card_eq_one_iff_unique.1 (f.card_connectedComponents.1.trans (by rw [hn]))).1
  have key : ∀ {z : OnePoint ℂ}, z.map (· ^ (2 - f.curve.nodes)) = q → z = q := fun {z} hz => by
    rw [hn] at hz
    induction z using OnePoint.rec <;> induction q using OnePoint.rec <;> simp_all
  exact hxy (by rw [key ((hf K z).symm.trans hx), key ((hf L w).symm.trans hy),
    Subsingleton.elim K L])

open scoped Classical in
/-- **Two components**: both branch points are the value at the node. -/
theorem eq_of_mem_branchPoints (hB : ∀ q ∈ branchPoints f.curve f.toFun, coordinate q = 0)
    {x : f.curve.carrier} (hx : x ∈ f.curve.branchSet) {q : OnePoint ℂ}
    (hq : q ∈ branchPoints f.curve f.toFun) : q = f.toFun x := by
  obtain ⟨j, hj, hb, hf⟩ := f.exists_covers hB
  have hn : f.curve.nodes = 1 := by
    obtain ⟨p, -⟩ := hx
    have := f.card_connectedComponents.2.1
    have := p.1.pos
    omega
  by_contra h
  refine (Multiset.count_pos.2 hq).ne' ?_
  rw [count_branchPoints f.mdifferentiable, eq_empty_of_forall_notMem (s := {x | ∀ y ∈ _, _ = q})
    fun y hy => ?_, image_empty, finsum_mem_empty, zero_add]
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun y hy => ?_
    obtain ⟨⟨K, z⟩, rfl⟩ := hb.2 y
    rw [if_neg fun hyb => h (hy.1.symm.trans (f.toFun_eq_of_mem_branchSet hyb hx)), add_zero]
    refine mapRamification_eq_zero_of_injOn f.mdifferentiable
      ⟨range (j K), (hj K).2.isOpen_range.mem_nhds (mem_range_self z), ?_⟩
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [hf, hf, hn, map_pow_one, map_pow_one] at hab
    rw [hab]
  · obtain ⟨z, hz, hzy⟩ := f.card_connectedComponents.2.2 y
    exact hzy ((hy z hz).trans (hy y mem_connectedComponent).symm)

/-- The number of components in terms of the branch points. -/
theorem nodes_eq_zero_iff (hB : ∀ q ∈ branchPoints f.curve f.toFun, coordinate q = 0) :
    f.curve.nodes = 0 ↔ ((0 : ℂ) : OnePoint ℂ) ∈ branchPoints f.curve f.toFun ∧
      ∞ ∈ branchPoints f.curve f.toFun := by
  refine ⟨fun hn => ⟨f.mem_branchPoints_of_nodes_eq_zero hB hn (coordinate_coe 0),
    f.mem_branchPoints_of_nodes_eq_zero hB hn coordinate_infty⟩, fun h => by_contra fun hn => ?_⟩
  have hx : f.curve.branch (⟨0, Nat.pos_of_ne_zero hn⟩, false) ∈ f.curve.branchSet :=
    mem_range_self _
  exact OnePoint.coe_ne_infty (0 : ℂ)
    ((f.eq_of_mem_branchPoints hB hx h.1).trans (f.eq_of_mem_branchPoints hB hx h.2).symm)

variable {f} {f' : StableMap 0 0 2}

/-- Two different points of a set with two elements are these elements. -/
theorem mk_eq_mk_of_ncard_eq_two {X : Type*} {S : Set X} (hS : S.ncard = 2) {x y x' y' : X}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hx' : x' ∈ S) (hy' : y' ∈ S) (hxy' : x' ≠ y') :
    s(x, y) = s(x', y') := by
  obtain ⟨u, v, -, rfl⟩ := ncard_eq_two.1 hS
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy hx' hy'
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hx' with rfl | rfl <;>
    rcases hy' with rfl | rfl <;> simp_all [Sym2.eq_swap]

/-- **The branch points determine the map**, if they are `0` and `∞`. -/
theorem toModuli_eq_of_branchPoints_eq
    (h : branchPoints f.curve f.toFun = branchPoints f'.curve f'.toFun)
    (hB : ∀ q ∈ branchPoints f.curve f.toFun, coordinate q = 0) : f.toModuli = f'.toModuli := by
  have hB' := h ▸ hB
  obtain ⟨j, hj, hb, hf⟩ := f.exists_covers hB
  obtain ⟨j', hj', hb', hf'⟩ := f'.exists_covers hB'
  have hn : f.curve.nodes = f'.curve.nodes := by
    have h1 := f.nodes_eq_zero_iff hB
    rw [h, ← f'.nodes_eq_zero_iff hB'] at h1
    have h2 := f.card_connectedComponents.2.1
    have h3 := f'.card_connectedComponents.2.1
    omega
  have hcard := f.card_connectedComponents.1
  rw [hn, ← f'.card_connectedComponents.1] at hcard
  have := ChartedSpace.locallyConnectedSpace ℂ f.curve.carrier
  have := ChartedSpace.locallyConnectedSpace ℂ f'.curve.carrier
  have : Finite (ConnectedComponents f.curve.carrier) := finite_of_compact_of_discrete
  have : Finite (ConnectedComponents f'.curve.carrier) := finite_of_compact_of_discrete
  let σ := (Finite.equivFinOfCardEq hcard).trans (Finite.equivFin _).symm
  obtain ⟨e, he⟩ := exists_biholomorph_of_parts hj (fun K => hj' (σ K)) hb
    (hb'.comp (σ.prodCongr (Equiv.refl (OnePoint ℂ))).bijective)
  have hef (x) : f'.toFun (e.toEquiv x) = f.toFun x := by
    obtain ⟨⟨K, z⟩, rfl⟩ := hb.2 x
    rw [he, hf, hf', hn]
  refine toModuli_eq_iff.2 ⟨e, ?_, fun i => i.elim0, hef⟩
  have key (k k') : Sym2.map e.toEquiv s((f.curve.node k).1, (f.curve.node k).2) =
      s((f'.curve.node k').1, (f'.curve.node k').2) := by
    have hx : (f.curve.node k).1 ∈ f.curve.branchSet := ⟨(k, false), rfl⟩
    have hx' : (f'.curve.node k').1 ∈ f'.curve.branchSet := ⟨(k', false), rfl⟩
    have h1 : f.toFun (f.curve.node k).1 ∈ branchPoints f.curve f.toFun := by_contra fun h1 =>
      (f.exists_injOn_of_notMem_branchPoints h1).1 hx
    have h2 := f'.eq_of_mem_branchPoints hB' hx' (h ▸ h1)
    have hn' : f'.curve.nodes = 1 := by
      have := k'.pos
      have := f'.card_connectedComponents.2.1
      omega
    have hS : (f'.toFun ⁻¹' {f.toFun (f.curve.node k).1}).ncard = 2 := by
      have h3 : f'.toFun ⁻¹' {f.toFun (f.curve.node k).1} =
          range fun K => j' K (f.toFun (f.curve.node k).1) := by
        ext x
        obtain ⟨⟨K, z⟩, rfl⟩ := hb'.2 x
        have h4 : f'.toFun (j' K z) = z := by
          rw [hf', hn', map_pow_one]
        rw [mem_preimage, h4, mem_singleton_iff]
        exact ⟨fun hz => ⟨K, by rw [hz]⟩, fun ⟨L, hL⟩ =>
          (Prod.mk.inj (hb'.1 (a₁ := (L, _)) (a₂ := (K, z)) hL)).2.symm⟩
      rw [h3, ncard_range_of_injective fun K L hKL =>
        (Prod.mk.inj (hb'.1 (a₁ := (K, _)) (a₂ := (L, _)) hKL)).1,
        f'.card_connectedComponents.1, hn']
    exact mk_eq_mk_of_ncard_eq_two hS (hef _) ((hef _).trans (f.toFun_node k).symm)
      (e.toEquiv.injective.ne (f.curve.node_fst_ne_snd k)) h2.symm
        ((f'.toFun_node k').symm.trans h2.symm) (f'.curve.node_fst_ne_snd k')
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨Fin.cast hn k, (key k _).symm⟩
  · rintro _ ⟨k', rfl⟩
    exact ⟨_, ⟨Fin.cast hn.symm k', rfl⟩, key _ k'⟩

end StableMap

end GromovWitten.FixedMaps
