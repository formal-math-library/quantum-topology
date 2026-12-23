/-
The branch points of an assembled map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyNodes
import Canon.Lemmas.GromovWitten.FixedMaps.BranchNumber
import Canon.Lemmas.GromovWitten.FixedMaps.DefBundle
import Canon.Lemmas.GromovWitten.FixedMaps.GluingMap
import Canon.Lemmas.GromovWitten.FixedMaps.Vertices
import Canon.Lemmas.GromovWitten.VirtualClass.BranchForm
import Canon.Lemmas.GromovWitten.VirtualClass.PowerBranch

/-!
# The branch points of an assembled map

A stable map that is put together along a graph has its branch points at `0` and at `∞`.  Every
vertex contributes its branch number: a contracted curve of genus `g` with `k` nodes counts
`2 g - 2 + k`, and the cover `z ↦ z ^ m` has `m - 1` critical points at each of its two ends.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.branchPoints_eq`: the branch points of an assembled map.
* `GromovWitten.FixedMaps.branchForm_glueMap`: the value of the branch map on the maps with a given
  graph.
-/

open Function Set Topology GromovWitten.TorusKnotBrane StableMappingClass.Moduli RiemannSurface
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- The components of a stable curve: twice the genus, less two, with the special points. -/
theorem finsum_genus_add_ncard {g n : ℕ} (C : StableNodalCurve g n) :
    (∑ᶠ K : ConnectedComponents C.carrier,
      (2 * Surface.genus (connectedComponent (componentPoint K)) +
        ((range C.mark ∪ C.branchSet) ∩ connectedComponent (componentPoint K)).ncard - 2)) + 2 =
      2 * g + n := by
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  have hf : HasMarkPoles C (fun _ => 1) (fun _ => 0) (fun _ => 0) :=
    ⟨fun _ => one_pos, fun _ _ => mdifferentiableAt_const, fun _ h => absurd rfl h, fun _ => rfl⟩
  have h := hf.card_branchDivisor (Q := fun _ => Polynomial.X) fun _ _ => Polynomial.natDegree_X
  have h0 : ∀ x : C.carrier, RiemannSurface.order (fun _ : C.carrier => (0 : ℂ) - 0) x = ⊤ :=
    fun x => meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => sub_self 0)
  rw [branchDivisor, Multiset.card_add, finsum_eq_sum_of_fintype, Multiset.card_sum] at h
  simp only [componentBranch, h0, if_true, Multiset.card_replicate, Multiset.card_nsmul,
    Multiset.card_cons, Multiset.card_map, Polynomial.derivative_X, Polynomial.roots_one,
    Multiset.empty_eq_zero, Multiset.card_zero, Finset.filter_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, zero_add] at h
  rw [finsum_eq_sum_of_fintype]
  omega

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {N : Fin a ⊕ Fin b → ℕ}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g 0 d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}

/-- The branches of a nodal curve. -/
theorem mem_branchSet_iff_mem_branches {n : ℕ} {C : NodalCurve n} {y : C.carrier} :
    y ∈ C.branchSet ↔ y ∈ branches C.node :=
  C.mem_branchSet_iff_exists_pair.trans mem_branches_iff.symm

theorem mem_coverEnds {v : Fin a ⊕ Fin b} {s : Fin e × Bool} :
    s ∈ coverEnds Γ ![] v ↔ slotVertex Γ (![] : Fin 0 → _) (.inl s) = v :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ s))

/-- A map without marked points has only ends of covers at its vertices. -/
theorem length_slots_eq_card (v : Fin a ⊕ Fin b) :
    (slots Γ (![] : Fin 0 → _) v).length = (coverEnds Γ ![] v).card := by
  refine (List.toFinset_card_of_nodup nodup_slots).symm.trans
    (Eq.trans (congrArg Finset.card (Finset.ext fun x => ?_)) (Finset.card_map .inl))
  rcases x with s | y
  · simp only [List.mem_toFinset, Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq,
      exists_eq_right, mem_coverEnds]
    exact mem_slots
  · exact y.elim0

/-- The branch number in terms of the ends of the covers. -/
theorem branchNumber_eq (v : Fin a ⊕ Fin b) :
    branchNumber Γ v =
      2 * (Γ.genus v : ℕ) + ∑ s ∈ coverEnds Γ ![] v, ((Γ.degree s.1 : ℕ) + 1) - 2 := by
  rw [branchNumber]
  congr 2
  refine (Finset.sum_nbij' (fun s => s.1) (fun k => (k, v.isRight)) ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨k, s⟩ hs
    rw [mem_coverEnds] at hs
    cases s
    exacts [Finset.mem_filter.2 ⟨Finset.mem_univ k, .inl hs⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ k, .inr hs⟩]
  · intro k hk
    rw [mem_coverEnds]
    cases v
    exacts [(Finset.mem_filter.1 hk).2.resolve_right Sum.inr_ne_inl,
      (Finset.mem_filter.1 hk).2.resolve_left Sum.inl_ne_inr]
  · rintro ⟨k, s⟩ hs
    have h := isRight_slotVertex (Γ := Γ) (m := (![] : Fin 0 → _)) (k, s)
    rw [mem_coverEnds.1 hs] at h
    exact congrArg _ h
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

namespace IsAssembly

/-- The part of the branch divisor at the curve of a vertex. -/
theorem finsum_curve (hA : IsAssembly (n := 0) Γ ![] C f i j) {v : Fin a ⊕ Fin b}
    (hv : ¬ IsPoint Γ (![] : Fin 0 → _) v) :
    ∑ᶠ K : ConnectedComponents (C v).carrier,
      componentBranchPoints f.curve f.toFun (i v (componentPoint K)) =
        .replicate (2 * Γ.genus v + N v - 2) (endPoint v.isRight) := by
  have := (C v).compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ (C v).carrier
  let := Fintype.ofFinite (ConnectedComponents (C v).carrier)
  obtain ⟨-, hi, hc⟩ := hA.curve v hv
  have himage := image_connectedComponent_eq hi (isCompact_range hi.continuous).isClosed
  have hcomp (x : (C v).carrier) : componentBranchPoints f.curve f.toFun (i v x) =
      .replicate (2 * Surface.genus (connectedComponent x) + ((range (C v).mark ∪ (C v).branchSet) ∩
        connectedComponent x).ncard - 2) (endPoint v.isRight) := by
    have hset : f.curve.branchSet ∩ connectedComponent (i v x) =
        i v '' ((range (C v).mark ∪ (C v).branchSet) ∩ connectedComponent x) := by
      rw [image_inter hi.injective, himage]
      ext y
      refine and_congr_left fun hy => ?_
      rw [← himage] at hy
      obtain ⟨y, -, rfl⟩ := hy
      rw [hi.injective.mem_set_image, mem_branchSet_iff_mem_branches, hA.mem_branches_curve hv,
        union_comm, ← toNodalCurve_branchSet]
      refine or_congr ?_ (mem_branchSet_iff_mem_branches (C := toNodalCurve (C v))).symm
      refine ⟨fun ⟨l, _, hl⟩ => ⟨l, hl⟩, fun ⟨l, hl⟩ => ⟨l, mem_endMarks.2 ?_, hl⟩⟩
      have hlt : (l : ℕ) < (slots Γ (![] : Fin 0 → _) v).length :=
        l.2.trans_eq (hA.length_slots v hv).symm
      rcases hs : (slots Γ (![] : Fin 0 → _) v)[(l : ℕ)] with s | y
      · exact ⟨s, List.getElem?_eq_some_iff.2 ⟨hlt, hs⟩⟩
      · exact y.elim0
    rw [componentBranchPoints, if_pos, hc, hset, ncard_image_of_injective _ hi.injective, ← himage,
      genus_eq_of_homeomorph (hi.isEmbedding.homeomorphImage (connectedComponent x)).symm]
    rw [← himage]
    rintro _ ⟨y, -, rfl⟩
    rw [hc, hc]
  have h := finsum_genus_add_ncard (C v)
  simp only [hcomp]
  rw [finsum_eq_sum_of_fintype] at h ⊢
  simp only [← Multiset.nsmul_singleton]
  rw [← Finset.sum_smul]
  congr 1
  omega

open scoped Classical in
/-- The part of the branch divisor on a cover. -/
theorem componentBranchPoints_cover (hA : IsAssembly (n := 0) Γ ![] C f i j) (k : Fin e)
    (z : OnePoint ℂ) : componentBranchPoints f.curve f.toFun (j k z) =
      ∑ s, .replicate ((Γ.degree k : ℕ) - 1 +
        if j k (endPoint s) ∈ f.curve.branchSet then 1 else 0) (endPoint s) := by
  obtain ⟨hj, hemb, hf⟩ := hA.cover k
  have hm := Γ.degree_pos k
  have hend (s : Bool) : f.toFun (j k (endPoint s)) = endPoint s := hA.toFun_cover_eq_iff.2 rfl
  have hram (z) : mapRamification f.toFun (j k z) =
      mapRamification (OnePoint.map fun z : ℂ => z ^ (Γ.degree k : ℕ)) z :=
    mapRamification_eq_of_eventuallyEq (isLocalDiffeomorphAt_of_injOn isOpen_univ
      hj.mdifferentiableOn hemb.injective.injOn (mem_univ z)) (.of_forall hf)
  rw [componentBranchPoints, if_neg, hA.connectedComponent_cover, finsum_mem_range hemb.injective,
    finsum_eq_sum_of_support_subset (s := Finset.univ.image endPoint),
    Finset.sum_image endPoint_injective.injOn]
  · simp only [hram, hend, mapRamification_map_pow_endPoint hm]
  · intro z hz
    by_contra h
    have hz' (s : Bool) : z ≠ endPoint s := fun hs =>
      h (Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, Finset.mem_univ s, hs.symm⟩))
    refine hz ?_
    beta_reduce
    rw [hram, mapRamification_map_pow_eq_zero hm hz', if_neg, Multiset.replicate_zero]
    intro hb
    obtain ⟨s, hs⟩ := hA.exists_eq_endPoint (mem_branchSet_iff_mem_branches.1 hb)
    exact hz' s hs
  · rw [hA.connectedComponent_cover]
    intro h
    have h1 := (h _ (mem_range_self (endPoint false))).trans
      (h _ (mem_range_self (endPoint true))).symm
    rw [hend, hend] at h1
    exact Bool.false_ne_true (endPoint_injective h1)

open scoped Classical in
/-- The branch points at one vertex, those on its curve and those at the ends of the covers. -/
theorem branchNumber_eq_add (hA : IsAssembly (n := 0) Γ ![] C f i j) (he : 0 < e)
    (v : Fin a ⊕ Fin b) : branchNumber Γ v =
      (if IsPoint Γ (![] : Fin 0 → _) v then 0 else 2 * Γ.genus v + N v - 2) +
        ∑ s ∈ coverEnds Γ ![] v, ((Γ.degree s.1 : ℕ) - 1 +
          if j s.1 (endPoint s.2) ∈ f.curve.branchSet then 1 else 0) := by
  have hpos (s : Fin e × Bool) : 0 < (Γ.degree s.1 : ℕ) := Γ.degree_pos s.1
  have hsum : ∑ s ∈ coverEnds Γ ![] v, ((Γ.degree s.1 : ℕ) + 1) =
      ∑ s ∈ coverEnds Γ ![] v, (Γ.degree s.1 : ℕ) + (coverEnds Γ ![] v).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hbr {s : Fin e × Bool} (hs : s ∈ coverEnds Γ ![] v) :
      j s.1 (endPoint s.2) ∈ f.curve.branchSet ↔
        ¬ IsPoint Γ (![] : Fin 0 → _) v ∨ 1 < (coverEnds Γ ![] v).card := by
    rw [mem_branchSet_iff_mem_branches, hA.mem_branches_cover, mem_coverEnds.1 hs]
    refine or_congr_right ⟨fun ⟨t, hst, ht⟩ => Finset.one_lt_card.2
      ⟨s, hs, t, mem_coverEnds.2 ht.symm, hst⟩, fun h => ?_⟩
    obtain ⟨t, ht, hst⟩ := Finset.exists_mem_ne h s
    exact ⟨t, hst.symm, (mem_coverEnds.1 ht).symm⟩
  have hall (h : ¬ IsPoint Γ (![] : Fin 0 → _) v ∨ 1 < (coverEnds Γ ![] v).card) :
      ∑ s ∈ coverEnds Γ ![] v, ((Γ.degree s.1 : ℕ) - 1 +
        if j s.1 (endPoint s.2) ∈ f.curve.branchSet then 1 else 0) =
          ∑ s ∈ coverEnds Γ ![] v, (Γ.degree s.1 : ℕ) := Finset.sum_congr rfl fun s hs => by
    rw [if_pos ((hbr hs).2 h), Nat.sub_add_cancel (hpos s)]
  rw [branchNumber_eq, hsum]
  by_cases hv : IsPoint Γ (![] : Fin 0 → _) v
  · have h2 : 2 * (Γ.genus v : ℕ) + (coverEnds Γ ![] v).card ≤ 2 :=
      length_slots_eq_card (Γ := Γ) v ▸ hv
    obtain ⟨s, hs⟩ := FixedMaps.exists_slotVertex_eq (Γ := Γ) (m := (![] : Fin 0 → _)) ⟨0, he⟩ v
    have h1 : 0 < (coverEnds Γ ![] v).card := Finset.card_pos.2 ⟨s, mem_coverEnds.2 hs⟩
    rw [if_pos hv]
    by_cases h : 1 < (coverEnds Γ ![] v).card
    · rw [hall (.inr h)]
      omega
    · obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (show (coverEnds Γ ![] v).card = 1 by omega)
      have hb := (hbr (ht ▸ Finset.mem_singleton_self t : t ∈ coverEnds Γ ![] v)).not.2 (by tauto)
      rw [ht, Finset.sum_singleton, Finset.sum_singleton, if_neg hb, Finset.card_singleton]
      have := hpos t
      rw [ht, Finset.card_singleton] at h2
      omega
  · have h2 : 2 < 2 * (Γ.genus v : ℕ) + (coverEnds Γ ![] v).card :=
      length_slots_eq_card (Γ := Γ) v ▸ not_le.1 hv
    have h3 : N v = (coverEnds Γ ![] v).card :=
      (hA.length_slots v hv).symm.trans (length_slots_eq_card v)
    rw [if_neg hv, hall (.inl hv)]
    omega

/-- The components of an assembled map are those of the curves at the vertices, and the covers. -/
theorem exists_components (hA : IsAssembly (n := 0) Γ ![] C f i j) :
    ∃ σ : (Σ v : {v // ¬ IsPoint Γ (![] : Fin 0 → _) v}, ConnectedComponents (C v).carrier) ⊕
        Fin e ≃ ConnectedComponents f.curve.carrier,
      (∀ v x, σ (.inl ⟨v, .mk x⟩) = .mk (i v x)) ∧ ∀ k z, σ (.inr k) = .mk (j k z) := by
  let σ : (Σ v : {v // ¬ IsPoint Γ (![] : Fin 0 → _) v}, ConnectedComponents (C v).carrier) ⊕
      Fin e → ConnectedComponents f.curve.carrier :=
    Sum.elim (fun q => (hA.curve q.1 q.1.2).2.1.continuous.connectedComponentsMap q.2)
      fun k => .mk (j k (endPoint false))
  have himage (v : {v // ¬ IsPoint Γ (![] : Fin 0 → _) v}) (x : (C v).carrier) :
      i v '' connectedComponent x = connectedComponent (i v x) := by
    have := (C v).compactSpace
    exact image_connectedComponent_eq (hA.curve v v.2).2.1
      (isCompact_range (hA.curve v v.2).2.1.continuous).isClosed x
  have hcov (k : Fin e) (z z' : OnePoint ℂ) : (ConnectedComponents.mk (j k z)) = .mk (j k z') := by
    rw [ConnectedComponents.coe_eq_coe', hA.connectedComponent_cover]
    exact mem_range_self z
  have hσ : Bijective σ := by
    refine ⟨?_, fun K => ?_⟩
    · have hne (v : {v // ¬ IsPoint Γ (![] : Fin 0 → _) v}) (x : (C v).carrier) (k : Fin e) :
          (ConnectedComponents.mk (i v x)) ≠ .mk (j k (endPoint false)) := fun h => by
        rw [ConnectedComponents.coe_eq_coe', hA.connectedComponent_cover] at h
        obtain ⟨z, hz⟩ := h
        exact hA.curve_ne_cover v.2 x k z hz.symm
      rintro (⟨v, K⟩ | k) (⟨v', K'⟩ | k') h
      · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
        obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe K'
        have h1 : i v x ∈ connectedComponent (i v' x') := ConnectedComponents.coe_eq_coe'.1 h
        rw [← himage] at h1
        obtain ⟨z, hz, hzx⟩ := h1
        obtain ⟨hv, hx⟩ := Sigma.mk.inj_iff.1 (hA.curve_injective v'.2 v.2 hzx)
        obtain rfl : v' = v := Subtype.ext hv
        obtain rfl := eq_of_heq hx
        exact congrArg (fun K => (Sum.inl ⟨v', K⟩ : (Σ v : {v // ¬ IsPoint Γ (![] : Fin 0 → _) v},
          ConnectedComponents (C v).carrier) ⊕ Fin e)) (ConnectedComponents.coe_eq_coe'.2 hz)
      · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
        exact (hne v x k' h).elim
      · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K'
        exact (hne v' x k h.symm).elim
      · have h1 : j k (endPoint false) ∈ connectedComponent (j k' (endPoint false)) :=
          ConnectedComponents.coe_eq_coe'.1 h
        rw [hA.connectedComponent_cover] at h1
        obtain ⟨z, hz⟩ := h1
        exact congrArg _ (hA.cover_injective hz).1.symm
    · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
      obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := hA.bijective.2 y
      exacts [⟨.inl ⟨v, .mk x⟩, rfl⟩, ⟨.inr k, hcov k _ z⟩]
  exact ⟨.ofBijective σ hσ, fun v x => rfl, fun k z => hcov k _ z⟩

/-- **The branch points of an assembled map.** -/
theorem branchPoints_eq (hA : IsAssembly (n := 0) Γ ![] C f i j) (he : 0 < e) :
    branchPoints f.curve f.toFun = ∑ v, .replicate (branchNumber Γ v) (endPoint v.isRight) := by
  classical
  have (v : Fin a ⊕ Fin b) : Finite (ConnectedComponents (C v).carrier) := by
    have := (C v).compactSpace
    have := ChartedSpace.locallyConnectedSpace ℂ (C v).carrier
    infer_instance
  let (v : Fin a ⊕ Fin b) := Fintype.ofFinite (ConnectedComponents (C v).carrier)
  obtain ⟨σ, hσ, hσ'⟩ := hA.exists_components
  have hcomp {K : ConnectedComponents f.curve.carrier} {x : f.curve.carrier} (h : K = .mk x) :
      componentBranchPoints f.curve f.toFun (componentPoint K) =
        componentBranchPoints f.curve f.toFun x := componentBranchPoints_eq
    (ConnectedComponents.coe_eq_coe'.1 ((surjInv_eq ConnectedComponents.surjective_coe K).trans h))
  have hcurve (v : {v // ¬ IsPoint Γ (![] : Fin 0 → _) v}) : ∑ K, componentBranchPoints f.curve
      f.toFun (componentPoint (σ (.inl ⟨v, K⟩))) =
        .replicate (2 * Γ.genus v + N v - 2) (endPoint v.1.isRight) := by
    rw [← hA.finsum_curve v.2, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun K _ => hcomp ?_
    rw [← hσ]
    exact congrArg (fun K => σ (.inl ⟨v, K⟩)) (surjInv_eq ConnectedComponents.surjective_coe K).symm
  have hcover (k : Fin e) := (hcomp (hσ' k (endPoint false))).trans
    (hA.componentBranchPoints_cover k _)
  have hvertex (v : Fin a ⊕ Fin b) : Multiset.replicate (branchNumber Γ v) (endPoint v.isRight) =
      (if ¬ IsPoint Γ (![] : Fin 0 → _) v then
        .replicate (2 * Γ.genus v + N v - 2) (endPoint v.isRight) else 0) +
      ∑ s ∈ coverEnds Γ ![] v, .replicate ((Γ.degree s.1 : ℕ) - 1 +
        if j s.1 (endPoint s.2) ∈ f.curve.branchSet then 1 else 0) (endPoint s.2) := by
    rw [hA.branchNumber_eq_add he, Multiset.replicate_add]
    simp only [← Multiset.nsmul_singleton, Finset.sum_smul]
    congr 1
    · split_ifs
      exacts [zero_smul .., rfl]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [← mem_coverEnds.1 hs, isRight_slotVertex]
  rw [branchPoints, ← finsum_comp_equiv σ, finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
    Fintype.sum_sigma, Finset.sum_congr rfl fun v _ => hcurve v,
    Finset.sum_congr rfl fun k _ => hcover k, Finset.sum_congr rfl fun v _ => hvertex v,
    Finset.sum_add_distrib, ← Finset.sum_filter, ← Fintype.sum_prod_type',
    ← Finset.sum_fiberwise Finset.univ fun s => slotVertex Γ (![] : Fin 0 → _) (.inl s)]
  exact congrArg (· + _) (Finset.sum_subtype _ (fun v => by rw [Finset.mem_filter_univ]) fun v =>
    Multiset.replicate (2 * (Γ.genus v : ℕ) + N v - 2) (endPoint v.isRight)).symm

end IsAssembly

/-- A map of positive degree has a cover. -/
theorem pos_of_fixedGraph (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) : 0 < e := by
  obtain ⟨k, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Γ.degree_sum.trans_ne hd.ne')
  exact k.pos

/-- The branch points of the map with given curves at the vertices. -/
theorem branchPoints_glueMap (hd : 0 < d)
    (hpt : ∀ v, IsPoint Γ (![] : Fin 0 → _) v → ∃ s, slotVertex Γ (![] : Fin 0 → _) (.inl s) = v)
    (x : ∀ v, StableNodalCurve.Moduli (Γ.genus v) (numPoints Γ ![] v)) :
    StableMap.Moduli.branchPoints (glueMap hpt x : StableMap.Moduli g 0 d) =
      .replicate (∑ v, branchNumber Γ (.inl v)) ((0 : ℂ) : OnePoint ℂ) +
        .replicate (∑ v, branchNumber Γ (.inr v)) ∞ := by
  refine ((exists_isAssembly (N := numPoints Γ (![] : Fin 0 → _)) (fun _ hv => (if_neg hv).symm) hpt
    fun v => (x v).out).choose_spec.choose_spec.choose_spec.branchPoints_eq
      (pos_of_fixedGraph hd Γ)).trans ?_
  simp only [Fintype.sum_sum_type, ← Multiset.nsmul_singleton, Finset.sum_smul]
  rfl

/-- **The branch map at the fixed maps.** -/
theorem branchForm_glueMap {r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    (hpt : ∀ v, IsPoint Γ (![] : Fin 0 → _) v → ∃ s, slotVertex Γ (![] : Fin 0 → _) (.inl s) = v)
    (x : ∀ v, StableNodalCurve.Moduli (Γ.genus v) (numPoints Γ ![] v)) {j : Fin (r + 1)}
    (hj : ∑ v, branchNumber Γ (.inl v) = j) :
    StableMap.Moduli.branchForm hd hr (glueMap hpt x : StableMap.Moduli g 0 d) = .point j := by
  refine FormSpace.ofPoints_eq_point ((branchPoints_glueMap hd hpt x).trans ?_)
  have h := StableMap.Moduli.card_branchPoints hd (glueMap hpt x : StableMap.Moduli g 0 d)
  rw [branchPoints_glueMap hd hpt x, Multiset.card_add, Multiset.card_replicate,
    Multiset.card_replicate] at h
  rw [hj, show ∑ v, branchNumber Γ (.inr v) = r - j by omega]

end GromovWitten.FixedMaps
