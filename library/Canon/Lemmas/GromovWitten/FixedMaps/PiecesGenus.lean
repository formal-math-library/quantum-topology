/-
The genus formula for the parts of a stable map that the circle fixes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Pieces
import Canon.Lemmas.RiemannSurface.SphereGenus

/-!
# The genus of a fixed map

The genus of a fixed map is the sum of those of its vertices and the number of cycles in the graph
of its vertices and covers.

## Main results

* `GromovWitten.FixedMaps.Dissection.genus_eq`
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.Dissection

variable {g n d a b e : ℕ} {f : StableMap g n d} {ν : f.Numbering a b e} (D : Dissection ν)

/-- **The nodes at a vertex**: those between contracted components, and one for every cover that
ends there; at a vertex without contracted components there is one less. -/
theorem ncard_nodes_at (v : Fin a ⊕ Fin b) [Decidable (Nonempty (ν.piece v))] :
    {z ∈ f.curve.nodePairs | ∀ x ∈ z, f.LiesAt x (ν.vertex v)}.ncard +
        (if Nonempty (ν.piece v) then 0 else 1) =
      (ν.inner v).ncard + Nat.card {s // f.LiesAt (D.pole s) (ν.vertex v)} := by
  split_ifs with h
  · obtain ⟨x₀⟩ := h
    choose y hy hn using fun s : {s // f.LiesAt (D.pole s) (ν.vertex v)} =>
      D.exists_mem_contracted s.2 x₀.2.2 x₀.2.1
    have hφ : Injective fun s : {s // f.LiesAt (D.pole s) (ν.vertex v)} => s(D.pole s, y s) := by
      intro s t hst
      rcases Sym2.eq_iff.1 hst with ⟨h, -⟩ | ⟨h, -⟩
      · exact Subtype.ext (D.injective_pole h)
      · exact absurd (h ▸ hy t) (D.cover_notMem_contracted _ _)
    have hU : {z ∈ f.curve.nodePairs | ∀ x ∈ z, f.LiesAt x (ν.vertex v)} =
        Sym2.map Subtype.val '' ν.inner v ∪
          range fun s : {s // f.LiesAt (D.pole s) (ν.vertex v)} => s(D.pole s, y s) := by
      ext z
      constructor
      · rintro ⟨hz, hzv⟩
        by_cases hc : ∀ x ∈ z, x ∈ f.contracted
        · induction z using Sym2.ind with
          | h x y =>
            exact .inl ⟨s(⟨x, hc x (Sym2.mem_mk_left x y), hzv x (Sym2.mem_mk_left x y)⟩,
              ⟨y, hc y (Sym2.mem_mk_right x y), hzv y (Sym2.mem_mk_right x y)⟩), hz, rfl⟩
        · push Not at hc
          obtain ⟨x, ⟨w, rfl⟩, hx⟩ := hc
          have hxv := hzv x (Sym2.mem_mk_left x w)
          obtain ⟨k, rfl⟩ := D.exists_pole hx hxv.1
          exact .inr ⟨⟨_, hxv⟩, congrArg (s(D.pole _, ·)) (eq_of_mem_nodePairs_of_mem (hn _) hz)⟩
      · rintro (⟨z, hz, rfl⟩ | ⟨s, rfl⟩)
        · refine ⟨hz, fun x hx => ?_⟩
          obtain ⟨x, -, rfl⟩ := Sym2.mem_map.1 hx
          exact x.2.2
        · refine ⟨hn s, fun x hx => ?_⟩
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          exacts [s.2, s.2.of_mem_nodePairs (hn s)]
    rw [hU, add_zero, ncard_union_eq ?_ ((ν.finite_inner v).image _) (finite_range _),
      ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ncard_range_of_injective hφ]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, -, rfl⟩ ⟨s, hs⟩
    obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 (hs.le (Sym2.mem_mk_left (D.pole s) (y s)))
    exact D.cover_notMem_contracted _ _ (hx.symm ▸ x.2.1)
  · have hV (x) (hx : f.LiesAt x (ν.vertex v)) : x ∉ f.contracted := fun hc => h ⟨⟨x, hc, hx⟩⟩
    have hinner : ν.inner v = ∅ := eq_empty_of_forall_notMem fun z _ => by
      induction z using Sym2.ind with
      | h x y => exact h ⟨x⟩
    obtain ⟨x, hx⟩ := StableMap.exists_liesAt (ν.vertex v)
    obtain ⟨k, rfl⟩ := D.exists_pole (hV x hx) hx.1
    have hiff {x} := D.liesAt_iff (x := x) hx fun x hx' => hV x (hx.of_mem_nodePairs hx')
    rw [hinner, ncard_empty, zero_add]
    by_cases hs : ∃ y, s(D.pole (k, v.isRight), y) ∈ f.curve.nodePairs
    · obtain ⟨y, hy⟩ := hs
      have hyv := hx.of_mem_nodePairs hy
      obtain ⟨l, rfl⟩ := D.exists_pole (hV y hyv) hyv.1
      have hkl : (k, v.isRight) ≠ (l, v.isRight) := fun h =>
        ne_of_mem_nodePairs hy (congrArg D.pole h)
      have h1 : {z ∈ f.curve.nodePairs | ∀ x ∈ z, f.LiesAt x (ν.vertex v)} =
          {s(D.pole (k, v.isRight), D.pole (l, v.isRight))} := by
        ext z
        constructor
        · rintro ⟨hz, hzv⟩
          induction z using Sym2.ind with
          | h x y =>
            rcases hiff.1 (hzv x (Sym2.mem_mk_left x y)) with rfl | h
            · rw [eq_of_mem_nodePairs_of_mem hz hy, mem_singleton_iff]
            · obtain rfl := eq_of_mem_nodePairs_of_mem h hy
              rw [eq_of_mem_nodePairs_of_mem hz (Sym2.eq_swap ▸ h), mem_singleton_iff, Sym2.eq_swap]
        · rintro rfl
          refine ⟨hy, fun x hx' => ?_⟩
          rcases Sym2.mem_iff.1 hx' with rfl | rfl
          exacts [hx, hyv]
      have h2 : {s | f.LiesAt (D.pole s) (ν.vertex v)} = {(k, v.isRight), (l, v.isRight)} := by
        ext s
        rw [mem_ofPred_eq, hiff, D.injective_pole.eq_iff]
        refine or_congr_right ⟨fun h => D.injective_pole (eq_of_mem_nodePairs_of_mem h hy), ?_⟩
        rintro rfl
        exact hy
      rw [h1, ncard_singleton]
      exact (ncard_pair hkl).symm.trans ((congrArg ncard h2.symm).trans
        (Nat.card_coe_set_eq _).symm)
    · push Not at hs
      have h1 : {z ∈ f.curve.nodePairs | ∀ x ∈ z, f.LiesAt x (ν.vertex v)} = ∅ := by
        refine eq_empty_of_forall_notMem fun z ⟨hz, hzv⟩ => ?_
        induction z using Sym2.ind with
        | h x y =>
          rcases hiff.1 (hzv x (Sym2.mem_mk_left x y)) with rfl | h
          exacts [hs _ hz, hs _ h]
      have h2 : {s | f.LiesAt (D.pole s) (ν.vertex v)} = {(k, v.isRight)} := by
        ext s
        rw [mem_ofPred_eq, hiff, D.injective_pole.eq_iff, or_iff_left (hs _)]
        rfl
      rw [h1, ncard_empty]
      exact (ncard_singleton _).symm.trans ((congrArg ncard h2.symm).trans
        (Nat.card_coe_set_eq _).symm)

/-- The special points and the contracted components of a fixed map lie over `0` and `∞`. -/
theorem exists_toFun_eq_endPoint (hf : f.toModuli ∈ fixedLocus g n d) {x : f.curve.carrier}
    (hx : x ∈ f.curve.specialSet ∨ x ∈ f.contracted) : ∃ s, f.toFun x = endPoint s := by
  rcases hx.elim (StableMap.toFun_eq_of_mem_specialSet hf) (StableMap.toFun_eq_of_contracted hf)
    with h | h
  exacts [⟨false, h⟩, ⟨true, h⟩]

include D in
/-- The components are those at the vertices and the covers. -/
theorem sum_genus_and_card (hf : f.toModuli ∈ fixedLocus g n d) :
    (∑ᶠ K : ConnectedComponents f.curve.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) = ∑ v, ∑ᶠ K : ConnectedComponents
        (ν.piece v), Surface.genus {x // ConnectedComponents.mk x = K} ∧
      Nat.card (ConnectedComponents f.curve.carrier) =
        (∑ v, Nat.card (ConnectedComponents (ν.piece v))) + e := by
  let W : (Fin a ⊕ Fin b) ⊕ Fin e → TopologicalSpace.Opens f.curve.carrier :=
    Sum.elim ν.piece fun k => ⟨range (D.cover k), (D.cover_spec k).2.1.isOpen_range⟩
  have hW (i) : IsOpenEmbedding (Subtype.val : W i → f.curve.carrier) :=
    (W i).isOpen.isOpenEmbedding_subtypeVal
  have hcover (k) : (∑ᶠ K : ConnectedComponents (W (.inr k)),
      Surface.genus {x // ConnectedComponents.mk x = K}) = 0 ∧
        Nat.card (ConnectedComponents (W (.inr k))) = 1 := by
    have e : OnePoint ℂ ≃ₜ W (.inr k) := (D.cover_spec k).2.1.isEmbedding.toHomeomorph
    have := e.surjective.connectedSpace e.continuous
    obtain ⟨h, h'⟩ := sum_genus_of_connected (X := W (.inr k))
    exact ⟨h.trans (genus_eq_zero_of_homeomorph e.symm), h'⟩
  have hfin : ∀ i, Finite (ConnectedComponents (W i)) := by
    rintro (v | k)
    · have : CompactSpace (W (.inl v)) := inferInstanceAs (CompactSpace (ν.piece v))
      have := ChartedSpace.locallyConnectedSpace ℂ (W (.inl v))
      infer_instance
    · exact Nat.finite_of_card_ne_zero ((hcover k).2.trans_ne one_ne_zero)
  have hb : Bijective fun p : Σ i, W i => (p.2 : f.curve.carrier) := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨v | k, x, hx⟩ ⟨w | l, y, hy⟩ (rfl : x = y)
      · obtain rfl := ν.eq_of_liesAt_vertex hx.2 hy.2
        rfl
      · obtain ⟨z, rfl⟩ := hy
        exact absurd hx.1 (D.cover_notMem_contracted _ _)
      · obtain ⟨z, rfl⟩ := hx
        exact absurd hy.1 (D.cover_notMem_contracted _ _)
      · obtain ⟨z, rfl⟩ := hx
        obtain ⟨w, hw⟩ := hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (D.injective_cover (a₁ := (l, w)) (a₂ := (k, z)) hw)
        rfl
    · by_cases hx : x ∈ f.contracted
      · obtain ⟨s, hs⟩ := exists_toFun_eq_endPoint hf (.inr hx)
        obtain ⟨v, -, hv⟩ := ν.exists_liesAt_vertex hs
        exact ⟨⟨.inl v, x, hx, hv⟩, rfl⟩
      · obtain ⟨k, z, rfl⟩ := D.exists_cover hx
        exact ⟨⟨.inr k, _, z, rfl⟩, rfl⟩
  obtain ⟨h1, h2⟩ := sum_genus_and_card_of_partition hW hb
  refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> rw [Fintype.sum_sum_type]
  · rw [Finset.sum_eq_zero fun k _ => (hcover k).1]
    rfl
  · rw [Finset.sum_congr rfl fun k _ => (hcover k).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    rfl

include D in
/-- **The genus formula.** -/
theorem genus_eq (hf : f.toModuli ∈ fixedLocus g n d) : (∑ v, ν.genus v) + e + 1 = g + a + b := by
  classical
  have hnodes : ∑ v, {z ∈ f.curve.nodePairs | ∀ x ∈ z, f.LiesAt x (ν.vertex v)}.ncard =
      f.curve.nodes := by
    rw [← finsum_eq_sum_of_fintype, ← ncard_iUnion_of_finite
      (fun v => (finite_range _).subset fun z hz => hz.1) fun v w hvw =>
        disjoint_left.2 fun z hz hz' => ?_, ← f.curve.ncard_nodePairs_eq]
    · refine congrArg ncard (Subset.antisymm (iUnion_subset fun v z hz => hz.1) fun z hz => ?_)
      induction z using Sym2.ind with
      | h x y =>
        obtain ⟨s, hs⟩ := exists_toFun_eq_endPoint hf (.inl (.inl
          (f.curve.mem_branchSet_iff_exists_pair.2 ⟨_, hz, Sym2.mem_mk_left x y⟩)))
        obtain ⟨v, -, hv⟩ := ν.exists_liesAt_vertex hs
        refine mem_iUnion.2 ⟨v, hz, fun u hu => ?_⟩
        rcases Sym2.mem_iff.1 hu with rfl | rfl
        exacts [hv, hv.of_mem_nodePairs hz]
    · induction z using Sym2.ind with
      | h x y =>
        exact hvw (ν.eq_of_liesAt_vertex (hz.2 x (Sym2.mem_mk_left x y))
          (hz'.2 x (Sym2.mem_mk_left x y)))
  have hpoles : ∑ v, Nat.card {s // f.LiesAt (D.pole s) (ν.vertex v)} = e * 2 := by
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.ofBijective (fun p => p.2.1) ⟨?_, fun s =>
      ⟨⟨_, s, D.liesAt_pole s⟩, rfl⟩⟩)]
    · simp
    · rintro ⟨v, s, hs⟩ ⟨w, t, ht⟩ (rfl : s = t)
      obtain rfl := ν.eq_of_liesAt_vertex hs ht
      rfl
  have hparts := D.sum_genus_and_card hf
  have h1 := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => D.ncard_nodes_at v
  have h2 := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => D.genus_add_card (v := v)
  have h3 : ∑ v, (if Nonempty (ν.piece v) then 0 else 1) +
      ∑ v, (if Nonempty (ν.piece v) then 1 else 0) = a + b := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => 1) fun v _ => by
      split_ifs <;> rfl]
    simp
  simp only [Finset.sum_add_distrib, hnodes, hpoles] at h1 h2
  have h4 := f.genus_eq
  rw [hparts.1, hparts.2] at h4
  omega

end GromovWitten.FixedMaps.Dissection
