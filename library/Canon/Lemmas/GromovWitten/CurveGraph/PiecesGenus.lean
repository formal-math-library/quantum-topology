/-
The genus formula for the parts of a map of a nodal curve.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Pieces
import Canon.Lemmas.RiemannSurface.SphereGenus

/-!
# The genus of a map with contracted parts and covers

The genus of a nodal curve with a map that contracts its components or has two ends on them is the
sum of those of its vertices and the number of cycles in the graph of its vertices and covers.

## Main results

* `GromovWitten.NodalMap.IsDissection.genus_eq`
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open GromovWitten.FixedMaps
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.NodalMap.IsDissection

variable {n : ℕ} {A : NodalCurve n} {T : Type*} {f : A.carrier → T} {P : Set T} {E : Type*}
  {j : E → OnePoint ℂ → A.carrier} (hD : IsDissection f P j)

include hD

/-- **The nodes at a vertex**: those between contracted components, and one for every cover that
ends there; at a vertex without contracted components there is one less. -/
theorem ncard_nodes_at [Finite E] (V : Vertex f P) [Decidable (Nonempty V.piece)] :
    {z ∈ A.nodePairs | ∀ x ∈ z, LiesAt f P x V}.ncard + (if Nonempty V.piece then 0 else 1) =
      V.inner.ncard + Nat.card {s : E × Bool // LiesAt f P (j s.1 (endPoint s.2)) V} := by
  split_ifs with h
  · obtain ⟨x₀⟩ := h
    choose y hy hn using fun s : {s : E × Bool // LiesAt f P (j s.1 (endPoint s.2)) V} =>
      hD.exists_mem_contracted s.2 x₀.2.2 x₀.2.1
    have hφ : Injective fun s : {s : E × Bool // LiesAt f P (j s.1 (endPoint s.2)) V} =>
        s(j s.1.1 (endPoint s.1.2), y s) := by
      intro s t hst
      rcases Sym2.eq_iff.1 hst with ⟨h, -⟩ | ⟨h, -⟩
      · exact Subtype.ext (hD.injective_ends h)
      · exact absurd (h ▸ hy t) (hD.cover_notMem_contracted _ _)
    have hU : {z ∈ A.nodePairs | ∀ x ∈ z, LiesAt f P x V} =
        Sym2.map Subtype.val '' V.inner ∪
          range fun s : {s : E × Bool // LiesAt f P (j s.1 (endPoint s.2)) V} =>
            s(j s.1.1 (endPoint s.1.2), y s) := by
      ext z
      constructor
      · rintro ⟨hz, hzv⟩
        by_cases hc : ∀ x ∈ z, x ∈ contracted f
        · induction z using Sym2.ind with
          | h x y =>
            exact .inl ⟨s(⟨x, hc x (Sym2.mem_mk_left x y), hzv x (Sym2.mem_mk_left x y)⟩,
              ⟨y, hc y (Sym2.mem_mk_right x y), hzv y (Sym2.mem_mk_right x y)⟩), hz, rfl⟩
        · push Not at hc
          obtain ⟨x, ⟨w, rfl⟩, hx⟩ := hc
          have hxv := hzv x (Sym2.mem_mk_left x w)
          obtain ⟨s, rfl⟩ := hD.exists_end hx hxv.1
          exact .inr ⟨⟨s, hxv⟩, congrArg (s(j s.1 (endPoint s.2), ·))
            (eq_of_mem_nodePairs_of_mem (hn _) hz)⟩
      · rintro (⟨z, hz, rfl⟩ | ⟨s, rfl⟩)
        · refine ⟨hz, fun x hx => ?_⟩
          obtain ⟨x, -, rfl⟩ := Sym2.mem_map.1 hx
          exact x.2.2
        · refine ⟨hn s, fun x hx => ?_⟩
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          exacts [s.2, hD.liesAt_of_mem_nodePairs s.2 (hn s)]
    rw [hU, add_zero, ncard_union_eq ?_ (V.finite_inner.image _) (finite_range _),
      ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ncard_range_of_injective hφ]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, -, rfl⟩ ⟨s, hs⟩
    obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 (hs.le (Sym2.mem_mk_left (j s.1.1 (endPoint s.1.2)) (y s)))
    exact hD.cover_notMem_contracted _ _ (hx.symm ▸ x.2.1)
  · have hV (x) (hx : LiesAt f P x V) : x ∉ contracted f := fun hc => h ⟨⟨x, hc, hx⟩⟩
    have hinner : V.inner = ∅ := eq_empty_of_forall_notMem fun z _ => by
      induction z using Sym2.ind with
      | h x y => exact h ⟨x⟩
    obtain ⟨x, hx⟩ := exists_liesAt V
    obtain ⟨s₀, rfl⟩ := hD.exists_end (hV x hx) hx.1
    have hiff {x} := hD.liesAt_iff (x := x) hx fun x hx' =>
      hV x (hD.liesAt_of_mem_nodePairs hx hx')
    rw [hinner, ncard_empty, zero_add]
    by_cases hs : ∃ y, s(j s₀.1 (endPoint s₀.2), y) ∈ A.nodePairs
    · obtain ⟨y, hy⟩ := hs
      have hyv := hD.liesAt_of_mem_nodePairs hx hy
      obtain ⟨t₀, rfl⟩ := hD.exists_end (hV y hyv) hyv.1
      have hst : s₀ ≠ t₀ := fun h => ne_of_mem_nodePairs hy (h ▸ rfl)
      have h1 : {z ∈ A.nodePairs | ∀ x ∈ z, LiesAt f P x V} =
          {s(j s₀.1 (endPoint s₀.2), j t₀.1 (endPoint t₀.2))} := by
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
      have h2 : {s : E × Bool | LiesAt f P (j s.1 (endPoint s.2)) V} = {s₀, t₀} := by
        ext s
        rw [mem_ofPred_eq, hiff, hD.injective_ends.eq_iff]
        refine or_congr_right ⟨fun h => hD.injective_ends (eq_of_mem_nodePairs_of_mem h hy), ?_⟩
        rintro rfl
        exact hy
      rw [h1, ncard_singleton]
      exact (ncard_pair hst).symm.trans ((congrArg ncard h2.symm).trans
        (Nat.card_coe_set_eq _).symm)
    · push Not at hs
      have h1 : {z ∈ A.nodePairs | ∀ x ∈ z, LiesAt f P x V} = ∅ := by
        refine eq_empty_of_forall_notMem fun z ⟨hz, hzv⟩ => ?_
        induction z using Sym2.ind with
        | h x y =>
          rcases hiff.1 (hzv x (Sym2.mem_mk_left x y)) with rfl | h
          exacts [hs _ hz, hs _ h]
      have h2 : {s : E × Bool | LiesAt f P (j s.1 (endPoint s.2)) V} = {s₀} := by
        ext s
        rw [mem_ofPred_eq, hiff, hD.injective_ends.eq_iff, or_iff_left (hs _)]
        rfl
      rw [h1, ncard_empty]
      exact (ncard_singleton _).symm.trans ((congrArg ncard h2.symm).trans
        (Nat.card_coe_set_eq _).symm)

/-- The components are those at the vertices and the covers. -/
theorem sum_genus_and_card {V : Type} [Fintype V] [Fintype E] (ν : V ≃ Vertex f P) :
    (∑ᶠ K : ConnectedComponents A.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) = ∑ v, ∑ᶠ K : ConnectedComponents
        (ν v).piece, Surface.genus {x // ConnectedComponents.mk x = K} ∧
      Nat.card (ConnectedComponents A.carrier) =
        (∑ v, Nat.card (ConnectedComponents (ν v).piece)) + Fintype.card E := by
  let W : V ⊕ E → TopologicalSpace.Opens A.carrier :=
    Sum.elim (fun v => (ν v).piece) fun k => ⟨range (j k), (hD.isOpenEmbedding k).isOpen_range⟩
  have hW (i) : IsOpenEmbedding (Subtype.val : W i → A.carrier) :=
    (W i).isOpen.isOpenEmbedding_subtypeVal
  have hcover (k) : (∑ᶠ K : ConnectedComponents (W (.inr k)),
      Surface.genus {x // ConnectedComponents.mk x = K}) = 0 ∧
        Nat.card (ConnectedComponents (W (.inr k))) = 1 := by
    have e : OnePoint ℂ ≃ₜ W (.inr k) := (hD.isOpenEmbedding k).isEmbedding.toHomeomorph
    have := e.surjective.connectedSpace e.continuous
    obtain ⟨h, h'⟩ := sum_genus_of_connected (X := W (.inr k))
    exact ⟨h.trans (genus_eq_zero_of_homeomorph e.symm), h'⟩
  have hfin : ∀ i, Finite (ConnectedComponents (W i)) := by
    rintro (v | k)
    · have : CompactSpace (W (.inl v)) := inferInstanceAs (CompactSpace (ν v).piece)
      have := ChartedSpace.locallyConnectedSpace ℂ (W (.inl v))
      infer_instance
    · exact Nat.finite_of_card_ne_zero ((hcover k).2.trans_ne one_ne_zero)
  have hb : Bijective fun p : Σ i, W i => (p.2 : A.carrier) := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨v | k, x, hx⟩ ⟨w | l, y, hy⟩ (rfl : x = y)
      · obtain rfl := ν.injective (hx.2.eq hy.2)
        rfl
      · obtain ⟨z, rfl⟩ := hy
        exact absurd hx.1 (hD.cover_notMem_contracted _ _)
      · obtain ⟨z, rfl⟩ := hx
        exact absurd hy.1 (hD.cover_notMem_contracted _ _)
      · obtain ⟨z, rfl⟩ := hx
        obtain ⟨w, hw⟩ := hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hD.injective (a₁ := (l, w)) (a₂ := (k, z)) hw)
        rfl
    · by_cases hx : x ∈ contracted f
      · obtain ⟨v, hv⟩ := ν.surjective (Quot.mk _ ⟨x, hD.mem_of_contracted x hx⟩)
        exact ⟨⟨.inl v, x, hx, hD.mem_of_contracted x hx, hv.symm⟩, rfl⟩
      · obtain ⟨k, z, rfl⟩ := hD.exists_cover x hx
        exact ⟨⟨.inr k, _, z, rfl⟩, rfl⟩
  obtain ⟨h1, h2⟩ := sum_genus_and_card_of_partition hW hb
  refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> rw [Fintype.sum_sum_type]
  · rw [Finset.sum_eq_zero fun k _ => (hcover k).1]
    rfl
  · rw [Finset.sum_congr rfl fun k _ => (hcover k).2, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
    rfl

/-- **The genus formula.** -/
theorem genus_eq {V : Type} [Fintype V] [Fintype E] (ν : V ≃ Vertex f P) {g : ℕ}
    (hg : (∑ᶠ K : ConnectedComponents A.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + A.nodes + 1 =
        g + Nat.card (ConnectedComponents A.carrier)) :
    (∑ v, (ν v).genus) + Fintype.card E + 1 = g + Fintype.card V := by
  classical
  have hlies (x) (hx : f x ∈ P) : ∃ v, LiesAt f P x (ν v) :=
    (ν.surjective (Quot.mk _ ⟨x, hx⟩)).imp fun v hv => ⟨hx, hv.symm⟩
  have hnodes : ∑ v, {z ∈ A.nodePairs | ∀ x ∈ z, LiesAt f P x (ν v)}.ncard = A.nodes := by
    rw [← finsum_eq_sum_of_fintype, ← ncard_iUnion_of_finite
      (fun v => (finite_range _).subset fun z hz => hz.1) fun v w hvw =>
        disjoint_left.2 fun z hz hz' => ?_, ← A.ncard_nodePairs_eq]
    · refine congrArg ncard (Subset.antisymm (iUnion_subset fun v z hz => hz.1) fun z hz => ?_)
      induction z using Sym2.ind with
      | h x y =>
        obtain ⟨v, hv⟩ := hlies x (hD.mem_of_special x (.inl
          (A.mem_branchSet_iff_exists_pair.2 ⟨_, hz, Sym2.mem_mk_left x y⟩)))
        refine mem_iUnion.2 ⟨v, hz, fun u hu => ?_⟩
        rcases Sym2.mem_iff.1 hu with rfl | rfl
        exacts [hv, hD.liesAt_of_mem_nodePairs hv hz]
    · induction z using Sym2.ind with
      | h x y =>
        exact hvw (ν.injective ((hz.2 x (Sym2.mem_mk_left x y)).eq
          (hz'.2 x (Sym2.mem_mk_left x y))))
  have hends : ∑ v, Nat.card {s : E × Bool // LiesAt f P (j s.1 (endPoint s.2)) (ν v)} =
      Fintype.card E * 2 := by
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.ofBijective (fun p => p.2.1) ⟨?_, fun s =>
      let ⟨v, hv⟩ := hlies _ (hD.end_mem s); ⟨⟨v, s, hv⟩, rfl⟩⟩)]
    · simp
    · rintro ⟨v, s, hs⟩ ⟨w, t, ht⟩ (rfl : s = t)
      obtain rfl := ν.injective (hs.eq ht)
      rfl
  have hparts := hD.sum_genus_and_card ν
  have h1 := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hD.ncard_nodes_at (ν v)
  have h2 := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hD.genus_add_card (V := ν v)
  have h3 : ∑ v, (if Nonempty (ν v).piece then 0 else 1) +
      ∑ v, (if Nonempty (ν v).piece then 1 else 0) = Fintype.card V := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => 1) fun v _ => by
      split_ifs <;> rfl]
    simp
  simp only [Finset.sum_add_distrib, hnodes, hends] at h1 h2
  rw [hparts.1, hparts.2] at hg
  omega

end GromovWitten.NodalMap.IsDissection
