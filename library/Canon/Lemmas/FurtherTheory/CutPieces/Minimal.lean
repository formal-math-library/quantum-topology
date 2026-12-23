/-
Families of cuts of a closed surface into planar pieces, none of which can be left out.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.Annuli
import Canon.Lemmas.FurtherTheory.CutPieces.OpenPieces
import Canon.Lemmas.FurtherTheory.CutPieces.Planarity

/-!
# Minimal families of cuts

On a closed surface of genus `g` the two descriptions of a minimal cut system agree: a finite family
of disjoint curves which leaves planar pieces, none of them superfluous, is the same as `g` disjoint
curves which together do not separate.

## Main results

* `FurtherTheory.CutPieces.exists_isOfType_compl`: the complement of `k` disjoint curves which
  together do not separate has genus `g - k` and `2 k` ends.
* `FurtherTheory.CutPieces.isConnected_compl_and_ncard_eq`: a family of disjoint curves which leaves
  planar pieces, none of them superfluous, has `g` members and does not separate.
-/

open Set Function Topology

noncomputable section

namespace FurtherTheory.CutPieces

open Surface

/-- The connected components of a disjoint union of open connected sets are these sets. -/
theorem connectedComponentIn_iUnion {S J : Type*} [TopologicalSpace S] {K : J → Set S}
    (hK : ∀ j, IsOpen (K j)) (hd : Pairwise (Disjoint on K)) {j : J} (hc : IsPreconnected (K j))
    {x : S} (hx : x ∈ K j) : connectedComponentIn (⋃ j, K j) x = K j := by
  refine subset_antisymm ?_ (hc.subset_connectedComponentIn hx (subset_iUnion K j))
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hK j)
    (isOpen_iUnion fun i : {i // i ≠ j} => hK i) ?_ (fun y hy => ?_)
    ⟨x, mem_connectedComponentIn (mem_iUnion.2 ⟨j, hx⟩), hx⟩
  · exact disjoint_iUnion_right.2 fun i => hd i.2.symm
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hi)
    · exact Or.inr (mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩)

/-- A connected set in a disjoint union of open sets lies in one of them. -/
theorem exists_subset_of_isPreconnected {S J : Type*} [TopologicalSpace S] {K : J → Set S}
    (hK : ∀ j, IsOpen (K j)) (hd : Pairwise (Disjoint on K)) {A : Set S} (hA : IsConnected A)
    (hAK : A ⊆ ⋃ j, K j) : ∃ j, A ⊆ K j := by
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hAK hx)
  refine ⟨j, hA.isPreconnected.subset_left_of_subset_union (hK j)
    (isOpen_iUnion fun i : {i // i ≠ j} => hK i) ?_ (fun y hy => ?_) ⟨x, hx, hj⟩⟩
  · exact disjoint_iUnion_right.2 fun i => hd i.2.symm
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hAK hy)
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hi)
    · exact Or.inr (mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩)

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- **Cutting without separating.**  The complement of `k` disjoint simple closed curves in a closed
surface of genus `g`, if connected, has genus `g - k` and `2 k` ends. -/
theorem exists_isOfType_compl (hS : IsOfType S g 0 0) {ι : Type*} [Finite ι] {c : ι → Set S}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hd : Pairwise (Disjoint on c))
    (hU : IsConnected (⋃ i, c i)ᶜ) :
    ∃ h, h + Nat.card ι = g ∧ IsOfType ↥(⋃ i, c i)ᶜ h 0 (2 * Nat.card ι) := by
  obtain ⟨b, hb, hbd, hbc⟩ := exists_annuli hS hc hd
  obtain ⟨J, hJ, K, h, n, hK, hKd, hKu, hKt, hn, hh⟩ := exists_pieces hS hb hbd
  simp only [hbc] at hKu
  obtain ⟨j, hj⟩ := exists_subset_of_isPreconnected hK hKd hU hKu.ge
  have hjK : K j = (⋃ i, c i)ᶜ := subset_antisymm (hKu ▸ subset_iUnion K j) hj
  have hone : ∀ i, i = j := fun i => by
    by_contra hij
    obtain ⟨x, hx⟩ : (K i).Nonempty := by
      have := (hKt i).connectedSpace
      exact nonempty_coe_sort.1 inferInstance
    exact disjoint_left.1 (hKd hij) hx (hj (hKu ▸ mem_iUnion.2 ⟨i, hx⟩))
  rw [Fintype.sum_eq_single j fun i hi => absurd (hone i) hi] at hn hh
  exact ⟨h j, by omega, hn ▸ hjK ▸ hKt j⟩

/-- **Planar pieces without superfluous cuts.**  A finite family of disjoint simple closed curves in
a closed surface of genus `g` which leaves planar pieces, and does so no more when any one of them
is left out, consists of `g` curves whose complement is connected. -/
theorem isConnected_compl_and_ncard_eq (hS : IsOfType S g 0 0) {C : Set (Set S)} (hC : C.Finite)
    (hc : ∀ c ∈ C, IsSimpleClosedCurve c) (hd : C.Pairwise Disjoint)
    (hp : ∀ x ∈ (⋃₀ C)ᶜ, ∃ f : connectedComponentIn (⋃₀ C)ᶜ x →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f)
    (hmin : ∀ c ∈ C, ¬ ∀ x ∈ (⋃₀ (C \ {c}))ᶜ, ∃ f : connectedComponentIn (⋃₀ (C \ {c}))ᶜ x →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) :
    IsConnected (⋃₀ C)ᶜ ∧ C.ncard = g := by
  classical
  have : Finite C := hC
  have hSc : ConnectedSpace S := hS.connectedSpace
  obtain ⟨b, hb, hbd, hbc⟩ := exists_annuli hS (c := fun c : C => (c : Set S))
    (fun c => hc c c.2) fun c d hcd => hd c.2 d.2 fun h => hcd (Subtype.ext h)
  obtain ⟨J, hJ, K, h, n, hK, hKd, hKu, hKt, hn, hh⟩ := exists_pieces hS hb hbd
  simp only [hbc] at hKu
  have hCu : ⋃ j, K j = (⋃₀ C)ᶜ := by rw [hKu, sUnion_eq_iUnion]
  have hKc : ∀ j, IsConnected (K j) := fun j =>
    isConnected_iff_connectedSpace.2 (hKt j).connectedSpace
  -- all pieces have genus zero, so their number is `1 - g + k`
  have h0 : ∀ j, h j = 0 := fun j => by
    obtain ⟨x, hx⟩ := (hKc j).nonempty
    have h1 := hp x (hCu ▸ mem_iUnion.2 ⟨j, hx⟩)
    rw [← hCu, connectedComponentIn_iUnion hK hKd (hKc j).isPreconnected hx] at h1
    exact (exists_isEmbedding_sphere_iff (hKt j)).1 h1
  simp only [h0, Nat.cast_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hh
  -- the two sides of a cut lie in pieces
  have hbK : ∀ (c : C) (q : Circle × ℝ), b c q ∈ ⋃ j, K j ↔ q.2 ≠ 0 := fun c q => by
    rw [hKu, mem_compl_iff, not_iff_not, mem_iUnion]
    constructor
    · rintro ⟨d, hd'⟩
      rw [← hbc] at hd'
      obtain ⟨z, hz⟩ := hd'
      obtain rfl : d = c := by
        by_contra hne
        exact disjoint_left.1 (hbd hne) ⟨_, hz⟩ ⟨q, rfl⟩
      rw [← (hb d).injective hz]
    · exact fun h => ⟨c, hbc c ▸ ⟨q.1, congrArg (b c) (Prod.ext rfl h.symm)⟩⟩
  have hside : ∀ (c : C) (T : Set ℝ), IsConnected T → (0 : ℝ) ∉ T →
      ∃ j, b c '' (univ ×ˢ T) ⊆ K j := fun c T hT hT0 =>
    exists_subset_of_isPreconnected hK hKd
      ((isConnected_univ.prod hT).image _ (hb c).continuous.continuousOn) (by
        rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
        exact (hbK c q).2 fun h => hT0 (h ▸ hq))
  choose p hpK using fun c => hside c (Ioi 0) isConnected_Ioi self_notMem_Ioi
  choose m hmK using fun c => hside c (Iio 0) isConnected_Iio self_notMem_Iio
  have hrange : ∀ c : C, (c : Set S) ⊆ range (b c) := fun c => by
    rw [← hbc c]
    rintro _ ⟨z, rfl⟩
    exact mem_range_self _
  have hside' : ∀ c q, b c q ∈ ⋃ j, K j → p c = m c → b c q ∈ K (p c) := fun c q hq hpm => by
    rcases ((hbK c q).1 hq).lt_or_gt with h | h
    · exact hpm ▸ hmK c ⟨q, ⟨mem_univ _, h⟩, rfl⟩
    · exact hpK c ⟨q, ⟨mem_univ _, h⟩, rfl⟩
  -- a cut between two pieces would be superfluous
  have hpm : ∀ c, p c = m c := by
    intro c
    by_contra hne
    refine hmin c c.2 ?_
    obtain ⟨J', hJ', K', h', n', hK', hKd', hKu', hKt', -, hh'⟩ := exists_pieces hS
      (ι := {d : C // d ≠ c}) (b := fun d => b d) (fun d => hb d)
      fun d e hde => hbd fun h => hde (Subtype.ext h)
    have hCu' : ⋃ j, K' j = (⋃₀ (C \ {(c : Set S)}))ᶜ := by
      rw [hKu']
      refine congrArg compl (Set.ext fun x => ?_)
      simp only [hbc, mem_iUnion, mem_sUnion]
      exact ⟨fun ⟨d, hd⟩ => ⟨d.1, ⟨d.1.2, fun h => d.2 (Subtype.ext h)⟩, hd⟩,
        fun ⟨d, hd, hx⟩ => ⟨⟨⟨d, hd.1⟩, fun h => hd.2 (congrArg Subtype.val h)⟩, hx⟩⟩
    have hKc' : ∀ j, IsConnected (K' j) := fun j =>
      isConnected_iff_connectedSpace.2 (hKt' j).connectedSpace
    choose φ hφ using fun j => exists_subset_of_isPreconnected hK' hKd' (hKc j)
      ((subset_iUnion K j).trans (by
        rw [hCu, hCu', compl_subset_compl]
        exact sUnion_mono sdiff_subset))
    have huniq : ∀ {i j x}, x ∈ K' i → x ∈ K' j → i = j := fun {i j x} hi hj => by
      by_contra hij
      exact disjoint_left.1 (hKd' hij) hi hj
    obtain ⟨q, hq⟩ := exists_subset_of_isPreconnected hK' hKd' (A := range (b c))
      (isConnected_range (hb c).continuous) (by
        rw [hKu']
        rintro _ ⟨y, rfl⟩ hy
        obtain ⟨d, z, hz⟩ := mem_iUnion.1 hy
        exact disjoint_left.1 (hbd d.2) ⟨_, hz⟩ ⟨y, rfl⟩)
    have hp' : φ (p c) = q := huniq
      (hφ _ (hpK c ⟨(1, 1), ⟨mem_univ _, mem_Ioi.2 one_pos⟩, rfl⟩)) (hq ⟨_, rfl⟩)
    have hm' : φ (m c) = q := huniq
      (hφ _ (hmK c ⟨(1, -1), ⟨mem_univ _, mem_Iio.2 neg_one_lt_zero⟩, rfl⟩)) (hq ⟨_, rfl⟩)
    have hφs : Surjective φ := fun j' => by
      obtain ⟨x, hx⟩ := (hKc' j').nonempty
      by_cases hxK : x ∈ ⋃ j, K j
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hxK
        exact ⟨j, huniq (hφ j hj) hx⟩
      · refine ⟨p c, hp'.trans (huniq (hq (hrange c ?_)) hx)⟩
        have hx' : x ∈ ⋃ j, K' j := mem_iUnion.2 ⟨j', hx⟩
        rw [hCu'] at hx'
        rw [hCu, mem_compl_iff, not_not] at hxK
        obtain ⟨d, hd, hxd⟩ := hxK
        by_cases hdc : d = c
        · exact hdc ▸ hxd
        · exact absurd ⟨d, ⟨hd, hdc⟩, hxd⟩ hx'
    have hlt : Fintype.card J' < Fintype.card J :=
      Fintype.card_lt_of_surjective_not_injective φ hφs fun h => hne (h (hp'.trans hm'.symm))
    have hcard : Nat.card {d : C // d ≠ c} + 1 = Nat.card C := by
      rw [← Finite.card_option]
      exact Nat.card_congr (Equiv.optionSubtypeNe c)
    have h0' : ∀ j, h' j = 0 := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum] at hh'
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh'
      have h1 : ∑ j, h' j = 0 := by omega
      exact fun j => Finset.sum_eq_zero_iff.1 h1 j (Finset.mem_univ j)
    intro x hx
    rw [← hCu'] at hx ⊢
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    rw [connectedComponentIn_iUnion hK' hKd' (hKc' j).isPreconnected hj]
    exact (exists_isEmbedding_sphere_iff (hKt' j)).2 (h0' j)
  -- so there is only one piece
  let V : J → Set S := fun j => K j ∪ ⋃ c : {c : C // p c = j}, range (b c)
  have hKV : ∀ {i c}, p c ≠ i → Disjoint (K i) (range (b c)) := fun {i c} hi =>
    disjoint_left.2 fun x hx ⟨q, hq⟩ => disjoint_left.1 (hKd hi)
      (hside' c q (hq ▸ mem_iUnion.2 ⟨i, hx⟩) (hpm c)) (hq ▸ hx)
  obtain ⟨j, hj⟩ : ∃ j, univ ⊆ V j := by
    refine exists_subset_of_isPreconnected (K := V) (fun j => ?_) (fun i j hij => ?_)
      isConnected_univ fun x _ => ?_
    · exact (hK j).union (isOpen_iUnion fun c => (hb c).isOpen_range)
    · refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hKd hij, ?_⟩,
        disjoint_union_right.2 ⟨?_, ?_⟩⟩
      · exact disjoint_iUnion_right.2 fun c => hKV fun h => hij (h.symm.trans c.2)
      · exact disjoint_iUnion_left.2 fun c => (hKV fun h => hij (c.2.symm.trans h)).symm
      · exact disjoint_iUnion_left.2 fun c => disjoint_iUnion_right.2 fun d =>
          hbd fun h => hij (c.2.symm.trans ((congrArg p h).trans d.2))
    · by_cases hx : x ∈ ⋃ j, K j
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨j, Or.inl hj⟩
      · rw [hCu, mem_compl_iff, not_not] at hx
        obtain ⟨c, hc, hxc⟩ := hx
        exact mem_iUnion.2 ⟨p ⟨c, hc⟩, Or.inr (mem_iUnion.2 ⟨⟨⟨c, hc⟩, rfl⟩, hrange ⟨c, hc⟩ hxc⟩)⟩
  have hone : ∀ i, i = j := fun i => by
    by_contra hij
    obtain ⟨x, hx⟩ := (hKc i).nonempty
    rcases hj (mem_univ x) with h | h
    · exact disjoint_left.1 (hKd hij) hx h
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hKV fun h => hij (h.symm.trans c.2)) hx hc
  have hJ1 : Fintype.card J = 1 := Fintype.card_eq_one_iff.2 ⟨j, hone⟩
  refine ⟨?_, ?_⟩
  · rw [← hCu, subset_antisymm (iUnion_subset fun i => hone i ▸ subset_rfl) (subset_iUnion K j)]
    exact hKc j
  · rw [← Nat.card_coe_set_eq]
    omega

/-- **Minimal families of cuts.**  A finite family of disjoint simple closed curves in a closed
surface of genus `g` leaves planar pieces, and does so no more when any one of them is left out, if
and only if it consists of `g` curves whose complement is connected. -/
theorem planar_and_minimal_iff (hS : IsOfType S g 0 0) {C : Set (Set S)} (hC : C.Finite)
    (hc : ∀ c ∈ C, IsSimpleClosedCurve c) (hd : C.Pairwise Disjoint) :
    ((∀ x ∈ (⋃₀ C)ᶜ, ∃ f : connectedComponentIn (⋃₀ C)ᶜ x →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) ∧
      ∀ c ∈ C, ¬ ∀ x ∈ (⋃₀ (C \ {c}))ᶜ, ∃ f : connectedComponentIn (⋃₀ (C \ {c}))ᶜ x →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) ↔
      IsConnected (⋃₀ C)ᶜ ∧ C.ncard = g := by
  refine ⟨fun h => isConnected_compl_and_ncard_eq hS hC hc hd h.1 h.2, fun ⟨hU, hg⟩ => ?_⟩
  have : Finite C := hC
  have hc' : ∀ c : C, IsSimpleClosedCurve (c : Set S) := fun c => hc c c.2
  have hd' : Pairwise (Disjoint on fun c : C => (c : Set S)) := fun c d hcd =>
    hd c.2 d.2 fun h => hcd (Subtype.ext h)
  rw [sUnion_eq_iUnion] at hU
  constructor
  · intro x hx
    obtain ⟨h, hh, hT⟩ := exists_isOfType_compl hS hc' hd' hU
    rw [Nat.card_coe_set_eq, hg] at hh
    rw [sUnion_eq_iUnion] at hx ⊢
    rw [hU.isPreconnected.connectedComponentIn hx]
    exact (exists_isEmbedding_sphere_iff hT).2 (by omega)
  · intro c hcC hp
    have := hS.t2Space
    obtain ⟨hopen, hin, hpre, he⟩ := isPreconnected_compl_iUnion_ne hS.isPlanarAt hc' hd'
      hU.isPreconnected ⟨c, hcC⟩
    have hK : (⋃ d ∈ {d : C | d ≠ ⟨c, hcC⟩}, (d : Set S)) = ⋃₀ (C \ {c}) := by
      ext x
      simp only [mem_iUnion, mem_sUnion, exists_prop]
      exact ⟨fun ⟨d, hd, hx⟩ => ⟨d, ⟨d.2, fun h => hd (Subtype.ext h)⟩, hx⟩,
        fun ⟨d, hd, hx⟩ => ⟨⟨d, hd.1⟩, fun h => hd.2 (congrArg Subtype.val h), hx⟩⟩
    rw [hK] at hopen hin hpre he
    obtain ⟨γ, -, hγ⟩ := hc c hcC
    have hx : γ 1 ∈ (⋃₀ (C \ {c}))ᶜ := hin (hγ ▸ mem_range_self 1)
    obtain ⟨f, hf⟩ := (hpre.connectedComponentIn hx) ▸ hp (γ 1) hx
    exact not_isEmbedding_sphere_of_isPreconnected_diff hS.isPlanarAt hopen (hc c hcC) hin
      (he ▸ hU.isPreconnected) f hf

end FurtherTheory.CutPieces

end
