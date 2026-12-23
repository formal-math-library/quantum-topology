/-
Apartments and product sublattices of the noncrossing partitions of any number of points.
-/
import Canon.Lemmas.Combinatorics.NoncrossingSubspace
import Canon.Lemmas.Combinatorics.NoncrossingTrees
import Canon.Lemmas.Geometry.OrthoschemeCone.DoubledMeets

/-!
# Meet products among noncrossing partitions

For adjacent points `i`, `j` let `v` have the one non-trivial block `{i, j}`, let `w` have the
blocks `{i}` and the rest, and let `S` hold the partitions with `i` alone or with `j`.  The ranks
of the meets with `v` and `w` cut out `S` as a product, and every chain lies with `v`, and with
`w`, in the Boolean sublattice of a noncrossing tree, with the edge `ij` or with `i` as a leaf.

## Main results

* `NoncrossingPartition.isMeetProduct_adjacent`: the product.
* `NoncrossingPartition.hasMeetApartments_singleBlock`,
  `NoncrossingPartition.hasMeetApartments_separate`: the apartments.
-/

open Finset Geometry.OrthoschemeCone

namespace NoncrossingPartition

variable {n : ℕ}

/-- The partition whose one non-trivial block is the pair `{i, j}`. -/
def singleBlock (i j : Fin n) : NoncrossingPartition n :=
  ofEdges {(i, j)} fun _ he _ hf => by
    rw [Finset.mem_singleton.1 he, Finset.mem_singleton.1 hf]
    exact not_crosses_self _

theorem singleBlock_le_iff {i j : Fin n} {z : NoncrossingPartition n} :
    singleBlock i j ≤ z ↔ z.1 i j :=
  ⟨fun h => h (edgeSpan_of_mem (Finset.mem_singleton_self _)), fun h =>
    edgeSpan_le_iff.2 fun _ he => (Finset.mem_singleton.1 he).symm ▸ h⟩

theorem rank_singleBlock {i j : Fin n} (h : i ≠ j) : (singleBlock i j).rank = 1 := by
  have hF := isForest_empty.insert_edge (e := (i, j))
    (fun h' => h ((edgeSpan_le_iff.2 (by simp) : edgeSpan ∅ ≤ ⊥) h')) (by simp)
  have h₁ := hF.rank_ofEdges
  simp only [Finset.insert_empty, Finset.card_singleton] at h₁
  exact h₁

theorem eq_discrete_of_rank_eq_zero {p : NoncrossingPartition n} (h : p.rank = 0) :
    p = discrete n :=
  ((discrete_le p).eq_of_not_lt fun hlt => by
    have := strictMono_rank hlt
    omega).symm

/-- The rank of the meet with the pair. -/
theorem rank_singleBlock_meet {i j : Fin n} (h : i ≠ j) (z : NoncrossingPartition n)
    [Decidable (z.1 i j)] : ((singleBlock i j).meet z).rank = if z.1 i j then 1 else 0 := by
  have hle : (singleBlock i j).meet z ≤ singleBlock i j := (le_meet_iff.1 le_rfl).1
  split_ifs with hz
  · rw [le_antisymm hle (le_meet_iff.2 ⟨le_rfl, singleBlock_le_iff.2 hz⟩), rank_singleBlock h]
  · have hlt : (singleBlock i j).meet z < singleBlock i j :=
      lt_of_le_of_ne hle fun e => hz (singleBlock_le_iff.1 (e ▸ (le_meet_iff.1 le_rfl).2))
    have := strictMono_rank hlt
    rw [rank_singleBlock h] at this
    omega

/-- The partition into `i` and the rest. -/
def separate (i : Fin n) : NoncrossingPartition n :=
  ⟨Setoid.ker fun x => decide (x = i), fun a b c d hab hbc hcd h₁ h₂ => by
    simp only [Setoid.ker_def, decide_eq_decide, Fin.lt_def, Fin.ext_iff] at *
    omega⟩

theorem separate_apply {i x y : Fin n} : (separate i).1 x y ↔ (x = i ↔ y = i) :=
  decide_eq_decide

theorem le_separate_iff {i : Fin n} {z : NoncrossingPartition n} :
    z ≤ separate i ↔ ∀ y, z.1 i y → y = i :=
  ⟨fun h _ hy => (separate_apply.1 (h hy)).1 rfl, fun h x y hxy => separate_apply.2
    ⟨fun hx => h y (hx ▸ hxy), fun hy => h x (hy ▸ z.1.symm hxy)⟩⟩

/-- Taking a point out of its block lowers the rank by one. -/
theorem rank_separate_meet_add_one {i : Fin n} {z : NoncrossingPartition n}
    (h : ¬ z ≤ separate i) : ((separate i).meet z).rank + 1 = z.rank := by
  classical
  have hlt : (separate i).meet z < z :=
    lt_of_le_of_ne (le_meet_iff.1 le_rfl).2 fun e => h (e ▸ (le_meet_iff.1 le_rfl).1)
  have h₁ := strictMono_rank hlt
  have hcard : Nat.card (Quotient ((separate i).meet z).1) ≤ Nat.card (Quotient z.1) + 1 := by
    let g : Fin n → Option (Quotient z.1) := fun x => if x = i then none else some ⟦x⟧
    refine (Nat.card_le_card_of_injective (Quotient.lift g ?_) ?_).trans
      (le_of_eq Finite.card_option)
    · intro x y hxy
      have := separate_apply.1 hxy.1
      by_cases hx : x = i
      · simp only [g, if_pos hx, if_pos (this.1 hx)]
      · simp only [g, if_neg hx, if_neg fun hy => hx (this.2 hy)]
        exact congrArg some (Quotient.sound hxy.2)
    · refine fun q q' => Quotient.inductionOn₂ q q' fun x y hxy => Quotient.sound ?_
      simp only [Quotient.lift_mk, g] at hxy
      split_ifs at hxy with hx hy hy
      · exact ⟨separate_apply.2 ⟨fun _ => hy, fun _ => hx⟩, hx.trans hy.symm ▸ z.1.refl y⟩
      · exact ⟨separate_apply.2 ⟨fun h' => absurd h' hx, fun h' => absurd h' hy⟩,
          Quotient.exact (Option.some.inj hxy)⟩
  have := ((separate i).meet z).rank_add_card
  have := z.rank_add_card
  omega

/-- The partitions with `i` alone or with `j`. -/
def aloneOrWith (i j : Fin n) : Set (NoncrossingPartition n) :=
  {z | z ≤ separate i ∨ z.1 i j}

/-- **The meets with the pair and with the separated point cut out a product.** -/
theorem isMeetProduct_adjacent {i j : Fin n} (hij : Adjacent i j) :
    IsMeetProduct rank (discrete n) (indiscrete n) meet (singleBlock i j) (separate i)
      (aloneOrWith i j) := by
  classical
  have key : ∀ z : NoncrossingPartition n,
      ((singleBlock i j).meet z).rank + ((separate i).meet z).rank ≤ z.rank ∧
        (((singleBlock i j).meet z).rank + ((separate i).meet z).rank = z.rank ↔
          z ∈ aloneOrWith i j) := fun z => by
    rw [rank_singleBlock_meet hij.1]
    by_cases hz : z ≤ separate i
    · have hzij : ¬ z.1 i j := fun h => hij.1 ((le_separate_iff.1 hz) j h).symm
      rw [if_neg hzij, le_antisymm (le_meet_iff.1 le_rfl).2 (le_meet_iff.2 ⟨hz, le_rfl⟩)]
      exact ⟨by omega, fun _ => .inl hz, fun _ => by omega⟩
    · have := rank_separate_meet_add_one hz
      split_ifs with hzij
      · exact ⟨by omega, fun _ => .inr hzij, fun _ => by omega⟩
      · exact ⟨by omega, fun h => absurd h (by omega), fun h => (h.elim hz hzij).elim⟩
  refine ⟨rank_singleBlock hij.1, fun z => (key z).1, fun z => (key z).2, ?_, ?_, .inr trivial⟩
  · intro z hz z' _ hv hw
    have hj : z.1 i j → z'.1 i j := fun h =>
      singleBlock_le_iff.1 (((le_meet_iff.2 ⟨le_rfl, singleBlock_le_iff.2 h⟩).trans hv).trans
        (le_meet_iff.1 le_rfl).2)
    have hrest : ∀ {x y}, x ≠ i → y ≠ i → z.1 x y → z'.1 x y := fun {x y} hx hy h =>
      (hw ⟨separate_apply.2 ⟨fun h' => absurd h' hx, fun h' => absurd h' hy⟩, h⟩).2
    have hfrom : ∀ {y}, z.1 i y → z'.1 i y := fun {y} h => by
      by_cases hy : y = i
      · exact hy ▸ z'.1.refl i
      rcases hz with hs | hjz
      · exact absurd ((le_separate_iff.1 hs) y h) hy
      · exact z'.1.trans (hj hjz) (hrest hij.1.symm hy (z.1.trans (z.1.symm hjz) h))
    intro x y h
    by_cases hx : x = i
    · subst hx
      exact hfrom h
    by_cases hy : y = i
    · subst hy
      exact z'.1.symm (hfrom (z.1.symm h))
    exact hrest hx hy h
  · intro y hy
    have hsingle := le_separate_iff.1 hy
    let f : Fin n → Fin n := fun x => if x = i then j else x
    have hf : ∀ x, x ≠ i → f x = x := fun x hx => if_neg hx
    let z : NoncrossingPartition n := ⟨Setoid.comap f y.1, fun a b c d hab hbc hcd hac hbd => by
      change y.1 (f a) (f c) at hac
      change y.1 (f b) (f d) at hbd
      change y.1 (f a) (f b)
      have h : f a = f b ∨ f a = f d ∨ f b = f c ∨ f c = f d ∨
          Cyclic (f a) (f b) (f c) (f d) := by
        obtain ⟨hne, hadj⟩ := hij
        have := a.isLt
        have := d.isLt
        have := j.isLt
        simp only [f, Cyclic, Fin.lt_def, ne_eq, Fin.ext_iff] at hab hbc hcd hne ⊢
        split_ifs <;> omega
      rcases h with h | h | h | h | h
      · exact h ▸ y.1.refl _
      · exact h.symm ▸ y.1.symm hbd
      · exact h.symm ▸ hac
      · exact y.1.trans hac (y.1.trans (h ▸ y.1.refl _) (y.1.symm hbd))
      · exact y.rel_of_cyclic h hac hbd⟩
    have hzij : z.1 i j := by
      change y.1 (f i) (f j)
      rw [hf j hij.1.symm, show f i = j from if_pos rfl]
    refine ⟨z, .inr hzij,
      le_antisymm (le_meet_iff.1 le_rfl).1 (le_meet_iff.2 ⟨le_rfl, singleBlock_le_iff.2 hzij⟩),
      le_antisymm ?_ (le_meet_iff.2 ⟨hy, ?_⟩)⟩
    · intro x x' hxx
      obtain ⟨hs, hzx⟩ := hxx
      by_cases hx : x = i
      · rw [hx, (separate_apply.1 hs).1 hx]
      · change y.1 (f x) (f x') at hzx
        rwa [hf x hx, hf x' fun h => hx ((separate_apply.1 hs).2 h)] at hzx
    · intro x x' hxx
      change y.1 (f x) (f x')
      by_cases hx : x = i
      · rw [hx, hsingle x' (hx ▸ hxx)]
      · rwa [hf x hx, hf x' fun h => hx (hsingle x (h ▸ y.1.symm hxx))]

/-- A tree through every chain whose edges in `u` compute the meet with `u` gives apartments. -/
theorem hasMeetApartments_of_isTree (hn : 0 < n) (u : NoncrossingPartition n)
    (H : ∀ C : Set (NoncrossingPartition n), IsChain (· ≤ ·) C →
      ∃ T A : Finset (Fin n × Fin n), IsTree T ∧ A ⊆ T ∧ (∀ z ∈ C, ∃ B ⊆ T, edgeSpan B = z.1) ∧
        ∀ B ⊆ T, u.1 ⊓ edgeSpan B = edgeSpan (A ∩ B)) :
    HasMeetApartments (n - 1) rank (discrete n) (indiscrete n) meet u := by
  classical
  let join : NoncrossingPartition n → NoncrossingPartition n → NoncrossingPartition n :=
    fun b₁ b₂ => if h : ∃ m, IsLUB {b₁, u.meet b₂} m then h.choose else b₁
  refine ⟨join, fun C hC _ => ?_⟩
  obtain ⟨T, A, hT, hAT, hchain, hmeet⟩ := H C hC
  have hcardT : Fintype.card T = n - 1 := by
    have := hT.card_add_one hn
    rw [Fintype.card_coe]
    omega
  let e : Fin (n - 1) ≃ T := (Fintype.equivFinOfCardEq hcardT).symm
  let emb : Fin (n - 1) ↪ Fin n × Fin n :=
    ⟨fun k => (e k).1, fun a b h => e.injective (Subtype.ext h)⟩
  have hsub : ∀ B : Finset (Fin (n - 1)), B.map emb ⊆ T := fun B x hx => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hx
    exact (e k).2
  have hex : ∀ B' ⊆ T, ∃ B : Finset (Fin (n - 1)), B.map emb = B' := fun B' h =>
    ⟨Finset.univ.filter fun k => (e k).1 ∈ B', by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk, hx⟩ => hx ▸ hk, fun hx => ⟨e.symm ⟨x, h hx⟩,
        by rw [Equiv.apply_symm_apply]; exact hx,
        show (e (e.symm ⟨x, h hx⟩)).1 = x by rw [Equiv.apply_symm_apply]⟩⟩⟩
  let β : Finset (Fin (n - 1)) → NoncrossingPartition n := fun B =>
    ofEdges (B.map emb) (hT.mono (hsub B)).noncrossing
  obtain ⟨A', hA'⟩ := hex A hAT
  have hrank : ∀ B, (β B).rank = B.card := fun B => by
    rw [(hT.mono (hsub B)).rank_ofEdges, Finset.card_map]
  have hA : ∀ B, u.meet (β B) = β (A' ∩ B) := fun B => Subtype.ext <| by
    change u.1 ⊓ edgeSpan (B.map emb) = edgeSpan ((A' ∩ B).map emb)
    rw [hmeet _ (hsub B), Finset.map_inter, hA']
  have hle : ∀ B B', β B ≤ β B' ↔ B ⊆ B' := fun B B' =>
    (hT.edgeSpan_le_edgeSpan_iff (hsub B) (hsub B')).trans Finset.map_subset_map
  have hlub : ∀ B B', IsLUB {β B, β B'} (β (B ∪ B')) := fun B B' => by
    refine ⟨?_, fun z hz => edgeSpan_le_iff.2 fun x hx => ?_⟩
    · rintro z (rfl | rfl)
      exacts [(hle _ _).2 Finset.subset_union_left, (hle _ _).2 Finset.subset_union_right]
    · rw [Finset.map_union, Finset.mem_union] at hx
      rcases hx with hx | hx
      exacts [(hz (Set.mem_insert _ _)) (edgeSpan_of_mem hx),
        (hz (Set.mem_insert_of_mem _ rfl)) (edgeSpan_of_mem hx)]
  refine ⟨β, A', ⟨hle, hrank, ?_, ?_⟩, fun z hz => ?_, fun B => ?_, fun B₁ B₂ _ => ?_⟩
  · exact eq_discrete_of_rank_eq_zero (by rw [hrank, Finset.card_empty])
  · refine le_antisymm (le_indiscrete _) ?_
    change (⊤ : Setoid (Fin n)) ≤ edgeSpan (Finset.univ.map emb)
    rw [← hT.connected]
    exact edgeSpan_mono fun x hx =>
      Finset.mem_map.2
      ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩
  · obtain ⟨B', hB', heq⟩ := hchain z hz
    obtain ⟨B, rfl⟩ := hex B' hB'
    exact ⟨B, Subtype.ext heq⟩
  · rw [hA, hrank]
  · have hex' : ∃ m, IsLUB {β B₁, u.meet (β B₂)} m :=
      ⟨β (B₁ ∪ (A' ∩ B₂)), by rw [hA]; exact hlub _ _⟩
    simp only [join, dif_pos hex']
    refine (hex'.choose_spec.unique ?_).symm
    rw [hA]
    exact hlub _ _

/-- **Apartments through an adjacent pair.** -/
theorem hasMeetApartments_singleBlock {i j : Fin n} (hij : Adjacent i j) :
    HasMeetApartments (n - 1) rank (discrete n) (indiscrete n) meet (singleBlock i j) := by
  classical
  refine hasMeetApartments_of_isTree (Fin.pos i) _ fun C hC => ?_
  obtain ⟨T, hT, hmem, hchain⟩ := exists_isTree_mem_of_adjacent hij hC
  refine ⟨T, {(i, j)}, hT, Finset.singleton_subset_iff.2 hmem, hchain, fun B hB => ?_⟩
  by_cases he : (i, j) ∈ B
  · rw [Finset.inter_eq_left.2 (Finset.singleton_subset_iff.2 he)]
    exact inf_eq_left.2 (edgeSpan_mono (Finset.singleton_subset_iff.2 he))
  · rw [Finset.singleton_inter_of_notMem he]
    have h : ¬ (ofEdges B (hT.mono hB).noncrossing).1 i j := fun h => he (by
      have h' : edgeSpan ({(i, j)} : Finset (Fin n × Fin n)) ≤ edgeSpan B :=
        edgeSpan_le_iff.2 fun e he' => (Finset.mem_singleton.1 he').symm ▸ h
      exact Finset.singleton_subset_iff.1
        ((hT.edgeSpan_le_edgeSpan_iff (Finset.singleton_subset_iff.2 hmem) hB).1 h'))
    have h0 := rank_singleBlock_meet hij.1 (ofEdges B (hT.mono hB).noncrossing)
    rw [if_neg h] at h0
    exact (congrArg Subtype.val (eq_discrete_of_rank_eq_zero h0)).trans
      (le_bot_iff.1 (edgeSpan_le_iff.2 (by simp))).symm

/-- **Apartments through a separated point.** -/
theorem hasMeetApartments_separate (i : Fin n) :
    HasMeetApartments (n - 1) rank (discrete n) (indiscrete n) meet (separate i) := by
  classical
  refine hasMeetApartments_of_isTree (Fin.pos i) _ fun C hC => ?_
  obtain ⟨T, hT, hleaf, hchain⟩ := exists_isTree_leaf i hC
  let A := T.filter fun e => ¬ (e.1 = i ∨ e.2 = i)
  refine ⟨T, A, hT, Finset.filter_subset _ _, hchain, fun B hB => ?_⟩
  have hF := hT.mono hB
  have hG : IsForest (A ∩ B) := hT.mono (Finset.inter_subset_right.trans hB)
  have hAB : edgeSpan (A ∩ B) ≤ (separate i).1 ⊓ edgeSpan B :=
    le_inf (edgeSpan_le_iff.2 fun e he => separate_apply.2 (by
        have := (Finset.mem_filter.1 (Finset.mem_inter.1 he).1).2
        tauto))
      (edgeSpan_mono Finset.inter_subset_right)
  by_cases hinc : ∃ e ∈ B, e.1 = i ∨ e.2 = i
  · obtain ⟨e, he, hei⟩ := hinc
    have hne : ¬ ofEdges B hF.noncrossing ≤ separate i := fun h => by
      have h' := separate_apply.1 (h (edgeSpan_of_mem he))
      rcases hei with hei | hei
      exacts [hF.ne e he (hei.trans (h'.1 hei).symm), hF.ne e he ((h'.2 hei).trans hei.symm)]
    have hsub : B \ (A ∩ B) ⊆ T.filter fun e => e.1 = i ∨ e.2 = i := fun x hx => by
      obtain ⟨hxB, hx'⟩ := Finset.mem_sdiff.1 hx
      exact Finset.mem_filter.2 ⟨hB hxB, by_contra fun h =>
        hx' (Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hB hxB, h⟩, hxB⟩)⟩
    have h₁ := (Finset.card_le_card hsub).trans hleaf
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right] at h₁
    have h₂ := rank_separate_meet_add_one hne
    rw [hF.rank_ofEdges] at h₂
    have heq : ofEdges (A ∩ B) hG.noncrossing = (separate i).meet (ofEdges B hF.noncrossing) :=
      (show ofEdges (A ∩ B) hG.noncrossing ≤ (separate i).meet (ofEdges B hF.noncrossing) from
        hAB).eq_of_not_lt fun hlt => by
          have := strictMono_rank hlt
          rw [hG.rank_ofEdges] at this
          omega
    exact (congrArg Subtype.val heq).symm
  · push Not at hinc
    have hBA : A ∩ B = B := Finset.inter_eq_right.2 fun e he => Finset.mem_filter.2
      ⟨hB he, fun h => h.elim (hinc e he).1 (hinc e he).2⟩
    rw [hBA] at hAB ⊢
    exact le_antisymm inf_le_right hAB

end NoncrossingPartition
