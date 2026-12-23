import Canon.Lemmas.DefectTQFT.Orbifold.DualParts
import Canon.Lemmas.DefectTQFT.Orbifold.Link
import Canon.Lemmas.DefectTQFT.TrivialRT.DA.DualModels
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.DualMarkings
import Canon.Lemmas.FurtherTheory.PointDefects.Balls

/-!
# The ball around a point dual to a tetrahedron

The cone on the dual of the boundary of a tetrahedron is the dual of the tetrahedron.

## Main results

* `FurtherTheory.ballComplex_lowerSphere`: this statement.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.OrbifoldLabels

noncomputable section

namespace FurtherTheory

theorem natFaces_top (N : ℕ) : natFaces (⊤ : PreAbstractSimplicialComplex (Fin N)) =
    {t | t ⊆ range N} := by
  ext t
  constructor
  · rintro ⟨s, -, rfl⟩ i hi
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    exact mem_range.2 j.isLt
  · intro ht
    refine ⟨univ.filter fun i : Fin N => (i : ℕ) ∈ t, ?_, ?_⟩
    · rcases eq_empty_or_nonempty (univ.filter fun i : Fin N => (i : ℕ) ∈ t) with h | h
      exacts [.inl h, .inr h]
    · ext i
      simp only [mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨j, hj, e⟩ => e ▸ hj, fun hi => ⟨⟨i, mem_range.1 (ht hi)⟩, hi, rfl⟩⟩

/-- The number of the barycentre of the tetrahedron. -/
theorem equivBitIndices_fifteen : Finset.equivBitIndices 15 = range 4 := by
  ext i
  simp only [Finset.equivBitIndices_apply, List.mem_toFinset, mem_range]
  have : Nat.bitIndices 15 = [0, 1, 2, 3] := by decide +kernel
  rw [this]
  simp
  omega

variable {D : DefectData.{u} 3} (A : OrbifoldLabels D)

/-- A simplex is a chain of faces of a tetrahedron if it is the barycentre of the tetrahedron or if
the rest of it is a chain of proper faces. -/
theorem isNatChain_iff {s : Finset ℕ} : IsNatChain {t | t ⊆ range 4} s ↔
    s = {15} ∨ IsNatChain (properFaces 4) (s.erase 15) := by
  have h15 : ∀ {m : ℕ}, Finset.equivBitIndices m ⊆ range 4 → m ≠ 15 →
      Finset.equivBitIndices m ⊂ range 4 := fun {m} h hm => h.ssubset_of_ne fun e =>
    hm (Finset.equivBitIndices.injective (e.trans equivBitIndices_fifteen.symm))
  constructor
  · rintro ⟨hne, hmem, hch⟩
    rcases eq_empty_or_nonempty (s.erase 15) with h | h
    · left
      obtain ⟨m, hm⟩ := hne
      have : m = 15 := by
        by_contra hm'
        exact notMem_empty m (h ▸ mem_erase.2 ⟨hm', hm⟩)
      subst this
      rw [← insert_erase hm, h]
      rfl
    · refine .inr ⟨h, fun t ht => ?_, hch.mono (coe_subset.2 (natChainOf_mono (erase_subset _ _)))⟩
      obtain ⟨m, hm, rfl⟩ := mem_image.1 ht
      obtain ⟨hm15, hms⟩ := mem_erase.1 hm
      have := hmem _ (mem_image_of_mem _ hms)
      exact ⟨h15 this.1 hm15, this.2⟩
  · rintro (rfl | ⟨hne, hmem, hch⟩)
    · refine ⟨singleton_nonempty _, fun t ht => ?_, ?_⟩
      · rw [natChainOf, image_singleton, mem_singleton] at ht
        rw [ht, equivBitIndices_fifteen]
        exact ⟨Finset.Subset.refl (range 4), ⟨0, by simp⟩⟩
      · rw [natChainOf, image_singleton, coe_singleton]
        exact IsChain.singleton
    · have hsub : ∀ t ∈ natChainOf s, t = range 4 ∨ t ∈ natChainOf (s.erase 15) := fun t ht => by
        obtain ⟨m, hm, rfl⟩ := mem_image.1 ht
        by_cases h : m = 15
        · exact .inl (h ▸ equivBitIndices_fifteen)
        · exact .inr (mem_image_of_mem _ (mem_erase.2 ⟨h, hm⟩))
      refine ⟨hne.mono (erase_subset _ _), fun t ht => ?_, fun a ha b hb hab => ?_⟩
      · rcases hsub t ht with rfl | h
        · exact ⟨Finset.Subset.refl (range 4), ⟨0, by simp⟩⟩
        · exact ⟨(hmem t h).1.1, (hmem t h).2⟩
      · rcases hsub a ha with rfl | h <;> rcases hsub b hb with rfl | h'
        · exact absurd rfl hab
        · exact .inr (hmem b h').1.subset
        · exact .inl (hmem a h).1.subset
        · exact hch h h' hab

/-- The least set of a chain of faces does not change with the tetrahedron. -/
theorem dualCell_natChainOf_erase {s : Finset ℕ} (h : IsNatChain (properFaces 4) (s.erase 15)) :
    dualCell (natChainOf s) = dualCell (natChainOf (s.erase 15)) ∧
      (dualCell (natChainOf s)).card ≤ 3 := by
  have hs : IsNatChain {t | t ⊆ range 4} s := isNatChain_iff.2 (.inr h)
  obtain ⟨hmem, hle⟩ := dualCell_spec hs.2.2 hs.nonempty_chain
  obtain ⟨hmem', hle'⟩ := dualCell_spec h.2.2 h.nonempty_chain
  have hlt := (h.2.1 _ hmem').1
  have hsub : dualCell (natChainOf s) ⊆ dualCell (natChainOf (s.erase 15)) :=
    hle _ (natChainOf_mono (erase_subset _ _) hmem')
  have heq : dualCell (natChainOf s) = dualCell (natChainOf (s.erase 15)) := by
    obtain ⟨m, hm, he⟩ := mem_image.1 hmem
    refine hsub.antisymm ?_
    by_cases h15 : m = 15
    · rw [h15, equivBitIndices_fifteen] at he
      exact absurd (he ▸ hsub) hlt.2
    · exact hle' _ (he ▸ mem_image_of_mem _ (mem_erase.2 ⟨h15, hm⟩))
  refine ⟨heq, ?_⟩
  have := card_lt_card hlt
  rw [card_range] at this
  rw [heq]
  omega

/-- The cone on the dual of the boundary of a tetrahedron is the dual of the tetrahedron. -/
theorem ballComplex_lowerSphere (ε : ℤˣ) :
    ballComplex ((if ε = 1 then id else .reverse) (A.lowerSphere 4 0)) 15
        (if ε = 1 then A.pos else A.neg) ε = A.dualComplex 0 (N := 4) ⊤ fun _ => ε := by
  classical
  rw [A.dualComplex_eq_natDual ⊤ (fun _ => ε) (isFiniteComplex_natFaces _)
    (fun l => ε * (-1) ^ inversions l) fun l => by
      rw [listingSign, inversions_map (Fin.val_strictMono.strictMonoOn _)]]
  have hl (s : Finset ℕ) : ((if ε = 1 then id else .reverse) (A.lowerSphere 4 0)).label s =
      A.lowerLabel 4 0 s := by split_ifs <;> rfl
  have hlab (s : Finset ℕ) : (ballComplex ((if ε = 1 then id else .reverse) (A.lowerSphere 4 0)) 15
      (if ε = 1 then A.pos else A.neg) ε).label s =
        A.natLabel 0 (natFaces (⊤ : PreAbstractSimplicialComplex (Fin 4)))
          (fun l => ε * (-1) ^ inversions l) s := by
    rw [label_ballComplex, hl]
    simp only [natLabel, lowerLabel, natFaces_top, isNatChain_iff]
    by_cases h15 : s = {15}
    · subst h15
      have e : natChainOf {15} = {range 4} := by
        rw [natChainOf, image_singleton, equivBitIndices_fifteen]
      have e' : dualCell ({range 4} : Finset (Finset ℕ)) = range 4 := by simp [dualCell]
      refine (if_pos rfl).trans (Eq.trans ?_ (if_pos ⟨.inl rfl, by rw [e]; simp⟩).symm)
      rw [e, e', card_range, inversions_eq_zero (Finset.pairwise_sort _ _), pow_zero, mul_one]
      rfl
    · rw [if_neg h15]
      by_cases h : IsNatChain (properFaces 4) (s.erase 15)
      · obtain ⟨he, hc⟩ := dualCell_natChainOf_erase h
        have hs := isNatChain_iff.2 (.inr h)
        rw [if_pos ⟨h, le_rfl⟩, if_pos ⟨.inr h, fun t ht => by
          simpa using card_le_card (hs.2.1 t ht).1⟩, he, A.stratum_eq (he ▸ hc)]
      · rw [if_neg fun h' => h h'.1, if_neg fun h' => h'.1.elim h15 h]
  refine ext_of_isTop hlab fun s hs => ?_
  obtain ⟨x, hx, hc⟩ := id hs
  have hT : (A.natDual 0 (natFaces (⊤ : PreAbstractSimplicialComplex (Fin 4)))
      (isFiniteComplex_natFaces _) fun l => ε * (-1) ^ inversions l).IsTop s :=
    ⟨x, (hlab s).symm.trans hx, hc⟩
  rw [show (A.natDual 0 (natFaces (⊤ : PreAbstractSimplicialComplex (Fin 4)))
      (isFiniteComplex_natFaces _) fun l => ε * (-1) ^ inversions l).orient s = _ from if_pos hT,
    zero_mul, pow_zero, one_mul]
  by_cases h15 : s = {15}
  · subst h15
    rw [orient_ballComplex_apex, sort_singleton, List.map_singleton, equivBitIndices_fifteen,
      flagSign]
    simp only [List.length_nil, mul_zero, pow_zero, one_mul, flagList, sdiff_empty, List.append_nil,
      inversions_eq_zero (Finset.pairwise_sort _ _), mul_one]
  have hmem : 15 ∈ s := by
    by_contra h
    have hT' := hx
    rw [label_ballComplex, if_neg h15, erase_eq_of_notMem h] at hT'
    have := StratifiedComplex.card_le _ hT'
    omega
  obtain ⟨t, h15t, rfl⟩ : ∃ t, 15 ∉ t ∧ insert 15 t = s := ⟨_, notMem_erase _ _, insert_erase hmem⟩
  have hxt : A.lowerLabel 4 0 t = some x := by
    rwa [label_ballComplex, if_neg h15, erase_insert h15t, hl] at hx
  rw [card_insert_of_notMem h15t] at hc
  have hS : (A.lowerSphere 4 0).IsTop t := ⟨x, hxt, by omega⟩
  have hchain : IsNatChain (properFaces 4) t := by
    rw [lowerLabel] at hxt
    split_ifs at hxt with h
    exact h.1
  have hlt : ∀ m ∈ t, m < 15 := fun m hm => by
    have h := (hchain.2.1 _ (mem_image_of_mem _ hm)).1
    refine lt_of_le_of_ne (le_of_equivBitIndices_subset (equivBitIndices_fifteen ▸ h.1)) ?_
    rintro rfl
    exact h15t hm
  have hsort : (insert 15 t).sort (· ≤ ·) = t.sort (· ≤ ·) ++ [15] := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (pairwise_sort _ _) (List.pairwise_append.2
      ⟨pairwise_sort _ _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩)
      ((List.perm_ext_iff_of_nodup (sort_nodup _ _) ?_).2 fun a => by simp [or_comm])
    · rw [List.mem_singleton.1 hb]
      exact (hlt a ((mem_sort _).1 ha)).le
    · rw [List.nodup_append]
      simp [sort_nodup, h15t]
  have ha : 15 ∉ ((if ε = 1 then id else .reverse) (A.lowerSphere 4 0)).vertices := fun h => by
    have h' : (((if ε = 1 then id else .reverse) (A.lowerSphere 4 0)).label {15}).isSome := h
    rw [hl, lowerLabel] at h'
    split_ifs at h' with hc
    · have := (hc.1.2.1 _ (mem_image_of_mem _ (mem_singleton_self 15))).1
      rw [equivBitIndices_fifteen] at this
      exact this.2 subset_rfl
    · simp at h'
  have hor : ((if ε = 1 then id else .reverse) (A.lowerSphere 4 0)).orient t =
      ε * (A.lowerSphere 4 0).orient t := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [if_pos rfl, one_mul]
      rfl
    · rw [if_neg (by decide), orient_reverse hS, neg_one_mul]
  have hshuffle : shuffleSign t {15} = 1 := by
    rw [shuffleSign_singleton_right, filter_false_of_mem fun m hm => (hlt m hm).not_gt, card_empty,
      pow_zero]
  rw [orient_ballComplex ha ⟨x, (hl t).trans hxt, by omega⟩, hor, hshuffle, mul_one,
    show (A.lowerSphere 4 0).orient t = _ from if_pos hS, hsort, List.map_append,
    List.map_singleton, equivBitIndices_fifteen]
  obtain ⟨hmin, hle⟩ := dualCell_spec hchain.2.2 hchain.nonempty_chain
  have hcard : (dualCell (natChainOf t)).card + t.card = 4 := by
    rw [lowerLabel, if_pos ⟨hchain, le_rfl⟩] at hxt
    have hp := card_lt_card (hchain.2.1 _ hmin).1
    rw [card_range] at hp
    have := A.stratum_fst_val (ε := 1) (card_pos.2 (hchain.2.1 _ hmin).2) hp.le
    rw [Option.some.inj hxt] at this
    omega
  have hlen := length_sort (s := t) (· ≤ ·)
  have hpair := pairwise_sort t (· ≤ ·)
  have hmt : ∀ m, m ∈ t.sort (· ≤ ·) ↔ m ∈ t := fun m => mem_sort _
  generalize t.sort (· ≤ ·) = w at hlen hpair hmt ⊢
  obtain _ | ⟨m, w⟩ := w
  · exact absurd hchain.1 (by simp [← card_pos, ← hlen])
  have hm : m ∈ t := (hmt m).1 List.mem_cons_self
  have he : dualCell (natChainOf t) = Finset.equivBitIndices m := by
    obtain ⟨m', hm', h⟩ := mem_image.1 hmin
    have h1 := hle _ (mem_image_of_mem _ hm)
    rw [← h] at h1
    have h2 : m ≤ m' := by
      rcases List.mem_cons.1 ((hmt m').2 hm') with rfl | h
      exacts [le_rfl, (List.pairwise_cons.1 hpair).1 _ h]
    rw [← h, (le_of_equivBitIndices_subset h1).antisymm h2]
  rw [List.map_cons, List.cons_append, flagSign, ← he, List.length_append, List.length_map,
    List.length_singleton]
  rw [List.length_cons] at hlen
  have h1 : ((-1 : ℤˣ)) ^ ((4 + (dualCell (natChainOf t)).card) * (3 + 1)) = 1 :=
    (show Even _ from ⟨(4 + (dualCell (natChainOf t)).card) * 2, by omega⟩).neg_one_pow
  have h2 : ((-1 : ℤˣ)) ^ (((dualCell (natChainOf t)).card - 1) * t.card) = 1 := by
    have : t.card = 4 - (dualCell (natChainOf t)).card := by omega
    have hp := (dualCell (natChainOf t)).card.le_of_lt_succ (by omega : _ < 4 + 1)
    rw [this]
    interval_cases (dualCell (natChainOf t)).card <;> decide
  rw [h1, hlen, h2, one_mul, one_mul, mul_neg, neg_neg]

end FurtherTheory
