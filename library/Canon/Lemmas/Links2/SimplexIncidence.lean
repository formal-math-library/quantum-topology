/-
Incidence numbers of simplices with ordered vertices.
-/
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Incidence numbers of simplices with ordered vertices

## Main definitions

* `AbstractSimplicialComplex.incidence s t`: the incidence number `[t : s]` of two finite sets of
  ordered vertices.

## Main results

* `AbstractSimplicialComplex.simplicialBoundaryMap_apply`: the coefficients of the boundary of a
  chain in terms of the incidence numbers.
* `AbstractSimplicialComplex.sum_incidence_mul_incidence`: the incidence numbers of the two faces
  between a simplex and a face of codimension two cancel.
-/

universe u v

open Finset

namespace AbstractSimplicialComplex

variable {V : Type u} [LinearOrder V]

/-- The **incidence number** `[t : s]` of two finite sets of ordered vertices.  It is `(-1)ⁱ` if
`s` is obtained from `t` by deleting the vertex `vᵢ` of `t = {v₀ < v₁ < …}`, and `0` if `s` is not
obtained from `t` by deleting a vertex. -/
def incidence (s t : Finset V) : ℤ :=
  ∑ v ∈ t, if t.erase v = s then (-1) ^ (t.filter (· < v)).card else 0

/-- The incidence number as a sum over the vertices in increasing order. -/
theorem incidence_eq_sum (s t : Finset V) {q : ℕ} (h : t.card = q) :
    incidence s t =
      ∑ m : Fin q, if t.erase (t.orderEmbOfFin h m) = s then (-1) ^ (m : ℕ) else 0 := by
  have hcard (m : Fin q) : (t.filter (· < t.orderEmbOfFin h m)).card = m := by
    have h1 : (t.filter (· < t.orderEmbOfFin h m)).card =
        ((univ.map (t.orderEmbOfFin h).toEmbedding).filter (· < t.orderEmbOfFin h m)).card := by
      rw [map_orderEmbOfFin_univ]
    have h2 : univ.filter ((fun w => w < t.orderEmbOfFin h m) ∘ (t.orderEmbOfFin h).toEmbedding) =
        Iio m := by
      ext i
      simp
    rw [h1, filter_map, card_map, h2, Fin.card_Iio]
  have h3 (f : V → ℤ) : ∑ v ∈ t, f v = ∑ m : Fin q, f (t.orderEmbOfFin h m) :=
    (congrArg (fun u => ∑ v ∈ u, f v) (map_orderEmbOfFin_univ t h)).symm.trans (sum_map _ _ _)
  rw [incidence, h3]
  exact sum_congr rfl fun m _ => by rw [hcard]

/-- If the incidence number is not zero, one vertex is deleted. -/
theorem exists_insert_eq_of_incidence_ne_zero {s t : Finset V} (h : incidence s t ≠ 0) :
    ∃ v ∉ s, insert v s = t := by
  obtain ⟨v, hv, h⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 : t.erase v = s := by
    by_contra h1
    exact h (if_neg h1)
  exact ⟨v, h1 ▸ notMem_erase v t, h1 ▸ insert_erase hv⟩

/-- If one vertex is deleted, the incidence number is a sign. -/
theorem isUnit_incidence_insert {s : Finset V} {v : V} (hv : v ∉ s) :
    IsUnit (incidence s (insert v s)) := by
  rw [incidence, sum_eq_single_of_mem v (mem_insert_self v s), if_pos (erase_insert hv)]
  · exact isUnit_neg_one.pow _
  · refine fun w hw hwv => if_neg fun h => hv ?_
    rw [← h]
    exact mem_erase.2 ⟨hwv.symm, mem_insert_self v s⟩

theorem card_eq_of_incidence_ne_zero {s t : Finset V} (h : incidence s t ≠ 0) :
    t.card = s.card + 1 := by
  obtain ⟨v, hv, rfl⟩ := exists_insert_eq_of_incidence_ne_zero h
  exact card_insert_of_notMem hv

/-- **Maximal flags.** A chain of sets between `s` and `T` is part of a flag from `s` to `T` in
which every set has one vertex more than the preceding one. -/
theorem exists_flag {j : ℕ} {s T : Finset V} (hT : s ⊆ T) (hj : T.card = s.card + j)
    {c : Finset (Finset V)} (hc : IsChain (· ⊆ ·) (c : Set (Finset V)))
    (hcs : ∀ u ∈ c, s ⊆ u ∧ u ⊆ T) :
    ∃ t : Fin (j + 1) → Finset V, t 0 = s ∧ t (Fin.last j) = T ∧
      (∀ i : Fin j, IsUnit (incidence (t i.castSucc) (t i.succ))) ∧ ∀ u ∈ c, ∃ i, t i = u := by
  induction j generalizing s c with
  | zero =>
    obtain rfl := eq_of_subset_of_card_le hT hj.le
    exact ⟨fun _ => s, rfl, rfl, fun i => i.elim0,
      fun u hu => ⟨0, (hcs u hu).1.antisymm (hcs u hu).2⟩⟩
  | succ j ih =>
    obtain ⟨m, hm, hmin⟩ := exists_min_image (insert T (c.erase s)) card (insert_nonempty _ _)
    have hsm : s ⊂ m := by
      rcases mem_insert.1 hm with rfl | hm
      · exact hT.ssubset_of_ne fun h => by rw [h] at hj; omega
      · exact (hcs m (mem_of_mem_erase hm)).1.ssubset_of_ne (ne_of_mem_erase hm).symm
    obtain ⟨v, hvm, hvs⟩ := exists_of_ssubset hsm
    have hmu : ∀ u ∈ insert T (c.erase s), m ⊆ u := by
      have h : IsChain (· ⊆ ·) (insert T (c : Set (Finset V))) :=
        hc.insert fun u hu _ => Or.inr (hcs u hu).2
      have h' {u : Finset V} (hu : u ∈ insert T (c.erase s)) : u ∈ insert T (c : Set (Finset V)) :=
        (mem_insert.1 hu).imp id mem_of_mem_erase
      exact fun u hu => (h.total (h' hm) (h' hu)).elim id fun hum =>
        (eq_of_subset_of_card_le hum (hmin u hu)).ge
    obtain ⟨t, h0, h1, h2, h3⟩ := ih (s := insert v s) (c := c.erase s)
      (insert_subset (hmu T (mem_insert_self _ _) hvm) hT)
      (by rw [card_insert_of_notMem hvs]; omega)
      (hc.mono (coe_subset.2 (erase_subset s c))) fun u hu =>
        ⟨insert_subset (hmu u (mem_insert_of_mem hu) hvm) (hcs u (mem_of_mem_erase hu)).1,
          (hcs u (mem_of_mem_erase hu)).2⟩
    refine ⟨Matrix.vecCons s t, rfl, h1, fun i => ?_, fun u hu => ?_⟩
    · refine Fin.cases ?_ h2 i
      show IsUnit (incidence s (t 0))
      exact h0 ▸ isUnit_incidence_insert hvs
    · by_cases hus : u = s
      · exact ⟨0, hus.symm⟩
      · obtain ⟨i, hi⟩ := h3 u (mem_erase.2 ⟨hus, hu⟩)
        exact ⟨i.succ, hi⟩

variable {K : AbstractSimplicialComplex V} (R : Type v) [Ring R]

/-- The incidence numbers are the coefficients of the boundary of a simplex. -/
theorem simplicialBoundaryMap_single_apply {q : ℕ} (t : K.Simplex (q + 1)) (s : K.Simplex q) :
    K.simplicialBoundaryMap R q (Finsupp.single t 1) s = incidence s.vertices t.vertices := by
  classical
  rw [simplicialBoundaryMap, Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply,
    incidence_eq_sum _ _ t.card_eq, Int.cast_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  have : t.deleteVertex m = s ↔
      t.vertices.erase (t.vertices.orderEmbOfFin t.card_eq m) = s.vertices := Simplex.ext_iff
  simp only [this]
  split_ifs <;> simp

omit [LinearOrder V] in
theorem vertices_injective (q : ℕ) :
    Function.Injective (Simplex.vertices : K.Simplex q → Finset V) :=
  fun _ _ => Simplex.ext

variable {R}

/-- The coefficients of the boundary of a chain. -/
theorem simplicialBoundaryMap_apply {q : ℕ} (c : K.Simplex (q + 1) →₀ R) (s : K.Simplex q)
    {F : Finset (Finset V)} (hF : ∀ t ∈ c.support, t.vertices ∈ F) :
    K.simplicialBoundaryMap R q c s =
      ∑ t ∈ F, incidence s.vertices t • c.mapDomain Simplex.vertices t := by
  classical
  have h1 : K.simplicialBoundaryMap R q c s =
      ∑ t ∈ c.support, incidence s.vertices t.vertices • c t := by
    conv_lhs => rw [← c.sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun t _ => ?_
    have h2 : Finsupp.single t (c t) = c t • Finsupp.single t (1 : R) := by simp
    rw [h2, map_smul, Finsupp.smul_apply, simplicialBoundaryMap_single_apply, smul_eq_mul,
      zsmul_eq_mul, Int.cast_comm]
  rw [h1]
  refine sum_of_injOn Simplex.vertices (vertices_injective _).injOn hF (fun t _ ht => ?_)
    fun t _ => by rw [Finsupp.mapDomain_apply (vertices_injective _)]
  have h3 : t ∉ (c.mapDomain Simplex.vertices).support := fun h => ht (by
    simpa using Finsupp.mapDomain_support h)
  rw [Finsupp.notMem_support_iff.1 h3, smul_zero]

/-- The coefficients of the boundary of a simplex, as a function on all finite sets. -/
theorem mapDomain_simplicialBoundaryMap_single {q : ℕ} (t : K.Simplex (q + 1)) (s : Finset V)
    (hs : s ∈ K) : (K.simplicialBoundaryMap R q (Finsupp.single t 1)).mapDomain Simplex.vertices s =
      incidence s t.vertices := by
  classical
  by_cases h : s.card = q + 1
  · exact (Finsupp.mapDomain_apply (vertices_injective q) _ (⟨s, hs, h⟩ : K.Simplex q)).trans
      (simplicialBoundaryMap_single_apply R t ⟨s, hs, h⟩)
  · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨u, hu⟩ => h (hu ▸ u.card_eq)]
    by_contra h1
    have h2 := card_eq_of_incidence_ne_zero (s := s) (t := t.vertices) fun h2 =>
      h1 (by rw [h2, Int.cast_zero])
    rw [t.card_eq] at h2
    omega

/-- The incidence numbers of the two faces between a simplex and a face of codimension two
cancel. -/
theorem sum_incidence_mul_incidence {s t : Finset V} (hs : s.Nonempty) {F : Finset (Finset V)}
    (hF : ∀ u ⊆ t, u.Nonempty → u ∈ F) : ∑ u ∈ F, incidence s u * incidence u t = 0 := by
  by_contra h
  obtain ⟨u, hu, h0⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := card_eq_of_incidence_ne_zero (left_ne_zero_of_mul h0)
  have h2 := card_eq_of_incidence_ne_zero (right_ne_zero_of_mul h0)
  obtain ⟨q, hq⟩ : ∃ q, s.card = q + 1 := Nat.exists_eq_add_one.2 hs.card_pos
  let K : AbstractSimplicialComplex V := ⊤
  let s' : K.Simplex q := ⟨s, hs, hq⟩
  let t' : K.Simplex (q + 2) := ⟨t, card_pos.1 (by omega), by omega⟩
  have h3 : K.simplicialBoundaryMap ℤ q (K.simplicialBoundaryMap ℤ (q + 1)
      (Finsupp.single t' 1)) s' = 0 :=
    DFunLike.congr_fun (LinearMap.congr_fun (simplicialBoundaryMap_comp K ℤ q) _) s'
  rw [simplicialBoundaryMap_apply _ _ (F := F)] at h3
  · refine h (Eq.trans (sum_congr rfl fun u _ => ?_) h3)
    by_cases h4 : u.Nonempty
    · rw [mapDomain_simplicialBoundaryMap_single t' u h4, smul_eq_mul, Int.cast_id]
    · have h5 : incidence s'.vertices u = 0 := by
        rw [not_nonempty_iff_eq_empty.1 h4]
        rfl
      rw [h5, zero_smul, zero_mul]
  · intro u hu
    rw [Finsupp.mem_support_iff, simplicialBoundaryMap_single_apply, Int.cast_id] at hu
    obtain ⟨v, -, h4⟩ := exists_insert_eq_of_incidence_ne_zero hu
    exact hF _ ((subset_insert v _).trans h4.le) (K.isRelLowerSet_faces u.mem).1

end AbstractSimplicialComplex
