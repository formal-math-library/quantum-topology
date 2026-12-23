/-
Edges of the cubic lattice meet only in common vertices, so a lattice link is a polygonal link.
-/
import Canon.Knot.Polygonal
import Canon.Published2.LatticeLink

/-!
# Lattice links are polygonal links

Two edges of the cubic lattice that have a point in common are equal or meet in a common end.  So
the closed polygons of a lattice link are simple and pairwise disjoint.

* `Published2.LatticeLink.isPolygonalLink_carrier`: the carrier of a lattice link with `n`
  components is a polygonal link with `n` components.
-/

namespace Published2.LatticeLink

/-- The point of `ℝ³` with given integer coordinates. -/
def toSpace (a : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) := !₂[(a 0 : ℝ), a 1, a 2]

theorem toSpace_apply (a : Fin 3 → ℤ) (k : Fin 3) : toSpace a k = a k := by
  fin_cases k <;> rfl

/-- The points of the edge between two lattice points, in coordinates. -/
theorem mem_segment_toSpace {a b : Fin 3 → ℤ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ segment ℝ (toSpace a) (toSpace b) ↔
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, x j = a j + s * (b j - a j) := by
  rw [segment_eq_image_lineMap]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  constructor
  · rintro rfl j
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, toSpace_apply, smul_eq_mul]
    ring
  · intro h
    ext j
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, toSpace_apply, smul_eq_mul, h j]
    ring

/-- A vector of `ℤ³` of length one for the sum norm is a coordinate vector up to sign. -/
theorem exists_of_sum_abs_eq_one {e : Fin 3 → ℤ} (h : ∑ k, |e k| = 1) :
    ∃ k, (e k = 1 ∨ e k = -1) ∧ ∀ j ≠ k, e j = 0 := by
  rw [Fin.sum_univ_three] at h
  have h0 := abs_nonneg (e 0)
  have h1 := abs_nonneg (e 1)
  have h2 := abs_nonneg (e 2)
  have hz : ∀ x : ℤ, |x| = 1 → x = 1 ∨ x = -1 := fun x hx => (abs_eq zero_le_one).1 hx
  rcases (by omega : |e 0| = 1 ∧ |e 1| = 0 ∧ |e 2| = 0 ∨ |e 0| = 0 ∧ |e 1| = 1 ∧ |e 2| = 0 ∨
    |e 0| = 0 ∧ |e 1| = 0 ∧ |e 2| = 1) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · refine ⟨0, hz _ a, fun j hj => ?_⟩
    fin_cases j <;> simp_all
  · refine ⟨1, hz _ b, fun j hj => ?_⟩
    fin_cases j <;> simp_all
  · refine ⟨2, hz _ c, fun j hj => ?_⟩
    fin_cases j <;> simp_all

/-- Two edges of the lattice that meet: either both points are the first ends, or the edges are
equal, with the same or with opposite directions. -/
theorem edge_cases {a b a' b' : Fin 3 → ℤ} (h : ∑ k, |b k - a k| = 1) (h' : ∑ k, |b' k - a' k| = 1)
    {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (he : AffineMap.lineMap (toSpace a) (toSpace b) s =
      AffineMap.lineMap (toSpace a') (toSpace b') t) :
    a = a' ∧ s = 0 ∧ t = 0 ∨ a = a' ∧ b = b' ∧ s = t ∨ a = b' ∧ b = a' := by
  obtain ⟨k, hk, hk0⟩ := exists_of_sum_abs_eq_one (e := fun k => b k - a k) h
  obtain ⟨m, hm, hm0⟩ := exists_of_sum_abs_eq_one (e := fun k => b' k - a' k) h'
  have hco : ∀ j, (a j : ℝ) + s * (b j - a j) = a' j + t * (b' j - a' j) := by
    intro j
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x j) he
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, toSpace_apply, smul_eq_mul] at this
    linarith
  have hkR : (b k - a k : ℝ) = 1 ∨ (b k - a k : ℝ) = -1 := by
    rcases hk with hk | hk
    · exact Or.inl (by exact_mod_cast hk)
    · exact Or.inr (by exact_mod_cast hk)
  have hmR : (b' m - a' m : ℝ) = 1 ∨ (b' m - a' m : ℝ) = -1 := by
    rcases hm with hm | hm
    · exact Or.inl (by exact_mod_cast hm)
    · exact Or.inr (by exact_mod_cast hm)
  have hk0R : ∀ j ≠ k, (b j - a j : ℝ) = 0 := fun j hj => by exact_mod_cast hk0 j hj
  have hm0R : ∀ j ≠ m, (b' j - a' j : ℝ) = 0 := fun j hj => by exact_mod_cast hm0 j hj
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have hint : ∀ d : ℤ, (d : ℝ) < 1 → (-1 : ℝ) < d → d = 0 := fun d h1 h2 => by
    have h3 : d < 1 := by exact_mod_cast h1
    have h4 : -1 < d := by exact_mod_cast h2
    omega
  by_cases hkm : k = m
  · subst hkm
    have hc := hco k
    have hj : ∀ j ≠ k, a j = a' j ∧ b j = a j ∧ b' j = a' j := fun j hj => by
      have h1 := hco j
      rw [hk0R j hj, hm0R j hj, mul_zero, mul_zero, add_zero, add_zero] at h1
      have h2 := hk0 j hj
      have h3 := hm0 j hj
      exact ⟨by exact_mod_cast h1, by omega, by omega⟩
    have hext : ∀ {x y : Fin 3 → ℤ}, x k = y k → (∀ j ≠ k, x j = y j) → x = y :=
      fun h1 h2 => funext fun j => if h : j = k then h ▸ h1 else h2 j h
    rcases hk with hk | hk <;> rcases hm with hm | hm <;>
      rw [show (b k - a k : ℝ) = ((b k - a k : ℤ) : ℝ) by push_cast; rfl,
        show (b' k - a' k : ℝ) = ((b' k - a' k : ℤ) : ℝ) by push_cast; rfl, hk, hm] at hc <;>
      push_cast at hc
    · have hd : a' k - a k = 0 := hint _ (by push_cast; linarith) (by push_cast; linarith)
      have hdR : (a' k : ℝ) - a k = 0 := by exact_mod_cast hd
      exact Or.inr (Or.inl ⟨hext (by omega) fun j h => (hj j h).1,
        hext (by omega) fun j h => by have := hj j h; omega, by linarith⟩)
    · rcases (by
        have h1 : (a' k - a k : ℤ) < 2 := by
          have : ((a' k - a k : ℤ) : ℝ) < 2 := by push_cast; linarith
          exact_mod_cast this
        have h2 : -1 < (a' k - a k : ℤ) := by
          have : (-1 : ℝ) < ((a' k - a k : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega : a' k - a k = 0 ∨ a' k - a k = 1) with hd | hd
      · have hdR : (a' k : ℝ) - a k = 0 := by exact_mod_cast hd
        exact Or.inl ⟨hext (by omega) fun j h => (hj j h).1, by linarith, by linarith⟩
      · exact Or.inr (Or.inr ⟨hext (by omega) fun j h => by have := hj j h; omega,
          hext (by omega) fun j h => by have := hj j h; omega⟩)
    · rcases (by
        have h1 : (a k - a' k : ℤ) < 2 := by
          have : ((a k - a' k : ℤ) : ℝ) < 2 := by push_cast; linarith
          exact_mod_cast this
        have h2 : -1 < (a k - a' k : ℤ) := by
          have : (-1 : ℝ) < ((a k - a' k : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega : a k - a' k = 0 ∨ a k - a' k = 1) with hd | hd
      · have hdR : (a k : ℝ) - a' k = 0 := by exact_mod_cast hd
        exact Or.inl ⟨hext (by omega) fun j h => (hj j h).1, by linarith, by linarith⟩
      · exact Or.inr (Or.inr ⟨hext (by omega) fun j h => by have := hj j h; omega,
          hext (by omega) fun j h => by have := hj j h; omega⟩)
    · have hd : a' k - a k = 0 := hint _ (by push_cast; linarith) (by push_cast; linarith)
      have hdR : (a' k : ℝ) - a k = 0 := by exact_mod_cast hd
      exact Or.inr (Or.inl ⟨hext (by omega) fun j h => (hj j h).1,
        hext (by omega) fun j h => by have := hj j h; omega, by linarith⟩)
  · left
    have h1 := hco k
    have h2 := hco m
    rw [hm0R k hkm, mul_zero, add_zero] at h1
    rw [hk0R m (Ne.symm hkm), mul_zero, add_zero] at h2
    have hs : s = 0 := by
      have h3 : a' k - a k = 0 := by
        refine hint _ ?_ ?_ <;> push_cast <;> rcases hkR with h | h <;> rw [h] at h1 <;> linarith
      have h4 : (a' k : ℝ) - a k = 0 := by exact_mod_cast h3
      rcases hkR with h | h <;> rw [h] at h1 <;> linarith
    have ht : t = 0 := by
      have h3 : a m - a' m = 0 := by
        refine hint _ ?_ ?_ <;> push_cast <;> rcases hmR with h | h <;> rw [h] at h2 <;> linarith
      have h4 : (a m : ℝ) - a' m = 0 := by exact_mod_cast h3
      rcases hmR with h | h <;> rw [h] at h2 <;> linarith
    refine ⟨funext fun j => ?_, hs, ht⟩
    have := hco j
    rw [hs, ht, zero_mul, zero_mul, add_zero, add_zero] at this
    exact_mod_cast this

section Cycle

variable {α : Type*}

/-- The pairs of consecutive members of a cyclic list with at least two members are the pairs of
consecutive members of the list, the first one following the last. -/
theorem exists_coe_cons_cons_iff {l : List α} {m : ℕ} (hl : l.length = m + 1) (hm : 1 ≤ m)
    {a b : α} : (∃ l' : List α, (l : Cycle α) = (a :: b :: l' : List α)) ↔
      ∃ k : Fin (m + 1), l.get (k.cast hl.symm) = a ∧ l.get ((k + 1).cast hl.symm) = b := by
  constructor
  · rintro ⟨l', h⟩
    obtain ⟨r, hr⟩ := Cycle.coe_eq_coe.1 h
    refine ⟨⟨r % (m + 1), Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · have h0 : (l.rotate r)[0]? = some a := by rw [hr]; rfl
      rw [List.getElem?_rotate (by omega), zero_add, hl] at h0
      rw [List.get_eq_getElem]
      exact (List.getElem_eq_iff _).2 h0
    · have h1 : (l.rotate r)[1]? = some b := by rw [hr]; rfl
      rw [List.getElem?_rotate (by omega), hl] at h1
      rw [List.get_eq_getElem]
      refine (List.getElem_eq_iff _).2 ?_
      rw [← h1]
      congr 1
      simp [Fin.val_add, add_comm]
  · rintro ⟨k, rfl, rfl⟩
    have hlen : (l.rotate k).length = m + 1 := by rw [List.length_rotate, hl]
    match h : l.rotate k, hlen with
    | [x], hx => simp at hx; omega
    | x :: y :: l', _ =>
      refine ⟨l', Cycle.coe_eq_coe.2 ⟨k, ?_⟩⟩
      rw [h]
      have h0 : (l.rotate k)[0]? = some x := by rw [h]; rfl
      have h1 : (l.rotate k)[1]? = some y := by rw [h]; rfl
      rw [List.getElem?_rotate (by omega), zero_add, hl, Nat.mod_eq_of_lt k.2] at h0
      rw [List.getElem?_rotate (by omega), hl] at h1
      congr 1
      · exact ((List.getElem_eq_iff _).2 h0).symm
      · congr 1
        refine ((List.getElem_eq_iff _).2 ?_).symm
        rw [← h1]
        congr 1
        simp [Fin.val_add, add_comm]

end Cycle

variable {n : ℕ} {c : Fin n → Cycle (Fin 3 → ℤ)}

/-- Consecutive points of a closed walk of a lattice link are neighbours. -/
theorem IsLatticeLink.sum_abs (h : IsLatticeLink c) {i : Fin n} {a b : Fin 3 → ℤ}
    {l : List (Fin 3 → ℤ)} (hc : c i = (a :: b :: l : List _)) : ∑ k, |b k - a k| = 1 := by
  have := h.chain i
  rw [hc, Cycle.chain_coe_cons] at this
  exact (List.isChain_cons_cons.1 this).1

/-- The closed polygon of the `i`-th component. -/
def polygon (c : Fin n → Cycle (Fin 3 → ℤ)) (i : Fin n) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ (a b : Fin 3 → ℤ) (l : List (Fin 3 → ℤ)), c i = (a :: b :: l : List _) ∧
    x ∈ segment ℝ (toSpace a) (toSpace b)}

theorem carrier_eq_iUnion (c : Fin n → Cycle (Fin 3 → ℤ)) : carrier c = ⋃ i, polygon c i := by
  ext x
  simp only [carrier, polygon, toSpace, Set.mem_iUnion, Set.mem_ofPred_eq]

/-- The closed polygon of a component of a lattice link is simple. -/
theorem IsLatticeLink.isPolygonal (h : IsLatticeLink c) (i : Fin n) :
    Knot.IsPolygonal (polygon c i) := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep (c i)
  have hl : c i = (l : Cycle _) := hl.symm
  have h3 := h.three_le_length i
  have hnd := h.nodup i
  rw [hl, Cycle.length_coe] at h3
  rw [hl, Cycle.nodup_coe_iff] at hnd
  obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := ⟨l.length - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  let v : Fin (m + 1) → Fin 3 → ℤ := fun k => l.get (k.cast hm.symm)
  have hv : Function.Injective v := fun k k' hk => by
    simpa [Fin.ext_iff] using List.nodup_iff_injective_get.1 hnd hk
  have hedge : ∀ a b : Fin 3 → ℤ, (∃ l' : List (Fin 3 → ℤ), c i = (a :: b :: l' : List _)) ↔
      ∃ k, v k = a ∧ v (k + 1) = b := fun a b => by
    rw [hl]
    exact exists_coe_cons_cons_iff hm (by omega)
  have hunit : ∀ k, ∑ j, |v (k + 1) j - v k j| = 1 := fun k => by
    obtain ⟨l', hl'⟩ := (hedge _ _).2 ⟨k, rfl, rfl⟩
    exact h.sum_abs hl'
  have hne : ∀ k : Fin (m + 1), k + 1 + 1 ≠ k := fun k hk => by
    have := congrArg Fin.val hk
    simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod] at this
    have hk := k.2
    rcases Nat.lt_or_ge (k.val + 1 + 1) (m + 1) with h1 | h1
    · rw [Nat.add_assoc] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at this
      omega
  refine ⟨m, fun k => toSpace (v k), ?_, ?_⟩
  · rintro ⟨k, s⟩ ⟨-, hs⟩ ⟨k', t⟩ ⟨-, ht⟩ he
    rcases edge_cases (hunit k) (hunit k') hs ht he with ⟨h1, rfl, rfl⟩ | ⟨h1, -, rfl⟩ | ⟨h1, h2⟩
    · rw [hv h1]
    · rw [hv h1]
    · have h1 := hv h1
      have h2 := hv h2
      exact absurd (h1 ▸ h2 : k + 1 = k') (fun h3 => hne k (by rw [h3, ← h1]))
  · ext x
    constructor
    · rintro ⟨⟨k, s⟩, ⟨-, hs⟩, rfl⟩
      obtain ⟨l', hl'⟩ := (hedge _ _).2 ⟨k, rfl, rfl⟩
      refine ⟨_, _, l', hl', ?_⟩
      rw [segment_eq_image_lineMap]
      exact ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩
    · rintro ⟨a, b, l', hl', hx⟩
      obtain ⟨k, rfl, rfl⟩ := (hedge a b).1 ⟨l', hl'⟩
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx
      rcases hs1.lt_or_eq with hs | rfl
      · exact ⟨(k, s), ⟨Set.mem_univ _, hs0, hs⟩, rfl⟩
      · refine ⟨(k + 1, 0), ⟨Set.mem_univ _, le_rfl, one_pos⟩, ?_⟩
        simp [Knot.polygonPath]

/-- Two edges of the lattice that meet have a common end. -/
theorem exists_common_end {a b a' b' : Fin 3 → ℤ} (h : ∑ k, |b k - a k| = 1)
    (h' : ∑ k, |b' k - a' k| = 1) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ segment ℝ (toSpace a) (toSpace b)) (hx' : x ∈ segment ℝ (toSpace a') (toSpace b')) :
    a = a' ∨ a = b' ∨ b = a' ∨ b = b' := by
  have key : ∀ {a b : Fin 3 → ℤ}, ∑ k, |b k - a k| = 1 → x ∈ segment ℝ (toSpace a) (toSpace b) →
      ∃ p q : Fin 3 → ℤ, (p = a ∧ q = b ∨ p = b ∧ q = a) ∧ ∑ k, |q k - p k| = 1 ∧
        ∃ s ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap (toSpace p) (toSpace q) s = x := by
    intro a b h hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hx
    rcases hs1.lt_or_eq with hs2 | rfl
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, h, s, ⟨hs0, hs2⟩, hs⟩
    · refine ⟨b, a, Or.inr ⟨rfl, rfl⟩, ?_, 0, ⟨le_rfl, one_pos⟩, ?_⟩
      · rw [← h]
        exact Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
      · rw [← hs, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  obtain ⟨p, q, hpq, hu, s, hs, h1⟩ := key h hx
  obtain ⟨p', q', hpq', hu', t, ht, h2⟩ := key h' hx'
  have := edge_cases hu hu' hs ht (h1.trans h2.symm)
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- A lattice link with `n` components is a polygonal link with `n` components. -/
theorem isPolygonalLink_carrier (h : IsLatticeLink c) : Knot.IsPolygonalLink (carrier c) n := by
  refine ⟨polygon c, h.isPolygonal, fun i j hij => ?_, carrier_eq_iUnion c⟩
  refine Set.disjoint_left.2 ?_
  rintro x ⟨a, b, l, hc, hx⟩ ⟨a', b', l', hc', hx'⟩
  have hmem : ∀ {i : Fin n} {a b : Fin 3 → ℤ} {l : List (Fin 3 → ℤ)},
      c i = (a :: b :: l : List _) → a ∈ c i ∧ b ∈ c i := fun h => by
    rw [h]
    exact ⟨Cycle.mem_coe_iff.2 (by simp), Cycle.mem_coe_iff.2 (by simp)⟩
  obtain ⟨h1, h2⟩ := hmem hc
  obtain ⟨h3, h4⟩ := hmem hc'
  rcases exists_common_end (h.sum_abs hc) (h.sum_abs hc') hx hx' with rfl | rfl | rfl | rfl
  · exact h.disjoint hij h1 h3
  · exact h.disjoint hij h1 h4
  · exact h.disjoint hij h2 h3
  · exact h.disjoint hij h2 h4

end Published2.LatticeLink
