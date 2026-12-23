import Canon.Lemmas.BorderedKnot.Duality.CanonicalDD
import Canon.Lemmas.BorderedKnot.MaximumBimodule
import Canon.Lemmas.Links2.BorderedKnot.CanonicalRelation
import Canon.Published2.DDBimodule

/-!
# The coefficients of the canonical type `DD` bimodule

The coefficient of a pure element in the map of the canonical type `DD` bimodule is its partner in
the algebra of the complementary states.
-/

namespace Published2.BorderedKnot.Terms

open _root_.BorderedKnot SliceState SliceAlgebra PureElement
open scoped TensorProduct

variable {m k : ℕ} {S : Finset ℕ} {x y : IdemState m k} {i : ℕ}

theorem mem_iff_ind {z : Finset ℕ} (a : ℕ) : a ∈ z ↔ ind z a = 1 := by
  by_cases h : a ∈ z <;> simp [ind, h]

theorem ind_cases (z : Finset ℕ) (a : ℕ) : ind z a = 0 ∨ ind z a = 1 := by
  by_cases h : a ∈ z <;> simp [ind, h]

theorem ind_sub_ind (y z : Finset ℕ) (a : ℕ) : ind y a - ind z a =
    countFrom y a - countFrom z a - (countFrom y (a + 1) - countFrom z (a + 1)) := by
  rw [countFrom_eq_succ_add_ind y a, countFrom_eq_succ_add_ind z a]
  ring

/-- A pure element whose weight is concentrated at one point and integral begins and ends at the
same state. -/
theorem left_eq_right (p : PureElement m k S) (h : ∀ t, t ≠ i → p.weight t = 0)
    (h' : Even (p.weight i)) : p.left = p.right := by
  have u : ∀ t, t ≠ i → countFrom p.left.1 t - countFrom p.right.1 t = 0 := fun t ht => by
    have := p.min_le t
    rwa [h t ht, Nat.cast_zero, abs_nonpos_iff] at this
  have e : countFrom p.left.1 i - countFrom p.right.1 i = 0 := by
    have h1 := ind_sub_ind p.left.1 p.right.1 i
    have h2 := p.parity i
    have := u (i + 1) (by omega)
    have := ind_cases p.left.1 i
    have := ind_cases p.right.1 i
    rw [Nat.even_iff] at h'
    rw [Int.even_iff] at h2
    omega
  ext a
  have h1 := ind_sub_ind p.left.1 p.right.1 a
  have : ∀ t, countFrom p.left.1 t - countFrom p.right.1 t = 0 := fun t => by
    by_cases ht : t = i
    · exact ht ▸ e
    · exact u t ht
  rw [this, this] at h1
  rw [mem_iff_ind, mem_iff_ind]
  omega

/-- A pure element of weight one half moves one interval past a point. -/
theorem moved_left (hi : i ∈ Finset.Icc 1 m) (p : PureElement m k S)
    (h : p.weight = Pi.single i 1) : CanMove i p.left ∧ moved i p.left = p.right := by
  have hi' := Finset.mem_Icc.1 hi
  have u : ∀ t, t ≠ i → countFrom p.left.1 t - countFrom p.right.1 t = 0 := fun t ht => by
    have := p.min_le t
    rwa [h, Pi.single_eq_of_ne ht, Nat.cast_zero, abs_nonpos_iff] at this
  have e : countFrom p.left.1 i - countFrom p.right.1 i = 1 ∨
      countFrom p.left.1 i - countFrom p.right.1 i = -1 := by
    have h1 := p.min_le i
    have h2 := p.parity i
    rw [h, Pi.single_eq_same] at h1 h2
    rw [abs_le] at h1
    rw [Int.even_iff] at h2
    push_cast at h1 h2
    omega
  have c := fun a => And.intro (ind_cases p.left.1 a) (ind_cases p.right.1 a)
  have d := ind_sub_ind p.left.1 p.right.1
  have d1 := d i
  have d2 := d (i - 1)
  rw [Nat.sub_add_cancel hi'.1, u (i - 1) (by omega)] at d2
  rw [u (i + 1) (by omega)] at d1
  have c1 := c i
  have c2 := c (i - 1)
  constructor
  · rw [CanMove, mem_iff_ind, mem_iff_ind]
    omega
  · ext a
    rw [mem_moved hi, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [mem_iff_ind, mem_iff_ind, h1]
      omega
    · rw [mem_iff_ind, mem_iff_ind, h2]
      omega
    · have d3 := d a
      have c3 := c a
      rw [u a h2, u (a + 1) (by omega)] at d3
      rw [mem_iff_ind, mem_iff_ind]
      omega

open Classical in
theorem coefficient_mono {m' k' : ℕ} {S' : Finset ℕ} (p : PureElement m k S) (W : ℕ → ℕ)
    (J : Finset ℕ) (c : SliceAlgebra m' k' S') :
    DDBimodule.coefficient p (mono S x y W J ⊗ₜ c) =
      if p.left = x ∧ p.right = y ∧ p.weight = W ∧ p.gens = J then c else 0 := by
  rw [DDBimodule.coefficient, TensorProduct.lift.tmul, mono]
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [ofData_self, ofOption, extend_basisElem, if_pos rfl]
    rfl
  · cases e : ofData (S := S) x y W J with
    | none => simp [ofOption]
    | some q =>
      rw [ofOption, extend_basisElem, if_neg]
      · rfl
      · rintro rfl
        exact h (eq_of_ofData e)

/-- The partner of a factor of a term is the other factor. -/
theorem letterMap_of_term {t : Bool × ℕ} (ht : t.2 ∈ Finset.Icc 1 m) {p : PureElement m k S}
    (h : p.weight = termWeight S t) (h' : p.gens = termGens S t) :
    (Applies p.left t ∧ termTo t p.left = p.right) ∧
      letterMap p = factor (Finset.Icc 1 m \ S) (complement p.left) t := by
  obtain ⟨c, i⟩ := t
  have key {y : IdemState m (m + 1 - k)} {W : ℕ → ℕ} {J : Finset ℕ} (hp : p.IsLetter)
      (hy : complement p.right = y)
      (hW : (fun t => if p.weight t = 2 then 0 else p.totalWeight t) = W)
      (hJ : (Finset.Icc 1 m).filter (p.weight · = 2) = J) :
      letterMap p = mono (Finset.Icc 1 m \ S) (complement p.left) y W J := by
    rw [letterMap, partner, if_pos hp, ← hy, ← hW, ← hJ]
    rfl
  cases c
  · have e : p.left = p.right := left_eq_right (i := i) p (fun t ht => by
      rw [h, termWeight]
      split_ifs <;> simp_all) (by
      rw [h, termWeight]
      split_ifs <;> simp_all)
    refine ⟨⟨(fun a => by cases a), e⟩, ?_⟩
    have hw : p.totalWeight = Pi.single i 2 := by
      funext t
      by_cases hi : i ∈ S
      · by_cases hti : t = i <;> simp [totalWeight, h, h', termWeight, termGens, hi, hti]
      · simp [totalWeight, h, h', termWeight, termGens, hi]
    refine key ⟨i, by simp [hw], fun t ht => by simp [hw, ht]⟩ (e ▸ rfl) ?_ ?_
    · funext t
      by_cases hi : i ∈ S <;> by_cases hti : t = i <;>
        simp_all [termWeight, termGens]
    · ext t
      by_cases hi : i ∈ S <;> by_cases hti : t = i <;>
        simp_all [termWeight, termGens]
  · obtain ⟨h1, h2⟩ := moved_left ht p h
    refine ⟨⟨fun _ => h1, h2⟩, ?_⟩
    have e : p.totalWeight = Pi.single i 1 := by
      funext t
      simp [totalWeight, h, h', termWeight, termGens]
    refine key ⟨i, by simp [e], fun t ht => by simp [e, ht]⟩ ?_ ?_ ?_
    · rw [← h2, complement_moved ht]
      rfl
    · funext t
      by_cases hti : t = i <;> simp [h, e, termWeight, hti]
    · ext t
      by_cases hti : t = i <;> simp [h, termWeight, termGens, hti]

/-- An element with a partner is a factor of a term. -/
theorem exists_term {p : PureElement m k S} (h : letterMap p ≠ 0) :
    ∃ t : Bool × ℕ, t.2 ∈ Finset.Icc 1 m ∧ p.weight = termWeight S t ∧ p.gens = termGens S t := by
  have hp : p.IsLetter := by_contra fun a => h (letterMap_of_not_isLetter a)
  obtain ⟨i, hi, him, ⟨hw, hg⟩ | ⟨hw, hg⟩ | ⟨hw, hg⟩⟩ := hp.shape
  · exact ⟨(true, i), Finset.mem_Icc.2 ⟨hi, him⟩, hw, hg⟩
  · refine ⟨(false, i), Finset.mem_Icc.2 ⟨hi, him⟩, ?_⟩
    have hS : i ∉ S := fun hS => by
      obtain ⟨u, hu⟩ : ∃ u, p.partner = some u :=
        Option.ne_none_iff_exists'.1 fun a => h (by rw [letterMap, a]; rfl)
      have hiu : i ∈ u.gens := by
        rw [(data_of_partner hu).2.2.2.2, hw]
        simp [hi, him]
      exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 (u.gens_subset hiu)).1).2 hS
    simp [termWeight, termGens, hS, hw, hg]
  · have hS : i ∈ S := (Finset.mem_inter.1 (p.gens_subset (by simp [hg]))).1
    exact ⟨(false, i), Finset.mem_Icc.2 ⟨hi, him⟩, by simp [termWeight, hS, hw],
      by simp [termGens, hS, hg]⟩

theorem term_unique {s t : Bool × ℕ} (h : termWeight S s = termWeight S t)
    (h' : termGens S s = termGens S t) : s = t := by
  obtain ⟨c, i⟩ := s
  obtain ⟨d, j⟩ := t
  have h1 := congrFun h i
  have h2 := Finset.ext_iff.1 h' i
  cases c <;> cases d <;> by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hij : i = j <;>
    simp_all [termWeight, termGens]

/-- The coefficient of a pure element in the map of the canonical type `DD` bimodule. -/
theorem coefficient_entry (p : PureElement m k S) :
    DDBimodule.coefficient p (entry S p.left p.right) = letterMap p := by
  classical
  have key : ∀ t, DDBimodule.coefficient p (if Applies p.left t ∧ termTo t p.left = p.right then
      term S p.left t else 0) = if (Applies p.left t ∧ termTo t p.left = p.right) ∧
        p.weight = termWeight S t ∧ p.gens = termGens S t then
          factor (Finset.Icc 1 m \ S) (complement p.left) t else 0 := fun t => by
    by_cases h : Applies p.left t ∧ termTo t p.left = p.right
    · rw [if_pos h, term, factor, coefficient_mono]
      simp [h]
    · rw [if_neg h, if_neg fun a => h a.1, map_zero]
  rw [entry, map_sum, Finset.sum_congr rfl fun t _ => key t]
  by_cases h : ∃ t : Bool × ℕ, t.2 ∈ Finset.Icc 1 m ∧ p.weight = termWeight S t ∧
      p.gens = termGens S t
  · obtain ⟨t, ht, h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := letterMap_of_term ht h1 h2
    rw [h4, Finset.sum_eq_single_of_mem t (by simpa using ht) fun s _ hs => if_neg fun a =>
      hs (term_unique (a.2.1.symm.trans h1) (a.2.2.symm.trans h2)), if_pos ⟨h3, h1, h2⟩]
  · rw [Finset.sum_eq_zero fun t ht => if_neg fun a => h ⟨t, (Finset.mem_product.1 ht).2, a.2⟩,
      not_not.1 (mt exists_term h)]

end Published2.BorderedKnot.Terms
