import Canon.Lemmas.GeometricCanonicalBasis.CellCount
import Canon.Lemmas.GeometricCanonicalBasis.PairCell

/-!
# The dimensions of the cells of pairs of flags

A cell of pairs of flags is described by three functions on the places of the vector spaces: `P'`
gives the blocks of the second flag, `Q` those of its standard numbering, and `P` the blocks of the
first flag in an adapted basis of the second one. The dimensions of the cell and of the schemes of
flags are numbers of pairs of places. For flags whose blocks are lines, except that the first block
can be larger, twice the codimension of the cell is thus a number of free places and a sum over the
inversions of a permutation.

## Main results

* `degree_eq`: the dimensions in terms of inversions.
* `IsWordPlace.sum_freeBelow`, `IsWordPlace.sum_inversionCount`: the two sums for flags of lines.
* `card_chartIndex_eq_sum`, `card_cellIndex_eq_sum`: the dimensions as numbers of pairs of places.
-/

universe u

open Finset

open KLRAlgebra (invPairing)

namespace ComparisonTheorems.GeometricCanonicalBasis

section Count

/-- The number of pairs with a given property, as a sum over bijective images. -/
theorem card_pairs {α α' β β' : Type*} [Fintype α'] [Fintype β'] (σ : α ≃ α') (τ : β ≃ β')
    (r : α' → β' → Prop) [DecidableRel r] :
    (Nat.card {p : α × β // r (σ p.1) (τ p.2)} : ℤ) = ∑ a, ∑ b, if r a b then 1 else 0 := by
  have e : {p : α × β // r (σ p.1) (τ p.2)} ≃ {p : α' × β' // r p.1 p.2} :=
    (σ.prodCongr τ).subtypeEquiv fun p => Iff.rfl
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_product',
    Finset.univ_product_univ, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  simp

end Count

section Degree

variable {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq I] {out inn : Ω → I} {N : I → ℕ}

/-- The number of pairs of places at `i` and `j` that are ordered by `P` and inverted by `Q`. -/
def inversionCount (P Q : ∀ i, Fin (N i) → ℕ) (i j : I) : ℤ :=
  ∑ a, ∑ b, if P i a < P j b ∧ Q j b < Q i a then 1 else 0

/-- A sum over the pairs of vertices with the Cartan matrix of a graph is a sum over the vertices
and the edges. -/
theorem sum_cartan_mul {c : I → I → ℤ} (hc : ∀ i j, c i j =
      (if i = j then 2 else 0) - Nat.card {h // s(out h, inn h) = s(i, j)})
    (hloop : ∀ h, out h ≠ inn h) (f : I → I → ℤ) : ∑ i, ∑ j, c i j * f i j =
      2 * ∑ i, f i i - ∑ h, (f (out h) (inn h) + f (inn h) (out h)) := by
  have h₁ (i j : I) : (Nat.card {h // s(out h, inn h) = s(i, j)} : ℤ) =
      ∑ h, ((if i = out h ∧ j = inn h then 1 else 0) + if i = inn h ∧ j = out h then 1 else 0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have := hloop h
    by_cases h₁ : i = out h ∧ j = inn h
    · obtain ⟨rfl, rfl⟩ := h₁
      simp [this]
    · by_cases h₂ : i = inn h ∧ j = out h
      · obtain ⟨rfl, rfl⟩ := h₂
        simp [this.symm, Sym2.eq_swap]
      · have : ¬ s(out h, inn h) = s(i, j) := fun h' => by
          rcases Sym2.eq_iff.1 h' with h' | h'
          · exact h₁ ⟨h'.1.symm, h'.2.symm⟩
          · exact h₂ ⟨h'.2.symm, h'.1.symm⟩
        simp [h₁, h₂, this]
  have h₂ (i₀ j₀ : Ω → I) : ∑ i, ∑ j, ∑ h, (if i = i₀ h ∧ j = j₀ h then (1 : ℤ) else 0) * f i j =
      ∑ h, f (i₀ h) (j₀ h) := by
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (i₀ h), Finset.sum_eq_single (j₀ h)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  simp_rw [hc, h₁, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, add_mul, Finset.sum_add_distrib,
    h₂]
  simp [Finset.mul_sum]

/-- The dimensions of the two charts minus twice the dimension of the cell, in terms of the free
places of the second flag and of the inversions between the two flags. -/
theorem degree_eq {c : I → I → ℤ} (hc : ∀ i j, c i j =
      (if i = j then 2 else 0) - Nat.card {h // s(out h, inn h) = s(i, j)})
    (hloop : ∀ h, out h ≠ inn h) {P P' Q : ∀ i, Fin (N i) → ℕ} (hQ : ∀ i, Monotone (Q i))
    (hPQ : ∀ i j x y, P i x = P j y ↔ Q i x = Q j y)
    (hQP : ∀ i, ∑ a, ∑ b, (if Q i a < Q i b then (1 : ℤ) else 0) =
      ∑ a, ∑ b, if P' i a < P' i b then 1 else 0) :
    ((∑ i, ∑ a, ∑ b, if P i a < P i b then (1 : ℤ) else 0) +
        ∑ h, ∑ x, ∑ y, if P (out h) y ≤ P (inn h) x then 1 else 0) +
      ((∑ i, ∑ a, ∑ b, if P' i a < P' i b then (1 : ℤ) else 0) +
        ∑ h, ∑ x, ∑ y, if Q (out h) y ≤ Q (inn h) x then 1 else 0) -
      2 * (((∑ i, ∑ a, ∑ b, if P' i a < P' i b ∧ b < a then (1 : ℤ) else 0) +
        ∑ i, ∑ a, ∑ b, if P i a < P i b ∧ b < a then 1 else 0) +
          ∑ h, ∑ x, ∑ y, if P (out h) y ≤ P (inn h) x ∧ Q (out h) y ≤ Q (inn h) x then 1 else 0) =
      2 * (∑ i, ∑ b, ∑ a, if P' i a < P' i b ∧ a < b then (1 : ℤ) else 0) -
        ∑ i, ∑ j, c i j * inversionCount P Q i j := by
  have h₁ (i : I) : ∑ a, ∑ b, (if P i a < P i b then (1 : ℤ) else 0) =
      ∑ a, ∑ b, if Q i a < Q i b then 1 else 0 := by
    have key (R : Fin (N i) → ℕ) : 2 * ∑ a, ∑ b, (if R a < R b then (1 : ℤ) else 0) =
        ∑ a, ∑ b, if R a = R b then 0 else 1 := by
      rw [two_mul]
      nth_rw 2 [Finset.sum_comm]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> omega
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rw [key, key]
    simp_rw [hPQ]
  have h₂ (i : I) : ∑ a, ∑ b, (if P' i a < P' i b then (1 : ℤ) else 0) =
      (∑ a, ∑ b, if P' i a < P' i b ∧ b < a then 1 else 0) +
        ∑ b, ∑ a, if P' i a < P' i b ∧ a < b then 1 else 0 := by
    nth_rw 3 [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt]
  have h₃ (i : I) : ∑ a, ∑ b, (if P i a < P i b ∧ b < a then (1 : ℤ) else 0) =
      inversionCount P Q i i := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => if_congr ?_ rfl rfl
    refine and_congr_right fun h => ⟨fun h' => (hQ i h'.le).lt_of_ne fun e => ?_,
      (hQ i).reflect_lt⟩
    exact h.ne' ((hPQ _ _ _ _).2 e)
  have h₄ (h : Ω) : (∑ x, ∑ y, if P (out h) y ≤ P (inn h) x then (1 : ℤ) else 0) +
      (∑ x, ∑ y, if Q (out h) y ≤ Q (inn h) x then 1 else 0) -
        2 * (∑ x, ∑ y, if P (out h) y ≤ P (inn h) x ∧ Q (out h) y ≤ Q (inn h) x then 1 else 0) =
      inversionCount P Q (out h) (inn h) + inversionCount P Q (inn h) (out h) := by
    rw [inversionCount, inversionCount]
    nth_rw 4 [Finset.sum_comm]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have := hPQ (inn h) (out h) x y
    split_ifs <;> omega
  rw [sum_cartan_mul hc hloop]
  simp_rw [← h₄, h₂, h₃, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have h₅ : ∑ i, ∑ a, ∑ b, (if P i a < P i b then (1 : ℤ) else 0) = ∑ i,
      ((∑ a, ∑ b, if P' i a < P' i b ∧ b < a then 1 else 0) +
        ∑ b, ∑ a, if P' i a < P' i b ∧ a < b then 1 else 0) :=
    Finset.sum_congr rfl fun i _ => by rw [h₁, hQP, h₂]
  rw [Finset.sum_add_distrib] at h₅
  linarith

end Degree

section Word

variable {I : Type*} {n s : ℕ} {w w' : Fin n → I} {N : I → ℕ} {P P' Q : ∀ i, Fin (N i) → ℕ}

/-- Pairs of an index and a number are equal when their indices and their numbers are. -/
theorem sigma_fin_ext {i j : I} (e : i = j) {x : Fin (N i)} {y : Fin (N j)} (h : (x : ℕ) = y) :
    (⟨i, x⟩ : Σ i, Fin (N i)) = ⟨j, y⟩ := by
  subst e
  rw [Fin.ext h]

/-- The places of a flag whose blocks from `s` on are lines, the block `s + q` at the vertex
`w q`. -/
structure IsWordPlace (s : ℕ) (w : Fin n → I) (P : ∀ i, Fin (N i) → ℕ) : Prop where
  exists_eq {i x} : s ≤ P i x → ∃ q, w q = i ∧ P i x = s + q
  eq_of_eq {i x y} : s ≤ P i x → P i x = P i y → x = y
  exists_apply q : ∃ x, P (w q) x = s + q

namespace IsWordPlace

/-- The place of the block `s + q`. -/
noncomputable def place (h : IsWordPlace s w P) (q : Fin n) : Fin (N (w q)) :=
  (h.exists_apply q).choose

/-- The place of the `q`-th letter lies in the block with number `s + q`. -/
theorem apply_place (h : IsWordPlace s w P) (q : Fin n) : P (w q) (h.place q) = s + q :=
  (h.exists_apply q).choose_spec

/-- The places of the blocks from `s` on, together. -/
theorem exists_place_eq (h : IsWordPlace s w P) {i : I} {x : Fin (N i)} (hx : s ≤ P i x) :
    ∃ q, (⟨w q, h.place q⟩ : Σ i, Fin (N i)) = ⟨i, x⟩ := by
  obtain ⟨q, rfl, hq⟩ := h.exists_eq hx
  exact ⟨q, congrArg (Sigma.mk (w q)) (h.eq_of_eq hx (hq.trans (h.apply_place q).symm)).symm⟩

/-- Different letters have different places. -/
theorem injective_place (h : IsWordPlace s w P) :
    Function.Injective fun q => (⟨w q, h.place q⟩ : Σ i, Fin (N i)) := fun q q' e => by
  have := congrArg (fun y : Σ i, Fin (N i) => P y.1 y.2) e
  simp only [apply_place] at this
  exact Fin.ext (by omega)

/-- A sum over all places where only those of the blocks from `s` on contribute. -/
theorem sum_place [Fintype I] (h : IsWordPlace s w P) {M : Type*} [AddCommMonoid M]
    (f : ∀ i, Fin (N i) → M) (hf : ∀ i x, P i x < s → f i x = 0) :
    ∑ i, ∑ x, f i x = ∑ q, f (w q) (h.place q) := by
  rw [← Fintype.sum_sigma']
  refine (Finset.sum_of_injOn _ h.injective_place.injOn (fun _ _ => Finset.mem_coe.2
    (Finset.mem_univ _)) (fun y _ hy => hf _ _ (not_le.1 fun hs => hy ?_)) fun q _ => rfl).symm
  obtain ⟨q, hq⟩ := h.exists_place_eq hs
  exact ⟨q, Finset.mem_coe.2 (Finset.mem_univ q), hq⟩

variable [Fintype I] [DecidableEq I]

/-- The pairs of places `a < b` with `b` in a later block, over all vertices, are as many as the
free places below the places of the letters. -/
theorem sum_freeBelow (h : IsWordPlace s w P) (hs : s ≤ 1) :
    ∑ i, ∑ b, ∑ a, (if P i a < P i b ∧ a < b then (1 : ℤ) else 0) =
      ∑ q, (freeBelow w (fun q => h.place q) q : ℤ) := by
  rw [h.sum_place _ fun i b hb => Finset.sum_eq_zero fun a _ => if_neg fun hab => by omega]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [freeBelow, Nat.count_eq_card_filter_range, Finset.card_filter, Nat.cast_sum]
  have key (a : Fin (N (w q))) : P (w q) a < P (w q) (h.place q) ∧ a < h.place q ↔
      (a : ℕ) < h.place q ∧ ∀ r, q < r → w r = w q → (h.place r : ℕ) ≠ a := by
    rw [and_comm, h.apply_place]
    refine and_congr_right fun ha => ⟨fun h₁ r hr e h₂ => ?_, fun h₁ => ?_⟩
    · have h₃ : P (w r) (h.place r) = P (w q) a :=
        congrArg (fun y : Σ i, Fin (N i) => P y.1 y.2) (sigma_fin_ext e h₂)
      have := h.apply_place r
      have := Fin.lt_def.1 hr
      omega
    · by_contra hlt
      obtain ⟨r, hr⟩ := h.exists_place_eq (i := w q) (x := a) (by omega)
      have h₃ : P (w r) (h.place r) = P (w q) a :=
        congrArg (fun y : Σ i, Fin (N i) => P y.1 y.2) hr
      have h₄ : (h.place r : ℕ) = a := congrArg (fun y : Σ i, Fin (N i) => (y.2 : ℕ)) hr
      have h₅ := h.apply_place r
      obtain h₆ | rfl := (show q ≤ r from Fin.le_def.2 (by omega)).lt_or_eq
      · exact h₁ r h₆ (congrArg Sigma.fst hr) h₄
      · exact ha.ne (Fin.ext h₄.symm)
  simp_rw [key]
  rw [Fin.sum_univ_eq_sum_range (fun a => if a < (h.place q : ℕ) ∧ ∀ r, q < r → w r = w q →
    (h.place r : ℕ) ≠ a then (1 : ℤ) else 0) (N (w q)),
    ← Finset.sum_subset (Finset.range_subset_range.2 (h.place q).2.le) fun a _ ha =>
      if_neg fun h => ha (Finset.mem_range.2 h.1)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact if_congr (and_iff_right (Finset.mem_range.1 ha)) rfl rfl

omit [DecidableEq I] in
/-- The pairing of the relative position of two words. -/
theorem sum_inversionCount (h : IsWordPlace s w P) (hs : s ≤ 1) (c : I → I → ℤ)
    (hPQ : ∀ i x, s ≤ P i x ↔ s ≤ Q i x) {u : Equiv.Perm (Fin n)}
    (hu : ∀ q, Q (w q) (h.place q) = s + u q) :
    ∑ i, ∑ j, c i j * inversionCount P Q i j = invPairing c w u := by
  simp_rw [inversionCount, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, h.sum_place (fun i a => ∑ j, ∑ b,
    c i j * if P i a < P j b ∧ Q j b < Q i a then 1 else 0) fun i a ha =>
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_, invPairing]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [h.sum_place (fun j b => c (w p) j * if P (w p) (h.place p) < P j b ∧
      Q j b < Q (w p) (h.place p) then 1 else 0) fun j b hb => ?_]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [h.apply_place, h.apply_place, hu, hu, mul_ite, mul_one, mul_zero]
      simp only [add_lt_add_iff_left, Fin.val_fin_lt]
    · rw [if_neg, mul_zero]
      omega
  · rw [if_neg, mul_zero]
    have := hPQ i a
    have := hPQ j b
    omega

end IsWordPlace

end Word

section Index

variable {I Ω : Type u} [Fintype I] [Fintype Ω] {out inn : Ω → I} {m m' : ℕ} {N : I → ℕ}
  {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ} {P P' Q : ∀ i, Fin (N i) → ℕ}

/-- The dimension of a chart in terms of the places of the flag. -/
theorem card_chartIndex_eq_sum {σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (N i)}
    (hP : ∀ i j, P i (σ i j) = level j) : (Nat.card (ChartIndex out inn ν) : ℤ) =
      (∑ i, ∑ a, ∑ b, if P i a < P i b then (1 : ℤ) else 0) +
        ∑ h, ∑ x, ∑ y, if P (out h) y ≤ P (inn h) x then 1 else 0 := by
  simp_rw [ChartIndex, ← hP, Nat.card_sum, Nat.card_sigma, Nat.cast_add, Nat.cast_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun i _ => card_pairs (σ i) (σ i) fun a b => P i a < P i b
  · exact Finset.sum_congr rfl fun h _ => card_pairs (σ (inn h)) (σ (out h)) fun x y =>
      P (out h) y ≤ P (inn h) x

/-- The dimension of a cell in terms of the places of the flags. -/
theorem card_cellIndex_eq_sum {e σ' : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (N i)}
    {σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (N i)} (hP : ∀ i j, P i (σ i j) = level j)
    (hP' : ∀ i j, P' i (σ' i j) = level j) (hQ : ∀ i j, Q i (e i j) = level j) :
    (Nat.card (CellIndex out inn e σ' σ) : ℤ) =
      ((∑ i, ∑ a, ∑ b, if P' i a < P' i b ∧ b < a then (1 : ℤ) else 0) +
        ∑ i, ∑ a, ∑ b, if P i a < P i b ∧ b < a then 1 else 0) +
          ∑ h, ∑ x, ∑ y,
            if P (out h) y ≤ P (inn h) x ∧ Q (out h) y ≤ Q (inn h) x then 1 else 0 := by
  have hQ' (i : I) (x : Fin (N i)) : level ((e i).symm x) = Q i x := by
    rw [← hQ, Equiv.apply_symm_apply]
  simp_rw [CellIndex, hQ', ← hP, ← hP', Nat.card_sum, Nat.card_sigma, Nat.cast_add, Nat.cast_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun i _ => card_pairs (σ' i) (σ' i) fun a b =>
      P' i a < P' i b ∧ b < a
  · exact Finset.sum_congr rfl fun i _ => card_pairs (σ i) (σ i) fun a b => P i a < P i b ∧ b < a
  · exact Finset.sum_congr rfl fun h _ => card_pairs (σ (inn h)) (σ (out h)) fun x y =>
      P (out h) y ≤ P (inn h) x ∧ Q (out h) y ≤ Q (inn h) x

end Index

end ComparisonTheorems.GeometricCanonicalBasis
