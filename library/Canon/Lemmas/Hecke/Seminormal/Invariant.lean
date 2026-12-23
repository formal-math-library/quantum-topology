import Canon.Lemmas.Hecke.Seminormal.Connected
import Canon.Lemmas.Hecke.Seminormal.Young
import Canon.Lemmas.Hecke.Seminormal.Exists

/-!
# Vectors of a seminormal module on which all generators act by one scalar

Let `D` be a finite convex set of cells and `q` a generic parameter. The generators of the Hecke
algebra have the eigenvalues `q` and `-1` on the seminormal module of `D`. This file determines
the vectors that all generators multiply by `q`, and bounds those that all generators multiply
by `-1`.

* `HeckeAlgebraB.Seminormal.sop_apply`: the coefficients of the value of a generator.
* `HeckeAlgebraB.Seminormal.apply_eq_of_forall_sop_eq`: a vector that all generators multiply
  by `q` has the same coefficient at all standard fillings.
* `HeckeAlgebraB.Seminormal.eq_zero_of_forall_sop_eq`: if `D` has two cells in one column, such a
  vector is zero.
* `HeckeAlgebraB.Seminormal.eq_zero_of_forall_sop_eq_neg`: if `D` has two cells in one row, the
  only vector that all generators multiply by `-1` is zero.
* `HeckeAlgebraB.Seminormal.sop_eq_of_row`, `HeckeAlgebraB.Seminormal.sop_eq_of_col`: on the
  module of a set of cells in one row the generators act as `q`, and on the module of a set of
  cells in one column as `-1`.
-/

namespace HeckeAlgebraB

namespace Seminormal

open TensorRep

section Coefficient

variable {R : Type*} [CommRing R] {I P : Type*} [DecidableEq P]

/-- The coefficient of a word in the value of an exchange operator. -/
theorem xop_apply (A B : I → I → R) (u v : P) (w : (P → I) →₀ R) (f : P → I) :
    xop A B u v w f = A (f u) (f v) * w f + B (f v) (f u) * w (f ∘ Equiv.swap u v) := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, Finsupp.add_apply]
    ring
  | single g c =>
    have hg : (Finsupp.single g c : (P → I) →₀ R) = c • bas g := by simp [bas]
    have hsw : g ∘ Equiv.swap u v = f ↔ g = f ∘ Equiv.swap u v :=
      ⟨fun h => by rw [← h, comp_swap_swap], fun h => by rw [h, comp_swap_swap]⟩
    rw [hg, map_smul, xop_bas]
    simp only [Finsupp.smul_apply, Finsupp.add_apply, bas, Finsupp.single_apply, smul_eq_mul,
      hsw]
    by_cases h1 : g = f
    · by_cases h2 : g = f ∘ Equiv.swap u v
      · have h3 : f v = f u := by
          have := congrFun h2 u
          rw [h1] at this
          simpa using this.symm
        simp only [h1, h2.symm.trans h1, if_true, h3]
        ring
      · simp only [h1, if_true, if_neg (h1 ▸ h2)]
        ring
    · by_cases h2 : g = f ∘ Equiv.swap u v
      · have h3 : g u = f v := by simp [h2]
        have h4 : g v = f u := by simp [h2]
        simp only [if_neg h1, if_pos h2, h3, h4]
        ring
      · simp only [if_neg h1, if_neg h2]
        ring

end Coefficient

section Apply

variable {k : Type*} [Field k] {q : k} {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- The coefficient of a standard filling in the projection of an element of the free module on
all words is its coefficient there. -/
theorem toStd_apply (w : (Fin m → ℕ × ℕ) →₀ k) (t : Std D m) : toStd D m w t = w t.1 := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply]
  | single g c =>
    have hg : (Finsupp.single g c : (Fin m → ℕ × ℕ) →₀ k) = c • bas g := by simp [bas]
    rw [hg, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    congr 1
    by_cases h : IsStd D g
    · rw [toStd_bas_of_isStd D m h, bas, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h' : g = t.1
      · rw [if_pos h', if_pos (Subtype.ext h')]
      · rw [if_neg h', if_neg fun e => h' (congrArg Subtype.val e)]
    · rw [toStd_bas_of_not_isStd D m h, bas, Finsupp.zero_apply, Finsupp.single_apply,
        if_neg fun e : g = t.1 => h (e ▸ t.2)]

open scoped Classical in
/-- The coefficient of a word in the inclusion of an element of the free module on the standard
fillings: its coefficient there if the word is a standard filling, and zero otherwise. -/
theorem ofStd_apply (v : Std D m →₀ k) (g : Fin m → ℕ × ℕ) :
    ofStd D m v g = if h : IsStd D g then v ⟨g, h⟩ else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy]
    split_ifs
    · rw [Finsupp.add_apply]
    · rw [add_zero]
  | single s c =>
    have hs : (Finsupp.single s c : Std D m →₀ k) = c • Finsupp.single s 1 := by simp
    rw [hs, map_smul, ofStd_single, Finsupp.smul_apply, bas, Finsupp.single_apply]
    by_cases h : IsStd D g
    · rw [dif_pos h, Finsupp.smul_apply, Finsupp.single_apply]
      by_cases h' : s.1 = g
      · rw [if_pos h', if_pos (Subtype.ext h')]
      · rw [if_neg h', if_neg fun e => h' (congrArg Subtype.val e)]
    · rw [dif_neg h, if_neg fun e : s.1 = g => h (e ▸ s.2), smul_zero]

open scoped Classical in
/-- The coefficient of a standard filling `t` in the value of the operator of a generator: the
diagonal coefficient of `t` times the coefficient of `t`, plus, if the filling `t'` with the two
entries exchanged is standard, the off-diagonal coefficient of `t'` times the coefficient of
`t'`. -/
theorem sop_apply (i : Fin (m - 1)) (v : Std D m →₀ k) (t : Std D m) :
    sop q D m i v t = wA q (wt q) (t.1 (posL i)) (t.1 (posR i)) * v t +
      wB q (wt q) (t.1 (posR i)) (t.1 (posL i)) *
        (if h : IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i)) then v ⟨_, h⟩ else 0) := by
  rw [sop, LinearMap.comp_apply, LinearMap.comp_apply, toStd_apply, fop, xop_apply, ofStd_apply,
    ofStd_apply, dif_pos t.2]

end Apply

section Invariant

variable {k : Type*} [Field k] {q : k} {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- The diagonal seminormal coefficient at two cells of which the second has content one more
than the first, such as a cell and its right neighbour, is `q`. -/
theorem wA_wt_of_content_succ (hq : IsGeneric q) {a b : ℕ × ℕ}
    (h : content b = content a + 1) : wA q (wt q) a b = q := by
  have h1 := wt_eq_of_content hq.1 h
  have h2 : wt q b - wt q a ≠ 0 := sub_ne_zero.2 (wt_ne_of_content_ne hq (by omega))
  unfold wA
  rw [div_eq_iff h2, h1]
  ring

/-- The diagonal seminormal coefficient at two cells of which the second has content one less
than the first, such as a cell and its lower neighbour, is `-1`. -/
theorem wA_wt_of_content_pred (hq : IsGeneric q) {a b : ℕ × ℕ}
    (h : content a = content b + 1) : wA q (wt q) a b = -1 := by
  have h1 := wt_eq_of_content hq.1 h
  have h2 : wt q b - wt q a ≠ 0 := sub_ne_zero.2 (wt_ne_of_content_ne hq (by omega))
  unfold wA
  rw [div_eq_iff h2, h1]
  ring

/-- A filling of a finite set of cells has as many entries as the set has cells. -/
theorem IsFilling.card_eq {t : Fin m → ℕ × ℕ} (ht : IsFilling D t) : D.card = m := by
  classical
  have h : D = Finset.univ.image t := by
    ext c
    rw [ht.mem_iff, Finset.mem_image]
    simp
  rw [h, Finset.card_image_of_injective _ ht.injective, Finset.card_univ, Fintype.card_fin]

/-- If a generator multiplies a vector of the seminormal module of a convex set by `q`, the
vector has the same coefficient at two standard fillings that differ by the exchange of the two
entries of the generator. -/
theorem apply_swap_of_sop_eq (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (i : Fin (m - 1)) {v : Std D m →₀ k} (hv : sop q D m i v = q • v) (t : Std D m)
    (h : IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i))) : v ⟨_, h⟩ = v t := by
  classical
  have h1 := congrArg (fun w : Std D m →₀ k => w t) hv
  simp only [Finsupp.smul_apply, smul_eq_mul] at h1
  rw [sop_apply, dif_pos h] at h1
  have h2 := wA_add_wA q (wt q) (wt_ne hq hD t (posR_val_eq i))
  have h3 : wB q (wt q) (t.1 (posR i)) (t.1 (posL i)) ≠ 0 := by
    have := wB_ne_zero_of_isStd hq i (⟨_, h⟩ : Std D m) (by simpa [comp_swap_swap] using t.2)
    simpa using this
  have h4 : wB q (wt q) (t.1 (posR i)) (t.1 (posL i)) * (v ⟨_, h⟩ - v t) = 0 := by
    unfold wB at h1 ⊢
    linear_combination h1 - v t * h2
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact absurd h5 h3
  · exact sub_eq_zero.1 h5

/-- If a generator multiplies a vector of the seminormal module of a convex set by `q`, the
vector has coefficient zero at the standard fillings in which the second entry of the generator
is directly below the first. -/
theorem apply_eq_zero_of_sop_eq (hq : IsGeneric q) (i : Fin (m - 1)) {v : Std D m →₀ k}
    (hv : sop q D m i v = q • v) (t : Std D m)
    (h : t.1 (posR i) = ((t.1 (posL i)).1 + 1, (t.1 (posL i)).2)) : v t = 0 := by
  classical
  have hns : ¬ IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i)) := fun hs =>
    hs.not_le_of_comp_swap (posR_val_eq i) (by
      rw [h]
      exact Prod.le_def.2 ⟨Nat.le_succ _, le_refl _⟩)
  have h1 := congrArg (fun w : Std D m →₀ k => w t) hv
  simp only [Finsupp.smul_apply, smul_eq_mul] at h1
  rw [sop_apply, dif_neg hns, wA_wt_of_content_pred hq (by rw [h, content_below]; ring)] at h1
  have h2 : (1 + q) * v t = 0 := by linear_combination -h1
  exact (mul_eq_zero.1 h2).resolve_left hq.one_add_ne_zero

/-- A vector of the seminormal module of a convex set that every generator multiplies by `q` has
the same coefficient at all standard fillings. -/
theorem apply_eq_of_forall_sop_eq (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    {v : Std D m →₀ k} (hv : ∀ i, sop q D m i v = q • v) (s t : Std D m) : v s = v t := by
  have h : Conn t s := conn_all s t
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨i, hi⟩ := hbc
    have hc : IsStd D (b.1 ∘ Equiv.swap (posL i) (posR i)) := hi ▸ c.2
    have h1 := apply_swap_of_sop_eq hq hD i (hv i) b hc
    have h2 : c = ⟨_, hc⟩ := Subtype.ext hi
    rw [h2, h1, ih]

/-- If a convex set of cells has two cells in one column, the only vector of its seminormal
module that every generator multiplies by `q` is zero. -/
theorem eq_zero_of_forall_sop_eq (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    {v : Std D m →₀ k} (hv : ∀ i, sop q D m i v = q • v) {a b : ℕ × ℕ} (ha : a ∈ D) (hb : b ∈ D)
    (hcol : a.2 = b.2) (hlt : a.1 < b.1) : v = 0 := by
  ext s
  rw [Finsupp.zero_apply]
  obtain rfl : D.card = m := s.2.toIsFilling.card_eq
  have hb' : (a.1 + 1, a.2) ∈ D :=
    hD.out ha hb ⟨Prod.le_def.2 ⟨Nat.le_succ _, le_refl _⟩, Prod.le_def.2 ⟨hlt, hcol.le⟩⟩
  obtain ⟨t, i, j, ht, hij, hi, hj⟩ := exists_isStd_consecutive D ha hb'
    (Prod.lt_iff.2 (Or.inl ⟨Nat.lt_succ_self _, le_refl _⟩))
    (fun y _ h1 h2 => by
      obtain ⟨h3, h4⟩ := Prod.le_def.1 h1
      obtain ⟨h5, h6⟩ := Prod.le_def.1 h2
      simp only at h5 h6
      rcases Nat.lt_or_ge a.1 y.1 with h7 | h7
      · exact Or.inr (Prod.ext (by simp only; omega) (by simp only; omega))
      · exact Or.inl (Prod.ext (by omega) (by omega)))
  let i' : Fin (D.card - 1) := ⟨i.val, by have := j.isLt; omega⟩
  have hL : (posL i' : Fin D.card) = i := rfl
  have hR : (posR i' : Fin D.card) = j := Fin.ext hij.symm
  rw [apply_eq_of_forall_sop_eq hq hD hv s ⟨t, ht⟩]
  refine apply_eq_zero_of_sop_eq hq i' (hv i') ⟨t, ht⟩ ?_
  rw [hL, hR]
  change t j = ((t i).1 + 1, (t i).2)
  rw [hi, hj]

/-- If a generator multiplies a vector of the seminormal module of a convex set by `-1` and the
vector has coefficient zero at a standard filling, it has coefficient zero at the standard
filling with the two entries of the generator exchanged. -/
theorem apply_swap_eq_zero_of_sop_eq_neg (hq : IsGeneric q) (i : Fin (m - 1))
    {v : Std D m →₀ k} (hv : sop q D m i v = -v) (t : Std D m)
    (h : IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i))) (h0 : v t = 0) : v ⟨_, h⟩ = 0 := by
  classical
  have h1 := congrArg (fun w : Std D m →₀ k => w t) hv
  simp only [Finsupp.neg_apply] at h1
  rw [sop_apply, dif_pos h, h0, mul_zero, zero_add, neg_zero] at h1
  have h3 : wB q (wt q) (t.1 (posR i)) (t.1 (posL i)) ≠ 0 := by
    have := wB_ne_zero_of_isStd hq i (⟨_, h⟩ : Std D m) (by simpa [comp_swap_swap] using t.2)
    simpa using this
  exact (mul_eq_zero.1 h1).resolve_left h3

/-- If a generator multiplies a vector of the seminormal module of a convex set by `-1`, the
vector has coefficient zero at the standard fillings in which the second entry of the generator
is directly to the right of the first. -/
theorem apply_eq_zero_of_sop_eq_neg (hq : IsGeneric q) (i : Fin (m - 1)) {v : Std D m →₀ k}
    (hv : sop q D m i v = -v) (t : Std D m)
    (h : t.1 (posR i) = ((t.1 (posL i)).1, (t.1 (posL i)).2 + 1)) : v t = 0 := by
  classical
  have hns : ¬ IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i)) := fun hs =>
    hs.not_le_of_comp_swap (posR_val_eq i) (by
      rw [h]
      exact Prod.le_def.2 ⟨le_refl _, Nat.le_succ _⟩)
  have h1 := congrArg (fun w : Std D m →₀ k => w t) hv
  simp only [Finsupp.neg_apply] at h1
  rw [sop_apply, dif_neg hns, wA_wt_of_content_succ hq (by rw [h, content_right])] at h1
  have h2 : (1 + q) * v t = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left hq.one_add_ne_zero

/-- A vector of the seminormal module of a convex set that every generator multiplies by `-1`
and that has coefficient zero at one standard filling is zero. -/
theorem eq_zero_of_apply_eq_zero (hq : IsGeneric q) {v : Std D m →₀ k}
    (hv : ∀ i, sop q D m i v = -v) {s : Std D m} (hs : v s = 0) : v = 0 := by
  ext t
  rw [Finsupp.zero_apply]
  have h : Conn s t := conn_all t s
  induction h with
  | refl => exact hs
  | @tail b c _ hbc ih =>
    obtain ⟨i, hi⟩ := hbc
    have hc : IsStd D (b.1 ∘ Equiv.swap (posL i) (posR i)) := hi ▸ c.2
    have h1 := apply_swap_eq_zero_of_sop_eq_neg hq i (hv i) b hc ih
    have h2 : c = ⟨_, hc⟩ := Subtype.ext hi
    rw [h2, h1]

/-- If a convex set of cells has two cells in one row, the only vector of its seminormal module
that every generator multiplies by `-1` is zero. -/
theorem eq_zero_of_forall_sop_eq_neg (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    {v : Std D m →₀ k} (hv : ∀ i, sop q D m i v = -v) {a b : ℕ × ℕ} (ha : a ∈ D) (hb : b ∈ D)
    (hrow : a.1 = b.1) (hlt : a.2 < b.2) : v = 0 := by
  by_cases hne : Nonempty (Std D m)
  · obtain ⟨s⟩ := hne
    obtain rfl : D.card = m := s.2.toIsFilling.card_eq
    have hb' : (a.1, a.2 + 1) ∈ D :=
      hD.out ha hb ⟨Prod.le_def.2 ⟨le_refl _, Nat.le_succ _⟩, Prod.le_def.2 ⟨hrow.le, hlt⟩⟩
    obtain ⟨t, i, j, ht, hij, hi, hj⟩ := exists_isStd_consecutive D ha hb'
      (Prod.lt_iff.2 (Or.inr ⟨le_refl _, Nat.lt_succ_self _⟩))
      (fun y _ h1 h2 => by
        obtain ⟨h3, h4⟩ := Prod.le_def.1 h1
        obtain ⟨h5, h6⟩ := Prod.le_def.1 h2
        simp only at h5 h6
        rcases Nat.lt_or_ge a.2 y.2 with h7 | h7
        · exact Or.inr (Prod.ext (by simp only; omega) (by simp only; omega))
        · exact Or.inl (Prod.ext (by omega) (by omega)))
    let i' : Fin (D.card - 1) := ⟨i.val, by have := j.isLt; omega⟩
    have hL : (posL i' : Fin D.card) = i := rfl
    have hR : (posR i' : Fin D.card) = j := Fin.ext hij.symm
    refine eq_zero_of_apply_eq_zero hq hv (s := ⟨t, ht⟩)
      (apply_eq_zero_of_sop_eq_neg hq i' (hv i') ⟨t, ht⟩ ?_)
    rw [hL, hR]
    change t j = ((t i).1, (t i).2 + 1)
    rw [hi, hj]
  · ext t
    exact absurd ⟨t⟩ hne

/-- On the seminormal module of a set of cells in one row, every generator acts as the
multiplication by `q`. -/
theorem sop_eq_of_row (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (hrow : ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1) (i : Fin (m - 1)) :
    sop q D m i = q • LinearMap.id := by
  apply hom_ext_single
  intro t
  have h1 := hrow _ (t.2.mem (posL i)) _ (t.2.mem (posR i))
  have hle : t.1 (posL i) ≤ t.1 (posR i) := by
    by_contra hcon
    refine t.2.not_le (posR_val_eq i) (Prod.le_def.2 ⟨h1.ge, ?_⟩)
    by_contra hcon'
    exact hcon (Prod.le_def.2 ⟨h1.le, (not_le.1 hcon').le⟩)
  have hns : ¬ IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i)) := fun hs =>
    hs.not_le_of_comp_swap (posR_val_eq i) hle
  rw [sop_single_of_not_isStd i t hns, LinearMap.smul_apply, LinearMap.id_apply]
  rcases t.2.adjacent_of_le hD (posR_val_eq i) hle with h' | h'
  · rw [wA_wt_of_content_succ hq (by rw [h', content_right])]
  · rw [h'] at h1
    simp at h1

/-- On the seminormal module of a set of cells in one column, every generator acts as the
multiplication by `-1`. -/
theorem sop_eq_of_col (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (hcol : ∀ a ∈ D, ∀ b ∈ D, a.2 = b.2) (i : Fin (m - 1)) :
    sop q D m i = -LinearMap.id := by
  apply hom_ext_single
  intro t
  have h1 := hcol _ (t.2.mem (posL i)) _ (t.2.mem (posR i))
  have hle : t.1 (posL i) ≤ t.1 (posR i) := by
    by_contra hcon
    refine t.2.not_le (posR_val_eq i) (Prod.le_def.2 ⟨?_, h1.ge⟩)
    by_contra hcon'
    exact hcon (Prod.le_def.2 ⟨(not_le.1 hcon').le, h1.le⟩)
  have hns : ¬ IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i)) := fun hs =>
    hs.not_le_of_comp_swap (posR_val_eq i) hle
  rw [sop_single_of_not_isStd i t hns, LinearMap.neg_apply, LinearMap.id_apply]
  rcases t.2.adjacent_of_le hD (posR_val_eq i) hle with h' | h'
  · rw [h'] at h1
    simp at h1
  · rw [wA_wt_of_content_pred hq (by rw [h', content_below]; ring), neg_smul, one_smul]

end Invariant

end Seminormal

end HeckeAlgebraB
