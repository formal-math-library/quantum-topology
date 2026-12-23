/-
The weights and relations of a winged grid across a destabilisation.
-/
import Canon.Lemmas.Dowlin.DeletionIdeal
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WingedParts

/-!
# Destabilisation of winged weighted grids

Let the weights of a winged grid be units where the degree is zero and let the corner weigh zero.
The weight of a cell after a destabilisation is a unit times the product of the weights of the
cells of the other row that are merged into it (`Grid.deletedWeight_eq_mul`), so it is again zero
at the corner.  The corner is left out of the relations (`Grid.wingRelationIdeal`): moving another
weight does not move it.  Across a destabilisation the relations away from the corner generate,
with the pair split off, those of the small grid, and conversely if the grid is separated and no
weight of degree one of a part without ends lies in the ideal
(`Grid.IsWinged.wingRelationIdeal_deletedWeight_le`).

## Main declarations

* `Grid.wingRelationIdeal`, `Grid.deletedFactor`, `Grid.deletedWeight_eq_mul`.
* `Grid.IsWinged.isUnit_potentialDerivative_double`.
* `Grid.IsWinged.wingRelationIdeal_deletedWeight_le`, `Grid.IsWinged.deletedWeight_notMem`.
-/

open Finset Function TrivSqZeroExt

namespace Grid

variable {A : Type*} [CommRing A]

/-- The ideal of the derivatives of the potential in the weights of the cells but the corner. -/
def wingRelationIdeal {N : ℕ} (w : Fin (N + 1) × Fin (N + 1) → A) : Ideal A :=
  Ideal.span (potentialDerivative w '' {v | v ≠ (0, Fin.last N)})

/-- A derivative away from the corner lies in the ideal. -/
theorem potentialDerivative_mem_wingRelationIdeal {N : ℕ} (w : Fin (N + 1) × Fin (N + 1) → A)
    {v : Fin (N + 1) × Fin (N + 1)} (hv : v ≠ (0, Fin.last N)) :
    potentialDerivative w v ∈ wingRelationIdeal w :=
  Ideal.subset_span ⟨v, hv, rfl⟩

/-- Exchanging two inner columns keeps the relations away from the corner. -/
theorem wingRelationIdeal_swapWeight {N : ℕ} {i j : Fin (N + 1)} (hi : i ≠ 0) (hj : j ≠ 0)
    (w : Fin (N + 1) × Fin (N + 1) → A) :
    wingRelationIdeal (swapWeight i j w) = wingRelationIdeal w := by
  have hne : ∀ v : Fin (N + 1) × Fin (N + 1), v ≠ (0, Fin.last N) →
      (Equiv.swap i j v.1, v.2) ≠ (0, Fin.last N) := fun v hv e => hv
    (Prod.ext ((swap_eq_zero_iff hi hj v.1).1 (congrArg Prod.fst e)) (congrArg Prod.snd e :))
  refine congrArg Ideal.span (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hne v hv, (potentialDerivative_swapWeight i j w v).symm⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hne v hv, by simp [potentialDerivative_swapWeight]⟩

section Factor

variable {n : ℕ} (c j : Fin n) (w : Fin (n + 1) × Fin (n + 1) → A) (up : Bool) (zi : A)

/-- The factor of a merged weight that comes from the deleted row. -/
def deletedFactor (q : Fin n × Fin n) : A :=
  if q = (c, j) then zi
  else if q.2 = j then
    ∏ l ∈ univ.filter (fun l => c.predAbove l = q.1), w (l, blockRow j up)
  else 1

/-- The row above which a merged row comes. -/
theorem predAbove_succAbove_blockRow (y : Fin n) :
    j.predAbove ((blockRow j up).succAbove y) = y := by
  refine (Fin.succAbove_right_injective (p := blockRow j up)) ?_
  cases up
  · exact Fin.succAbove_predAbove (Fin.succAbove_ne (blockRow j false) y)
  · exact Fin.succ_succAbove_predAbove (Fin.succAbove_ne (blockRow j true) y)

/-- **The merged weights**: a factor from the deleted row times the product over the other. -/
theorem deletedWeight_eq_mul (q : Fin n × Fin n) :
    deletedWeight c j w up zi q = deletedFactor c j w up zi q *
      ∏ l ∈ univ.filter (fun l => c.predAbove l = q.1), w (l, (blockRow j up).succAbove q.2) := by
  obtain ⟨x, y⟩ := q
  have hcc : c.castSucc ≠ c.succ := ne_of_lt Fin.castSucc_lt_succ
  by_cases hq : (x, y) = (c, j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hq
    rw [deletedWeight_self, deletedFactor, if_pos rfl, cutCentre, succAbove_blockRow,
      show (univ.filter fun l => x.predAbove l = x) = {x.castSucc, x.succ} by
        ext l; simp [predAbove_eq_self_iff x l], prod_pair hcc]
    cases up <;> simp only [blockCol, blockRow, Bool.not_true, Bool.not_false, cond_true,
      cond_false] <;> ring
  have hsplit : (univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
      (c.predAbove p.1, j.predAbove p.2) = (x, y))) =
        (univ.filter fun l => c.predAbove l = x) ×ˢ univ.filter fun m => j.predAbove m = y := by
    ext p
    simp [Prod.ext_iff]
  rw [deletedWeight_of_ne hq, deletedFactor, if_neg hq, hsplit, prod_product]
  by_cases hy : y = j
  · subst hy
    rw [if_pos rfl, show (univ.filter fun m => y.predAbove m = y) =
      {blockRow y up, blockRow y (!up)} by
        ext m; simp [predAbove_eq_self_iff y m, eq_blockRow_iff y up m], succAbove_blockRow]
    simp only [prod_pair (blockRow_not_ne y up).symm, prod_mul_distrib]
  · rw [if_neg hy, one_mul, show (univ.filter fun m => j.predAbove m = y) =
      {(blockRow j up).succAbove y} by
        ext m
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun e => eq_of_predAbove_eq_of_ne (e.trans
          (predAbove_succAbove_blockRow j up y).symm) (e ▸ hy), fun e => e ▸
            predAbove_succAbove_blockRow j up y⟩]
    simp only [prod_singleton]

variable {c j w up zi}

/-- The factor is a unit when the deleted row is one outside the block. -/
theorem isUnit_deletedFactor (hzi : IsUnit zi)
    (hrow : ∀ l, c.predAbove l ≠ c → IsUnit (w (l, blockRow j up))) (q : Fin n × Fin n) :
    IsUnit (deletedFactor c j w up zi q) := by
  obtain ⟨x, y⟩ := q
  rw [deletedFactor]
  split_ifs with hq hy
  · exact hzi
  · simp only at hy
    exact IsUnit.prod_iff.2 fun l hl => hrow l fun e => hq
      (Prod.ext ((mem_filter.1 hl).2.symm.trans e) hy)
  · exact isUnit_one

/-- Moving a weight outside the deleted row does not move the factor. -/
theorem deletedFactor_perturbWeight {v : Fin (n + 1) × Fin (n + 1)} {ζ : DualNumber A}
    (hv : v.2 ≠ blockRow j up) (hζ₁ : ζ.fst = zi) (hζ₂ : ζ.snd = 0) (q : Fin n × Fin n) :
    deletedFactor c j (perturbWeight w v) up ζ q = inl (deletedFactor c j w up zi q) := by
  have hζ : ζ = inl zi := TrivSqZeroExt.ext (by simp [hζ₁]) (by simp [hζ₂])
  have hrow : ∀ l, perturbWeight w v (l, blockRow j up) = inlHom A A (w (l, blockRow j up)) :=
    fun l => perturbWeight_of_ne w fun e => hv (congrArg Prod.snd e).symm
  simp only [deletedFactor, hζ, apply_ite inl, inl_one, hrow, ← map_prod]
  rfl

end Factor

namespace IsWinged

variable {n : ℕ} {d : Fin (n + 1) × Fin (n + 1) → ℕ} {w : Fin (n + 1) × Fin (n + 1) → A}

/-- Where the degree of a row of total degree two sits in one cell, the others are units. -/
theorem isUnit_prod_update_row (h : IsWinged d) (hu : ∀ p, d p = 0 → IsUnit (w p))
    {v : Fin (n + 1) × Fin (n + 1)} (hv : v.2 ≠ Fin.last n) (h2 : d v = 2) :
    IsUnit (∏ x, update w v 1 (x, v.2)) := by
  refine IsUnit.prod_iff.2 fun x _ => ?_
  by_cases hx : x = v.1
  · subst hx; simp
  · rw [update_of_ne (fun e => hx (by rw [← e]))]
    refine hu _ ?_
    have hle := add_le_sum (f := fun z => d (z, v.2)) (fun _ _ => Nat.zero_le _) (mem_univ x)
      (mem_univ v.1) hx
    rw [h.row_sum v.2 hv, Prod.mk.eta, h2] at hle
    omega

/-- Where the degree of a column of total degree two sits in one cell, the others are units. -/
theorem isUnit_prod_update_col (h : IsWinged d) (hu : ∀ p, d p = 0 → IsUnit (w p))
    {v : Fin (n + 1) × Fin (n + 1)} (hv : v.1 ≠ 0) (h2 : d v = 2) :
    IsUnit (∏ y, update w v 1 (v.1, y)) := by
  refine IsUnit.prod_iff.2 fun y _ => ?_
  by_cases hy : y = v.2
  · subst hy; simp
  · rw [update_of_ne (fun e => hy (by rw [← e]))]
    refine hu _ ?_
    have hle := add_le_sum (f := fun z => d (v.1, z)) (fun _ _ => Nat.zero_le _) (mem_univ y)
      (mem_univ v.2) hy
    rw [h.col_sum v.1 hv, Prod.mk.eta, h2] at hle
    omega

/-- **The derivative at a double cell of a wing** is a unit. -/
theorem isUnit_potentialDerivative_double (h : IsWinged d) (hu : ∀ p, d p = 0 → IsUnit (w p))
    (hw0 : w (0, Fin.last n) = 0) {v : Fin (n + 1) × Fin (n + 1)} (hne : v ≠ (0, Fin.last n))
    (hwing : v.1 = 0 ∨ v.2 = Fin.last n) (h2 : d v = 2) :
    IsUnit (potentialDerivative w v) := by
  obtain ⟨x, y⟩ := v
  rcases hwing with rfl | rfl
  · have hy : y ≠ Fin.last n := fun e => hne (by rw [e])
    have h0 : ∏ z, update w (0, y) 1 (0, z) = 0 :=
      prod_eq_zero (mem_univ (Fin.last n)) (by rw [update_of_ne hne.symm]; exact hw0)
    rw [potentialDerivative]
    simpa only [h0, sub_zero] using h.isUnit_prod_update_row hu (v := (0, y)) hy h2
  · have hx : x ≠ 0 := fun e => hne (by rw [e])
    have h0 : ∏ z, update w (x, Fin.last n) 1 (z, Fin.last n) = 0 :=
      prod_eq_zero (mem_univ 0) (by rw [update_of_ne hne.symm]; exact hw0)
    rw [potentialDerivative]
    simpa only [h0, zero_sub] using
      (h.isUnit_prod_update_col hu (v := (x, Fin.last n)) hx h2).neg

section Field

variable {σ : Type*} {K : Type*} [Field K] {w : Fin (n + 1) × Fin (n + 1) → MvPolynomial σ K}

/-- The derivative at an inner double cell is zero or a unit. -/
theorem potentialDerivative_eq_zero_or_isUnit (h : IsWinged d)
    (hu : ∀ p, d p = 0 → IsUnit (w p)) {v : Fin (n + 1) × Fin (n + 1)} (hx : v.1 ≠ 0)
    (hy : v.2 ≠ Fin.last n) (h2 : d v = 2) :
    potentialDerivative w v = 0 ∨ IsUnit (potentialDerivative w v) := by
  obtain ⟨a, -, ha⟩ :=
    MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (h.isUnit_prod_update_row hu hy h2)
  obtain ⟨b, -, hb⟩ :=
    MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (h.isUnit_prod_update_col hu hx h2)
  rw [potentialDerivative, ha, hb, ← map_sub]
  by_cases he : a - b = 0
  · exact Or.inl (by simp [he])
  · exact Or.inr ((Ne.isUnit he).map _)

/-- The derivative at a cell outside the last row is homogeneous of the degree left. -/
theorem isHomogeneous_potentialDerivative (h : IsWinged d)
    (hw : ∀ p, (w p).IsHomogeneous (d p)) (hw0 : w (0, Fin.last n) = 0)
    {v : Fin (n + 1) × Fin (n + 1)} (hv : v.2 ≠ Fin.last n) :
    (potentialDerivative w v).IsHomogeneous (2 - d v) := by
  obtain ⟨x, y⟩ := v
  simp only at hv
  have hupd : ∀ p, (update w (x, y) 1 p).IsHomogeneous (update d (x, y) 0 p) := fun p => by
    rcases eq_or_ne p (x, y) with rfl | hp
    · simpa using MvPolynomial.isHomogeneous_one σ K
    · simpa [update_of_ne hp] using hw p
  have hdeg : ∀ {ι : Type} [Fintype ι] (f : ι → Fin (n + 1) × Fin (n + 1)) (a : ι),
      f a = (x, y) → Injective f → ∑ i, d (f i) = 2 →
      (∏ i, update w (x, y) 1 (f i)).IsHomogeneous (2 - d (x, y)) := by
    intro ι _ f a ha hf hsum
    classical
    have hs : ∑ i, update d (x, y) 0 (f i) = 2 - d (x, y) := by
      rw [← hsum, ← add_sum_erase univ _ (mem_univ a), ← add_sum_erase univ (fun i => d (f i))
        (mem_univ a), ha, update_self, Nat.add_sub_cancel_left, zero_add]
      exact sum_congr rfl fun i hi => update_of_ne (fun e => (mem_erase.1 hi).1
        (hf (e.trans ha.symm))) _ _
    rw [← hs]
    exact MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => hupd _
  rw [potentialDerivative]
  refine MvPolynomial.IsHomogeneous.sub
    (hdeg (fun z => (z, y)) x rfl (fun _ _ e => congrArg Prod.fst e) (h.row_sum y hv)) ?_
  by_cases hx : x = 0
  · subst hx
    rw [prod_eq_zero (mem_univ (Fin.last n))
      (by rw [update_of_ne (fun e => hv (congrArg Prod.snd e).symm)]; exact hw0)]
    exact MvPolynomial.isHomogeneous_zero σ K _
  · exact hdeg (fun z => (x, z)) y rfl (fun _ _ e => congrArg Prod.snd e) (h.col_sum x hx)

end Field

end IsWinged

section Deletion

variable {n : ℕ} {c j : Fin (n + 1)} {up : Bool} {w : Fin (n + 2) × Fin (n + 2) → A} {zi : A}
  (hrl : blockRow j up ≠ Fin.last (n + 1))

include hrl in
/-- The corner stays of weight zero. -/
theorem deletedWeight_corner (hw0 : w (0, Fin.last (n + 1)) = 0) :
    deletedWeight c j w up zi (0, Fin.last n) = 0 := by
  rw [deletedWeight_eq_mul, prod_eq_zero (mem_filter.2 ⟨mem_univ (0 : Fin (n + 2)),
    Fin.predAbove_right_zero (i := c)⟩) (by rwa [(succAbove_eq_last_iff hrl _).2 rfl]), mul_zero]

variable {d : Fin (n + 2) × Fin (n + 2) → ℕ} (h : IsWinged d)
  (hr : d (c.castSucc, blockRow j up) + d (c.succ, blockRow j up) = 2)
  (hu : ∀ p, d p = 0 → IsUnit (w p))

include hrl h hr hu in
/-- The deleted row is one of units outside the block. -/
theorem IsWinged.isUnit_of_deleted (l : Fin (n + 2)) (hl : c.predAbove l ≠ c) :
    IsUnit (w (l, blockRow j up)) := by
  rw [Ne, predAbove_eq_self_iff, not_or] at hl
  exact hu _ (h.eq_zero_of_row hrl (ne_of_lt Fin.castSucc_lt_succ) hr hl.1 hl.2)

include hrl h hr hu in
/-- The product of the deleted row outside the block is a unit. -/
theorem IsWinged.isUnit_rowProd : IsUnit (rowProd (c.succ, j.succ) w (blockRow j up)) := by
  refine IsUnit.prod_iff.2 fun l _ => ?_
  rw [offBlock_succ_apply]
  split_ifs with hl
  · exact isUnit_one
  · exact h.isUnit_of_deleted hrl hr hu l fun e =>
      hl ⟨(predAbove_eq_self_iff c l).1 e, blockRow_eq_or j up⟩

include hrl h hr hu in
/-- The merged weights of degree zero are units. -/
theorem IsWinged.isUnit_deletedWeight (hzi : IsUnit zi) (q : Fin (n + 1) × Fin (n + 1))
    (hq : Grid.deleteRowDegree c (blockRow j up) d q = 0) :
    IsUnit (deletedWeight c j w up zi q) := by
  rw [deletedWeight_eq_mul]
  exact (isUnit_deletedFactor hzi (h.isUnit_of_deleted hrl hr hu) q).mul
    (IsUnit.prod_iff.2 fun l hl => hu _ (sum_eq_zero_iff.1 hq l hl))

variable (hw0 : w (0, Fin.last (n + 1)) = 0)
  (hz : zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1)

omit hrl in
/-- The first scalar is a derivative. -/
theorem cutFirst_eq_potentialDerivative :
    cutFirst c j w up = potentialDerivative w (blockCol c (!up), blockRow j up) := by
  rw [potentialDerivative, prod_update_row, prod_update_col, Bool.not_not, cutFirst]

omit hrl in
include hz in
/-- The second scalar is a unit times a derivative. -/
theorem cutSecond_eq_potentialDerivative :
    cutSecond c j w up zi = zi * potentialDerivative w (blockCol c up, blockRow j up) := by
  rw [potentialDerivative, prod_update_row, prod_update_col, cutSecond]
  linear_combination (-(w (blockCol c (!up), blockRow j up))) * hz

include hrl hz in
/-- The pair lies in the relations away from the corner. -/
theorem span_pair_le_wingRelationIdeal :
    Ideal.span {cutFirst c j w up, cutSecond c j w up zi} ≤ wingRelationIdeal w := by
  have hne : ∀ b, (blockCol c b, blockRow j up) ≠ (0, Fin.last (n + 1)) := fun b e =>
    hrl (congrArg Prod.snd e)
  refine Ideal.span_le.2 (Set.insert_subset ?_ (Set.singleton_subset_iff.2 ?_))
  · rw [cutFirst_eq_potentialDerivative]
    exact potentialDerivative_mem_wingRelationIdeal w (hne _)
  · rw [cutSecond_eq_potentialDerivative hz]
    exact Ideal.mul_mem_left _ _ (potentialDerivative_mem_wingRelationIdeal w (hne _))

include hrl hw0 hz in
/-- **The chain rule away from the corner.** -/
theorem wingRelationIdeal_le_span_sup :
    wingRelationIdeal w ≤ Ideal.span {cutFirst c j w up, cutSecond c j w up zi} ⊔
      wingRelationIdeal (deletedWeight c j w up zi) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨ζ, hζ, hζ₁, -⟩ := exists_perturbInv hz v
  have h := sum_snd_sub_mem_span hζ hζ₁
  set s := ∑ q, (deletedWeight c j (perturbWeight w v) up ζ q).snd *
    potentialDerivative (deletedWeight c j w up zi) q
  have hs : s ∈ wingRelationIdeal (deletedWeight c j w up zi) := by
    refine sum_mem fun q _ => ?_
    by_cases hq : q = (0, Fin.last n)
    · rw [hq, deletedWeight_corner hrl (w := perturbWeight w v) (by
        rw [perturbWeight_of_ne w (Ne.symm hv), hw0, inl_zero]), snd_zero, zero_mul]
      exact zero_mem _
    · exact Ideal.mul_mem_left _ _ (potentialDerivative_mem_wingRelationIdeal _ hq)
  rw [show potentialDerivative w v = -(s - potentialDerivative w v) + s by ring]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (neg_mem h)) (Submodule.mem_sup_right hs)

include hrl hz in
/-- Moving a cell outside the deleted row moves only the cell it is merged into, by the factor
times the product of the cells merged with it. -/
theorem mul_potentialDerivative_mem {l : Fin (n + 2)} {y : Fin (n + 1)}
    (hv : (l, (blockRow j up).succAbove y) ≠ (0, Fin.last (n + 1))) :
    deletedFactor c j w up zi (c.predAbove l, y) *
      (∏ a ∈ (univ.filter fun a => c.predAbove a = c.predAbove l).erase l,
        w (a, (blockRow j up).succAbove y)) *
      potentialDerivative (deletedWeight c j w up zi) (c.predAbove l, y) ∈
        wingRelationIdeal w := by
  classical
  set v := (l, (blockRow j up).succAbove y) with hvdef
  obtain ⟨ζ, hζ, hζ₁, hζ₂⟩ := exists_perturbInv hz v
  have hvr : v.2 ≠ blockRow j up := Fin.succAbove_ne _ _
  have hsnd : ∀ q, (deletedWeight c j (perturbWeight w v) up ζ q).snd =
      deletedFactor c j w up zi q *
        (∏ a ∈ univ.filter (fun a => c.predAbove a = q.1),
          perturbWeight w v (a, (blockRow j up).succAbove q.2)).snd := fun q => by
    rw [deletedWeight_eq_mul, deletedFactor_perturbWeight hvr hζ₁ (hζ₂ (Or.inl hvr))]
    simp
  have h := sum_snd_sub_mem_span hζ hζ₁
  rw [Fintype.sum_eq_single (c.predAbove l, y) fun q hq => by
    rw [hsnd, snd_finset_prod, sum_eq_zero, mul_zero, zero_mul]
    intro a ha
    rw [perturbWeight_of_ne w fun e => ?_, snd_inl, zero_mul]
    simp only [hvdef, Prod.mk.injEq] at e
    exact hq (Prod.ext (by rw [← e.1, (mem_filter.1 ha).2]) (Fin.succAbove_right_injective e.2))]
    at h
  rw [hsnd, snd_finset_prod, sum_eq_single l] at h
  · simp only [snd_perturbWeight, fst_perturbWeight, if_pos hvdef.symm, one_mul] at h
    have h1 := add_mem (span_pair_le_wingRelationIdeal hrl hz h)
      (potentialDerivative_mem_wingRelationIdeal w hv)
    rwa [sub_add_cancel] at h1
  · intro a _ ha
    rw [perturbWeight_of_ne w fun e => ha (congrArg Prod.fst e), snd_inl, zero_mul]
  · exact fun hl => absurd (by simp) hl

end Deletion

section Field

variable {n : ℕ} {c j : Fin (n + 1)} {up : Bool} {σ : Type*} {K : Type*} [Field K]
  {w : Fin (n + 2) × Fin (n + 2) → MvPolynomial σ K} {zi : MvPolynomial σ K}
  {d : Fin (n + 2) × Fin (n + 2) → ℕ} (hrl : blockRow j up ≠ Fin.last (n + 1)) (h : IsWinged d)
  (hr : d (c.castSucc, blockRow j up) + d (c.succ, blockRow j up) = 2)
  (hu : ∀ p, d p = 0 → IsUnit (w p))
  (hz : zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1)

include hrl h hr hu hz in
/-- The merged weights are homogeneous of the merged degrees. -/
theorem IsWinged.isHomogeneous_deletedWeight (hw : ∀ p, (w p).IsHomogeneous (d p))
    (q : Fin (n + 1) × Fin (n + 1)) :
    (deletedWeight c j w up zi q).IsHomogeneous (Grid.deleteRowDegree c (blockRow j up) d q) := by
  rw [deletedWeight_eq_mul, ← zero_add (Grid.deleteRowDegree _ _ _ _)]
  exact (isHomogeneous_of_isUnit (isUnit_deletedFactor (IsUnit.of_mul_eq_one _ hz)
    (h.isUnit_of_deleted hrl hr hu) q)).mul
      (MvPolynomial.IsHomogeneous.prod _ _ _ fun l _ => hw _)

variable {P : Ideal (MvPolynomial σ K)}
  (hone : ∀ S, IsWingPart d S → (∀ v ∈ S, v.1 ≠ 0 ∧ v.2 ≠ Fin.last (n + 1)) →
    ∀ v ∈ S, d v = 1 → w v ∉ P)

include hrl h hr hu hz hone in
/-- **The relations of the small grid away from the corner** lie in every ideal containing those
of the large one, if the grid is separated and no weight of degree one of a part without ends is
in the ideal. -/
theorem IsWinged.wingRelationIdeal_deletedWeight_le (hsep : IsSeparated d)
    (hle : wingRelationIdeal w ≤ P) :
    wingRelationIdeal (deletedWeight c j w up zi) ≤ P := by
  have hzi : IsUnit zi := IsUnit.of_mul_eq_one _ hz
  have h' := h.deleteRowDegree hrl hr
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨x, y⟩, hne, rfl⟩
  set D := potentialDerivative (deletedWeight c j w up zi) (x, y)
  have key : ∀ l, c.predAbove l = x →
      (∏ a ∈ (univ.filter fun a => c.predAbove a = x).erase l,
        w (a, (blockRow j up).succAbove y)) * D ∈ P := by
    rintro l rfl
    have hv : (l, (blockRow j up).succAbove y) ≠ (0, Fin.last (n + 1)) := fun e => hne (by
      simp only [Prod.mk.injEq, succAbove_eq_last_iff hrl] at e
      rw [e.1, e.2, Fin.predAbove_right_zero])
    have h1 := hle (mul_potentialDerivative_mem hrl hz hv)
    rw [mul_assoc] at h1
    exact (Ideal.unit_mul_mem_iff_mem P
      (isUnit_deletedFactor hzi (h.isUnit_of_deleted hrl hr hu) _)).1 h1
  by_cases hx : x = c
  swap
  · obtain ⟨l, hl⟩ : ∃ l, c.predAbove l = x := Fin.predAbove_surjective c x
    have h1 := key l hl
    rwa [prod_eq_one, one_mul] at h1
    intro a ha
    simp only [mem_erase, mem_filter, mem_univ, true_and] at ha
    exact absurd (eq_of_predAbove_eq_of_ne (ha.2.trans hl.symm) (ha.2 ▸ hx)) ha.1
  subst hx
  set y' := (blockRow j up).succAbove y
  have hfib : (univ.filter fun a => x.predAbove a = x) = {x.castSucc, x.succ} := by
    ext l; simp [predAbove_eq_self_iff x l]
  have hne' : x.castSucc ≠ x.succ := ne_of_lt Fin.castSucc_lt_succ
  have h1 := key x.succ (by simp)
  have h2 := key x.castSucc (by simp)
  rw [hfib] at h1 h2
  rw [erase_insert_of_ne hne', erase_singleton, insert_empty, prod_singleton] at h1
  rw [erase_insert (by simp [hne']), prod_singleton] at h2
  rcases Nat.eq_zero_or_pos (d (x.castSucc, y')) with h0 | h0
  · exact (Ideal.unit_mul_mem_iff_mem P (hu _ h0)).1 h1
  rcases Nat.eq_zero_or_pos (d (x.succ, y')) with h0' | h0'
  · exact (Ideal.unit_mul_mem_iff_mem P (hu _ h0')).1 h2
  have hd : Grid.deleteRowDegree x (blockRow j up) d (x, y) =
      d (x.castSucc, y') + d (x.succ, y') := by
    rw [Grid.deleteRowDegree, hfib, sum_pair hne']
  have hle2 := h'.le_two hne
  rw [hd] at hle2
  have hd2 : Grid.deleteRowDegree x (blockRow j up) d (x, y) = 2 := by omega
  have hnotwing : ¬(x = 0 ∨ y = Fin.last n) := fun hwing => by
    have := (hsep.deleteRowDegree h hrl hr).le_one hne hwing
    omega
  rw [not_or] at hnotwing
  rcases h'.potentialDerivative_eq_zero_or_isUnit
      (h.isUnit_deletedWeight hrl hr hu hzi) hnotwing.1 hnotwing.2 hd2 with he | he
  · rw [show D = 0 from he]
    exact P.zero_mem
  exfalso
  -- the double cell is a part without ends
  have hS : IsWingPart (Grid.deleteRowDegree x (blockRow j up) d) {(x, y)} := by
    refine ⟨fun v hv => ?_, fun v hv e => hnotwing.1 ?_, fun v hv _ z hz' => ?_,
      fun v hv _ z hz' => ?_⟩ <;> rw [Set.mem_singleton_iff] at hv <;> subst hv
    · omega
    · exact congrArg Prod.fst e
    · simp only at hz'
      by_contra hzx
      have h3 := add_le_sum (f := fun z => Grid.deleteRowDegree x (blockRow j up) d (z, y))
        (fun _ _ => Nat.zero_le _) (mem_univ z) (mem_univ x) fun e => hzx (by simp [e])
      rw [h'.row_sum y hnotwing.2] at h3
      omega
    · simp only at hz'
      by_contra hzy
      have h3 := add_le_sum (f := fun z => Grid.deleteRowDegree x (blockRow j up) d (x, z))
        (fun _ _ => Nat.zero_le _) (mem_univ z) (mem_univ y) fun e => hzy (by simp [e])
      rw [h'.col_sum x hnotwing.1] at h3
      omega
  obtain ⟨hS₁, hS₂⟩ := hS.pullCells h hrl hr (fun v hv => by
    rw [Set.mem_singleton_iff] at hv; subst hv; exact hnotwing)
  exact hone _ hS₁ hS₂ (x.castSucc, y') ⟨h0, (x, y), rfl, by simp⟩ (by omega)
    ((Ideal.mul_unit_mem_iff_mem P he).1 h1)

include hrl h hr hu hz hone in
/-- **The weights of degree one of the parts without ends** stay outside the ideal. -/
theorem IsWinged.deletedWeight_notMem {S : Set (Fin (n + 1) × Fin (n + 1))}
    (hS : IsWingPart (Grid.deleteRowDegree c (blockRow j up) d) S)
    (hin : ∀ v ∈ S, v.1 ≠ 0 ∧ v.2 ≠ Fin.last n) {q : Fin (n + 1) × Fin (n + 1)} (hq : q ∈ S)
    (h1 : Grid.deleteRowDegree c (blockRow j up) d q = 1) : deletedWeight c j w up zi q ∉ P := by
  have hsum : ∑ l ∈ univ.filter (fun l => c.predAbove l = q.1),
      d (l, (blockRow j up).succAbove q.2) = 1 := h1
  obtain ⟨l, hl, hl0⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  rw [← add_sum_erase _ _ hl] at hsum
  obtain ⟨hS₁, hS₂⟩ := hS.pullCells h hrl hr hin
  rw [deletedWeight_eq_mul, ← mul_prod_erase _ _ hl, ← mul_assoc,
    Ideal.mul_unit_mem_iff_mem P (IsUnit.prod_iff.2 fun a ha => hu _
      (sum_eq_zero_iff.1 (by omega : ∑ a ∈ (univ.filter fun l => c.predAbove l = q.1).erase l,
        d (a, (blockRow j up).succAbove q.2) = 0) a ha)),
    Ideal.unit_mul_mem_iff_mem P (isUnit_deletedFactor (IsUnit.of_mul_eq_one _ hz)
      (h.isUnit_of_deleted hrl hr hu) q)]
  exact hone _ hS₁ hS₂ _ ⟨Nat.pos_of_ne_zero hl0, q, hq, (mem_filter.1 hl).2.symm⟩ (by omega)

end Field

end Grid
