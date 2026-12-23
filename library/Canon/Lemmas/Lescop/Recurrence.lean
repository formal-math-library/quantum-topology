/-
Recursions for the coefficients of the sublinks with the unknot.
-/
import Canon.Lemmas.Lescop.SquareFreeSum
import Canon.Lemmas.Lescop.Twist

/-!
# The coefficients of the sublinks with one distinguished component

For a family on `Option κ`, with `U` the component `none`, the coefficient of
`u₀^(|S| + 1) u_{J ∖ S}` in degree `|J ∪ U|` of the sublink on `J ∪ U` and that of
`u₀^(|S| - 1) u_{J ∖ S}` two degrees below satisfy, by the relation of Torres at each component, a
recursion in `S ⊆ J`.  Their sums over `J` are products of the solution `v` of `v = y (l + e v)`.

## Main definitions

* `Lescop.PotentialFamily.pCoeff`, `Lescop.PotentialFamily.qCoeff`: the coefficients.

## Main results

* `Lescop.PotentialFamily.exists_gen_eq`: the sums of the two coefficients.
-/

noncomputable section

namespace Lescop

open MvPolynomial

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
theorem insert_sdiff_insert_eq {J S : Finset κ} {i : κ} (hi : i ∉ J) :
    insert i J \ insert i S = J \ S := by
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h, h'⟩
    · exact absurd (Or.inl rfl) h'
    · exact ⟨h, fun hs => h' (Or.inr hs)⟩
  · rintro ⟨h, h'⟩
    exact ⟨Or.inr h, fun hs => hs.elim (fun hji => hi (hji ▸ h)) h'⟩

theorem squareFree_empty : squareFree (∅ : Finset κ) = 0 := by
  ext i
  simp [squareFree_apply]

theorem coeff_squareFree_empty (f : MvPolynomial κ ℚ) :
    coeff (squareFree (∅ : Finset κ)) f = constantCoeff f := by
  rw [constantCoeff_eq, squareFree_empty]

/-- The coefficient of `u₀^(|S| + k) u_{J ∖ S}` of a polynomial in the variable `u₀`. -/
def shiftedCoeff (g : Polynomial (MvPolynomial κ ℚ)) (k : ℕ) (J S : Finset κ) : ℚ :=
  coeff (squareFree (J \ S)) (g.coeff (S.card + k))

omit [Fintype κ] [DecidableEq κ] in
theorem coeff_linear_mul_coeff_succ (σ : MvPolynomial κ ℚ) (c : ℚ)
    (g : Polynomial (MvPolynomial κ ℚ)) (m : ℕ) :
    ((Polynomial.C σ + Polynomial.C (C c) * Polynomial.X) * g).coeff (m + 1) =
      σ * g.coeff (m + 1) + C c * g.coeff m := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul]

theorem shiftedCoeff_linear_mul (b : κ → ℚ) (c : ℚ) (g : Polynomial (MvPolynomial κ ℚ)) (k : ℕ)
    (J S : Finset κ) :
    shiftedCoeff ((Polynomial.C (linForm b) + Polynomial.C (C c) * Polynomial.X) * g) (k + 1) J S =
      linkStep c b (shiftedCoeff g k) J S := by
  rw [shiftedCoeff, ← add_assoc, coeff_linear_mul_coeff_succ, coeff_add, coeff_C_mul,
    coeff_squareFree_linForm_mul, linkStep, shiftedCoeff, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [shiftedCoeff, Finset.sdiff_insert, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hj).2]
  congr 3
  omega

omit [Fintype κ] in
theorem linkStep_congr (c : ℚ) {b b' : κ → ℚ} {φ φ' : Finset κ → Finset κ → ℚ} {J S : Finset κ}
    (hS : S ⊆ J) (hb : ∀ j ∈ J, b j = b' j) (h : ∀ S' ⊆ J, φ J S' = φ' J S') :
    linkStep c b φ J S = linkStep c b' φ' J S := by
  rw [linkStep, linkStep, h S hS]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjJ := (Finset.mem_sdiff.mp hj).1
  rw [hb j hjJ, h _ (Finset.insert_subset hjJ hS)]

theorem shiftedCoeff_add (g g' : Polynomial (MvPolynomial κ ℚ)) (k : ℕ) (J S : Finset κ) :
    shiftedCoeff (g + g') k J S = shiftedCoeff g k J S + shiftedCoeff g' k J S := by
  simp only [shiftedCoeff, Polynomial.coeff_add, coeff_add]

theorem shiftedCoeff_C_mul (c : ℚ) (g : Polynomial (MvPolynomial κ ℚ)) (k : ℕ)
    (J S : Finset κ) :
    shiftedCoeff (Polynomial.C (C c) * g) k J S = c * shiftedCoeff g k J S := by
  simp only [shiftedCoeff, Polynomial.coeff_C_mul, coeff_C_mul]

namespace PotentialFamily

variable {e : Matrix κ κ ℤ} {l : κ → ℤ} {ε : ℤ} (F : PotentialFamily (consMatrix e l ε))

/-- The coefficient of `u₀^(|S| + 1) u_{J ∖ S}` in degree `|J ∪ U|` of the sublink on
`J ∪ U`. -/
def qCoeff (J S : Finset κ) : ℚ :=
  shiftedCoeff (optionEquivLeft ℚ κ (F.qPoly J.insertNone)) 1 J S

/-- The coefficient of `u₀^(|S| - 1) u_{J ∖ S}` two degrees below; it is `1` for `J = S = ∅`. -/
def pCoeff (J S : Finset κ) : ℚ :=
  if S = ∅ then (if J = ∅ then 1 else 0)
  else coeff (squareFree (J \ S))
    ((optionEquivLeft ℚ κ (component (J.card - 1) (F.poly J.insertNone))).coeff (S.card - 1))

theorem optionEquivLeft_linForm_linkVector {J : Finset κ} (i : κ) :
    optionEquivLeft ℚ κ (linForm (linkVector (consMatrix e l ε) (some i) J.insertNone)) =
      Polynomial.C (linForm (linkVector e i J)) + Polynomial.C (C (l i : ℚ)) * Polynomial.X := by
  rw [optionEquivLeft_linForm]
  congr 3
  · ext j; simp [linkVector, consMatrix]
  · simp [linkVector, consMatrix]

omit [Fintype κ] in
theorem linkVector_linkStep (c : ℚ) (φ : Finset κ → Finset κ → ℚ) (i : κ) {J S : Finset κ}
    (hS : S ⊆ J) :
    linkStep c (linkVector e i J) φ J S = linkStep c (fun j => (e i j : ℚ)) φ J S :=
  linkStep_congr c hS (fun _ hj => if_pos hj) fun _ _ => rfl

/-- The coefficients of the product of the linking form of `i` and the lowest component. -/
theorem shiftedCoeff_torresForm {J S : Finset κ} {i : κ} (hS : S ⊆ J) :
    shiftedCoeff (optionEquivLeft ℚ κ
        (F.torresForm (linkVector (consMatrix e l ε) (some i) J.insertNone) J.insertNone)) 0 J S =
      linkStep (l i) (fun j => (e i j : ℚ)) F.pCoeff J S := by
  rw [← linkVector_linkStep _ _ i hS, torresForm, Finset.card_insertNone]
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · obtain rfl := Finset.subset_empty.mp hS
    have h : (∅ : Finset κ).insertNone = {none} := by ext o; cases o <;> simp
    simp [h, shiftedCoeff, linkStep, pCoeff, linkVector, consMatrix, coeff_squareFree_empty]
  rw [if_neg (by have := hJ.card_pos; omega), map_mul, optionEquivLeft_linForm_linkVector,
    show J.card + 1 - 2 = J.card - 1 by omega]
  set g := optionEquivLeft ℚ κ (component (J.card - 1) (F.poly J.insertNone))
  have hne : ∀ j, insert j S ≠ ∅ := fun j => Finset.insert_ne_empty j S
  rcases S.eq_empty_or_nonempty with rfl | hne'
  · rw [shiftedCoeff, Finset.card_empty, zero_add, add_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
      mul_zero, add_zero, Finset.sdiff_empty, coeff_squareFree_linForm_mul, linkStep]
    simp only [pCoeff, hne, if_false, if_true, if_neg hJ.ne_empty, mul_zero, zero_add,
      Finset.sdiff_empty]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sdiff_insert, Finset.sdiff_empty]
    simp [g]
  · obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by have := hne'.card_pos; omega⟩
    rw [shiftedCoeff, add_zero, hm, coeff_linear_mul_coeff_succ, coeff_add, coeff_C_mul,
      coeff_squareFree_linForm_mul, linkStep, add_comm]
    simp only [pCoeff, hne, if_false, hne'.ne_empty, hm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hj).2, hm, Finset.sdiff_insert]
    simp [g]

theorem pCoeff_insert {J S : Finset κ} {i : κ} (hi : i ∉ J) (hS : S ⊆ J) :
    F.pCoeff (insert i J) (insert i S) = linkStep (l i) (fun j => (e i j : ℚ)) F.pCoeff J S := by
  have hiS : i ∉ S := fun h => hi (hS h)
  have hi' : some i ∉ J.insertNone := by simpa using hi
  have hins : (insert i J).insertNone = insert (some i) J.insertNone := by
    ext o; cases o <;> simp
  rw [← F.shiftedCoeff_torresForm hS]
  have hk := F.killVar_component hi' (Finset.insertNone_nonempty (s := J))
  rw [Finset.card_insertNone, Nat.add_sub_cancel, ← hins] at hk
  rw [← hk, optionEquivLeft_killVar, shiftedCoeff, Polynomial.coeff_map, RingHom.coe_coe,
    coeff_squareFree_killVar (fun h => hi (Finset.mem_sdiff.mp h).1), pCoeff,
    if_neg (Finset.insert_ne_empty i S), Finset.card_insert_of_notMem hi,
    Finset.card_insert_of_notMem hiS, Nat.add_sub_cancel, Nat.add_sub_cancel,
    insert_sdiff_insert_eq hi, add_zero]

theorem qCoeff_insert {J S : Finset κ} {i : κ} (hi : i ∉ J) (hS : S ⊆ J) :
    F.qCoeff (insert i J) (insert i S) = linkStep (l i) (fun j => (e i j : ℚ)) F.qCoeff J S +
      1 / 24 * linkStep (l i) (fun j => (e i j : ℚ)) (linkStep (l i) (fun j => (e i j : ℚ))
        (linkStep (l i) (fun j => (e i j : ℚ)) F.pCoeff)) J S := by
  have hiS : i ∉ S := fun h => hi (hS h)
  have hi' : some i ∉ J.insertNone := by simpa using hi
  have hset : insert i J \ insert i S = J \ S := insert_sdiff_insert_eq hi
  have hins : (insert i J).insertNone = insert (some i) J.insertNone := by
    ext o; cases o <;> simp
  have h1 : F.qCoeff (insert i J) (insert i S) =
      shiftedCoeff (optionEquivLeft ℚ κ
        (killVar (some i) (F.qPoly (insert (some i) J.insertNone)))) 2 J S := by
    rw [optionEquivLeft_killVar, qCoeff, shiftedCoeff, shiftedCoeff, hset, hins,
      Polynomial.coeff_map, RingHom.coe_coe,
      coeff_squareFree_killVar (fun h => hi (Finset.mem_sdiff.mp h).1),
      Finset.card_insert_of_notMem hiS]
  have hq : ∀ S', shiftedCoeff (optionEquivLeft ℚ κ (F.qPoly J.insertNone)) 1 J S' =
      F.qCoeff J S' := fun S' => by unfold qCoeff; rfl
  rw [h1, F.killVar_qPoly hi' Finset.insertNone_nonempty]
  rw [map_add, map_mul, map_mul, map_mul, map_pow, optionEquivLeft_linForm_linkVector,
    optionEquivLeft_C, mul_assoc, pow_two, mul_assoc, shiftedCoeff_add, shiftedCoeff_C_mul,
    shiftedCoeff_linear_mul, shiftedCoeff_linear_mul, linkVector_linkStep _ _ i hS,
    linkVector_linkStep _ _ i hS]
  refine congrArg₂ (· + ·) (linkStep_congr _ hS (fun _ _ => rfl) fun S' _ => hq S') ?_
  refine congrArg ((1 / 24 : ℚ) * ·) (linkStep_congr _ hS (fun _ _ => rfl) fun S' hS' => ?_)
  rw [shiftedCoeff_linear_mul, linkVector_linkStep _ _ i hS']
  exact linkStep_congr _ hS' (fun _ _ => rfl) fun S'' hS'' => F.shiftedCoeff_torresForm hS''

theorem pCoeff_empty (J : Finset κ) : F.pCoeff J ∅ = if J = ∅ then 1 else 0 := if_pos rfl

theorem qCoeff_empty_empty : F.qCoeff ∅ ∅ = F.zeta {none} := by
  have h : (∅ : Finset κ).insertNone = {none} := by ext o; cases o <;> simp
  simp [qCoeff, shiftedCoeff, h, qPoly, optionEquivLeft_X_none, optionEquivLeft_C,
    squareFree_empty]

/-- The sums of the coefficients are products of the solution of `v = y (l + e v)` and, in degree
`|J ∪ U|`, its companion `κ = y (w³ + e κ)`, `w = l + e v`. -/
theorem exists_gen_eq {R : Type*} [CommRing R] [Algebra ℚ R] {y : κ → R}
    (hy : ∀ i, y i * y i = 0) :
    ∃ v k : κ → R,
      (∀ i, v i = y i * ((l i : R) + ∑ j, (e i j : R) * v j)) ∧
      (∀ i, k i = y i * (((l i : R) + ∑ j, (e i j : R) * v j) ^ 3 + ∑ j, (e i j : R) * k j)) ∧
      (∀ S, gen y F.pCoeff S = ∏ i ∈ S, v i) ∧
      ∀ S, gen y F.qCoeff S = (∏ i ∈ S, v i) * gen y F.qCoeff ∅ +
        algebraMap ℚ R (1 / 24) * ∑ i ∈ S, k i * ∏ j ∈ S.erase i, v j := by
  set D : κ → (Finset κ → Finset κ → ℚ) → Finset κ → Finset κ → ℚ :=
    fun i φ => linkStep (l i) (fun j => (e i j : ℚ)) φ with hD
  have hgD : ∀ i φ S, gen y (D i φ) S = (l i : R) * gen y φ S +
      ∑ j ∈ Finset.univ \ S, (e i j : R) * gen y φ (insert j S) := by
    intro i φ S
    simp [hD, gen_linkStep, map_intCast]
  have hP : ∀ i S, i ∉ S → gen y F.pCoeff (insert i S) = y i * gen y (D i F.pCoeff) S :=
    fun i S hi => gen_insert hy hi fun J hJ hS => F.pCoeff_insert hJ hS
  have hP0 : gen y F.pCoeff ∅ = 1 := by
    simp [gen, pCoeff_empty, apply_ite (algebraMap ℚ R)]
  set v : κ → R := fun i => gen y F.pCoeff {i} with hv
  have hvy : ∀ i, y i ∣ v i := fun i => gen_insert_dvd _ (Finset.mem_singleton_self i)
  have hv0 : ∀ i, v i * v i = 0 := fun i => by
    obtain ⟨a, ha⟩ := hvy i
    rw [ha, mul_mul_mul_comm, hy, zero_mul]
  have hveq : ∀ i, v i = y i * ((l i : R) + ∑ j, (e i j : R) * v j) := by
    intro i
    simpa [hgD, hP0, hv] using hP i ∅ (Finset.notMem_empty i)
  set w : κ → R := fun i => (l i : R) + ∑ j, (e i j : R) * v j with hw
  -- the sum over the complement of `S` may be extended to all the indices
  have hcompl : ∀ (S : Finset κ) (f : κ → R), (∀ j ∈ S, f j = 0) →
      ∑ j ∈ Finset.univ \ S, f j = ∑ j, f j := fun S f hf =>
    Finset.sum_subset (Finset.sdiff_subset) fun j _ hj => hf j (by simpa using hj)
  -- the solution of a system on the complement of `S` is the expected one
  have huniq : ∀ (S : Finset κ) (X X' c : κ → R),
      (∀ i ∉ S, X i = y i * (c i + ∑ j ∈ Finset.univ \ S, (e i j : R) * X j)) →
      (∀ i ∉ S, X' i = y i * (c i + ∑ j ∈ Finset.univ \ S, (e i j : R) * X' j)) →
      ∀ i ∉ S, X i = X' i := by
    intro S X X' c h h' i hi
    refine sub_eq_zero.mp ?_
    have h0 := eq_zero_of_eq_mul_sum (y := fun i => if i ∈ S then 0 else y i)
      (d := fun i => if i ∈ S then 0 else X i - X' i)
      (fun i => by split_ifs <;> simp [hy]) (fun i j => (e i j : R)) (fun i => ?_) i
    · simpa [hi] using h0
    by_cases hiS : i ∈ S
    · simp [hiS]
    · simp only [hiS, if_false]
      rw [h i hiS, h' i hiS, ← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      simp only [mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, zero_add, mul_sub]
      congr 1
      exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  have hprod : ∀ (S : Finset κ), ∀ j ∈ S, v j * ∏ i ∈ S, v i = 0 :=
    fun S j hj => mul_prod_eq_zero hv0 hj
  have hPi : ∀ S, gen y F.pCoeff S = ∏ i ∈ S, v i := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hP0
    | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      refine huniq S (fun i => gen y F.pCoeff (insert i S)) (fun i => v i * ∏ j ∈ S, v j)
        (fun i => (l i : R) * ∏ j ∈ S, v j) (fun i hi => ?_) (fun i _ => ?_) a ha
      · rw [hP i S hi, hgD, ih]
      · rw [hcompl S _ fun j hj => by rw [hprod S j hj, mul_zero], hveq i]
        rw [mul_assoc, add_mul, Finset.sum_mul]
        congr 2
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hiter : ∀ i φ (c : R), (∀ S, gen y φ S = c * ∏ j ∈ S, v j) →
      ∀ S, gen y (D i φ) S = w i * c * ∏ j ∈ S, v j := by
    intro i φ c hφ S
    rw [hgD, hφ]
    have hterm : ∀ j ∈ Finset.univ \ S, (e i j : R) * gen y φ (insert j S) =
        (e i j : R) * (c * (v j * ∏ x ∈ S, v x)) := fun j hj => by
      rw [hφ, Finset.prod_insert (Finset.mem_sdiff.mp hj).2]
    rw [Finset.sum_congr rfl hterm,
      hcompl S _ fun j hj => by rw [hprod S j hj, mul_zero, mul_zero]]
    simp only [hw, add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have hD3 : ∀ i S, gen y (D i (D i (D i F.pCoeff))) S = w i ^ 3 * ∏ j ∈ S, v j := fun i S => by
    rw [hiter i _ (w i * (w i * 1)) (hiter i _ (w i * 1)
      (hiter i _ 1 fun S => by rw [hPi, one_mul]))]
    ring
  have hQ : ∀ i S, i ∉ S → gen y F.qCoeff (insert i S) = y i * ((l i : R) * gen y F.qCoeff S +
      ∑ j ∈ Finset.univ \ S, (e i j : R) * gen y F.qCoeff (insert j S) +
      algebraMap ℚ R (1 / 24) * (w i ^ 3 * ∏ j ∈ S, v j)) := by
    intro i S hi
    rw [gen_insert (ψ := fun J S => D i F.qCoeff J S + 1 / 24 * D i (D i (D i F.pCoeff)) J S)
      hy hi fun J hJ hS => F.qCoeff_insert hJ hS]
    congr 1
    rw [← hgD, ← hD3]
    simp only [gen, Finset.mul_sum, ← Finset.sum_add_distrib, map_add, map_mul, mul_add, hD]
    exact Finset.sum_congr rfl fun J _ => by ring
  set t := algebraMap ℚ R (1 / 24) with ht
  have ht24 : (24 : R) * t = 1 := by
    rw [ht, ← map_ofNat (algebraMap ℚ R) 24, ← map_mul]
    norm_num
  set k : κ → R := fun i => 24 * (gen y F.qCoeff {i} - v i * gen y F.qCoeff ∅) with hk
  have hky : ∀ i, y i ∣ k i := fun i => Dvd.dvd.mul_left
    (dvd_sub (gen_insert_dvd _ (Finset.mem_singleton_self i)) ((hvy i).mul_right _)) _
  have hkv : ∀ i, k i * v i = 0 := fun i => by
    obtain ⟨a, ha⟩ := hky i
    obtain ⟨b, hb⟩ := hvy i
    rw [ha, hb, mul_mul_mul_comm, hy, zero_mul]
  have hkeq : ∀ i, k i = y i * (w i ^ 3 + ∑ j, (e i j : R) * k j) := by
    intro i
    have h1 := hQ i ∅ (Finset.notMem_empty i)
    simp only [Finset.sdiff_empty, Finset.prod_empty, mul_one, insert_empty_eq] at h1
    have h2 : ∑ j, (e i j : R) * k j = 24 * (∑ j, (e i j : R) * gen y F.qCoeff {j} -
        (∑ j, (e i j : R) * v j) * gen y F.qCoeff ∅) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [hk]; ring
    rw [h2, hk]
    linear_combination (24 : R) * h1 - 24 * gen y F.qCoeff ∅ * hveq i +
      y i * w i ^ 3 * ht24
  refine ⟨v, k, hveq, hkeq, hPi, fun S => ?_⟩
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    set Q := gen y F.qCoeff ∅
    set K := ∑ i ∈ S, k i * ∏ j ∈ S.erase i, v j with hK
    have hterm : ∀ i ∉ S, (∏ j ∈ insert i S, v j) * Q +
        t * ∑ j ∈ insert i S, k j * ∏ x ∈ (insert i S).erase j, v x =
        v i * ((∏ j ∈ S, v j) * Q + t * K) + t * k i * ∏ j ∈ S, v j := by
      intro i hi
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.erase_insert hi]
      have hs : ∑ j ∈ S, k j * ∏ x ∈ (insert i S).erase j, v x = v i * K := by
        rw [hK, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.erase_insert_of_ne (by rintro rfl; exact hi hj),
          Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h))]
        ring
      rw [hs]
      ring
    have hzero : ∀ j ∈ S, v j * ((∏ x ∈ S, v x) * Q + t * K) + t * k j * ∏ x ∈ S, v x = 0 := by
      intro j hj
      have hk0 : k j * ∏ x ∈ S, v x = 0 := by
        rw [← Finset.mul_prod_erase S v hj, ← mul_assoc, hkv, zero_mul]
      have hK0 : v j * K = 0 := by
        rw [hK, Finset.mul_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rcases eq_or_ne i j with rfl | hij
        · rw [← mul_assoc, mul_comm (v i), hkv, zero_mul]
        · rw [mul_left_comm, mul_prod_eq_zero hv0 (Finset.mem_erase.mpr ⟨hij.symm, hj⟩), mul_zero]
      linear_combination Q * hprod S j hj + t * hK0 + t * hk0
    rw [hterm a ha]
    refine huniq S (fun i => gen y F.qCoeff (insert i S))
      (fun i => v i * ((∏ j ∈ S, v j) * Q + t * K) + t * k i * ∏ j ∈ S, v j)
      (fun i => (l i : R) * gen y F.qCoeff S + t * (w i ^ 3 * ∏ j ∈ S, v j))
      (fun i hi => ?_) (fun i _ => ?_) a ha
    · rw [hQ i S hi]; ring
    · rw [hcompl S _ fun j hj => by rw [hzero j hj, mul_zero], ih]
      have hsum : ∑ j, (e i j : R) * (v j * ((∏ x ∈ S, v x) * Q + t * K) +
          t * k j * ∏ x ∈ S, v x) = (∑ j, (e i j : R) * v j) * ((∏ x ∈ S, v x) * Q + t * K) +
            (∑ j, (e i j : R) * k j) * (t * ∏ x ∈ S, v x) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      linear_combination ((∏ j ∈ S, v j) * Q + t * K) * hveq i +
        t * (∏ j ∈ S, v j) * hkeq i

end PotentialFamily

end Lescop
