/-
The components of degree `|J| - 2` and `|J|` of the potential function of a sublink.
-/
import Canon.Lemmas.Lescop.Series
import Canon.Lemmas.Lescop.FamilyComap

/-!
# The two lowest components of a potential family

The series of the potential function of the sublink on `J` starts in degree `|J| - 2`, and its
component of degree `|J|` carries `ζ`.  An equation `T · den = 2 sinh (L / 2) · p_J`, as the
relation of Torres gives, determines the components of `T` of degree `|J| - 1` and `|J| + 1` by
these two.

## Main definitions

* `Lescop.PotentialFamily.qPoly`: the component of degree `|J|`, for a knot `ζ u`.
* `Lescop.PotentialFamily.torresForm`: `L` times the component of degree `|J| - 2`.
* `Lescop.PotentialFamily.restrict`: the family of a sublink.

## Main results

* `Lescop.PotentialFamily.component_poly_eq_zero`
* `Lescop.PotentialFamily.components_of_mul_eq`
* `Lescop.PotentialFamily.killVar_component`, `Lescop.PotentialFamily.killVar_qPoly`: Torres.
-/

noncomputable section

namespace Lescop

open MvPolynomial

variable {ι : Type*} [Fintype ι]

theorem expCoeff_add (p q : AddMonoidAlgebra ℤ (ι → ℚ)) (α : ι → ℕ) :
    expCoeff (p + q) α = expCoeff p α + expCoeff q α := by
  rw [expCoeff, AddMonoidAlgebra.coeff_add,
    Finsupp.sum_add_index' (by simp) (fun v a b => by push_cast; ring)]
  rfl

theorem expCoeff_single (v : ι → ℚ) (c : ℤ) (α : ι → ℕ) :
    expCoeff (AddMonoidAlgebra.single v c) α = c * ∏ i, v i ^ α i / ((α i).factorial : ℚ) := by
  simp [expCoeff]

variable [DecidableEq ι]

theorem expCoeff_squareFree (p : AddMonoidAlgebra ℤ (ι → ℚ)) (S : Finset ι) :
    expCoeff p (fun i => if i ∈ S then 1 else 0) = coeff (squareFree S) (component S.card p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [expCoeff, component_zero_right]
  | add p q hp hq => rw [expCoeff_add, component_add, coeff_add, hp, hq]
  | single v c =>
    rw [expCoeff_single, component_single, coeff_C_mul, ← mul_one (linForm v ^ S.card),
      coeff_squareFree_linForm_pow_mul, Finset.powersetCard_self, Finset.sum_singleton]
    have h : coeff (squareFree (S \ S)) (1 : MvPolynomial ι ℚ) = 1 := by
      rw [show squareFree (S \ S) = 0 from by ext; simp [squareFree_apply], coeff_zero_one]
    have h' : ∀ i, v i ^ (if i ∈ S then 1 else 0) / (((if i ∈ S then 1 else 0).factorial : ℕ) : ℚ) =
        if i ∈ S then v i else 1 := fun i => by split_ifs <;> simp
    rw [h, mul_one, Finset.prod_congr rfl fun i _ => h' i, Finset.prod_ite_mem, Finset.univ_inter]
    have : (S.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp

theorem coeff_single_linForm_mul (v : ι → ℚ) (f : MvPolynomial ι ℚ) (j : ι) (k : ℕ) :
    coeff (Finsupp.single j (k + 1)) (linForm v * f) = v j * coeff (Finsupp.single j k) f := by
  rw [linForm, Finset.sum_mul, coeff_sum, Finset.sum_eq_single j]
  · rw [mul_assoc, coeff_C_mul, coeff_X_mul', if_pos (by simp)]
    congr 2
    ext i
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  · intro i _ hi
    rw [mul_assoc, coeff_C_mul, coeff_X_mul', if_neg (by simp [hi.symm]), mul_zero]
  · simp

theorem expCoeff_double (p : AddMonoidAlgebra ℤ (ι → ℚ)) (j : ι) :
    expCoeff p (fun i => if i = j then 2 else 0) =
      coeff (Finsupp.single j 2) (component 2 p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [expCoeff, component_zero_right]
  | add p q hp hq => rw [expCoeff_add, component_add, coeff_add, hp, hq]
  | single v c =>
    rw [expCoeff_single, component_single, coeff_C_mul, ← mul_one (linForm v ^ 2), pow_two,
      mul_assoc, coeff_single_linForm_mul, coeff_single_linForm_mul, Finsupp.single_zero,
      coeff_zero_one, Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp), if_pos rfl]
    norm_num
    ring

omit [DecidableEq ι] in
theorem component_zero_eq (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    component 0 p = C (((p.coeff.sum fun _ c => c) : ℤ) : ℚ) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [component_zero_right]
  | add p q hp hq =>
    rw [component_add, hp, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (by simp) (by simp), Int.cast_add, map_add]
  | single v c => simp [component_single]

omit [DecidableEq ι] in
theorem linForm_eq_C_mul_X {v : ι → ℚ} {j : ι} (hv : ∀ i, i ≠ j → v i = 0) :
    linForm v = C (v j) * X j :=
  Finset.sum_eq_single j (fun i _ hi => by simp [hv i hi]) (by simp)

omit [DecidableEq ι] in
theorem linForm_ne_zero {v : ι → ℚ} {i : ι} (h : v i ≠ 0) : linForm v ≠ 0 := by
  classical
  intro h0
  have := congrArg (coeff (Finsupp.single i (0 + 1))) h0
  rw [← mul_one (linForm v), coeff_single_linForm_mul] at this
  simp [h] at this

theorem insertNone_eq_insert {κ : Type*} [DecidableEq κ] (J : Finset κ) :
    J.insertNone = insert none (J.map Function.Embedding.some) := by
  ext a; cases a <;> simp

namespace PotentialFamily

variable {e : Matrix ι ι ℤ} (F : PotentialFamily e)

theorem killVar_component_poly {J : Finset ι} {i : ι} (hi : i ∉ J) (d : ℕ) :
    killVar i (component d (F.poly J)) = component d (F.poly J) := by
  rw [← component_setZero]
  congr 1
  refine AddMonoidAlgebra.ext ?_
  rw [setZero, AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff]
  conv_rhs => rw [← Finsupp.mapDomain_id (v := (F.poly J).coeff)]
  exact Finsupp.mapDomain_congr fun v hv => funext fun j => by
    rcases eq_or_ne j i with rfl | h
    · simp [F.supported J v hv j hi]
    · simp [h]

theorem coeff_component_poly {J : Finset ι} {i : ι} (hi : i ∉ J) (d : ℕ) {m : ι →₀ ℕ}
    (hm : m i ≠ 0) : coeff m (component d (F.poly J)) = 0 := by
  simpa [coeff_killVar, hm] using congrArg (coeff m) (F.killVar_component_poly hi d).symm

theorem component_zero_poly (i : ι) : component 0 (F.poly {i}) = 1 := by
  simp [component_zero_eq, F.total i]

theorem component_two_poly (i : ι) :
    component 2 (F.poly {i}) = C (F.zeta {i} + 1 / 24) * X i ^ 2 := by
  have hz : F.zeta {i} + 1 / 24 = coeff (Finsupp.single i 2) (component 2 (F.poly {i})) := by
    simp [zeta, linkZeta, expCoeff_double]
  rw [hz, X_pow_eq_monomial, C_mul_monomial, mul_one]
  ext m
  rw [coeff_monomial]
  split_ifs with hm
  · rw [hm]
  · by_cases h : ∀ j, j ≠ i → m j = 0
    · refine (isHomogeneous_component 2 _).coeff_eq_zero fun hdeg => hm ?_
      rw [Finsupp.degree_eq_sum, Finset.sum_eq_single i (fun j _ hj => h j hj) (by simp)] at hdeg
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [hdeg]
      · simp [h j hj, hj]
    · push Not at h
      obtain ⟨j, hj, hmj⟩ := h
      exact F.coeff_component_poly (by simpa using hj) 2 hmj

/-- The component of degree `|J|` of the potential function of the sublink on `J`: for a knot
`ζ u`. -/
def qPoly (J : Finset ι) : MvPolynomial ι ℚ :=
  if J.card = 1 then ∑ j ∈ J, C (F.zeta J) * X j else component J.card (F.poly J)

/-- The product of `v · u` and the component of degree `|J| - 2` of the potential function of the
sublink on `J`: for a knot with variable `u` the constant `(v · u) / u`. -/
def torresForm (v : ι → ℚ) (J : Finset ι) : MvPolynomial ι ℚ :=
  if J.card = 1 then ∑ j ∈ J, C (v j) else linForm v * component (J.card - 2) (F.poly J)

theorem torresForm_zero (J : Finset ι) : F.torresForm 0 J = 0 := by
  rw [torresForm]; split_ifs <;> simp [linForm_zero]

theorem zeta_eq_coeff (J : Finset ι) :
    F.zeta J = (-1) ^ (J.card - 1) * coeff (squareFree J) (F.qPoly J) := by
  unfold qPoly
  split_ifs with h
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.sum_singleton, coeff_C_mul, coeff_X, if_pos]
    · simp
    · ext i; simp [squareFree_apply, Finsupp.single_apply, eq_comm]
  · simp [zeta, linkZeta, h, expCoeff_squareFree]

/-- The series of the potential function of the sublink on `J` starts in degree `|J| - 2`. -/
theorem component_poly_eq_zero {J : Finset ι} {d : ℕ} (hd : d < J.card - 2) :
    component d (F.poly J) = 0 := by
  induction hn : J.card using Nat.strong_induction_on generalizing J d with
  | _ n ih =>
    subst hn
    refine eq_zero_of_killVar (isHomogeneous_component d _) (J := J) (by omega) fun i hi => ?_
    have hc : (J.erase i).card = J.card - 1 := Finset.card_erase_of_mem hi
    have ht := F.torres (J.erase i) i (Finset.notMem_erase i J)
      (Finset.card_pos.mp (by omega))
    rw [Finset.insert_erase hi, denominator, if_neg (by omega), mul_one] at ht
    rw [← component_setZero, ht]
    exact component_bracket_mul_eq_zero (d := (J.erase i).card - 2) _ _
      (fun j hj => ih _ (by omega) hj rfl) (by omega)

/-- The two lowest components of a sum `T` with `T · den = 2 sinh ((v · u) / 2) · p_J`. -/
theorem components_of_mul_eq {J : Finset ι} (hJ : J.Nonempty) {v : ι → ℚ}
    (hv : ∀ i ∉ J, v i = 0) {T : AddMonoidAlgebra ℤ (ι → ℚ)}
    (h : T * denominator J = bracket v * F.poly J) :
    component (J.card - 1) T = F.torresForm v J ∧
      component (J.card + 1) T = linForm v * F.qPoly J +
        C (1 / 24) * linForm v ^ 2 * F.torresForm v J := by
  unfold qPoly torresForm
  by_cases h1 : J.card = 1
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.card_singleton, if_true, Finset.sum_singleton, Nat.sub_self]
    have hL : linForm v = C (v j) * X j := linForm_eq_C_mul_X fun i hi => hv i (by simp [hi])
    have hU : linForm (indicatorVector {j}) = (X j : MvPolynomial ι ℚ) := by
      rw [linForm_eq_C_mul_X (j := j) fun i hi => by simp [indicatorVector, hi]]
      simp [indicatorVector]
    rw [denominator, if_pos h1, mul_comm] at h
    have hlow : ∀ q : AddMonoidAlgebra ℤ (ι → ℚ), ∀ k < 0, component k q = 0 := by simp
    have h0 := congrArg (component (0 + 1)) h
    rw [component_succ_bracket_mul _ _ (hlow _), component_succ_bracket_mul _ _ (hlow _), hU, hL,
      F.component_zero_poly, mul_one, mul_comm (C (v j))] at h0
    have hT0 : component 0 T = C (v j) := mul_left_cancel₀ (X_ne_zero j) h0
    refine ⟨hT0, ?_⟩
    have h2 := congrArg (component (0 + 3)) h
    rw [component_add_three_bracket_mul _ _ (hlow _), component_add_three_bracket_mul _ _ (hlow _),
      hU, hL, F.component_zero_poly, hT0, zero_add, F.component_two_poly, map_add] at h2
    refine mul_left_cancel₀ (X_ne_zero j) ?_
    rw [hL]
    linear_combination h2
  · have h2 : 2 ≤ J.card := by have := hJ.card_pos; omega
    rw [if_neg h1, if_neg h1]
    rw [denominator, if_neg h1, mul_one] at h
    have hp : ∀ k < J.card - 2, component k (F.poly J) = 0 := fun k =>
      F.component_poly_eq_zero
    obtain ⟨d, hd⟩ : ∃ d, J.card = d + 2 := ⟨J.card - 2, by omega⟩
    simp only [hd, Nat.add_sub_cancel] at hp ⊢
    rw [h, show d + 2 - 1 = d + 1 by omega, component_succ_bracket_mul _ _ hp,
      show d + 2 + 1 = d + 3 by omega, component_add_three_bracket_mul _ _ hp]
    exact ⟨rfl, by ring⟩

omit [Fintype ι] in
theorem linkVector_eq_zero {J : Finset ι} (i : ι) : ∀ j ∉ J, linkVector e i J j = 0 :=
  fun _ hj => if_neg hj

/-- The relation of Torres in degree `|J| - 1`. -/
theorem killVar_component {J : Finset ι} {i : ι} (hi : i ∉ J) (hJ : J.Nonempty) :
    killVar i (component (J.card - 1) (F.poly (insert i J))) =
      F.torresForm (linkVector e i J) J := by
  rw [← component_setZero]
  exact (F.components_of_mul_eq hJ (linkVector_eq_zero i) (F.torres J i hi hJ)).1

/-- The relation of Torres in degree `|J| + 1`. -/
theorem killVar_qPoly {J : Finset ι} {i : ι} (hi : i ∉ J) (hJ : J.Nonempty) :
    killVar i (F.qPoly (insert i J)) = linForm (linkVector e i J) * F.qPoly J +
      C (1 / 24) * linForm (linkVector e i J) ^ 2 * F.torresForm (linkVector e i J) J := by
  rw [qPoly, Finset.card_insert_of_notMem hi, if_neg (by have := hJ.card_pos; omega),
    ← component_setZero]
  exact (F.components_of_mul_eq hJ (linkVector_eq_zero i) (F.torres J i hi hJ)).2

end PotentialFamily

/-! ### Restriction to a sublink -/

namespace PotentialFamily

variable {κ : Type*} [DecidableEq κ] {e : Matrix ι ι ℤ} (F : PotentialFamily e)

/-- The family of a sublink. -/
def restrict (f : κ ↪ ι) : PotentialFamily (e.submatrix f f) :=
  (F.exists_comap f (e.submatrix f f) fun _ _ _ => rfl).choose

omit [Fintype ι] in
theorem restrict_poly (f : κ ↪ ι) (J : Finset κ) :
    (F.restrict f).poly J =
      AddMonoidAlgebra.mapDomain (compExponent f) (F.poly (J.map f)) :=
  (F.exists_comap f (e.submatrix f f) fun _ _ _ => rfl).choose_spec J

theorem restrict_zeta [Fintype κ] (f : κ ↪ ι) (J : Finset κ) :
    (F.restrict f).zeta J = F.zeta (J.map f) := by
  rw [zeta, restrict_poly, linkZeta_mapDomain_comp]
  rfl

end PotentialFamily

end Lescop
