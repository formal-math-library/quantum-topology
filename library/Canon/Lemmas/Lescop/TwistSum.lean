/-
The generating function of the change of `ζ` under the twist.
-/
import Canon.Lemmas.Lescop.PairSum
import Canon.Lemmas.Lescop.Recurrence

/-!
# The change of the coefficients of degree `|J|` under the twist, summed

With weights `y^J`, `y` of square zero, the change of the coefficient of `u_J` in the component of
degree `|J|` under surgery on the unknot `U` is a rational function of `G = ∑ l v`, `∑ l k` and
the sum of the coefficients of the sublinks with `U`.

## Main results

* `Lescop.TwistData.sq_mul_sum_coeff_sub`
-/

noncomputable section

namespace Lescop

open MvPolynomial

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The sum over the non-empty `J` of `y^J` times the coefficient of `u_J` in degree `|J|`. -/
def PotentialFamily.qSum {e : Matrix κ κ ℤ} (F : PotentialFamily e) {R : Type*} [CommRing R]
    [Algebra ℚ R] (y : κ → R) : R :=
  ∑ J ∈ (Finset.univ : Finset (Finset κ)).filter (·.Nonempty),
    (∏ j ∈ J, y j) * algebraMap ℚ R (coeff (squareFree J) (F.qPoly J))

namespace TwistData

variable {e : Matrix κ κ ℤ} {l : κ → ℤ} {ε : ℤ} (T : TwistData e l ε)

theorem coeff_qPoly_sub {J : Finset κ} (hJ : J.Nonempty) {a : κ} (ha : a ∉ J) (hla : l a = 1)
    (hea : ∀ j ∈ J, e a j = 1) :
    coeff (squareFree J) (T.target.qPoly J) - coeff (squareFree J) (T.base.qPoly J) =
      ∑ S ∈ J.powerset, ((-(ε : ℚ)) ^ (S.card + 1) * S.card.factorial * ∏ i ∈ S, (l i : ℚ)) *
          T.source.qCoeff J S -
        1 / 24 * (coeff (squareFree J)
            (linForm (T.weight J) * T.target.torresForm (T.weight J) J) -
          coeff (squareFree J) (linForm (T.weight J) * T.base.torresForm (T.weight J) J)) := by
  rw [← coeff_sub, T.qPoly_sub_qPoly hJ ha hla hea, coeff_sub, coeff_C_mul, mul_assoc (C _),
    coeff_C_mul, mul_sub, coeff_sub]
  congr 1
  set p := (T.expansion (J.card + 1) J).divX with hp
  rw [Polynomial.eval_eq_sum_range' (n := p.natDegree + J.card + 1) (by omega), coeff_sum,
    Finset.mul_sum, Finset.sum_powerset]
  refine (Finset.sum_subset (s₁ := Finset.range (J.card + 1))
    (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    fun k _ hk => ?_).symm.trans ?_
  · rw [mul_pow, ← map_pow C, mul_left_comm, coeff_C_mul, mul_comm (p.coeff k),
      coeff_squareFree_linForm_pow_mul,
      Finset.powersetCard_eq_empty.mpr (by simpa using hk)]
    simp
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← map_pow C, mul_left_comm, coeff_C_mul, mul_comm (p.coeff k),
    coeff_squareFree_linForm_pow_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hSJ, rfl⟩ := Finset.mem_powersetCard.mp hS
  have hprod : ∏ i ∈ S, T.weight J i = ∏ i ∈ S, (l i : ℚ) :=
    Finset.prod_congr rfl fun i hi => if_pos (hSJ hi)
  have hq : T.source.qCoeff J S = coeff (squareFree (J \ S)) (p.coeff S.card) := by
    rw [hp, Polynomial.coeff_divX, PotentialFamily.qCoeff, shiftedCoeff, PotentialFamily.qPoly,
      Finset.card_insertNone, if_neg (by have := hJ.card_pos; omega)]
    rfl
  rw [hprod, hq]
  ring

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The summed change of the coefficients of degree `|J|`, times `u²`, `u = 1 + ε ∑ l v`. -/
theorem sq_mul_sum_coeff_sub {y : κ → R} (hy : ∀ i, y i * y i = 0) {a : κ} (hya : y a = 0)
    (hla : l a = 1) (hea : ∀ j, j ≠ a → e a j = 1) {v v' k : κ → R}
    (hv : ∀ i, v i = y i * ((l i : R) + ∑ j, (e i j : R) * v j))
    (hv' : ∀ i, v' i = y i * ((l i : R) + ∑ j, (blowDownMatrix e l ε i j : R) * v' j))
    (hP : ∀ i, y i ∣ k i)
    (hQ : ∀ S, gen y T.source.qCoeff S = (∏ i ∈ S, v i) * gen y T.source.qCoeff ∅ +
      algebraMap ℚ R (1 / 24) * ∑ i ∈ S, k i * ∏ j ∈ S.erase i, v j) :
    (1 + (ε : R) * ∑ i, (l i : R) * v i) ^ 2 *
        (T.target.qSum y - T.base.qSum y +
          algebraMap ℚ R (1 / 24) * (∑ i, (l i : R) * v' i - ∑ i, (l i : R) * v i) -
          (ε : R) * algebraMap ℚ R (T.source.zeta {none})) =
      -(ε : R) * (1 + (ε : R) * ∑ i, (l i : R) * v i) * gen y T.source.qCoeff ∅ +
        (ε : R) ^ 2 * algebraMap ℚ R (1 / 24) * ∑ i, (l i : R) * k i := by
  set t := algebraMap ℚ R (1 / 24) with ht
  set c : R := -(ε : R) with hc
  set x : κ → R := fun i => (l i : R) * v i with hx
  have hvy : ∀ i, y i ∣ v i := fun i => ⟨_, hv i⟩
  have hyy : ∀ i {r r' : R}, y i ∣ r → y i ∣ r' → r * r' = 0 := by
    rintro i r r' ⟨p, rfl⟩ ⟨q, rfl⟩
    rw [mul_mul_mul_comm, hy, zero_mul]
  have hx0 : ∀ i, x i * x i = 0 := fun i =>
    hyy i ((hvy i).mul_left _) ((hvy i).mul_left _)
  -- the sum over `S` of the recursion
  set W : Finset κ → R := fun S => c ^ (S.card + 1) * (S.card.factorial : R) *
    (∏ i ∈ S, (l i : R)) with hW
  have key : ∑ J : Finset κ, (∏ j ∈ J, y j) * algebraMap ℚ R (∑ S ∈ J.powerset,
      ((-(ε : ℚ)) ^ (S.card + 1) * S.card.factorial * ∏ i ∈ S, (l i : ℚ)) *
        T.source.qCoeff J S) = ∑ S, W S * gen y T.source.qCoeff S := by
    simp only [gen, map_sum, Finset.mul_sum, map_mul, map_pow, map_neg, map_intCast, map_natCast,
      map_prod]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun S => Finset.univ.filter (S ⊆ ·))
      (by simp)]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun J _ => by
      simp only [hW, hc]; ring
  obtain ⟨hs1, hs2⟩ := one_sub_mul_sum_powerset hx0 c
  have hu : (1 : R) - c * ∑ i, x i = 1 + (ε : R) * ∑ i, (l i : R) * v i := by
    simp only [hc, hx]; ring
  rw [hu] at hs1 hs2
  set s1 := ∑ s : Finset κ, c ^ s.card * (s.card.factorial • ∏ i ∈ s, x i) with hs1d
  set s2 := ∑ s : Finset κ, c ^ s.card * ((s.card + 1).factorial • ∏ i ∈ s, x i) with hs2d
  have hmain : ∑ S, W S * gen y T.source.qCoeff S =
      c * s1 * gen y T.source.qCoeff ∅ + c ^ 2 * t * s2 * ∑ i, (l i : R) * k i := by
    have hb : ∑ S : Finset κ, W S * ∑ i ∈ S, k i * ∏ j ∈ S.erase i, v j =
        c ^ 2 * s2 * ∑ i, (l i : R) * k i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun i => Finset.univ.filter (i ∈ ·))
        (by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs2d, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (i ∉ ·)))]
      · refine Finset.sum_nbij' (fun S => S.erase i) (fun S => insert i S) ?_ ?_ ?_ ?_ ?_
        · intro S _; simp
        · intro S _; simp
        · intro S hS; exact Finset.insert_erase (by simpa using hS)
        · intro S hS; exact Finset.erase_insert (by simpa using hS)
        · intro S hS
          have hiS : i ∈ S := by simpa using hS
          have hcard : S.card = (S.erase i).card + 1 := by
            rw [Finset.card_erase_add_one hiS]
          have hl : ∏ j ∈ S, (l j : R) = (l i : R) * ∏ j ∈ S.erase i, (l j : R) :=
            (Finset.mul_prod_erase S _ hiS).symm
          simp only [hW, hx, Finset.prod_mul_distrib, nsmul_eq_mul, hcard, hl]
          ring
      · intro S _ hS
        have hiS : i ∈ S := by simpa using hS
        have h0 : (∏ j ∈ S, x j) * k i = 0 :=
          hyy i ((Dvd.dvd.mul_left (hvy i) _).trans (Finset.dvd_prod_of_mem x hiS)) (hP i)
        rw [nsmul_eq_mul]
        linear_combination (c ^ 2 * c ^ S.card * ((S.card + 1).factorial : R) * (l i : R)) * h0
    have ha : ∑ S, W S * ∏ i ∈ S, v i = c * s1 := by
      rw [hs1d, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [hW, hx, Finset.prod_mul_distrib, nsmul_eq_mul]
      ring
    rw [show c * s1 * gen y T.source.qCoeff ∅ + c ^ 2 * t * s2 * ∑ i, (l i : R) * k i =
      c * s1 * gen y T.source.qCoeff ∅ + t * (c ^ 2 * s2 * ∑ i, (l i : R) * k i) by ring,
      ← ha, ← hb, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by rw [hQ S]; ring
  -- the sum over the sets without the auxiliary knot
  have hdiff : T.target.qSum y - T.base.qSum y + t * (∑ i, (l i : R) * v' i -
      ∑ i, (l i : R) * v i) - (ε : R) * algebraMap ℚ R (T.source.zeta {none}) =
      ∑ S, W S * gen y T.source.qCoeff S := by
    rw [← key, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : Finset κ => J.Nonempty),
      ← T.target.sum_coeff_linForm_mul_torresForm hy l hv',
      ← T.base.sum_coeff_linForm_mul_torresForm hy l hv]
    have h0 : ∑ J ∈ (Finset.univ : Finset (Finset κ)).filter (fun J => ¬J.Nonempty),
        (∏ j ∈ J, y j) *
        algebraMap ℚ R (∑ S ∈ J.powerset, ((-(ε : ℚ)) ^ (S.card + 1) * S.card.factorial *
          ∏ i ∈ S, (l i : ℚ)) * T.source.qCoeff J S) =
        -((ε : R) * algebraMap ℚ R (T.source.zeta {none})) := by
      simp [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq', T.source.qCoeff_empty_empty]
    rw [h0, PotentialFamily.qSum, PotentialFamily.qSum, ← sub_eq_add_neg]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun J hJ => ?_
    by_cases haJ : a ∈ J
    · rw [Finset.prod_eq_zero haJ hya]; simp
    · have h := T.coeff_qPoly_sub (Finset.mem_filter.mp hJ).2 haJ hla fun j hj =>
        hea j fun h => haJ (h ▸ hj)
      rw [show T.weight J = fun i => if i ∈ J then (l i : ℚ) else 0 from rfl] at h
      rw [eq_add_of_sub_eq h.symm, map_add, map_mul, map_sub, map_sub, ← ht]
      ring
  rw [hdiff, hmain]
  linear_combination c * gen y T.source.qCoeff ∅ * (1 + (ε : R) * ∑ i, (l i : R) * v i) * hs1 +
    c ^ 2 * t * (∑ i, (l i : R) * k i) * hs2

end TwistData

end Lescop
