/-
The component of degree `|J| - 2` against two linking forms.
-/
import Canon.Lemmas.Lescop.SquareFreeSum
import Canon.Lemmas.Lescop.Components

/-!
# The lowest component against two linking forms

For a linking vector `l` and a potential family, the coefficient of `u_J` in
`(l · u) ((l · u) P_J)`, `P_J` the component of degree `|J| - 2`, sums over `J` with weights `y^J` to `∑ l v`, where
`v = y (l + e v)`: this is the expansion in the trees of linking numbers.

## Main results

* `Lescop.PotentialFamily.sum_coeff_linForm_mul_torresForm`
-/

noncomputable section

namespace Lescop

open MvPolynomial

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

namespace PotentialFamily

variable {e : Matrix κ κ ℤ} (F : PotentialFamily e)

/-- The coefficient of the two entries `a`, `b` in the product of a linking vector with the lowest
component of the sublink on `J`; it is `1` for a knot. -/
def pairCoeff (J : Finset κ) (a b : κ) : ℚ :=
  if J.card = 1 then 1 else if a = b then 0
  else coeff (squareFree ((J.erase b).erase a)) (component (J.card - 2) (F.poly J))

theorem pairCoeff_comm (J : Finset κ) (a b : κ) : F.pairCoeff J a b = F.pairCoeff J b a := by
  rw [pairCoeff, pairCoeff, Finset.erase_right_comm, if_congr (eq_comm (a := a)) rfl rfl]

theorem coeff_torresForm (v : κ → ℚ) {J : Finset κ} {b : κ} (hb : b ∈ J) :
    coeff (squareFree (J.erase b)) (F.torresForm v J) = ∑ a ∈ J, v a * F.pairCoeff J a b := by
  rw [torresForm]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h
    obtain rfl := Finset.mem_singleton.mp hb
    have h0 : squareFree (∅ : Finset κ) = 0 := by ext i; simp [squareFree_apply]
    simp [pairCoeff, h0]
  · rw [coeff_squareFree_linForm_mul]
    have hs : ∑ a ∈ J, v a * F.pairCoeff J a b = ∑ a ∈ J.erase b, v a * F.pairCoeff J a b :=
      (Finset.sum_erase J (by simp [pairCoeff, h])).symm
    rw [hs]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [pairCoeff, if_neg h, if_neg (Finset.ne_of_mem_erase ha)]

/-- The coefficient of `u_{J ∖ b}` in the product of `l · u` and the lowest component. -/
def treeCoeff (l : κ → ℤ) (J : Finset κ) (b : κ) : ℚ :=
  if b ∈ J then coeff (squareFree (J.erase b))
    (F.torresForm (fun i => if i ∈ J then (l i : ℚ) else 0) J) else 0

theorem treeCoeff_insert (l : κ → ℤ) {J : Finset κ} {b : κ} (hb : b ∉ J) :
    F.treeCoeff l (insert b J) b =
      if J = ∅ then (l b : ℚ) else ∑ j ∈ J, (e b j : ℚ) * F.treeCoeff l J j := by
  rw [treeCoeff, if_pos (Finset.mem_insert_self b J)]
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [F.coeff_torresForm _ (Finset.mem_insert_self b ∅)]
    simp [pairCoeff]
  rw [if_neg hJ.ne_empty, torresForm, Finset.card_insert_of_notMem hb,
    if_neg (by have := hJ.card_pos; omega), Finset.erase_insert hb, coeff_squareFree_linForm_mul]
  have h1 : ∀ a ∈ J, coeff (squareFree (J.erase a))
      (component (J.card + 1 - 2) (F.poly (insert b J))) =
      ∑ j ∈ J, (e b j : ℚ) * F.pairCoeff J j a := by
    intro a ha
    rw [← coeff_squareFree_killVar (i := b) (fun h => hb (Finset.mem_of_mem_erase h)),
      show J.card + 1 - 2 = J.card - 1 by omega, F.killVar_component hb hJ,
      F.coeff_torresForm _ ha]
    exact Finset.sum_congr rfl fun j hj => by rw [linkVector, if_pos hj]
  have h2 : ∀ j ∈ J, F.treeCoeff l J j = ∑ a ∈ J, (l a : ℚ) * F.pairCoeff J a j := by
    intro j hj
    rw [treeCoeff, if_pos hj, F.coeff_torresForm _ hj]
    exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]
  rw [Finset.sum_congr rfl fun a ha => by rw [if_pos (Finset.mem_insert_of_mem ha), h1 a ha,
    Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h2 j hj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [F.pairCoeff_comm J j a]; ring

/-- The sum over the non-empty `J` of `y^J` times the coefficient of `u_J` in `(l · u)² P_J`. -/
theorem sum_coeff_linForm_mul_torresForm {R : Type*} [CommRing R] [Algebra ℚ R] {y : κ → R}
    (hy : ∀ i, y i * y i = 0) (l : κ → ℤ) {v : κ → R}
    (hv : ∀ i, v i = y i * ((l i : R) + ∑ j, (e i j : R) * v j)) :
    ∑ J ∈ (Finset.univ : Finset (Finset κ)).filter (·.Nonempty), (∏ j ∈ J, y j) *
        algebraMap ℚ R (coeff (squareFree J)
          (linForm (fun i => if i ∈ J then (l i : ℚ) else 0) *
            F.torresForm (fun i => if i ∈ J then (l i : ℚ) else 0) J)) =
      ∑ i, (l i : R) * v i := by
  set t : κ → R := fun b => gen y (fun J _ => F.treeCoeff l J b) {b} with ht
  have ht' : ∀ b, t b = ∑ J : Finset κ, (∏ j ∈ J, y j) * algebraMap ℚ R (F.treeCoeff l J b) := by
    intro b
    refine Finset.sum_subset (Finset.subset_univ _) fun J _ hJ => ?_
    have hbJ : b ∉ J := by simpa using hJ
    simp [treeCoeff, hbJ]
  have hteq : ∀ b, t b = y b * ((l b : R) + ∑ j, (e b j : R) * t j) := by
    intro b
    have h := gen_insert (φ := fun J _ => F.treeCoeff l J b)
      (ψ := fun J _ => if J = ∅ then (l b : ℚ) else ∑ j ∈ J, (e b j : ℚ) * F.treeCoeff l J j)
      hy (Finset.notMem_empty b) fun J hJ _ => F.treeCoeff_insert l hJ
    rw [insert_empty_eq] at h
    rw [show t b = _ from h]
    congr 1
    have hsum : ∀ j, (e b j : R) * t j =
        ∑ J : Finset κ, (∏ i ∈ J, y i) * algebraMap ℚ R ((e b j : ℚ) * F.treeCoeff l J j) :=
      fun j => by
        rw [ht' j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun J _ => by rw [map_mul, map_intCast]; ring
    rw [Finset.sum_congr rfl fun j _ => hsum j, Finset.sum_comm]
    simp only [gen, Finset.empty_subset, Finset.filter_true]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
      ← Finset.add_sum_erase (Finset.univ : Finset (Finset κ))
        (fun J => ∑ j, (∏ i ∈ J, y i) * algebraMap ℚ R ((e b j : ℚ) * F.treeCoeff l J j))
        (Finset.mem_univ ∅)]
    simp only [if_true, Finset.prod_empty, one_mul, map_intCast, treeCoeff,
      Finset.notMem_empty, if_false, mul_zero, map_zero, Finset.sum_const_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [if_neg (Finset.mem_erase.mp hJ).1, map_sum, Finset.mul_sum]
    exact Finset.sum_subset (Finset.subset_univ J) fun j _ hj => by simp [hj]
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => by
    rw [← eq_of_eq_mul_add_sum hy (fun i j => (e i j : R)) hteq hv i, ht' i, Finset.mul_sum],
    Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun J _ => ?_
  split_ifs with hJ
  · rw [coeff_squareFree_linForm_mul, map_sum, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ J)
      (f := fun i => (l i : R) * ((∏ j ∈ J, y j) * algebraMap ℚ R (F.treeCoeff l J i)))
      fun i _ hi => by simp [treeCoeff, hi]]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos hi, map_mul, map_intCast, treeCoeff, if_pos hi]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
    simp [treeCoeff]

end PotentialFamily

end Lescop
