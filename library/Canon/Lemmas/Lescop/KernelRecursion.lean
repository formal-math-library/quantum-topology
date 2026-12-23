/-
The components of a potential function at a point, from those of the sublinks.
-/
import Canon.Lemmas.Lescop.Components
import Canon.Lemmas.Lescop.SquareZeroTop
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Inversion of the relations of Torres at a point

At a point `u` the relations of Torres express the alternating sums over the sublinks of the two
lowest components of the potential functions.  In variables `y` of square zero they say that
`∑ c_T ∏_T φ` is simple, where `φ j = y j ∏ k (1 - u j e k j y k)`, and the coefficient of all the
variables after multiplication by the determinant of the weighted Laplacian gives `c` at the whole
link.

## Main definitions

* `Lescop.linkValue e u i T`: the linking form of `i` with the components in `T`, at `u`.
* `Lescop.laplacian e u`: the weighted Laplacian.
* `Lescop.twisted e u y`: the variables `φ`.

## Main results

* `Lescop.PotentialFamily.eval_qPoly_univ`: the component of degree `|ι|` at a point.
* `Lescop.PotentialFamily.eval_torresForm_univ`: the lowest component at a point.
-/

noncomputable section

namespace Lescop

open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linking form of the component `i` with those in `T`, at the point `u`. -/
def linkValue (e : Matrix ι ι ℤ) (u : ι → ℚ) (i : ι) (T : Finset ι) : ℚ :=
  ∑ j ∈ T, (e i j : ℚ) * u j

/-- The Laplacian of the linking numbers with weights `u`. -/
def laplacian (e : Matrix ι ι ℤ) (u : ι → ℚ) : Matrix ι ι ℚ := fun j k =>
  if j = k then ∑ m ∈ Finset.univ.erase j, (e j m : ℚ) * u m else -(u j * (e j k : ℚ))

/-- The variables `φ j = y j ∏ k (1 - u j e k j y k)`. -/
def twisted (e : Matrix ι ι ℤ) (u : ι → ℚ) {R : Type*} [CommRing R] [Algebra ℚ R] (y : ι → R)
    (j : ι) : R :=
  y j * ∏ k, (1 - algebraMap ℚ R (u j * (e k j : ℚ)) * y k)

/-! ### Evaluation at points with some zero coordinates -/

omit [Fintype ι] in
theorem eval_killVar (w : ι → ℚ) (k : ι) (f : MvPolynomial ι ℚ) :
    eval w (killVar k f) = eval (Function.update w k 0) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [killVar]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rcases eq_or_ne i k with rfl | h <;> simp [*, killVar]

/-- The alternating sum over the sets of coordinates put to zero is the square-free term. -/
theorem sum_powerset_eval_eq {f : MvPolynomial ι ℚ} {d : ℕ} {B : Finset ι}
    (hf : f.IsHomogeneous d) (hd : d ≤ B.card) (hsupp : ∀ i ∉ B, killVar i f = f) (u : ι → ℚ) :
    ∑ S ∈ B.powerset, (-1 : ℚ) ^ S.card * eval (S.piecewise 0 u) f =
      coeff (squareFree B) f * ∏ i ∈ B, u i := by
  have hu : ∏ i ∈ B, u i = ∏ i, u i ^ squareFree B i := by
    simp [squareFree_apply, pow_ite]
  simp only [eval_eq', Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single (squareFree B)]
  · rw [Finset.sum_eq_single (∅ : Finset ι) _ (by simp)]
    · simp [hu]
    · intro S hS hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
        simp [hi, squareFree_apply, Finset.mem_powerset.1 hS hi]), mul_zero, mul_zero]
  · intro m hm hne
    have hin : ∀ i ∉ B, m i = 0 := fun i hi => by
      by_contra h
      have := congrArg (coeff m) (hsupp i hi)
      rw [coeff_killVar, if_neg h] at this
      exact (mem_support_iff.1 hm) this.symm
    obtain ⟨i, hiB, hi⟩ : ∃ i ∈ B, m i = 0 := by
      by_contra hno
      push Not at hno
      refine hne (Finsupp.ext fun i => ?_)
      have hdeg : ∑ j ∈ B, m j = d := by
        have := hf (mem_support_iff.1 hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
        rw [← this]
        exact Finset.sum_subset (Finset.subset_univ B) fun j _ hj => hin j hj
      by_cases hi : i ∈ B
      · rw [squareFree_apply, if_pos hi]
        have h1 : ∀ j ∈ B, 1 ≤ m j := fun j hj => Nat.one_le_iff_ne_zero.2 (hno j hj)
        by_contra hm1
        have : B.card < ∑ j ∈ B, m j := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_lt_sum h1 ⟨i, hi, lt_of_le_of_ne (h1 i hi) (Ne.symm hm1)⟩
        omega
      · rw [squareFree_apply, if_neg hi, hin i hi]
    rw [← Finset.insert_erase hiB, Finset.sum_powerset_insert (Finset.notMem_erase i B),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun S hS => ?_
    have hiS : i ∉ S := fun h => Finset.notMem_erase i B (Finset.mem_powerset.1 hS h)
    rw [Finset.card_insert_of_notMem hiS, Finset.piecewise_insert,
      Finset.prod_congr rfl fun j _ => show
        Function.update (S.piecewise (0 : ι → ℚ) u) i ((0 : ι → ℚ) i) j ^ m j =
          S.piecewise (0 : ι → ℚ) u j ^ m j by rcases eq_or_ne j i with rfl | h <;> simp [*]]
    ring
  · intro h
    simp [notMem_support_iff.1 h]

namespace PotentialFamily

variable {e : Matrix ι ι ℤ} (F : PotentialFamily e) (u : ι → ℚ)

/-- The product of `v · u` and the lowest component of the sublink on `T`, at `u`. -/
def torresValue (v : ι → ℚ) (T : Finset ι) : ℚ :=
  eval u (F.torresForm (T.piecewise v 0) T)

/-- The component of degree `|T|` of the sublink on `T`, at `u`; zero for the empty set. -/
def qValue (T : Finset ι) : ℚ :=
  if T.Nonempty then eval u (F.qPoly T) else 0

omit [DecidableEq ι] in
theorem eval_linForm (v : ι → ℚ) : eval u (linForm v) = ∑ i, v i * u i := by
  simp [linForm]

theorem eval_linForm_linkVector (i : ι) (T : Finset ι) :
    eval u (linForm (linkVector e i T)) = linkValue e u i T := by
  simp [eval_linForm, linkVector, linkValue, ite_mul]

omit [Fintype ι] in
theorem linkValue_piecewise {T S : Finset ι} (h : Disjoint T S) (i : ι) :
    linkValue e (S.piecewise 0 u) i (T ∪ S) = linkValue e u i T := by
  rw [linkValue, Finset.sum_union h, linkValue,
    Finset.sum_eq_zero (s := S) fun j hj => by simp [hj], add_zero]
  exact Finset.sum_congr rfl fun j hj => by simp [Finset.disjoint_left.1 h hj]

theorem isHomogeneous_qPoly (J : Finset ι) : (F.qPoly J).IsHomogeneous J.card := by
  unfold qPoly
  split_ifs with h
  · rw [h]
    exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  · exact isHomogeneous_component _ _

theorem isHomogeneous_torresForm (v : ι → ℚ) {J : Finset ι} (hJ : J.Nonempty) :
    (F.torresForm v J).IsHomogeneous (J.card - 1) := by
  unfold torresForm
  split_ifs with h
  · rw [h]
    exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C _ _
  · rw [show J.card - 1 = 1 + (J.card - 2) by have := hJ.card_pos; omega]
    exact (isHomogeneous_linForm v).mul (isHomogeneous_component _ _)

theorem killVar_qPoly_self {J : Finset ι} {i : ι} (hi : i ∉ J) :
    killVar i (F.qPoly J) = F.qPoly J := by
  unfold qPoly
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [killVar, ne_of_mem_of_not_mem hj hi]
  · exact F.killVar_component_poly hi _

theorem killVar_torresForm_self {J : Finset ι} {i : ι} (hi : i ∉ J) {v : ι → ℚ}
    (hv : v i = 0) : killVar i (F.torresForm v J) = F.torresForm v J := by
  unfold torresForm
  split_ifs
  · simp [killVar]
  · rw [map_mul, F.killVar_component_poly hi, killVar_linForm,
      Function.update_eq_self_iff.2 hv.symm]

theorem linForm_mul_torresForm {T : Finset ι} {v w : ι → ℚ} (hv : ∀ i ∉ T, v i = 0)
    (hw : ∀ i ∉ T, w i = 0) :
    linForm v * F.torresForm w T = linForm w * F.torresForm v T := by
  unfold torresForm
  split_ifs with h
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 h
    rw [linForm_eq_C_mul_X (fun i hi => hv i (by simp [hi]) : ∀ i ≠ j, v i = 0),
      linForm_eq_C_mul_X (fun i hi => hw i (by simp [hi]) : ∀ i ≠ j, w i = 0)]
    simp only [Finset.sum_singleton]
    ring
  · ring

/-- The relation of Torres for the product of a linear form and the lowest component. -/
theorem killVar_torresForm_insert {T : Finset ι} {k : ι} (hk : k ∉ T) (hT : T.Nonempty)
    (v : ι → ℚ) :
    killVar k (F.torresForm ((insert k T).piecewise v 0) (insert k T)) =
      linForm (linkVector e k T) * F.torresForm (T.piecewise v 0) T := by
  rw [torresForm, Finset.card_insert_of_notMem hk, if_neg (by have := hT.card_pos; omega),
    map_mul, killVar_linForm, show T.card + 1 - 2 = T.card - 1 by omega,
    F.killVar_component hk hT]
  have hv : Function.update ((insert k T).piecewise v 0) k 0 = T.piecewise v (0 : ι → ℚ) := by
    funext j
    rcases eq_or_ne j k with rfl | h <;> simp [*, Finset.piecewise]
  rw [hv]
  exact F.linForm_mul_torresForm (fun i hi => by simp [hi]) (linkVector_eq_zero k)

/-- The product of a linear form and the lowest component, with the variables in `S` put to
zero. -/
theorem eval_piecewise_torresForm (v : ι → ℚ) {T S : Finset ι} (hT : T.Nonempty)
    (h : Disjoint T S) :
    eval (S.piecewise 0 u) (F.torresForm ((T ∪ S).piecewise v 0) (T ∪ S)) =
      (∏ k ∈ S, linkValue e u k T) * F.torresValue u v T := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.union_empty]; simp [torresValue]
  | insert k S hk ih =>
    rw [Finset.disjoint_insert_right] at h
    have hkT : k ∉ T ∪ S := by simp [h.1, hk]
    rw [Finset.union_insert, Finset.piecewise_insert, Pi.zero_apply, ← eval_killVar,
      F.killVar_torresForm_insert hkT (hT.mono Finset.subset_union_left), map_mul, ih h.2,
      eval_linForm_linkVector, linkValue_piecewise u h.2, Finset.prod_insert hk]
    ring

/-- The component of degree `|J|`, with the variables in `S` put to zero. -/
theorem eval_piecewise_qPoly {T S : Finset ι} (hT : T.Nonempty) (h : Disjoint T S) :
    eval (S.piecewise 0 u) (F.qPoly (T ∪ S)) =
      (∏ k ∈ S, linkValue e u k T) * F.qValue u T +
        1 / 24 * ∑ k ∈ S, (∏ j ∈ S.erase k, linkValue e u j T) * linkValue e u k T ^ 2 *
          F.torresValue u (fun j => (e k j : ℚ)) T := by
  induction S using Finset.induction_on with
  | empty => simp [qValue, hT]
  | insert k S hk ih =>
    rw [Finset.disjoint_insert_right] at h
    have hkT : k ∉ T ∪ S := by simp [h.1, hk]
    have hlk : linkVector e k (T ∪ S) = (T ∪ S).piecewise (fun j => (e k j : ℚ)) 0 := by
      funext j; simp [linkVector, Finset.piecewise]
    rw [Finset.union_insert, Finset.piecewise_insert, Pi.zero_apply, ← eval_killVar,
      F.killVar_qPoly hkT (hT.mono Finset.subset_union_left), map_add, map_mul, map_mul,
      map_mul, map_pow, eval_C, eval_linForm_linkVector, linkValue_piecewise u h.2, ih h.2, hlk,
      F.eval_piecewise_torresForm u _ hT h.2, Finset.prod_insert hk, Finset.sum_insert hk,
      Finset.erase_insert hk]
    have hs : ∑ j ∈ S, (∏ i ∈ (insert k S).erase j, linkValue e u i T) * linkValue e u j T ^ 2 *
        F.torresValue u (fun i => (e j i : ℚ)) T =
        linkValue e u k T * ∑ j ∈ S, (∏ i ∈ S.erase j, linkValue e u i T) *
          linkValue e u j T ^ 2 * F.torresValue u (fun i => (e j i : ℚ)) T := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact hk hj),
        Finset.prod_insert (fun h => hk (Finset.mem_of_mem_erase h))]
      ring
    rw [hs]
    ring

theorem torresValue_empty (v : ι → ℚ) : F.torresValue u v ∅ = 0 := by
  simp [torresValue, F.torresForm_zero]

/-- The relation of Torres in alternating form, lowest component. -/
theorem sum_powerset_torresValue (v : ι → ℚ) {B : Finset ι} (hB : B.Nonempty) :
    ∑ T ∈ B.powerset, (-1 : ℚ) ^ (B \ T).card * (∏ k ∈ B \ T, linkValue e u k T) *
        F.torresValue u v T = if B.card = 1 then ∑ j ∈ B, v j else 0 := by
  set f := F.torresForm (B.piecewise v 0) B with hf
  have h := sum_powerset_eval_eq (F.isHomogeneous_torresForm (B.piecewise v 0) hB)
    (B := B) (by omega) (fun i hi => F.killVar_torresForm_self hi (by simp [hi])) u
  rw [(F.isHomogeneous_torresForm (B.piecewise v 0) hB).coeff_eq_zero (d := squareFree B) (by
    rw [Finsupp.degree_eq_sum]
    simp [squareFree_apply]
    have := hB.card_pos
    omega), zero_mul] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self B)] at h
  have htop : eval (B.piecewise 0 u) f = if B.card = 1 then ∑ j ∈ B, v j else 0 := by
    rw [hf, torresForm]
    split_ifs with h1
    · rw [map_sum]
      exact Finset.sum_congr rfl fun j hj => by simp [hj]
    · rw [map_mul, eval_linForm, Finset.sum_eq_zero fun i _ => by
        by_cases hi : i ∈ B <;> simp [hi], zero_mul]
  rw [← hf, htop] at h
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset B), torresValue_empty, mul_zero,
    zero_add]
  have hre : ∑ T ∈ B.powerset.erase ∅, (-1 : ℚ) ^ (B \ T).card *
      (∏ k ∈ B \ T, linkValue e u k T) * F.torresValue u v T =
      ∑ S ∈ B.powerset.erase B, (-1 : ℚ) ^ S.card * eval (S.piecewise 0 u) f := by
    refine Finset.sum_nbij' (fun T => B \ T) (fun S => B \ S) ?_ ?_ ?_ ?_ ?_
    all_goals intro X hX
    all_goals simp only [Finset.mem_erase, Finset.mem_powerset] at hX ⊢
    · exact ⟨fun h => hX.1 (Finset.subset_empty.1 fun x hx =>
        absurd hx (Finset.mem_sdiff.1 (h.symm ▸ hX.2 hx)).2), Finset.sdiff_subset⟩
    · exact ⟨fun h => hX.1 (hX.2.antisymm (Finset.sdiff_eq_empty_iff_subset.1 h)),
        Finset.sdiff_subset⟩
    · exact Finset.sdiff_sdiff_eq_self hX.2
    · exact Finset.sdiff_sdiff_eq_self hX.2
    · rw [hf, mul_assoc, ← F.eval_piecewise_torresForm u v (Finset.nonempty_iff_ne_empty.2 hX.1)
        (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hX.2]
  rw [hre]
  split_ifs with h1
  · rw [if_pos h1] at h
    rw [h1] at h
    linear_combination h
  · rw [if_neg h1] at h
    linear_combination h

/-- The relation of Torres in alternating form, degree `|B|`. -/
theorem sum_powerset_qValue {B : Finset ι} (hB : B.Nonempty) :
    ∑ T ∈ B.powerset, (-1 : ℚ) ^ (B \ T).card * ((∏ k ∈ B \ T, linkValue e u k T) *
        F.qValue u T + 1 / 24 * ∑ k ∈ B \ T, (∏ j ∈ (B \ T).erase k, linkValue e u j T) *
          linkValue e u k T ^ 2 * F.torresValue u (fun j => (e k j : ℚ)) T) =
      (-1) ^ (B.card - 1) * F.zeta B * ∏ i ∈ B, u i := by
  have h := sum_powerset_eval_eq (F.isHomogeneous_qPoly B) (B := B) le_rfl
    (fun i hi => F.killVar_qPoly_self hi) u
  have hz : coeff (squareFree B) (F.qPoly B) = (-1) ^ (B.card - 1) * F.zeta B := by
    rw [F.zeta_eq_coeff, ← mul_assoc, ← mul_pow]
    simp
  rw [hz, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self B)] at h
  have htop : eval (B.piecewise 0 u) (F.qPoly B) = 0 := by
    rw [eval_eq']
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra h0
      push Not at h0
      have h1 := F.isHomogeneous_qPoly B (mem_support_iff.1 hm)
      rw [show m = 0 from Finsupp.ext h0, map_zero] at h1
      exact hB.card_pos.ne h1
    have hiB : i ∈ B := by
      by_contra hiB
      have := congrArg (coeff m) (F.killVar_qPoly_self (J := B) hiB)
      rw [coeff_killVar, if_neg hi] at this
      exact (mem_support_iff.1 hm) this.symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiB, hi]), mul_zero]
  rw [htop, mul_zero, zero_add] at h
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset B), ← h]
  rw [show F.qValue u ∅ = 0 from if_neg (by simp)]
  simp only [torresValue_empty, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  refine Finset.sum_nbij' (fun T => B \ T) (fun S => B \ S) ?_ ?_ ?_ ?_ ?_
  all_goals intro X hX
  all_goals simp only [Finset.mem_erase, Finset.mem_powerset] at hX ⊢
  · exact ⟨fun h => hX.1 (Finset.subset_empty.1 fun x hx =>
      absurd hx (Finset.mem_sdiff.1 (h.symm ▸ hX.2 hx)).2), Finset.sdiff_subset⟩
  · exact ⟨fun h => hX.1 (hX.2.antisymm (Finset.sdiff_eq_empty_iff_subset.1 h)),
      Finset.sdiff_subset⟩
  · exact Finset.sdiff_sdiff_eq_self hX.2
  · exact Finset.sdiff_sdiff_eq_self hX.2
  · rw [← F.eval_piecewise_qPoly u (Finset.nonempty_iff_ne_empty.2 hX.1) Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hX.2]

/-! ### The relations in variables of square zero -/

section Ring

variable {R : Type*} [CommRing R] [Algebra ℚ R] {y : ι → R}

omit [Fintype ι] [DecidableEq ι] in
theorem prod_one_sub_mul_of_mul_self {x : R} (hx : x * x = 0) (T : Finset ι) (c : ι → ℚ) :
    ∏ j ∈ T, (1 - (algebraMap ℚ R) (c j) * x) = 1 - (algebraMap ℚ R) (∑ j ∈ T, c j) * x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, map_add]
    linear_combination ((algebraMap ℚ R) (c a) * (algebraMap ℚ R) (∑ j ∈ T, c j)) * hx

omit [DecidableEq ι] in
theorem prod_twisted (hy : ∀ i, y i * y i = 0) (T : Finset ι) :
    ∏ j ∈ T, twisted e u y j =
      (∏ j ∈ T, y j) * ∏ k, (1 - (algebraMap ℚ R) (linkValue e u k T) * y k) := by
  simp only [twisted, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [prod_one_sub_mul_of_mul_self (hy k), linkValue]
  simp only [mul_comm (u _)]

/-- The expansion of a sum `∑ c_T ∏_T φ`. -/
theorem sum_mul_prod_twisted (hy : ∀ i, y i * y i = 0) (c : Finset ι → ℚ) :
    ∑ T, (algebraMap ℚ R) (c T) * ∏ j ∈ T, twisted e u y j =
      ∑ B, (∏ i ∈ B, y i) * (algebraMap ℚ R) (∑ T ∈ B.powerset,
        (-1 : ℚ) ^ (B \ T).card * (∏ k ∈ B \ T, linkValue e u k T) * c T) := by
  have h : ∀ T : Finset ι, (algebraMap ℚ R) (c T) * ∏ j ∈ T, twisted e u y j =
      ∑ B ∈ Finset.univ.filter (T ⊆ ·), (∏ i ∈ B, y i) *
        (algebraMap ℚ R) ((-1 : ℚ) ^ (B \ T).card * (∏ k ∈ B \ T, linkValue e u k T) * c T) := fun
            T => by
    have hT : (∏ j ∈ T, y j) * ∏ k, (1 - (algebraMap ℚ R) (linkValue e u k T) * y k) =
        (∏ j ∈ T, y j) * ∏ k ∈ Tᶜ, (1 - (algebraMap ℚ R) (linkValue e u k T) * y k) := by
      rw [← Finset.prod_mul_prod_compl T, ← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by
        linear_combination (-(algebraMap ℚ R) (linkValue e u j T)) * hy j
    rw [prod_twisted u hy T, hT]
    simp only [sub_eq_add_neg, Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_nbij' (fun S => T ∪ S) (fun B => B \ T) ?_ ?_ ?_ ?_ ?_
    all_goals intro X hX
    all_goals simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
      at hX ⊢
    · exact Finset.subset_union_left
    · exact fun x hx => by simp only [Finset.mem_compl]; exact (Finset.mem_sdiff.1 hx).2
    · exact Finset.union_sdiff_cancel_left (disjoint_compl_right.mono_right hX)
    · exact Finset.union_sdiff_of_subset hX
    · have hd : Disjoint T X := disjoint_compl_right.mono_right hX
      rw [Finset.union_sdiff_cancel_left hd, Finset.prod_union hd, Finset.prod_neg,
        Finset.prod_mul_distrib]
      simp only [map_mul, map_prod, map_pow, map_neg, map_one]
      ring
  simp only [h, map_sum, Finset.mul_sum]
  exact Finset.sum_comm' fun T B => by simp

/-- The lowest components in the variables `φ`. -/
theorem sum_torresValue_mul_prod_twisted (hy : ∀ i, y i * y i = 0) (v : ι → ℚ) :
    ∑ T, (algebraMap ℚ R) (F.torresValue u v T) * ∏ j ∈ T, twisted e u y j = ∑ j, (algebraMap ℚ R)
        (v j) * y j := by
  rw [sum_mul_prod_twisted u hy, ← Finset.sum_subset (Finset.subset_univ
    ((Finset.univ : Finset (Finset ι)).filter fun B => B.card = 1)) fun B _ hB => ?_,
    show (Finset.univ.filter fun B : Finset ι => B.card = 1) =
      Finset.univ.map ⟨_, Finset.singleton_injective⟩ by
        ext J; simp [Finset.card_eq_one, eq_comm], Finset.sum_map]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.Embedding.coeFn_mk,
      F.sum_powerset_torresValue u v (Finset.singleton_nonempty j)]
    simp [mul_comm]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp [torresValue_empty]
    · rw [F.sum_powerset_torresValue u v hne, if_neg hB, map_zero, mul_zero]

open TrivSqZeroExt

/-- The moved variables in dual numbers. -/
def movedVar (u : ι → ℚ) (y z : ι → R) : ι → DualNumber R :=
  fun j => inl (y j) + inr (algebraMap ℚ R (u j) * y j * z j)

omit [Fintype ι] [DecidableEq ι] in
theorem movedVar_mul_self (hy : ∀ i, y i * y i = 0) (z : ι → R) (j : ι) :
    movedVar u y z j * movedVar u y z j = 0 := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [movedVar, hy]
  · simp only [movedVar, fst_add, snd_add, fst_inl, fst_inr, snd_inl, snd_inr, DualNumber.snd_mul,
      snd_zero, zero_add, add_zero]
    linear_combination (2 * (algebraMap ℚ R) (u j) * z j) * hy j

omit [DecidableEq ι] in
theorem snd_prod_twisted_movedVar (hy : ∀ i, y i * y i = 0) {E : Matrix ι ι ℚ}
    (hE : ∀ j k, j ≠ k → E j k = (e k j : ℚ)) {b : ι → ℚ} {z : ι → R}
    (hz : ∀ j, z j = (algebraMap ℚ R) (b j) + ∑ k, (algebraMap ℚ R) (E j k) * ((algebraMap ℚ R) (u
        k) * y k) * z k) (T : Finset ι) :
    (∏ j ∈ T, twisted e u (movedVar u y z) j).fst = ∏ j ∈ T, twisted e u y j ∧
    (∏ j ∈ T, twisted e u (movedVar u y z) j).snd =
      (algebraMap ℚ R) (∑ j ∈ T, u j * b j) * ∏ j ∈ T, twisted e u y j := by
  classical
  have hone : ∀ j, (twisted e u (movedVar u y z) j).fst = twisted e u y j ∧
      (twisted e u (movedVar u y z) j).snd = (algebraMap ℚ R) (u j * b j) * twisted e u y j := by
    intro j
    have hp : ∀ K : Finset ι,
        (∏ k ∈ K, ((1 : DualNumber R) -
          algebraMap ℚ (DualNumber R) (u j * (e k j : ℚ)) * movedVar u y z k)).fst =
            ∏ k ∈ K, (1 - (algebraMap ℚ R) (u j * (e k j : ℚ)) * y k) ∧
        (∏ k ∈ K, ((1 : DualNumber R) -
          algebraMap ℚ (DualNumber R) (u j * (e k j : ℚ)) * movedVar u y z k)).snd =
            -(∑ k ∈ K, (algebraMap ℚ R) (u j * (e k j : ℚ)) * ((algebraMap ℚ R) (u k) * y k * z k))
                *
              ∏ k ∈ K, (1 - (algebraMap ℚ R) (u j * (e k j : ℚ)) * y k) := by
      intro K
      induction K using Finset.induction_on with
      | empty => simp
      | insert a K ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
          fst_mul, DualNumber.snd_mul, ih.1, ih.2]
        simp only [movedVar, algebraMap_eq_inl', fst_sub, snd_sub, fst_one, snd_one, fst_mul,
          DualNumber.snd_mul, fst_inl, snd_inl, fst_add, snd_add, fst_inr, snd_inr, zero_add,
          add_zero, zero_sub, zero_mul]
        refine ⟨trivial, ?_⟩
        linear_combination (-((algebraMap ℚ R) (u j * (e a j : ℚ)) * (algebraMap ℚ R) (u j * (e a j
            : ℚ)) * (algebraMap ℚ R) (u a) * z a) *
          ∏ k ∈ K, (1 - (algebraMap ℚ R) (u j * (e k j : ℚ)) * y k)) * hy a
    obtain ⟨hf, hs⟩ := hp Finset.univ
    rw [twisted, twisted, fst_mul, DualNumber.snd_mul, hf, hs]
    simp only [movedVar, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, zero_add, add_zero,
      true_and]
    have hsum : y j * ∑ k, (algebraMap ℚ R) (E j k) * ((algebraMap ℚ R) (u k) * y k) * z k =
        y j * ∑ k, (algebraMap ℚ R) ((e k j : ℚ)) * ((algebraMap ℚ R) (u k) * y k * z k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases eq_or_ne j k with rfl | h
      · linear_combination (((algebraMap ℚ R) (E j j) - (algebraMap ℚ R) ((e j j : ℚ))) *
          (algebraMap ℚ R) (u j) * z j) * hy j
      · rw [hE j k h]; ring
    have hfac : ∑ k, (algebraMap ℚ R) (u j * (e k j : ℚ)) * ((algebraMap ℚ R) (u k) * y k * z k) =
        (algebraMap ℚ R) (u j) * ∑ k, (algebraMap ℚ R) ((e k j : ℚ)) * ((algebraMap ℚ R) (u k) * y
            k * z k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
    rw [hfac, map_mul]
    linear_combination ((algebraMap ℚ R) (u j) * ∏ k, (1 - (algebraMap ℚ R) (u j * (e k j : ℚ)) * y
        k)) * hsum +
      ((algebraMap ℚ R) (u j) * y j * ∏ k, (1 - (algebraMap ℚ R) (u j * (e k j : ℚ)) * y k)) * hz j
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, fst_mul,
      DualNumber.snd_mul, (hone a).1, (hone a).2, ih.1, ih.2, map_add]
    exact ⟨rfl, by ring⟩

/-- The lowest components weighted by one linear form, in the variables `φ`. -/
theorem sum_torresValue_mul_linear (hy : ∀ i, y i * y i = 0) {E : Matrix ι ι ℚ}
    (hE : ∀ j k, j ≠ k → E j k = (e k j : ℚ)) (v : ι → ℚ) {b : ι → ℚ} {z : ι → R}
    (hz : ∀ j, z j = (algebraMap ℚ R) (b j) + ∑ k, (algebraMap ℚ R) (E j k) * ((algebraMap ℚ R) (u
        k) * y k) * z k) :
    ∑ T, (algebraMap ℚ R) (F.torresValue u v T * ∑ j ∈ T, u j * b j) * ∏ j ∈ T, twisted e u y j =
      ∑ j, (algebraMap ℚ R) (v j) * ((algebraMap ℚ R) (u j) * y j * z j) := by
  have h := congrArg TrivSqZeroExt.snd
    (F.sum_torresValue_mul_prod_twisted u (y := movedVar u y z) (movedVar_mul_self u hy z) v)
  simp only [snd_sum, DualNumber.snd_mul, algebraMap_eq_inl', snd_inl, fst_inl, zero_mul,
    add_zero, (snd_prod_twisted_movedVar u hy hE hz _).2] at h
  simp only [movedVar, snd_add, snd_inl, snd_inr, zero_add] at h
  rw [← h]
  exact Finset.sum_congr rfl fun T _ => by rw [map_mul]; ring

/-- The lowest components weighted by the square of the linear form of the row `i`. -/
theorem sum_torresValue_mul_sq (hy : ∀ i, y i * y i = 0) {E : Matrix ι ι ℚ}
    (hE : ∀ j k, j ≠ k → E j k = (e k j : ℚ)) (hEsymm : ∀ j k, E j k = E k j)
    {H : Matrix ι ι R}
    (hH : ∀ a b, H a b = (algebraMap ℚ R) (E a b) + ∑ m, (algebraMap ℚ R) (E a m) * ((algebraMap ℚ
        R) (u m) * y m) * H m b) (i : ι) :
    ∑ T, (algebraMap ℚ R) (F.torresValue u (E i) T * (∑ j ∈ T, u j * E j i) ^ 2) *
        ∏ j ∈ T, twisted e u y j =
      ∑ l, (algebraMap ℚ R) (u l ^ 2) * y l * H l i ^ 3 := by
  set Y : ι → R := fun m => (algebraMap ℚ R) (u m) * y m with hY
  set dz : ι → R := fun j => ∑ l, H j l * Y l * (algebraMap ℚ R) (u l) * H l i ^ 2 with hdz
  set w := movedVar u y (fun j => H j i) with hw
  set zz : ι → DualNumber R := fun j => inl (H j i) + inr (dz j) with hzz
  have hdzeq : ∀ j, dz j =
      ∑ k, (algebraMap ℚ R) (E j k) * Y k * ((algebraMap ℚ R) (u k) * H k i ^ 2 + dz k) := by
    intro j
    simp only [hdz]
    rw [Finset.sum_congr rfl fun k _ => by rw [hH j k, add_mul, add_mul, add_mul,
        Finset.sum_mul, Finset.sum_mul, Finset.sum_mul], Finset.sum_add_distrib,
      Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by simp only [hY]; ring)
      (Finset.sum_congr rfl fun l _ => by simp only [hY]; ring)
  have hzz' : ∀ j, zz j = algebraMap ℚ (DualNumber R) (E j i) +
      ∑ k, algebraMap ℚ (DualNumber R) (E j k) *
        (algebraMap ℚ (DualNumber R) (u k) * w k) * zz k := by
    intro j
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [hzz, hw, movedVar, algebraMap_eq_inl', fst_add, fst_inl, fst_inr, fst_sum,
        fst_mul, add_zero]
      exact hH j i
    · simp only [hzz, hw, movedVar, algebraMap_eq_inl', fst_add, snd_add, fst_inl, snd_inl,
        fst_inr, snd_inr, snd_sum, fst_mul, DualNumber.snd_mul, add_zero, zero_add,
        zero_mul]
      rw [hdzeq j]
      exact Finset.sum_congr rfl fun k _ => by simp only [hY]; ring
  have h := congrArg TrivSqZeroExt.snd (F.sum_torresValue_mul_linear u (y := w)
    (movedVar_mul_self u hy _) hE (E i) hzz')
  rw [snd_sum, snd_sum] at h
  have hz0 : ∀ j, H j i = (algebraMap ℚ R) (E j i) + ∑ k, (algebraMap ℚ R) (E j k) * ((algebraMap ℚ
      R) (u k) * y k) * H k i := fun j => hH j i
  simp only [DualNumber.snd_mul, algebraMap_eq_inl', snd_inl, fst_inl, zero_mul, add_zero,
    fst_mul, hw, (snd_prod_twisted_movedVar u hy hE hz0 _).2] at h
  refine (Finset.sum_congr rfl fun T _ => by simp only [map_mul, map_pow]; ring).trans (h.trans ?_)
  have hHs : ∀ a b, H a b = H b a := fun a b =>
    resolvent_symm (y := Y) (E := E.map (algebraMap ℚ R)) (fun m => by
      simp only [hY]; linear_combination ((algebraMap ℚ R) (u m)) ^ 2 * hy m)
      (fun p q => by simp [hEsymm p q]) (fun p q => hH p q) a b
  have hlast : ∑ k, (algebraMap ℚ R) (E i k) * (Y k * ((algebraMap ℚ R) (u k) * H k i ^ 2 + dz k)) =
      ∑ l, (algebraMap ℚ R) (u l ^ 2) * y l * H l i ^ 3 := by
    rw [Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm, ← hdzeq i]
    simp only [hdz, hY]
    exact Finset.sum_congr rfl fun l _ => by rw [hHs i l, map_pow]; ring
  rw [← hlast]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hzz, hY, movedVar, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, add_zero,
    zero_add]
  ring

omit [Algebra ℚ R] in
theorem sum_mul_sum_prod (hy : ∀ i, y i * y i = 0) (a : ι → Finset ι → R) :
    ∑ i, y i * ∑ B, (∏ j ∈ B, y j) * a i B =
      ∑ B, (∏ j ∈ B, y j) * ∑ i ∈ B, a i (B.erase i) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun i => Finset.univ.filter fun B : Finset ι => i ∈ B)
    (show ∀ B i, B ∈ (Finset.univ : Finset (Finset ι)) ∧ i ∈ B ↔
      B ∈ Finset.univ.filter (fun B : Finset ι => i ∈ B) ∧ i ∈ (Finset.univ : Finset ι) by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B => i ∈ B),
    Finset.sum_eq_zero fun B hB => by
      rw [← mul_assoc, mul_prod_eq_zero hy (Finset.mem_filter.1 hB).2, zero_mul], zero_add]
  refine Finset.sum_nbij' (fun B => insert i B) (fun B => B.erase i) ?_ ?_ ?_ ?_ ?_
  all_goals intro B hB
  all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
  · exact Finset.mem_insert_self i B
  · exact Finset.notMem_erase i B
  · exact Finset.erase_insert hB
  · exact Finset.insert_erase hB
  · rw [Finset.erase_insert hB, Finset.prod_insert hB]
    ring

/-- The components of degree `|T|` in the variables `φ`. -/
theorem sum_qValue_mul_prod_twisted (hy : ∀ i, y i * y i = 0) (he : e.IsSymm)
    {E : Matrix ι ι ℚ} (hE : ∀ j k, j ≠ k → E j k = (e k j : ℚ)) (hEsymm : ∀ j k, E j k = E k j)
    {H : Matrix ι ι R}
    (hH : ∀ a b, H a b = (algebraMap ℚ R) (E a b) + ∑ m, (algebraMap ℚ R) (E a m) * ((algebraMap ℚ
        R) (u m) * y m) * H m b) :
    ∑ T, (algebraMap ℚ R) (F.qValue u T) * ∏ j ∈ T, twisted e u y j =
      (∑ B : Finset ι, (∏ i ∈ B, y i) * (algebraMap ℚ R) (if B.Nonempty then
          (-1) ^ (B.card - 1) * F.zeta B * ∏ i ∈ B, u i else 0)) +
        (algebraMap ℚ R) (1 / 24) * ∑ i, y i * ∑ l, (algebraMap ℚ R) (u l ^ 2) * y l * H l i ^ 3 :=
            by
  simp only [← F.sum_torresValue_mul_sq u hy hE hEsymm hH, sum_mul_prod_twisted u hy]
  rw [sum_mul_sum_prod hy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [mul_left_comm, ← mul_add, ← map_sum, ← map_mul, ← map_add]
  congr 2
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [qValue]
  rw [if_pos hB, ← F.sum_powerset_qValue u hB]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm' (s := B) (t := fun i => (B.erase i).powerset) (t' := B.powerset)
    (s' := fun T => B \ T) (by
      intro i T
      simp only [Finset.mem_powerset, Finset.mem_sdiff]
      constructor
      · rintro ⟨hi, hT⟩
        exact ⟨⟨hi, fun h => Finset.notMem_erase i B (hT h)⟩,
          hT.trans (Finset.erase_subset i B)⟩
      · rintro ⟨⟨hi, hiT⟩, hT⟩
        exact ⟨hi, fun x hx => Finset.mem_erase.2 ⟨fun h => hiT (h ▸ hx), hT hx⟩⟩)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [mul_add, Finset.mul_sum, add_assoc, ← mul_assoc, left_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨hkB, hkT⟩ := Finset.mem_sdiff.1 hk
  have hsd : B.erase k \ T = (B \ T).erase k := by
    rw [Finset.erase_sdiff_comm]
  have hv : F.torresValue u (E k) T = F.torresValue u (fun j => (e k j : ℚ)) T := by
    unfold torresValue
    congr 2
    funext j
    by_cases hj : j ∈ T
    · simp [hj, hE k j (fun h => hkT (h ▸ hj)), he.apply]
    · simp [hj]
  have hl : ∑ j ∈ T, u j * E j k = linkValue e u k T := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hE j k (fun h => hkT (h ▸ hj)), mul_comm]
  rw [hsd, hv, hl, Finset.card_erase_of_mem hk]
  obtain ⟨m, hm⟩ : ∃ m, (B \ T).card = m + 1 :=
    ⟨(B \ T).card - 1, by have := Finset.card_pos.2 ⟨k, hk⟩; omega⟩
  rw [hm, Nat.add_sub_cancel, pow_succ]
  ring

end Ring

/-! ### Inversion -/

/-- The columns of the Laplacian of a proper complement add up to zero. -/
theorem det_laplacian_sub_linkValue (he : e.IsSymm) {T : Finset ι} (hT : T ≠ Finset.univ) :
    ((laplacian e u - Matrix.diagonal fun k => linkValue e u k T).submatrix
      (Subtype.val : ↥(Tᶜ) → ι) Subtype.val).det = 0 := by
  obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.compl_eq_empty_iff T |>.not.2 hT)
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun _ => 1, fun h => one_ne_zero
    (congrFun h ⟨k₀, hk₀⟩), funext fun k => ?_⟩
  have hk : (k : ι) ∉ T := Finset.mem_compl.1 k.2
  rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
  simp only [one_mul, Matrix.submatrix_apply, Matrix.sub_apply]
  rw [Finset.sum_coe_sort Tᶜ fun j =>
    laplacian e u j k - Matrix.diagonal (fun k => linkValue e u k T) j k,
    ← Finset.add_sum_erase _ _ k.2]
  have hoff : ∀ j ∈ Tᶜ.erase (k : ι),
      laplacian e u j k - Matrix.diagonal (fun k => linkValue e u k T) j k =
        -((e k j : ℚ) * u j) := fun j hj => by
    rw [Matrix.diagonal_apply_ne _ (Finset.ne_of_mem_erase hj), laplacian,
      if_neg (Finset.ne_of_mem_erase hj), he.apply, sub_zero, mul_comm]
  rw [Finset.sum_congr rfl hoff, Matrix.diagonal_apply_eq, laplacian, if_pos rfl,
    Finset.sum_neg_distrib, linkValue, ← sub_eq_add_neg, sub_sub,
    ← Finset.sum_union ?_, sub_eq_zero]
  · congr 1
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_compl]
    constructor
    · intro hj
      by_cases hjT : j ∈ T
      · exact Or.inl hjT
      · exact Or.inr ⟨hj, hjT⟩
    · rintro (hj | hj)
      · exact fun h => hk (h ▸ hj)
      · exact hj.1
  · exact Finset.disjoint_left.2 fun j hj hj' =>
      (Finset.mem_compl.1 (Finset.mem_of_mem_erase hj')) hj

/-- The determinant of the Laplacian in the variables of the square-zero ring. -/
def laplacianDet (e : Matrix ι ι ℤ) (u : ι → ℚ) : SquareZeroRing ι :=
  (1 - Matrix.diagonal squareZeroVar * (-laplacian e u).map (algebraMap ℚ _)).det

/-- The top coefficient after multiplication by the determinant of the Laplacian. -/
theorem topCoeff_laplacianDet_mul_prod_twisted (he : e.IsSymm) (T : Finset ι) :
    topCoeff ι (laplacianDet e u * ∏ j ∈ T, twisted e u squareZeroVar j) =
      if T = Finset.univ then 1 else 0 := by
  set L := fun k => linkValue e u k T
  set M := laplacian e u - Matrix.diagonal L with hM
  have hdet : (∏ k, (1 - algebraMap ℚ (SquareZeroRing ι) (L k) * squareZeroVar k)) *
      laplacianDet e u =
        (1 - Matrix.diagonal squareZeroVar * (-M).map (algebraMap ℚ _)).det := by
    rw [← Matrix.det_diagonal, laplacianDet, ← Matrix.det_mul]
    congr 1
    ext i j
    simp only [hM, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply,
      Matrix.neg_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      simp only [map_sub, map_neg]
      linear_combination (-algebraMap ℚ (SquareZeroRing ι) (L i) *
        algebraMap ℚ (SquareZeroRing ι) (laplacian e u i i)) * squareZeroVar_mul_self i
    · simp only [map_sub, map_neg, map_zero]
      linear_combination (-algebraMap ℚ (SquareZeroRing ι) (L i) *
        algebraMap ℚ (SquareZeroRing ι) (laplacian e u i j)) * squareZeroVar_mul_self i
  rw [prod_twisted u squareZeroVar_mul_self, mul_comm, mul_assoc, hdet, det_one_sub_mul_eq_sum,
    Finset.sum_congr rfl fun S _ => show
      ((-1) ^ S.card * ∏ i ∈ S, squareZeroVar i) *
          (((-M).map (algebraMap ℚ (SquareZeroRing ι))).submatrix
            (Subtype.val : S → ι) Subtype.val).det =
        (∏ i ∈ S, squareZeroVar i) *
          algebraMap ℚ _ ((M.submatrix (Subtype.val : S → ι) Subtype.val).det) by
      have h1 : ((-M).map (algebraMap ℚ (SquareZeroRing ι))).submatrix
          (Subtype.val : S → ι) Subtype.val =
            (algebraMap ℚ _).mapMatrix (-(M.submatrix (Subtype.val : S → ι) Subtype.val)) := by
        ext a b
        simp
      rw [h1, ← RingHom.map_det, Matrix.det_neg, Fintype.card_coe, map_mul, map_pow, map_neg,
        map_one, mul_mul_mul_comm, ← mul_pow]
      ring,
    topCoeff_prod_mul_sum]
  split_ifs with hT
  · subst hT
    have : IsEmpty ↥((Finset.univ : Finset ι)ᶜ) := ⟨fun x => by simpa using x.2⟩
    exact Matrix.det_isEmpty
  · exact det_laplacian_sub_linkValue u he hT

/-- A sum of products of the variables `φ` gives its value at the whole set. -/
theorem eq_topCoeff_of_sum_eq (he : e.IsSymm) {c : Finset ι → ℚ} {X : SquareZeroRing ι}
    (h : ∑ T, algebraMap ℚ _ (c T) * ∏ j ∈ T, twisted e u squareZeroVar j = X) :
    c Finset.univ = topCoeff ι (laplacianDet e u * X) := by
  rw [← h, Finset.mul_sum, map_sum]
  simp only [mul_left_comm (laplacianDet e u), topCoeff_algebraMap_mul,
    topCoeff_laplacianDet_mul_prod_twisted u he, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The component of degree `|ι|` at a point.** -/
theorem eval_qPoly_univ [Nonempty ι] (he : e.IsSymm) {E : Matrix ι ι ℚ}
    (hE : ∀ j k, j ≠ k → E j k = (e k j : ℚ)) (hEsymm : ∀ j k, E j k = E k j)
    {H : Matrix ι ι (SquareZeroRing ι)}
    (hH : ∀ a b, H a b = algebraMap ℚ _ (E a b) +
      ∑ m, algebraMap ℚ _ (E a m) * (algebraMap ℚ _ (u m) * squareZeroVar m) * H m b) :
    eval u (F.qPoly Finset.univ) = topCoeff ι (laplacianDet e u *
      ((∑ B : Finset ι, (∏ i ∈ B, squareZeroVar i) * algebraMap ℚ _ (if B.Nonempty then
          (-1) ^ (B.card - 1) * F.zeta B * ∏ i ∈ B, u i else 0)) +
        algebraMap ℚ _ (1 / 24) * ∑ i, squareZeroVar i *
          ∑ l, algebraMap ℚ _ (u l ^ 2) * squareZeroVar l * H l i ^ 3)) := by
  rw [← eq_topCoeff_of_sum_eq u he
    (F.sum_qValue_mul_prod_twisted u squareZeroVar_mul_self he hE hEsymm hH), qValue,
    if_pos Finset.univ_nonempty]

/-- The product of `v · u` and the lowest component at a point. -/
theorem eval_torresForm_univ (he : e.IsSymm) (v : ι → ℚ) :
    eval u (F.torresForm v Finset.univ) =
      topCoeff ι (laplacianDet e u * ∑ j, algebraMap ℚ _ (v j) * squareZeroVar j) := by
  rw [← eq_topCoeff_of_sum_eq u he
    (F.sum_torresValue_mul_prod_twisted u squareZeroVar_mul_self v), torresValue,
    Finset.piecewise_univ]

end PotentialFamily

end Lescop
