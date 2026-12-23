/-
The potential function of a link at the kernel vector of its linking matrix.
-/
import Canon.Lemmas.Lescop.BlowDown
import Canon.Lemmas.Lescop.FormulaInvariance
import Canon.Lemmas.Lescop.GammaExpansion
import Canon.Lemmas.Lescop.KernelRecursion

/-!
# The potential function at the kernel vector

Let a link with linking matrix `e` be bordered by a component with linking numbers `v` and framing
`a`, and let `α` solve `e α = -v`.  With `r = a + v · α` the matrix with the framing `a - r`
annihilates `u = (1, α)`.  At `u` the component of degree `|ι| + 1` of the potential function is
the surgery sum of the bordered matrix less `r` times that of `e`, up to a multiple of `det e`,
and the component of degree `|ι| - 1` is a multiple of `det e`.

Route: the inverted relations of Torres and `∑ l, u l * H a l = 0` for the solution `H` of
`H = E + E y H`, `E` the matrix that annihilates `u`.

## Main results

* `Lescop.PotentialFamily.eval_qPoly_consMatrix`
* `Lescop.PotentialFamily.eval_component_consMatrix`
* `Lescop.PotentialFamily.component_card_sub_one_eq_zero`
-/

noncomputable section

namespace Lescop

open MvPolynomial

/-! ### A symmetric matrix with a kernel vector -/

section Degenerate

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {E : Matrix κ κ ℚ} {u : κ → ℚ}
  {Y : κ → SquareZeroRing κ} {H : Matrix κ κ (SquareZeroRing κ)}

omit [Fintype κ] [DecidableEq κ] in
theorem mul_self_eq_zero_of_eq (hY : ∀ m, Y m = algebraMap ℚ _ (u m) * squareZeroVar m) (m : κ) : Y
    m * Y m = 0 := by
  rw [hY, mul_mul_mul_comm, squareZeroVar_mul_self, mul_zero]

/-- The solution annihilates a kernel vector. -/
theorem sum_resolvent_mul_eq_zero (hEu : ∀ i, ∑ j, E i j * u j = 0)
    (hY : ∀ m, Y m = algebraMap ℚ _ (u m) * squareZeroVar m)
    (hH : ∀ a b, H a b = algebraMap ℚ _ (E a b) + ∑ m, algebraMap ℚ _ (E a m) * Y m * H m b) (a :
        κ) :
    ∑ l, H a l * algebraMap ℚ _ (u l) = 0 := by
  set z := fun a => ∑ l, H a l * algebraMap ℚ _ (u l) with hz
  have h : ∀ a, z a = ∑ m, algebraMap ℚ _ (E a m) * (Y m * z m) := by
    intro a
    simp only [hz, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun l _ => by rw [hH a l, add_mul, Finset.sum_mul],
      Finset.sum_add_distrib, ← Finset.sum_congr rfl fun l _ => map_mul (algebraMap ℚ
          (SquareZeroRing κ)) (E a l) (u l),
      ← map_sum, hEu, map_zero, zero_add, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
  have hz0 := eq_zero_of_eq_mul_sum (d := fun m => Y m * z m) (mul_self_eq_zero_of_eq hY)
    (fun a m => algebraMap ℚ _ (E a m)) fun a => congrArg (Y a * ·) (h a)
  refine (h a).trans (Finset.sum_eq_zero fun m _ => ?_)
  rw [hz0, mul_zero]

/-- At one variable the top coefficient of a product with `det (1 - y E)` is that with the
diagonal entry of the solution. -/
theorem topCoeff_var_mul_det (hY : ∀ m, Y m = algebraMap ℚ _ (u m) * squareZeroVar m)
    (hH : ∀ a b, H a b = algebraMap ℚ _ (E a b) + ∑ m, algebraMap ℚ _ (E a m) * Y m * H m b) {i o :
        κ} (hio : i ≠ o) :
    topCoeff κ (squareZeroVar o * (Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _)))) =
        -(u i * topCoeff κ (squareZeroVar i * squareZeroVar o * ((Matrix.det (1 - Matrix.diagonal Y
        * E.map (algebraMap ℚ _))) * H i i))) := by
  have hy := mul_self_eq_zero_of_eq hY
  obtain ⟨hd, hdH, -⟩ :=
    det_and_resolvent_eq_map (killHom i) hy (killHom_algebraMap_mul_var hY i) E hH
  have hfix : killHom i (squareZeroVar o) = squareZeroVar o := by rw [killHom_var,
      Function.update_of_ne hio.symm]
  conv_lhs => rw [hd]
  rw [show squareZeroVar o * (killHom i (Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ
      _))) * (1 - killHom i (H i i) * Y i)) =
      killHom i (squareZeroVar o * (Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _)))) -
          algebraMap ℚ _ (u i) * (squareZeroVar i * squareZeroVar o * (killHom i (Matrix.det (1 -
          Matrix.diagonal Y * E.map (algebraMap ℚ _))) * killHom i (H i i))) by
    rw [map_mul, hfix, hY]; ring, map_sub, topCoeff_killHom, zero_sub, topCoeff_algebraMap_mul,
    ← hdH i]

theorem topCoeff_var_var_mul_det_mul_sum (hEu : ∀ i, ∑ j, E i j * u j = 0)
    (hY : ∀ m, Y m = algebraMap ℚ _ (u m) * squareZeroVar m)
    (hH : ∀ a b, H a b = algebraMap ℚ _ (E a b) + ∑ m, algebraMap ℚ _ (E a m) * Y m * H m b) {i o :
        κ} (hio : i ≠ o)
    (a : κ) :
    u i * topCoeff κ (squareZeroVar i * squareZeroVar o * ((Matrix.det (1 - Matrix.diagonal Y *
        E.map (algebraMap ℚ _))) * H a i)) + u o * topCoeff κ (squareZeroVar i * squareZeroVar o *
        ((Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _))) * H a o)) =
      0 := by
  have h := congrArg (fun x => topCoeff κ (squareZeroVar i * squareZeroVar o * (Matrix.det (1 -
      Matrix.diagonal Y * E.map (algebraMap ℚ _))) * x))
    (sum_resolvent_mul_eq_zero hEu hY hH a)
  simp only [Finset.mul_sum, map_sum, mul_zero, map_zero] at h
  have hterm : ∀ l, topCoeff κ (squareZeroVar i * squareZeroVar o * (Matrix.det (1 -
      Matrix.diagonal Y * E.map (algebraMap ℚ _))) * (H a l * algebraMap ℚ _ (u l))) =
      u l * topCoeff κ (squareZeroVar i * squareZeroVar o * ((Matrix.det (1 - Matrix.diagonal Y *
          E.map (algebraMap ℚ _))) * H a l)) := fun l => by
    rw [← topCoeff_algebraMap_mul]; ring_nf
  rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_eq_add i o hio (fun l _ hl => by
    rw [topCoeff_mul_det_mul_resolvent E hY hH (by
      simp [killHom_var, hl.1.symm, hl.2.symm]) a, mul_zero]) (by simp) (by simp)] at h
  exact h

/-- With `u o = 1` the top coefficient of `det (1 - y E)` times a variable is `u` times that of
the variable `o`. -/
theorem topCoeff_det_mul_var (hEu : ∀ i, ∑ j, E i j * u j = 0) (hE : ∀ i j, E i j = E j i)
    (hY : ∀ m, Y m = algebraMap ℚ _ (u m) * squareZeroVar m)
    (hH : ∀ a b, H a b = algebraMap ℚ _ (E a b) + ∑ m, algebraMap ℚ _ (E a m) * Y m * H m b) {o :
        κ} (hu : u o = 1)
    (i : κ) : topCoeff κ ((Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _))) *
        squareZeroVar i) = u i * topCoeff κ ((Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap
        ℚ _))) * squareZeroVar o) := by
  rcases eq_or_ne i o with rfl | hio
  · rw [hu, one_mul]
  have hsymm : H o i = H i o := resolvent_symm_map (mul_self_eq_zero_of_eq hY) hE hH o i
  have h1 := topCoeff_var_var_mul_det_mul_sum hEu hY hH hio i
  have h2 := topCoeff_var_var_mul_det_mul_sum hEu hY hH hio o
  have h3 := topCoeff_var_mul_det hY hH hio
  have h4 := topCoeff_var_mul_det hY hH hio.symm
  rw [hsymm] at h2
  rw [mul_comm (squareZeroVar o) (squareZeroVar i)] at h4
  rw [hu, one_mul] at h1 h2 h4
  rw [mul_comm (Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _))), mul_comm (Matrix.det
      (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _))), h3, h4]
  linear_combination (-1) * h2 + u i * h1

/-- The diagonal entry at `o`, times the variable and the determinant, has top coefficient zero. -/
theorem topCoeff_det_mul_var_mul_diag (hEu : ∀ i, ∑ j, E i j * u j = 0)
    (hY : ∀ m, Y m = algebraMap ℚ _ (u m) * squareZeroVar m)
    (hH : ∀ a b, H a b = algebraMap ℚ _ (E a b) + ∑ m, algebraMap ℚ _ (E a m) * Y m * H m b) {o :
        κ} (hu : u o = 1) :
    topCoeff κ ((Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _))) * (squareZeroVar o *
        H o o)) = 0 := by
  have h := congrArg (fun x => topCoeff κ (squareZeroVar o * (Matrix.det (1 - Matrix.diagonal Y *
      E.map (algebraMap ℚ _))) * x))
    (sum_resolvent_mul_eq_zero hEu hY hH o)
  simp only [Finset.mul_sum, map_sum, mul_zero, map_zero] at h
  have hterm : ∀ l, topCoeff κ (squareZeroVar o * (Matrix.det (1 - Matrix.diagonal Y * E.map
      (algebraMap ℚ _))) * (H o l * algebraMap ℚ _ (u l))) =
      u l * topCoeff κ (squareZeroVar o * ((Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ
          _))) * H o l)) := fun l => by
    rw [← topCoeff_algebraMap_mul]; ring_nf
  rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_eq_single o (fun l _ hl => by
    rw [topCoeff_mul_det_mul_resolvent E hY hH (by simp [killHom_var, hl.symm]) o, mul_zero])
      (by simp), hu, one_mul] at h
  rwa [← mul_left_comm]

/-- The cubic sum reduces to the squares of the diagonal. -/
theorem topCoeff_det_mul_cubic (hEu : ∀ i, ∑ j, E i j * u j = 0) (hE : ∀ i j, E i j = E j i)
    (hY : ∀ m, Y m = algebraMap ℚ _ (u m) * squareZeroVar m)
    (hH : ∀ a b, H a b = algebraMap ℚ _ (E a b) + ∑ m, algebraMap ℚ _ (E a m) * Y m * H m b) :
    topCoeff κ ((Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _))) * ∑ i, squareZeroVar
        i * ∑ l, algebraMap ℚ _ (u l ^ 2) * squareZeroVar l * H l i ^ 3) =
      -topCoeff κ ((Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _))) * ∑ i, Y i * H i i
          ^ 2) := by
  have hy := mul_self_eq_zero_of_eq hY
  have hs := resolvent_symm_map hy hE hH
  simp only [Finset.mul_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ∀ l ≠ i, topCoeff κ ((Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _))) *
      (squareZeroVar i * (algebraMap ℚ _ (u l ^ 2) * squareZeroVar l * H l i ^ 3))) =
      topCoeff κ ((Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _))) * squareZeroVar i *
          H i i * (H i l * algebraMap ℚ _ (u l))) := by
    intro l hl
    obtain ⟨-, -, hsplit⟩ :=
      det_and_resolvent_eq_map (killHom l) hy (killHom_algebraMap_mul_var hY l) E hH
    have h1 := hsplit i i
    have h2 := hsplit l i
    have hzero := topCoeff_mul_det_mul_resolvent E hY hH (j := l)
      (x := squareZeroVar i * killHom l (H i i))
      (by rw [map_mul, killHom_var, Function.update_of_ne hl.symm, killHom_killHom]) i
    have hcube : squareZeroVar i * (algebraMap ℚ _ (u l ^ 2) * squareZeroVar l * H l i ^ 3) =
        squareZeroVar i * algebraMap ℚ _ (u l) * H i l * (H i i - killHom l (H i i)) := by
      rw [show killHom l (H i l) = killHom l (H l i) by rw [hs i l]] at h1
      rw [hs i l, map_pow]
      linear_combination (-(squareZeroVar i * algebraMap ℚ _ (u l) * H l i)) * h1 +
        (-(squareZeroVar i * algebraMap ℚ _ (u l) * H l i ^ 3)) * hY l +
        (squareZeroVar i * algebraMap ℚ _ (u l) * Y l * H l i * (H l i + killHom l (H l i))) * h2 +
        (squareZeroVar i * algebraMap ℚ _ (u l) * H l i * (H l i + killHom l (H l i)) * killHom l
            (H l l) *
          killHom l (H l i)) * hy l
    rw [hcube, show (Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _))) * (squareZeroVar
        i * algebraMap ℚ _ (u l) * H i l * (H i i - killHom l (H i i))) =
        (Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _))) * squareZeroVar i * H i i *
            (H i l * algebraMap ℚ _ (u l)) -
          algebraMap ℚ _ (u l) * (squareZeroVar i * killHom l (H i i) * ((Matrix.det (1 -
              Matrix.diagonal Y * E.map (algebraMap ℚ _))) * H i l)) by ring,
      map_sub, topCoeff_algebraMap_mul, hzero, mul_zero, sub_zero]
  have hzero := congrArg (fun x => topCoeff κ ((Matrix.det (1 - Matrix.diagonal Y * E.map
      (algebraMap ℚ _))) * squareZeroVar i * H i i * x))
    (sum_resolvent_mul_eq_zero hEu hY hH i)
  simp only [Finset.mul_sum, map_sum, mul_zero, map_zero] at hzero
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hzero ⊢
  rw [Finset.sum_congr rfl fun l hl => hterm l (Finset.ne_of_mem_erase hl),
    show squareZeroVar i * (algebraMap ℚ _ (u i ^ 2) * squareZeroVar i * H i i ^ 3) = 0 by
      linear_combination (algebraMap ℚ _ (u i ^ 2) * H i i ^ 3) * squareZeroVar_mul_self i,
    mul_zero, map_zero, zero_add, hY,
    show (Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _))) * (algebraMap ℚ _ (u i) *
        squareZeroVar i * H i i ^ 2) = (Matrix.det (1 - Matrix.diagonal Y * E.map (algebraMap ℚ
        _))) * squareZeroVar i * H i i * (H i i * algebraMap ℚ _ (u i)) by ring]
  linear_combination hzero

theorem squareZeroVar_mul_sum (o : κ) (g : Finset κ → ℚ) :
    squareZeroVar o * ∑ J, (∏ i ∈ J, squareZeroVar i) * algebraMap ℚ _ (g J) =
      ∑ J, (∏ i ∈ J, squareZeroVar i) * algebraMap ℚ _ (if o ∈ J then g (J.erase o) else 0) := by
  have h := PotentialFamily.sum_mul_sum_prod (y := squareZeroVar (ι := κ)) squareZeroVar_mul_self
    fun i B => if i = o then algebraMap ℚ _ (g B) else 0
  rw [Finset.sum_eq_single o (fun i _ hi => by simp [hi]) (by simp)] at h
  simp only [if_true, Finset.sum_ite_eq'] at h
  simp only [apply_ite (algebraMap ℚ (SquareZeroRing κ)), map_zero]
  exact h

end Degenerate

theorem figureEightOn_submatrix {ι κ : Type*} (E : Matrix ι ι ℤ) (f : κ ↪ ι) (J : Finset κ) :
    figureEightOn (E.submatrix f f) J = figureEightOn E (J.map f) := by
  let g : J ≃ (J.map f : Finset ι) :=
    Equiv.ofBijective (fun j => ⟨f j, Finset.mem_map_of_mem f j.2⟩)
      ⟨fun a b h => Subtype.ext (f.injective (congrArg Subtype.val h)), fun b => by
        obtain ⟨j, hj, hjb⟩ := Finset.mem_map.1 b.2
        exact ⟨⟨j, hj⟩, Subtype.ext hjb⟩⟩
  rw [figureEightOn_eq_figureEightLinking E (J.map f) (J.equivFin.symm.trans g)]
  rfl

namespace PotentialFamily

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The component of degree `|J| - 1` vanishes. -/
theorem component_card_sub_one_eq_zero {e : Matrix ι ι ℤ} (F : PotentialFamily e) {J : Finset ι}
    (hJ : 2 ≤ J.card) : component (J.card - 1) (F.poly J) = 0 := by
  induction hn : J.card using Nat.strong_induction_on generalizing J with
  | _ n ih =>
    subst hn
    refine eq_zero_of_killVar (isHomogeneous_component _ _) (J := J) (by omega) fun i hi => ?_
    have hc : (J.erase i).card = J.card - 1 := Finset.card_erase_of_mem hi
    have ht := F.torres (J.erase i) i (Finset.notMem_erase i J)
      (Finset.card_pos.mp (by omega))
    rw [Finset.insert_erase hi] at ht
    rw [← component_setZero]
    by_cases h1 : (J.erase i).card = 1
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h1
      have hodd : component 1 (F.poly {j}) = 0 := by
        have hneg : ∀ p : AddMonoidAlgebra ℤ (ι → ℚ),
            component 1 (AddMonoidAlgebra.mapDomain (fun v => -v) p) = -component 1 p := by
          intro p
          induction p using AddMonoidAlgebra.induction_linear with
          | zero => simp [component_zero_right, AddMonoidAlgebra.mapDomain_zero]
          | add p q hp hq =>
            rw [AddMonoidAlgebra.mapDomain_add, component_add, component_add, hp, hq, neg_add]
          | single v c => simp [component_single, linForm_neg]
        have h := hneg (F.poly {j})
        rw [F.symmetric, eq_neg_iff_add_eq_zero, ← two_mul] at h
        exact (mul_eq_zero.1 h).resolve_left two_ne_zero
      have hlow : ∀ q : AddMonoidAlgebra ℤ (ι → ℚ), ∀ k < 0, component k q = 0 := by simp
      have h := congrArg (component (0 + 2)) ht
      rw [denominator, if_pos h1, mul_comm, component_add_two_bracket_mul _ _ (hlow _),
        component_add_two_bracket_mul _ _ (hlow _), hj, zero_add, hodd, mul_zero] at h
      rw [show J.card - 1 = 1 by omega]
      exact (mul_eq_zero.1 h).resolve_left (linForm_ne_zero (i := j) (by simp [indicatorVector]))
    · rw [denominator, if_neg h1, mul_one] at ht
      rw [ht, show J.card - 1 = (J.erase i).card - 2 + 2 by omega,
        component_add_two_bracket_mul _ _ (fun k hk => F.component_poly_eq_zero hk),
        show (J.erase i).card - 2 + 1 = (J.erase i).card - 1 by omega,
        ih _ (by omega) (by omega) rfl, mul_zero]

section Bordered

variable {e : Matrix ι ι ℤ} {v : ι → ℤ} {a : ℤ}

theorem laplacianDet_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {e : Matrix κ κ ℤ}
    {E : Matrix κ κ ℚ} {u : κ → ℚ} (hE : ∀ j k, j ≠ k → E j k = (e k j : ℚ)) (he : e.IsSymm)
    (hEu : ∀ i, ∑ j, E i j * u j = 0) {Y : κ → SquareZeroRing κ}
    (hY : ∀ m, Y m = algebraMap ℚ _ (u m) * squareZeroVar m) :
    laplacianDet e u = (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _)).det := by
  rw [laplacianDet]
  congr 2
  ext j k
  simp only [Matrix.diagonal_mul, Matrix.map_apply, Matrix.neg_apply, laplacian, hY]
  rcases eq_or_ne j k with rfl | hjk
  · have h := hEu j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_zero_iff_eq_neg] at h
    rw [if_pos rfl, ← Finset.sum_congr rfl fun m hm => show E j m * u m = (e j m : ℚ) * u m by
      rw [hE j m (Finset.ne_of_mem_erase hm).symm, he.apply], ← h, map_mul]
    ring
  · rw [if_neg hjk, neg_neg, hE j k hjk, he.apply, map_mul]
    ring

omit [Fintype ι] [DecidableEq ι] in
theorem isSymm_consMatrix (he : e.IsSymm) (v : ι → ℤ) (a : ℤ) : (consMatrix e v a).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    rcases i with _ | i <;> rcases j with _ | j <;> simp [consMatrix, he.apply]

omit [DecidableEq ι] in
/-- The matrix that annihilates `(1, α)`. -/
theorem exists_degenerate_consMatrix (he : e.IsSymm) (v : ι → ℤ) (a : ℤ) (α : ι → ℚ)
    (hα : ∀ i, ∑ j, (e i j : ℚ) * α j = -(v i : ℚ)) :
    ∃ E : Matrix (Option ι) (Option ι) ℚ,
      (∀ j k, j ≠ k → E j k = (consMatrix e v a k j : ℚ)) ∧ (∀ j k, E j k = E k j) ∧
      (∀ i, ∑ j, E i j * j.elim 1 α = 0) ∧
      ∀ j k, (consMatrix e v a j k : ℚ) =
        E j k + if j = none ∧ k = none then (a : ℚ) + ∑ i, (v i : ℚ) * α i else 0 := by
  refine ⟨fun j k => (consMatrix e v a j k : ℚ) -
    if j = none ∧ k = none then (a : ℚ) + ∑ i, (v i : ℚ) * α i else 0, ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    simp only [if_neg fun h : j = none ∧ k = none => hjk (h.1.trans h.2.symm), sub_zero,
      (isSymm_consMatrix he v a).apply]
  · intro j k
    simp only [(isSymm_consMatrix he v a).apply j k, and_comm]
  · rintro (_ | i)
    · simp [Fintype.sum_option, consMatrix]
    · simp [Fintype.sum_option, consMatrix, hα i]
  · intro j k
    ring

/-- The lowest component of the bordered link, times the first variable. -/
theorem topCoeff_laplacianDet_mul_none (he : e.IsSymm) (α : ι → ℚ)
    (hα : ∀ i, ∑ j, (e i j : ℚ) * α j = -(v i : ℚ)) :
    topCoeff (Option ι) (laplacianDet (consMatrix e v a) (fun o => o.elim 1 α) *
        squareZeroVar none) =
      (-1) ^ Fintype.card ι * (∏ i, α i) * (e.det : ℚ) := by
  obtain ⟨E, hoff, hsymm, hEu, hsplit⟩ := exists_degenerate_consMatrix he v a α hα
  set u : Option ι → ℚ := fun o => o.elim 1 α with hu
  set Y := fun m => algebraMap ℚ (SquareZeroRing (Option ι)) (u m) * squareZeroVar m with hY
  have hy := mul_self_eq_zero_of_eq (Y := Y) fun _ => rfl
  rw [laplacianDet_eq hoff (isSymm_consMatrix he v a) hEu (Y := Y) fun _ => rfl]
  obtain ⟨H, hH⟩ := exists_resolvent hy (E.map (algebraMap ℚ _))
  obtain ⟨H₁, hH₁⟩ := exists_resolvent hy ((consMatrix e v a).map (Int.cast : ℤ → _))
  have hd := (det_and_diag_resolvent_add hy hH (o := none)
    (r := algebraMap ℚ _ ((a : ℚ) + ∑ i, (v i : ℚ) * α i)) (fun j k => by
      rw [Matrix.map_apply, Matrix.map_apply,
        ← map_intCast (algebraMap ℚ (SquareZeroRing (Option ι))), hsplit j k,
        map_add, apply_ite (algebraMap ℚ _), map_zero]) hH₁).1
  rw [← sum_prod_mul_principalMinor] at hd
  have hmul : squareZeroVar none * (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _)).det =
      squareZeroVar none * ∑ S : Finset (Option ι), (∏ o ∈ S, squareZeroVar o) *
        algebraMap ℚ _ ((∏ o ∈ S, u o) *
          ((-1) ^ S.card * (principalMinor (consMatrix e v a) S : ℚ))) := by
    have hS : ∀ S : Finset (Option ι), (∏ o ∈ S, squareZeroVar o) * algebraMap ℚ _
        ((∏ o ∈ S, u o) * ((-1) ^ S.card * (principalMinor (consMatrix e v a) S : ℚ))) =
          (∏ o ∈ S, Y o) * algebraMap ℚ _
            ((-1) ^ S.card * (principalMinor (consMatrix e v a) S : ℚ)) := fun S => by
      simp only [hY, Finset.prod_mul_distrib, map_mul, map_prod]
      ring
    simp only [hS, hd]
    linear_combination ((1 - Matrix.diagonal Y * E.map (algebraMap ℚ _)).det *
      algebraMap ℚ _ ((a : ℚ) + ∑ i, (v i : ℚ) * α i) * algebraMap ℚ _ (u none)) *
        squareZeroVar_mul_self (ι := Option ι) none
  rw [mul_comm, hmul, ← Finset.prod_singleton squareZeroVar none, topCoeff_prod_mul_sum,
    show ({none} : Finset (Option ι))ᶜ = Finset.univ.map Function.Embedding.some by
      ext (_ | i) <;> simp,
    Finset.prod_map, Finset.card_map, Finset.card_univ,
    show (Finset.univ.map Function.Embedding.some : Finset (Option ι)) =
      (∅ : Finset ι).insertNoneᶜ by ext (_ | i) <;> simp,
    ← det_compl, det_compl_insertNone, Finset.compl_empty, principalMinor_univ]
  simp [hu]
  ring

/-- **The lowest component at the kernel vector.** -/
theorem eval_component_consMatrix [Nonempty ι] (he : e.IsSymm)
    (F : PotentialFamily (consMatrix e v a)) (α : ι → ℚ)
    (hα : ∀ i, ∑ j, (e i j : ℚ) * α j = -(v i : ℚ)) :
    eval (fun o => o.elim 1 α) (component (Fintype.card ι - 1) (F.poly Finset.univ)) =
      (-1) ^ Fintype.card ι * (∏ i, α i) * (e.det : ℚ) := by
  have h := F.eval_torresForm_univ (fun o => o.elim 1 α) (isSymm_consMatrix he v a)
    (Pi.single none 1)
  rw [torresForm, Finset.card_univ, Fintype.card_option,
    if_neg (by have := Fintype.card_pos (α := ι); omega),
    show Fintype.card ι + 1 - 2 = Fintype.card ι - 1 by omega, map_mul, eval_linForm,
    Finset.sum_eq_single none (fun o _ ho => by simp [ho]) (by simp),
    Finset.sum_eq_single (M := SquareZeroRing (Option ι)) none (fun o _ ho => by simp [ho])
      (by simp)] at h
  simp only [Pi.single_eq_same, Option.elim_none, mul_one, one_mul, map_one] at h
  rw [h, topCoeff_laplacianDet_mul_none he α hα]

/-- **The component of degree `|ι| + 1` at the kernel vector.** -/
theorem eval_qPoly_consMatrix (he : e.IsSymm) (F : PotentialFamily (consMatrix e v a))
    (α : ι → ℚ) (hα : ∀ i, ∑ j, (e i j : ℚ) * α j = -(v i : ℚ)) {r : ℚ}
    (hr : r = a + ∑ i, (v i : ℚ) * α i) :
    eval (fun o => o.elim 1 α) (F.qPoly Finset.univ) =
      (-1) ^ Fintype.card ι * (∏ i, α i) *
        (formulaSum (consMatrix e v a) F.zeta -
          r * formulaSum e (fun J => F.zeta (J.map Function.Embedding.some)) +
          (e.det : ℚ) * (r ^ 2 + 1 + ∑ i, α i ^ 2) / 24) := by
  subst hr
  obtain ⟨E, hoff, hsymm, hEu, hsplit⟩ := exists_degenerate_consMatrix he v a α hα
  set r := (a : ℚ) + ∑ i, (v i : ℚ) * α i
  set u : Option ι → ℚ := fun o => o.elim 1 α with hu
  set Y := fun m => algebraMap ℚ (SquareZeroRing (Option ι)) (u m) * squareZeroVar m with hY
  have hy := mul_self_eq_zero_of_eq (Y := Y) fun _ => rfl
  set Dn := (1 - Matrix.diagonal Y * E.map (algebraMap ℚ _)).det with hDn
  obtain ⟨H, hH⟩ := exists_resolvent hy (E.map (algebraMap ℚ _))
  obtain ⟨H₁, hH₁⟩ := exists_resolvent hy ((consMatrix e v a).map (Int.cast : ℤ → _))
  obtain ⟨hd, hdiag, hnone⟩ := det_and_diag_resolvent_add hy hH (o := none)
    (r := algebraMap ℚ _ r) (fun j k => by
      rw [Matrix.map_apply, Matrix.map_apply,
        ← map_intCast (algebraMap ℚ (SquareZeroRing (Option ι))), hsplit j k,
        map_add, apply_ite (algebraMap ℚ _), map_zero]) hH₁
  set P : Finset (Option ι) → ℚ := fun S =>
    (∏ o ∈ S, u o) * ((-1) ^ S.card * (principalMinor (consMatrix e v a) S : ℚ)) with hP
  set c : Finset (Option ι) → ℚ := fun B => if B.Nonempty then
    (-1) ^ (B.card - 1) * F.zeta B * ∏ o ∈ B, u o else 0 with hc
  set g : Finset (Option ι) → ℚ := fun B =>
    (∏ o ∈ B, u o) * (figureEightOn (consMatrix e v a) B : ℚ) with hg
  have hD₁ : (1 - Matrix.diagonal Y * (consMatrix e v a).map (Int.cast : ℤ → _)).det =
      ∑ S : Finset (Option ι), (∏ o ∈ S, squareZeroVar o) * algebraMap ℚ _ (P S) := by
    rw [← sum_prod_mul_principalMinor]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [hP, hY, Finset.prod_mul_distrib, map_mul, map_prod]
    ring
  have hG : ∑ o, Y o * H o o ^ 2 + 2 * algebraMap ℚ _ r * (squareZeroVar none * H none none) +
      algebraMap ℚ _ (r ^ 2) * squareZeroVar none + ∑ o, Y o =
      ∑ B : Finset (Option ι), (∏ o ∈ B, squareZeroVar o) * algebraMap ℚ _ (g B) := by
    have h := sum_prod_mul_figureEightOn (consMatrix e v a) Y hy H₁ hH₁
    rw [Fintype.sum_option (f := fun o => Y o * H₁ o o ^ 2)] at h
    simp only [hdiag (some _) (Option.some_ne_none _)] at h
    rw [Fintype.sum_option (f := fun o => Y o * H o o ^ 2)]
    refine Eq.trans ?_ (h.symm.trans (Finset.sum_congr rfl fun B _ => ?_))
    · have hnone' : Y none * H₁ none none ^ 2 =
          Y none * (H none none + algebraMap ℚ _ r) ^ 2 := by
        linear_combination (H₁ none none + (H none none + algebraMap ℚ _ r)) * hnone
      rw [hnone', show Y none = squareZeroVar none by simp [hY, hu], map_pow]
      ring
    · simp only [hg, hY, Finset.prod_mul_distrib, map_mul, map_prod, map_intCast]
      ring
  have hone : topCoeff (Option ι) (Dn * squareZeroVar none) =
      (-1) ^ Fintype.card ι * (∏ i, α i) * (e.det : ℚ) := by
    rw [← topCoeff_laplacianDet_mul_none he α hα,
      laplacianDet_eq hoff (isSymm_consMatrix he v a) hEu (Y := Y) fun _ => rfl]
  have hsq : topCoeff (Option ι) (Dn * ∑ o, Y o) =
      (1 + ∑ i, α i ^ 2) * ((-1) ^ Fintype.card ι * (∏ i, α i) * (e.det : ℚ)) := by
    rw [Finset.mul_sum, map_sum, ← hone,
      show (1 + ∑ i, α i ^ 2 : ℚ) = ∑ o, u o ^ 2 by simp [hu, Fintype.sum_option],
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [show Dn * Y o = algebraMap ℚ _ (u o) * (Dn * squareZeroVar o) by simp only [hY]; ring,
      topCoeff_algebraMap_mul,
      topCoeff_det_mul_var hEu hsymm (fun _ => rfl) hH (o := none) (by simp) o]
    ring
  have hvalue : eval u (F.qPoly Finset.univ) =
      topCoeff (Option ι) (Dn * ∑ B, (∏ o ∈ B, squareZeroVar o) * algebraMap ℚ _ (c B)) -
        1 / 24 * topCoeff (Option ι) (Dn * ∑ o, Y o * H o o ^ 2) := by
    rw [F.eval_qPoly_univ u (isSymm_consMatrix he v a) hoff hsymm (H := H) hH,
      laplacianDet_eq hoff (isSymm_consMatrix he v a) hEu (Y := Y) fun _ => rfl, mul_add,
      map_add, mul_left_comm, topCoeff_algebraMap_mul,
      topCoeff_det_mul_cubic hEu hsymm (fun _ => rfl) hH, mul_neg, ← sub_eq_add_neg]
  have hsplitD : ∀ f : Finset (Option ι) → ℚ,
      topCoeff (Option ι) (Dn * ∑ B, (∏ o ∈ B, squareZeroVar o) * algebraMap ℚ _ (f B)) =
        ∑ B, P Bᶜ * f B +
          r * ∑ K : Finset ι, P K.insertNoneᶜ * f (K.map Function.Embedding.some) := by
    intro f
    have hDn' : Dn = (∑ S : Finset (Option ι), (∏ o ∈ S, squareZeroVar o) *
        algebraMap ℚ _ (P S)) * (1 + algebraMap ℚ _ r * squareZeroVar none) := by
      rw [← hD₁, hd, show Y none = squareZeroVar none by simp [hY, hu]]
      linear_combination (Dn * (algebraMap ℚ _ r) ^ 2) *
        squareZeroVar_mul_self (ι := Option ι) none
    rw [hDn', mul_assoc, add_mul, one_mul, mul_assoc, squareZeroVar_mul_sum, mul_add,
      mul_left_comm, map_add, topCoeff_algebraMap_mul, topCoeff_mul_sum, topCoeff_mul_sum]
    congr 2
    rw [sum_finset_option, Finset.sum_eq_zero fun K _ => by simp, zero_add]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [if_pos (by simp), show K.insertNone.erase none = K.map Function.Embedding.some by
      ext (_ | i) <;> simp]
  have hQ := hsplitD g
  rw [← hG, mul_add, mul_add, mul_add, map_add, map_add, map_add, hsq,
    show Dn * (2 * algebraMap ℚ _ r * (squareZeroVar none * H none none)) =
      algebraMap ℚ _ (2 * r) * (Dn * (squareZeroVar none * H none none)) by
      rw [map_mul, map_ofNat]; ring,
    topCoeff_algebraMap_mul,
    topCoeff_det_mul_var_mul_diag hEu (fun _ => rfl) hH (o := none) (by simp),
    mul_left_comm, topCoeff_algebraMap_mul, hone] at hQ
  have hprod : ∀ B : Finset (Option ι),
      (∏ o ∈ Bᶜ, u o) * ∏ o ∈ B, u o = ∏ i, α i := fun B => by
    rw [Finset.prod_compl_mul_prod, Fintype.prod_option]
    simp [hu]
  have hfull : ∑ B, P Bᶜ * c B - 1 / 24 * ∑ B, P Bᶜ * g B =
      (-1) ^ Fintype.card ι * (∏ i, α i) * formulaSum (consMatrix e v a) F.zeta := by
    rw [formulaSum_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp [hc, hg, figureEightOn_empty]
    obtain ⟨k, hk⟩ : ∃ k, B.card = k + 1 := ⟨B.card - 1, by have := hB.card_pos; omega⟩
    have hcard : Bᶜ.card + k = Fintype.card ι := by
      rw [Finset.card_compl, Fintype.card_option]
      have := B.card_le_univ
      rw [Fintype.card_option] at this
      omega
    simp only [hP, hc, hg, if_pos hB, hk, Nat.add_sub_cancel]
    have hsign : (-1 : ℚ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    rw [← hcard, ← hprod B, pow_add, pow_succ]
    linear_combination ((1 : ℚ) / 24 * (-1) ^ Bᶜ.card * (∏ o ∈ Bᶜ, u o) * (∏ o ∈ B, u o) *
      (principalMinor (consMatrix e v a) Bᶜ : ℚ) *
        (figureEightOn (consMatrix e v a) B : ℚ)) * hsign
  have hsub : ∑ K : Finset ι, P K.insertNoneᶜ * c (K.map Function.Embedding.some) -
      1 / 24 * ∑ K : Finset ι, P K.insertNoneᶜ * g (K.map Function.Embedding.some) =
      -((-1) ^ Fintype.card ι * (∏ i, α i) *
        formulaSum e fun J => F.zeta (J.map Function.Embedding.some)) := by
    rw [formulaSum_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hminor : principalMinor (consMatrix e v a) K.insertNoneᶜ = principalMinor e Kᶜ := by
      rw [← det_compl, det_compl_insertNone]
    have hcompl : K.insertNoneᶜ = Kᶜ.map Function.Embedding.some := by
      ext (_ | i) <;> simp
    have hL : figureEightOn (consMatrix e v a) (K.map Function.Embedding.some) =
        figureEightOn e K := (figureEightOn_submatrix _ Function.Embedding.some K).symm
    rcases K.eq_empty_or_nonempty with rfl | hK
    · simp [hc, hg, figureEightOn_empty]
    obtain ⟨k, hk⟩ : ∃ k, K.card = k + 1 := ⟨K.card - 1, by have := hK.card_pos; omega⟩
    have hcard : Kᶜ.card + (k + 1) = Fintype.card ι := by
      rw [← hk, Finset.card_compl_add_card]
    simp only [hP, hc, hg, hminor, hL, Finset.map_nonempty, if_pos hK, Finset.card_map, hk,
      Nat.add_sub_cancel]
    rw [hcompl, Finset.prod_map, Finset.prod_map, Finset.card_map, ← hcard,
      ← Finset.prod_compl_mul_prod K α, pow_add, pow_succ]
    simp only [hu, Function.Embedding.some_apply, Option.elim_some]
    have hsign : (-1 : ℚ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination ((1 : ℚ) / 24 * (-1) ^ Kᶜ.card * (∏ i ∈ Kᶜ, α i) * (∏ i ∈ K, α i) *
      (principalMinor e Kᶜ : ℚ) * (figureEightOn e K : ℚ)) *
        hsign
  rw [hvalue, hsplitD c]
  linear_combination (-(1 : ℚ) / 24) * hQ + hfull + r * hsub

end Bordered

end PotentialFamily

end Lescop
