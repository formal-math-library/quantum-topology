/-
The base of the root datum of D(2, 1; α).
-/
import Canon.Lemmas.LieSuper.Kac.ExceptionalBase

/-!
# The base of the root datum of `D(2, 1; α)`

A root datum whose roots are those of `D(2, 1; α)`, the even roots `±2 x`, `±2 y`, `±2 z` and the
odd roots `±x ± y ± z` for orthogonal vectors `x`, `y`, `z` of which the lengths add up to zero, has
the simple roots `x - y - z`, `2 y`, `2 z`.

## Main definitions and results

* `LieSuperalgebraB.gramDTwoOne`: half the Gram matrix of these simple roots, in terms of the
  lengths of `y` and `z`; `LieSuperalgebraB.det_gramDTwoOne`: its determinant.
* `LieSuperalgebraB.SuperRootDatum.IsTypeDTwoOne.exists_isBase`: the base.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Half the Gram matrix of the simple roots `x - y - z`, `2 y`, `2 z` of `D(2, 1; α)`, for
orthogonal vectors `x`, `y`, `z` with `(y, y) = b`, `(z, z) = c` and `(x, x) = -(b + c)`; the node
`0` is odd. -/
def gramDTwoOne (b c : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, -b, -c; -b, 2 * b, 0; -c, 0, 2 * c]

/-- The determinant of the Gram matrix `gramDTwoOne`. -/
theorem det_gramDTwoOne (b c : K) : (gramDTwoOne b c).det = -2 * b * c * (b + c) := by
  rw [gramDTwoOne, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

namespace SuperRootDatum

namespace IsTypeDTwoOne

variable {D : SuperRootDatum K V} {x y z : V}

/-- The length of a vector is not zero if its double is an even root. -/
private theorem form_self_ne_zero_of_two_mem {w : V} (hw : (2 * 1 : K) • w ∈ D.even) :
    D.form w w ≠ 0 := fun h0 => D.form_self_ne_zero _ hw (by
  rw [map_smul, map_smul, LinearMap.smul_apply, h0, smul_zero, smul_zero])

/-- The vector `x` of the roots of `D(2, 1; α)` has non-zero length. -/
theorem form_x_x_ne_zero (h : D.IsTypeDTwoOne x y z) : D.form x x ≠ 0 :=
  form_self_ne_zero_of_two_mem ((h.mem_even_iff _).mpr ⟨1, Or.inl rfl, Or.inl rfl⟩)

/-- The vector `y` of the roots of `D(2, 1; α)` has non-zero length. -/
theorem form_y_y_ne_zero (h : D.IsTypeDTwoOne x y z) : D.form y y ≠ 0 :=
  form_self_ne_zero_of_two_mem ((h.mem_even_iff _).mpr ⟨1, Or.inl rfl, Or.inr (Or.inl rfl)⟩)

/-- The vector `z` of the roots of `D(2, 1; α)` has non-zero length. -/
theorem form_z_z_ne_zero (h : D.IsTypeDTwoOne x y z) : D.form z z ≠ 0 :=
  form_self_ne_zero_of_two_mem ((h.mem_even_iff _).mpr ⟨1, Or.inl rfl, Or.inr (Or.inr rfl)⟩)

/-- The lengths of `y` and `z` do not add up to zero. -/
theorem form_add_form_ne_zero (h : D.IsTypeDTwoOne x y z) : D.form y y + D.form z z ≠ 0 :=
  fun h0 => h.form_x_x_ne_zero (by linear_combination h.form_sum - h0)

variable [CharZero K]

/-- The Gram matrix of the simple roots of `D(2, 1; α)` is invertible. -/
theorem det_gramDTwoOne_ne_zero (h : D.IsTypeDTwoOne x y z) :
    (gramDTwoOne (D.form y y) (D.form z z)).det ≠ 0 := by
  rw [det_gramDTwoOne]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) h.form_y_y_ne_zero)
    h.form_z_z_ne_zero) h.form_add_form_ne_zero

omit [CharZero K] in
/-- The Gram matrix of the simple roots `x - y - z`, `2 y`, `2 z` of `D(2, 1; α)`. -/
private theorem form_simple (h : D.IsTypeDTwoOne x y z) (i j : Fin 3) :
    D.form (![x - y - z, (2 : K) • y, (2 : K) • z] i)
      (![x - y - z, (2 : K) • y, (2 : K) • z] j) =
      2 * gramDTwoOne (D.form y y) (D.form z z) i j := by
  have hyx : D.form y x = 0 := (D.form_symm y x).trans h.form_x_y
  have hzx : D.form z x = 0 := (D.form_symm z x).trans h.form_x_z
  have hzy : D.form z y = 0 := (D.form_symm z y).trans h.form_y_z
  have hxx : D.form x x = -(D.form y y + D.form z z) := by linear_combination h.form_sum
  fin_cases i <;> fin_cases j <;>
    simp only [gramDTwoOne, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_sub,
      map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h.form_x_y, h.form_x_z,
      h.form_y_z, hyx, hzx, hzy, hxx] <;>
    ring

/-- **The base of `D(2, 1; α)`.** A root datum whose roots are those of `D(2, 1; α)`, for vectors
`x`, `y`, `z`, has a base whose Gram matrix is a multiple of `gramDTwoOne`, the first simple root
being odd and the two others even. -/
theorem exists_isBase (h : D.IsTypeDTwoOne x y z) :
    ∃ α : Fin 3 → V, D.IsBase α (gramDTwoOne (D.form y y) (D.form z z)) (parityAt 3 0) := by
  set α : Fin 3 → V := ![x - y - z, (2 : K) • y, (2 : K) • z] with hα
  set E : ZMod 2 → Set V := fun j => if j = 0 then D.even else D.odd with hE
  have hE0 : E 0 = D.even := if_pos rfl
  have hE1 : E 1 = D.odd := if_neg one_ne_zero
  have hodd : ∀ s t u : K, IsSign s → IsSign t → IsSign u →
      s • x + t • y + u • z ∈ D.even ∪ D.odd := fun s t u hs ht hu =>
    Or.inr ((h.mem_odd_iff _).mpr ⟨s, t, u, hs, ht, hu, rfl⟩)
  -- the seven positive roots are reached
  have r0 : IsReached (D.even ∪ D.odd) α ((1 : K) • x + (-1 : K) • y + (-1 : K) • z) := by
    have h1 : IsReached (D.even ∪ D.odd) α (α 0) := IsReached.base 0
    have e : α 0 = (1 : K) • x + (-1 : K) • y + (-1 : K) • z := by
      simp only [hα, Matrix.cons_val_zero]
      module
    rwa [e] at h1
  have add1 : ∀ s u : K, IsSign s → IsSign u →
      IsReached (D.even ∪ D.odd) α (s • x + (-1 : K) • y + u • z) →
      IsReached (D.even ∪ D.odd) α (s • x + (1 : K) • y + u • z) := by
    intro s u hs hu hr
    have e : s • x + (-1 : K) • y + u • z + α 1 = s • x + (1 : K) • y + u • z := by
      simp only [hα, Matrix.cons_val_one, Matrix.cons_val_zero]
      module
    have h1 := IsReached.add 1 hr (e ▸ hodd s 1 u hs (Or.inl rfl) hu)
    rwa [e] at h1
  have add2 : ∀ s t : K, IsSign s → IsSign t →
      IsReached (D.even ∪ D.odd) α (s • x + t • y + (-1 : K) • z) →
      IsReached (D.even ∪ D.odd) α (s • x + t • y + (1 : K) • z) := by
    intro s t hs ht hr
    have e : s • x + t • y + (-1 : K) • z + α 2 = s • x + t • y + (1 : K) • z := by
      simp only [hα, Matrix.cons_val]
      module
    have h1 := IsReached.add 2 hr (e ▸ hodd s t 1 hs ht (Or.inl rfl))
    rwa [e] at h1
  have hpos : ∀ t u : K, IsSign t → IsSign u →
      IsReached (D.even ∪ D.odd) α ((1 : K) • x + t • y + u • z) := by
    rintro t u (rfl | rfl) (rfl | rfl)
    · exact add2 _ _ (Or.inl rfl) (Or.inl rfl) (add1 _ _ (Or.inl rfl) (Or.inr rfl) r0)
    · exact add1 _ _ (Or.inl rfl) (Or.inr rfl) r0
    · exact add2 _ _ (Or.inl rfl) (Or.inr rfl) r0
    · exact r0
  have h2x : IsReached (D.even ∪ D.odd) α ((2 : K) • x) := by
    have e : (1 : K) • x + (1 : K) • y + (1 : K) • z + α 0 = (2 : K) • x := by
      simp only [hα, Matrix.cons_val_zero]
      module
    have h1 := IsReached.add 0 (hpos 1 1 (Or.inl rfl) (Or.inl rfl))
      (e ▸ Or.inl ((h.mem_even_iff _).mpr ⟨1, Or.inl rfl, Or.inl (by rw [mul_one])⟩))
    rwa [e] at h1
  have h2y : IsReached (D.even ∪ D.odd) α ((2 : K) • y) := IsReached.base 1
  have h2z : IsReached (D.even ∪ D.odd) α ((2 : K) • z) := IsReached.base 2
  have htwo : ∀ (s : K) (w : V), IsSign s → IsReached (D.even ∪ D.odd) α ((2 : K) • w) →
      IsReached (D.even ∪ D.odd) α ((2 * s) • w) ∨
        IsReached (D.even ∪ D.odd) α (-((2 * s) • w)) := by
    rintro s w (rfl | rfl) hw
    · exact Or.inl (by rwa [mul_one])
    · exact Or.inr (by rwa [mul_neg_one, neg_smul, neg_neg])
  refine ⟨α, IsBase.of_isReached hE0 hE1 (fun i => ?_) two_ne_zero h.form_simple
    (linearIndependent_of_gram_eq_smul D.form two_ne_zero h.det_gramDTwoOne_ne_zero
      h.form_simple) ?_⟩
  · fin_cases i
    · exact (h.mem_odd_iff _).mpr ⟨1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, by
        simp only [hα, Fin.zero_eta, Matrix.cons_val_zero]
        module⟩
    · exact (h.mem_even_iff _).mpr ⟨1, Or.inl rfl, Or.inr (Or.inl (by
        simp only [hα, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]))⟩
    · exact (h.mem_even_iff _).mpr ⟨1, Or.inl rfl, Or.inr (Or.inr (by
        simp only [hα, Fin.reduceFinMk, Matrix.cons_val, mul_one]))⟩
  · rw [hE0, hE1]
    rintro β (hβ | hβ)
    · obtain ⟨s, hs, rfl | rfl | rfl⟩ := (h.mem_even_iff β).mp hβ
      · exact htwo s x hs h2x
      · exact htwo s y hs h2y
      · exact htwo s z hs h2z
    · obtain ⟨s, t, u, rfl | rfl, ht, hu, rfl⟩ := (h.mem_odd_iff β).mp hβ
      · exact Or.inl (hpos t u ht hu)
      · refine Or.inr ?_
        have e : -((-1 : K) • x + t • y + u • z) = (1 : K) • x + (-t) • y + (-u) • z := by module
        rw [e]
        exact hpos (-t) (-u) ht.neg hu.neg

end IsTypeDTwoOne

end SuperRootDatum

end LieSuperalgebraB
