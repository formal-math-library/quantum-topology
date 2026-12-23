/-
Fuchsian surface groups of genus two from right-angled hexagons.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.RelatorArea
import Canon.Lemmas.QuantumRep.RightAngledHexagon

/-!
# Surface groups in the reflection groups of right-angled hexagons

The surface group of genus two is a subgroup of the Coxeter group of a right-angled hexagon.  The
reflections in the sides of any right-angled hexagon of the upper half-plane generate a discrete
copy of that Coxeter group, so every such hexagon gives a discrete faithful representation of the
surface group in `SL(2, ℝ)`, whose matrices are products of the matrices of the reflections.

## Main definitions and results

* `FurtherNotions.HexagonFamily.IsHexagon`: six lines that bound a right-angled hexagon.
* `FurtherNotions.HexagonFamily.IsHexagon.marking`: the representation of the surface group.
* `FurtherNotions.HexagonFamily.isTeichmullerPoint_marking`: in a connected family of hexagons with one
  point of Teichmüller space all of them give points of Teichmüller space.
-/

open FurtherTheory.Faithful.Marking FlatConnection QuantumRep.SUn UpperHalfPlane
open QuantumRep.SUn.Hexagon (SurfaceTwo embedding embedding_injective genWord matrix system)
open scoped MatrixGroups Real

noncomputable section

namespace FurtherNotions.HexagonFamily

/-! ### Lines of the upper half-plane -/

/-- The function whose sign tells the side of the line `c|z|² - 2ax - b = 0` with the coefficients
`v = (a, b, c)`. -/
def side (v : ℝ × ℝ × ℝ) (z : ℍ) : ℝ :=
  v.2.2 * (z.re * z.re + z.im * z.im) - 2 * v.1 * z.re - v.2.1

/-- The inversive product of two lines. -/
def kappa (v w : ℝ × ℝ × ℝ) : ℝ :=
  v.1 * w.1 + (v.2.1 * w.2.2 + v.2.2 * w.2.1) / 2

/-- The matrix of the reflection in a line with normalised coefficients. -/
def reflMatrix (v : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![v.1, v.2.1; v.2.2, -v.1]

/-- The product of two of these matrices with the factors exchanged. -/
theorem reflMatrix_mul_add (v w : ℝ × ℝ × ℝ) :
    reflMatrix v * reflMatrix w + reflMatrix w * reflMatrix v = (2 * kappa v w) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflMatrix, kappa] <;> ring

/-- The trace of the product of two of these matrices. -/
theorem trace_reflMatrix_mul (v w : ℝ × ℝ × ℝ) :
    (reflMatrix v * reflMatrix w).trace = 2 * kappa v w := by
  simp [reflMatrix, kappa, Matrix.trace_fin_two]
  ring

/-- The determinant of one of these matrices. -/
theorem det_reflMatrix (v : ℝ × ℝ × ℝ) : (reflMatrix v).det = -kappa v v := by
  rw [reflMatrix, Matrix.det_fin_two_of, kappa]
  ring

/-- The denominator of a reflection is positive. -/
theorem denominator_pos {v : ℝ × ℝ × ℝ} (hv : kappa v v = 1) (z : ℍ) :
    0 < (v.2.2 * z.re - v.1) * (v.2.2 * z.re - v.1) + v.2.2 * z.im * (v.2.2 * z.im) := by
  rcases eq_or_ne v.2.2 0 with h | h
  · have : v.1 * v.1 = 1 := by simpa [kappa, h] using hv
    simp [h, this]
  · have : 0 < v.2.2 * z.im * (v.2.2 * z.im) := mul_self_pos.2 (mul_ne_zero h z.im_pos.ne')
    nlinarith [mul_self_nonneg (v.2.2 * z.re - v.1)]

/-- Where a reflection sends the side function of another line. -/
theorem side_smul_mul {v w : ℝ × ℝ × ℝ} (hw : kappa w w = 1) {r : GL (Fin 2) ℝ}
    (hr : r.1 = reflMatrix w) (z : ℍ) :
    side v (r • z) *
        ((w.2.2 * z.re - w.1) * (w.2.2 * z.re - w.1) + w.2.2 * z.im * (w.2.2 * z.im)) =
      side v z - 2 * kappa v w * side w z := by
  have hdet : ¬ (0 : ℝ) < r.det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hr, det_reflMatrix, hw]
    norm_num
  have hD := denominator_pos hw z
  have hz : (↑(r • z) : ℂ) = starRingEnd ℂ
      (((w.1 : ℂ) * z + w.2.1) / ((w.2.2 : ℂ) * z - w.1)) := by
    rw [coe_smul, σ, if_neg hdet]
    simp [num, denom, hr, reflMatrix, sub_eq_add_neg]
  have hden : Complex.normSq ((w.2.2 : ℂ) * z - w.1) =
      (w.2.2 * z.re - w.1) * (w.2.2 * z.re - w.1) + w.2.2 * z.im * (w.2.2 * z.im) := by
    simp [Complex.normSq_apply]
  have hnorm : (r • z).re * (r • z).re + (r • z).im * (r • z).im =
      ((w.1 * z.re + w.2.1) * (w.1 * z.re + w.2.1) + w.1 * z.im * (w.1 * z.im)) /
        ((w.2.2 * z.re - w.1) * (w.2.2 * z.re - w.1) + w.2.2 * z.im * (w.2.2 * z.im)) := by
    calc _ = Complex.normSq (↑(r • z) : ℂ) := by simp [Complex.normSq_apply]
      _ = _ := by rw [hz, Complex.normSq_conj, map_div₀, hden]; simp [Complex.normSq_apply]
  have hre : (r • z).re =
      ((w.1 * z.re + w.2.1) * (w.2.2 * z.re - w.1) + w.1 * z.im * (w.2.2 * z.im)) /
        ((w.2.2 * z.re - w.1) * (w.2.2 * z.re - w.1) + w.2.2 * z.im * (w.2.2 * z.im)) := by
    calc _ = (↑(r • z) : ℂ).re := (coe_re _).symm
      _ = _ := by rw [hz, Complex.conj_re, Complex.div_re, hden, ← add_div]; simp
  simp only [side, kappa] at hw ⊢
  rw [hnorm, hre]
  set D := (w.2.2 * z.re - w.1) * (w.2.2 * z.re - w.1) + w.2.2 * z.im * (w.2.2 * z.im) with hDdef
  field_simp
  rw [hDdef]
  linear_combination (exp := 1)
    (v.2.2 * (z.re * z.re + z.im * z.im) - 2 * v.1 * z.re - v.2.1) * hw

/-- A form `c|z|² - 2ax - b` with `a² + bc ≤ 0` has one sign on the upper half-plane. -/
theorem side_pos_of_kappa_nonpos {v : ℝ × ℝ × ℝ} (hv : kappa v v ≤ 0) {p : ℍ} (hp : 0 < side v p)
    (z : ℍ) : 0 < side v z := by
  have key : ∀ u : ℍ, v.2.2 ≠ 0 → 0 < v.2.2 * side v u := fun u h => by
    have h1 : 0 < v.2.2 * u.im * (v.2.2 * u.im) := mul_self_pos.2 (mul_ne_zero h u.im_pos.ne')
    simp only [side, kappa] at hv ⊢
    nlinarith [mul_self_nonneg (v.2.2 * u.re - v.1)]
  rcases eq_or_ne v.2.2 0 with h | h
  · have h1 : v.1 = 0 := by
      simp only [kappa, h, mul_zero, zero_mul, add_zero, zero_div] at hv
      exact mul_self_eq_zero.1 (le_antisymm hv (mul_self_nonneg _))
    simpa [side, h, h1] using hp
  · have h1 := pos_of_mul_pos_left (key p h) hp.le
    exact pos_of_mul_pos_right (key z h) h1.le

/-! ### The reflection group -/

/-- The six lines with the coefficients `v` bound a right-angled hexagon with the point `p` inside:
neighbouring lines are orthogonal and the outer sides of two others are disjoint. -/
structure IsHexagon (v : Fin 6 → ℝ × ℝ × ℝ) (p : ℍ) : Prop where
  normalized : ∀ i, kappa (v i) (v i) = 1
  orthogonal : ∀ i, kappa (v (i + 1)) (v i) = 0
  disjoint : ∀ i j, i ≠ j → ¬(j = i + 1 ∨ i = j + 1) → kappa (v i) (v j) ≤ -1
  side_pos : ∀ i, 0 < side (v i) p

variable {v : Fin 6 → ℝ × ℝ × ℝ} {p : ℍ}

namespace IsHexagon

variable (H : IsHexagon v p)

include H in
/-- Neighbouring lines are orthogonal. -/
theorem kappa_adjacent {i j : Fin 6} (h : j = i + 1 ∨ i = j + 1) : kappa (v i) (v j) = 0 := by
  have hsymm : ∀ x y, kappa x y = kappa y x := fun x y => by simp only [kappa]; ring
  rcases h with rfl | rfl
  exacts [(hsymm _ _).trans (H.orthogonal i), H.orthogonal j]

include H in
/-- The matrix of a reflection is its own inverse. -/
theorem reflMatrix_mul_self (i : Fin 6) : reflMatrix (v i) * reflMatrix (v i) = 1 := by
  have h := reflMatrix_mul_add (v i) (v i)
  rw [H.normalized, ← two_smul ℝ, mul_one] at h
  exact smul_right_injective _ two_ne_zero h

include H in
/-- The matrices of the reflections in neighbouring lines anticommute. -/
theorem reflMatrix_mul_succ (i : Fin 6) :
    reflMatrix (v (i + 1)) * reflMatrix (v i) = -(reflMatrix (v i) * reflMatrix (v (i + 1))) := by
  have h := reflMatrix_mul_add (v (i + 1)) (v i)
  rw [H.orthogonal, mul_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The reflection in the line `i`. -/
def refl (i : Fin 6) : GL (Fin 2) ℝ :=
  ⟨reflMatrix (v i), reflMatrix (v i), H.reflMatrix_mul_self i, H.reflMatrix_mul_self i⟩

/-- The reflections, as permutations of the upper half-plane. -/
def reflPerm (i : Fin 6) : Equiv.Perm ℍ :=
  MulAction.toPermHom (GL (Fin 2) ℝ) ℍ (H.refl i)

/-- The reflections satisfy the relations of the Coxeter group. -/
theorem reflPerm_liftable : CoxeterMatrix.IsLiftable matrix H.reflPerm := by
  intro i j
  by_cases hij : i = j
  · subst hij
    have h : H.refl i * H.refl i = 1 := Units.ext (H.reflMatrix_mul_self i)
    rw [reflPerm, ← map_mul, h, map_one, one_pow]
  · by_cases hadj : j = i + 1 ∨ i = j + 1
    · have h : (H.refl i * H.refl j) ^ 2 = -1 := by
        have h1 := reflMatrix_mul_add (v i) (v j)
        rw [H.kappa_adjacent hadj, mul_zero, zero_smul] at h1
        refine Units.ext ?_
        change (reflMatrix (v i) * reflMatrix (v j)) ^ 2 = -1
        rw [pow_two, mul_assoc, ← mul_assoc (reflMatrix (v j)), eq_neg_of_add_eq_zero_right h1,
          neg_mul, mul_neg, mul_assoc, H.reflMatrix_mul_self, mul_one, H.reflMatrix_mul_self]
      rw [show matrix.M i j = 2 by simp [matrix, hij, hadj], reflPerm, reflPerm, ← map_mul,
        ← map_pow, h]
      exact Equiv.ext fun z => (UpperHalfPlane.neg_smul 1 z).trans (one_smul _ z)
    · rw [show matrix.M i j = 0 by simp [matrix, hij, hadj], pow_zero]

/-- The action of the Coxeter group on the upper half-plane. -/
def action : matrix.Group →* Equiv.Perm ℍ :=
  system.lift ⟨H.reflPerm, H.reflPerm_liftable⟩

/-- A reflection exchanges the sides of its line. -/
theorem side_refl_self (i : Fin 6) (z : ℍ) :
    (side (v i) (H.refl i • z) < 0 ↔ 0 < side (v i) z) ∧
      (0 < side (v i) (H.refl i • z) ↔ side (v i) z < 0) := by
  have h := side_smul_mul (v := v i) (H.normalized i) (r := H.refl i) rfl z
  rw [H.normalized] at h
  have hn := denominator_pos (H.normalized i) z
  constructor <;> constructor <;> intro hs <;> by_contra hc <;> nlinarith

/-- The reflection in a neighbouring side preserves the sides of a line. -/
theorem side_refl_adjacent {i j : Fin 6} (hij : j = i + 1 ∨ i = j + 1) (z : ℍ) :
    (0 < side (v i) z → 0 < side (v i) (H.refl j • z)) ∧
      (side (v i) z < 0 → side (v i) (H.refl j • z) < 0) := by
  have h := side_smul_mul (v := v i) (H.normalized j) (r := H.refl j) rfl z
  rw [H.kappa_adjacent hij] at h
  have hn := denominator_pos (H.normalized j) z
  constructor <;> intro hs <;> by_contra hc <;> nlinarith

include H in
/-- The outer sides of two lines that are not neighbours are disjoint. -/
theorem side_pos_of_side_neg {i j : Fin 6} (hne : i ≠ j) (hadj : ¬(j = i + 1 ∨ i = j + 1))
    {z : ℍ} (hz : side (v j) z < 0) : 0 < side (v i) z := by
  have hadd : ∀ u, side (v i + v j) u = side (v i) u + side (v j) u := fun u => by
    simp only [side, Prod.fst_add, Prod.snd_add]
    ring
  have hk : kappa (v i + v j) (v i + v j) ≤ 0 := by
    have h1 := H.normalized i
    have h2 := H.normalized j
    have h3 := H.disjoint i j hne hadj
    simp only [kappa, Prod.fst_add, Prod.snd_add] at h1 h2 h3 ⊢
    linarith
  have h := side_pos_of_kappa_nonpos hk (p := p) (by
    rw [hadd]
    exact add_pos (H.side_pos i) (H.side_pos j)) z
  rw [hadd] at h
  linarith

/-- The image of a simple reflection. -/
theorem action_simple_mul (i : Fin 6) (w : matrix.Group) (z : ℍ) :
    H.action (system.simple i * w) z = H.refl i • H.action w z := by
  rw [map_mul, Equiv.Perm.mul_apply, action, CoxeterSystem.lift_apply_simple]
  rfl

/-- Every element moves the inner point to the inner side of a line exactly when the reflection
in that line increases its length. -/
theorem side_action (n : ℕ) : ∀ (w : matrix.Group) (i : Fin 6), system.length w = n →
    (0 < side (v i) (H.action w p) ∧ system.length (system.simple i * w) = n + 1) ∨
      (side (v i) (H.action w p) < 0 ∧ system.length (system.simple i * w) + 1 = n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w i hw
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [system.length_eq_zero_iff] at hw
      subst hw
      left
      refine ⟨by simpa using H.side_pos i, ?_⟩
      rw [mul_one, system.length_simple]
    have hw1 : w ≠ 1 := fun h => by simp [h] at hw; omega
    obtain ⟨j, hj⟩ := system.exists_leftDescent_of_ne_one hw1
    rw [system.isLeftDescent_iff, hw] at hj
    set u := system.simple j * w with hu
    have hwu : w = system.simple j * u := by rw [hu, system.simple_mul_simple_cancel_left]
    have hj' : system.length (system.simple j * u) = system.length u + 1 := by
      rw [← hwu]; omega
    have huj : 0 < side (v j) (H.action u p) := by
      rcases ih _ (by omega) u j rfl with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · omega
    have hwp : H.action w p = H.refl j • H.action u p := by
      rw [hwu, action_simple_mul]
    have hwj : side (v j) (H.action w p) < 0 := by
      rw [hwp]; exact ((H.side_refl_self j _).1).2 huj
    by_cases hij : i = j
    · subst hij
      exact Or.inr ⟨hwj, by rw [← hu]; omega⟩
    have key : 0 < side (v i) (H.action w p) →
        system.length (system.simple i * w) = n + 1 := by
      intro hpos
      rcases system.length_simple_mul w i with h | h
      · omega
      exfalso
      rcases ih _ (show system.length (system.simple i * w) < n by omega)
        (system.simple i * w) i rfl with ⟨h1, -⟩ | ⟨-, h1⟩
      · rw [action_simple_mul] at h1
        exact absurd ((H.side_refl_self i _).2.1 h1) hpos.le.not_gt
      · rw [system.simple_mul_simple_cancel_left] at h1
        omega
    by_cases hadj : j = i + 1 ∨ i = j + 1
    · rcases ih _ (by omega) u i rfl with ⟨hp, -⟩ | ⟨hm, hl⟩
      · have := (H.side_refl_adjacent hadj (H.action u p)).1 hp
        rw [← hwp] at this
        exact Or.inl ⟨this, key this⟩
      · refine Or.inr ⟨hwp ▸ (H.side_refl_adjacent hadj _).2 hm, ?_⟩
        have hcomm : system.simple i * system.simple j = system.simple j * system.simple i := by
          have h2 := system.simple_mul_simple_pow i j
          rw [show matrix.M i j = 2 by simp [matrix, hij, hadj], pow_two, mul_eq_one_iff_eq_inv,
            mul_inv_rev, system.inv_simple, system.inv_simple] at h2
          exact h2
        have he : system.simple i * w = system.simple j * (system.simple i * u) := by
          rw [hwu, ← mul_assoc, hcomm, mul_assoc]
        have h3 := system.length_mul_le (system.simple j) (system.simple i * u)
        rw [← he, system.length_simple] at h3
        rcases system.length_simple_mul w i with h | h <;> omega
    · exact Or.inl ⟨H.side_pos_of_side_neg hij hadj hwj,
        key (H.side_pos_of_side_neg hij hadj hwj)⟩

/-- An element that moves the inner point to the inside of the hexagon is trivial. -/
theorem eq_one_of_action_mem_interior {w : matrix.Group}
    (h : ∀ i, 0 < side (v i) (H.action w p)) : w = 1 := by
  by_contra hw
  obtain ⟨i, hi⟩ := system.exists_leftDescent_of_ne_one hw
  rw [system.isLeftDescent_iff] at hi
  rcases H.side_action _ w i rfl with ⟨-, h'⟩ | ⟨h', -⟩
  · omega
  · exact absurd (h i) h'.le.not_gt

/-! ### The surface group -/

/-- The relation of the surface group holds for the words of its generators in six square roots of
one of which neighbouring ones anticommute. -/
theorem genWord_relation {A : Type*} [Ring A] (r : Fin 6 → A) (hsq : ∀ i, r i * r i = 1)
    (hanti : ∀ i, r (i + 1) * r i = -(r i * r (i + 1))) :
    r 0 * r 1 * r 3 * r 4 * (r 3 * r 2 * r 1 * r 0) * (r 4 * r 3 * r 1 * r 0) *
      (r 0 * r 1 * r 2 * r 3) * (r 2 * r 4 * r 0 * r 1 * r 2 * r 5 * r 4 * r 2 *
        (r 2 * r 0 * r 4 * r 2) * (r 2 * r 4 * r 5 * r 2 * r 1 * r 0 * r 4 * r 2) *
        (r 2 * r 4 * r 0 * r 2)) = 1 := by
  have s : ∀ i x, r i * (r i * x) = x := fun i x => by rw [← mul_assoc, hsq, one_mul]
  have a : ∀ i x, r (i + 1) * (r i * x) = -(r i * (r (i + 1) * x)) := fun i x => by
    rw [← mul_assoc, hanti, neg_mul, mul_assoc]
  have a0 : ∀ x, r 1 * (r 0 * x) = -(r 0 * (r 1 * x)) := a 0
  have a2 : ∀ x, r 3 * (r 2 * x) = -(r 2 * (r 3 * x)) := a 2
  have a3 : ∀ x, r 4 * (r 3 * x) = -(r 3 * (r 4 * x)) := a 3
  have a4 : ∀ x, r 5 * (r 4 * x) = -(r 4 * (r 5 * x)) := a 4
  have a5 : ∀ x, r 5 * (r 0 * x) = -(r 0 * (r 5 * x)) := fun x => by
    have h : r 0 * (r 5 * x) = -(r 5 * (r 0 * x)) := a 5 x
    rw [h, neg_neg]
  have b0 : r 1 * r 0 = -(r 0 * r 1) := hanti 0
  have b1 : r 2 * r 1 = -(r 1 * r 2) := hanti 1
  have b2 : r 3 * r 2 = -(r 2 * r 3) := hanti 2
  have b3 : r 4 * r 3 = -(r 3 * r 4) := hanti 3
  have b4 : r 5 * r 4 = -(r 4 * r 5) := hanti 4
  simp only [mul_assoc, s, a0, a2, a3, a4, a5, b0, b1, b2, b3, b4, hsq, mul_neg, neg_neg, neg_mul,
    mul_one]

/-- The matrices of the generators `a₁, b₁, a₂, b₂`: products of reflections. -/
def genMatrix (x : Fin 2 × Fin 2) : SL(2, ℝ) :=
  ⟨((genWord x).map fun i => reflMatrix (v i)).prod, by
    have h : ∀ i, (reflMatrix (v i)).det = -1 := fun i => by rw [det_reflMatrix, H.normalized]
    obtain ⟨i, j⟩ := x
    fin_cases i <;> fin_cases j <;> simp [genWord, h]⟩

/-- In the linear group they are the products of the reflections along their words. -/
theorem toGL_genMatrix (x : Fin 2 × Fin 2) :
    Matrix.SpecialLinearGroup.toGL (H.genMatrix x) = ((genWord x).map H.refl).prod := by
  refine Units.ext ?_
  rw [← Units.coeHom_apply, ← Units.coeHom_apply, map_list_prod, List.map_map]
  rfl

/-- The matrices of the generators have the relation of the surface group. -/
theorem genMatrix_relation :
    ∀ r ∈ ({FreeGroup.mk (surfaceWord 2)} : Set (FreeGroup (Fin 2 × Fin 2))),
      FreeGroup.lift H.genMatrix r = 1 := by
  rintro r rfl
  have hinv : ∀ i, (H.refl i)⁻¹ = H.refl i := fun i => rfl
  refine Matrix.SpecialLinearGroup.toGL_injective ?_
  rw [map_one, FreeGroup.lift_mk, map_list_prod]
  refine Units.ext ?_
  simp only [surfaceWord, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
    List.prod_cons, List.prod_nil, Bool.cond_true, Bool.cond_false, mul_one, map_inv,
    toGL_genMatrix, Fin.succ_zero_eq_one]
  simp only [genWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    mul_inv_rev, hinv, Units.val_mul, Units.val_one]
  have h := genWord_relation (fun i => (H.refl i).1) H.reflMatrix_mul_self H.reflMatrix_mul_succ
  simpa only [mul_assoc] using h

/-- The representation of the surface group of genus two. -/
def rep : SurfaceTwo →* SL(2, ℝ) :=
  PresentedGroup.toGroup H.genMatrix_relation

/-- The matrices act as the reflection group does. -/
theorem action_embedding (x : SurfaceTwo) (z : ℍ) : H.action (embedding x) z = H.rep x • z := by
  have h : H.action.comp embedding = ((MulAction.toPermHom (GL (Fin 2) ℝ) ℍ).comp
      Matrix.SpecialLinearGroup.toGL).comp H.rep :=
    PresentedGroup.ext fun x => by
      simp only [MonoidHom.comp_apply, embedding, rep, PresentedGroup.toGroup.of]
      rw [toGL_genMatrix, map_list_prod, map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod
        (List.map_congr_left fun i _ => CoxeterSystem.lift_apply_simple _ _ i)
  exact Equiv.ext_iff.1 (DFunLike.congr_fun h x) z

/-- A matrix of the surface group that moves the inner point to the inside of the hexagon comes
from the identity. -/
theorem eq_one_of_rep_smul_mem_interior {x : SurfaceTwo}
    (h : ∀ i, 0 < side (v i) (H.rep x • p)) : x = 1 :=
  embedding_injective <| by
    rw [map_one]
    exact H.eq_one_of_action_mem_interior fun i => H.action_embedding x p ▸ h i

/-- The representation on the central extension of the surface group. -/
def marking : SurfaceGroupExtension 2 →* SL(2, ℝ) :=
  H.rep.comp (SurfaceGroupExtension.toSurfaceGroup 2)

/-- The values of the representation at the generators. -/
theorem markedGenerator_marking (x : Fin 2 × Fin 2) :
    markedGenerator H.marking x = H.genMatrix x := by
  simp [markedGenerator, marking, rep, SurfaceGroupExtension.toSurfaceGroup]

/-- The representation kills the central generator. -/
theorem marking_centre : H.marking (SurfaceGroupExtension.centre 2) = 1 := by
  simp [marking, SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]

/-- Only the powers of the central generator go to central matrices. -/
theorem marking_comap_center :
    (Subgroup.center SL(2, ℝ)).comap H.marking =
      Subgroup.zpowers (SurfaceGroupExtension.centre 2) := by
  refine le_antisymm (fun x hx => ?_) (Subgroup.zpowers_le.2 (by
    rw [Subgroup.mem_comap, marking_centre]; exact one_mem _))
  have h1 : SurfaceGroupExtension.toSurfaceGroup 2 x = 1 := by
    refine H.eq_one_of_rep_smul_mem_interior fun i => ?_
    obtain ⟨r, hr, hrx⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hx
    have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by rintro rfl; simp at hr)
    have e : H.rep (SurfaceGroupExtension.toSurfaceGroup 2 x) • p = p := by
      show H.marking x • p = p
      ext1
      rw [coe_specialLinearGroup_apply]
      simp [← hrx, h0]
    rw [e]
    exact H.side_pos i
  rw [← Hexagon.extensionRep_comap_center, Subgroup.mem_comap, Hexagon.extensionRep,
    MonoidHom.comp_apply, h1, map_one]
  exact one_mem _

/-- The image of the representation is discrete. -/
theorem discreteTopology_range_marking : DiscreteTopology H.marking.range := by
  have hc : ∀ i, Continuous (side (v i)) := fun i => by
    unfold side
    exact ((continuous_const.mul ((continuous_re.mul continuous_re).add
      (continuous_im.mul continuous_im))).sub (continuous_const.mul continuous_re)).sub
        continuous_const
  refine discreteTopology_iff_isOpen_singleton_one.2 ?_
  have e : ({1} : Set H.marking.range) =
      Subtype.val ⁻¹' {a : SL(2, ℝ) | ∀ i, 0 < side (v i) (a • p)} := by
    ext ⟨a, y, rfl⟩
    constructor
    · intro ha i
      have h1 : H.marking y = 1 := congrArg Subtype.val (Set.mem_singleton_iff.1 ha)
      change 0 < side (v i) (H.marking y • p)
      rw [h1, one_smul]
      exact H.side_pos i
    · intro ha
      refine Subtype.ext ?_
      show H.marking y = 1
      rw [marking, MonoidHom.comp_apply, H.eq_one_of_rep_smul_mem_interior ha, map_one]
  rw [e]
  refine IsOpen.preimage continuous_subtype_val ?_
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((hc i).comp (continuous_id.smul continuous_const))

end IsHexagon

/-! ### Connected families -/

/-- In a connected family of right-angled hexagons with the same inner point one point of
Teichmüller space makes all of them points of Teichmüller space. -/
theorem isTeichmullerPoint_marking {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {v : X → Fin 6 → ℝ × ℝ × ℝ} {p : ℍ} (hv : ∀ i, Continuous fun x => v x i)
    (H : ∀ x, IsHexagon (v x) p) {x₀ : X} (h₀ : IsTeichmullerPoint (H x₀).marking) (x : X) :
    IsTeichmullerPoint (H x).marking := by
  have hrefl : ∀ i, Continuous fun x => reflMatrix (v x i) := fun i => by
    refine continuous_matrix fun a b => ?_
    fin_cases a <;> fin_cases b
    exacts [(hv i).fst, (hv i).snd.fst, (hv i).snd.snd, (hv i).fst.neg]
  have hgen : ∀ y, Continuous fun x => (H x).genMatrix y := fun y =>
    (continuous_list_prod (genWord y) fun i _ => hrefl i).subtype_mk _
  have hI : Continuous fun a : SL(2, ℝ) => a • UpperHalfPlane.I :=
    continuous_id.smul continuous_const
  have hvert : ∀ j, Continuous fun x => relatorVertex (H x).marking UpperHalfPlane.I j := by
    intro j
    simp only [relatorVertex_eq, IsHexagon.markedGenerator_marking, ← List.map_take]
    refine hI.comp (continuous_list_prod _ fun y _ => ?_)
    cases y.2
    exacts [(hgen y.1).inv, hgen y.1]
  have harea : Continuous fun x => relatorArea (H x).marking UpperHalfPlane.I :=
    continuous_finsetSum _ fun j _ => continuous_geodesicAreaIntegral (hvert j) (hvert (j + 1))
  have key := eq_zero_of_angle_eq_zero (x₀ := x₀)
    (f := fun x => relatorArea (H x).marking UpperHalfPlane.I -
      relatorArea (H x₀).marking UpperHalfPlane.I) (harea.sub continuous_const)
    (fun u => by
      rw [Real.Angle.coe_sub, relatorArea_angle (H u).marking_centre,
        relatorArea_angle (H x₀).marking_centre, sub_zero]) (sub_self _) x
  exact ⟨(H x).marking_centre, (H x).marking_comap_center, (H x).discreteTopology_range_marking,
    (sub_eq_zero.1 key).symm ▸ h₀.2.2.2⟩

end FurtherNotions.HexagonFamily

end
