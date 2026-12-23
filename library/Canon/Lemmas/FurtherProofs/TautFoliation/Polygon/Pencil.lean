/-
Polygons inscribed in the unit circle and the pencil of polynomials through their corners.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelPolygon

/-!
# The pencil of an inscribed polygon

A polygon with `2 * n` corners on the unit circle gives two monic polynomials of degree `n`, one
with the even corners as roots, one with the odd ones.  The line through them, parametrised so
that the product of the roots of the member `w` is `w`, has for `w` on the circle one root on each
side of every second kind, and for `w` in the open disc all roots in the open disc.

## Main definitions

* `FurtherProofs.TautFoliation.PolygonAngles`: the angles of the corners.
* `FurtherProofs.TautFoliation.PolygonAngles.pencil`: the pencil.

## Main results

* `FurtherProofs.TautFoliation.PolygonAngles.exists_roots_pencil`: the roots on the sides.
* `FurtherProofs.TautFoliation.PolygonAngles.norm_lt_of_eval`: the roots inside.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Metric Complex Polynomial
open FloerAnalysis.NICE
open scoped Real ComplexConjugate

/-- The point of the circle at a sum of angles. -/
theorem circlePoint_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    circlePoint (∑ i ∈ s, f i) = ∏ i ∈ s, circlePoint (f i) := by
  simp only [circlePoint, ofReal_sum, Finset.sum_mul, Complex.exp_sum]

/-- A point of the circle is not zero. -/
theorem circlePoint_ne_zero (t : ℝ) : circlePoint t ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_circlePoint]; norm_num)

/-- A point of the circle times its conjugate is one. -/
theorem circlePoint_mul_conj (t : ℝ) : circlePoint t * conj (circlePoint t) = 1 := by
  rw [Complex.mul_conj, normSq_eq_norm_sq, norm_circlePoint]
  simp

/-- The angles of the corners of a polygon with `2 * n` corners in counterclockwise order,
continued over the later turns. -/
structure PolygonAngles (n : ℕ) where
  /-- The angle of a corner. -/
  θ : ℕ → ℝ
  strictMono : StrictMono θ
  add_turn : ∀ k, θ (k + 2 * n) = θ k + 2 * π

namespace PolygonAngles

variable {n : ℕ} (K : PolygonAngles n)

/-- The same corners read from the next one on. -/
def rotate : PolygonAngles n where
  θ k := K.θ (k + 1)
  strictMono := fun _ _ h => K.strictMono (Nat.add_lt_add_right h 1)
  add_turn k := by rw [add_right_comm, K.add_turn]

/-- A polygon has corners. -/
theorem pos (K : PolygonAngles n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have := K.add_turn 0
    simp [Real.pi_ne_zero] at this
  · exact h

/-- The sum of the angles of the even corners of one turn. -/
def total : ℝ := ∑ i : Fin n, K.θ (2 * i)

/-- The monic polynomial with the even corners as roots. -/
def poly : ℂ[X] := ∏ i : Fin n, (X - C (circlePoint (K.θ (2 * i))))

/-- The sum of the angles grows when the corners are read from the next one on. -/
theorem total_lt : K.total < K.rotate.total := by
  have : Nonempty (Fin n) := ⟨⟨0, K.pos⟩⟩
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    K.strictMono (Nat.lt_succ_self _)

/-- After two corners the sum of the angles has grown by one turn. -/
theorem total_rotate_rotate : K.rotate.rotate.total = K.total + 2 * π := by
  have h1 := Finset.sum_range_succ (fun i => K.θ (2 * i)) n
  rw [Finset.sum_range_succ'] at h1
  have h2 := K.add_turn 0
  simp only [zero_add] at h2
  simp only [total, rotate]
  rw [Fin.sum_univ_eq_sum_range (fun i => K.θ (2 * i + 1 + 1)),
    Fin.sum_univ_eq_sum_range (fun i => K.θ (2 * i))]
  simp only [mul_add, mul_one, mul_zero, h2] at h1
  linarith

/-- The two sums of angles are less than a turn apart. -/
theorem total_lt' : K.rotate.total < K.total + 2 * π :=
  K.total_rotate_rotate ▸ K.rotate.total_lt

/-- After two corners the polynomial is the same. -/
theorem poly_rotate_rotate : K.rotate.rotate.poly = K.poly := by
  set f : ℕ → ℂ[X] := fun i => X - C (circlePoint (K.θ (2 * i))) with hf
  have h1 := Finset.prod_range_succ f n
  rw [Finset.prod_range_succ'] at h1
  have h2 : f n = f 0 := by
    have := K.add_turn 0
    simp only [zero_add] at this
    simp only [hf, mul_zero, this, circlePoint_add_two_pi]
  rw [h2] at h1
  have h3 := mul_right_cancel₀ (X_sub_C_ne_zero _) h1
  simp only [poly, rotate]
  rw [Fin.prod_univ_eq_prod_range (fun i => X - C (circlePoint (K.θ (2 * i + 1 + 1)))),
    Fin.prod_univ_eq_prod_range f, ← h3]
  simp only [hf, mul_add, mul_one]

/-- The polynomial is monic. -/
theorem monic_poly : K.poly.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

/-- The polynomial has degree `n`. -/
theorem natDegree_poly : K.poly.natDegree = n := by
  rw [poly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

/-- The value of the polynomial. -/
theorem eval_poly (ζ : ℂ) :
    K.poly.eval ζ = ∏ i : Fin n, (ζ - circlePoint (K.θ (2 * i))) := by
  simp [poly, eval_prod]

/-! ### The pencil -/

/-- The two products of corners differ. -/
theorem circlePoint_total_ne : circlePoint K.total - circlePoint K.rotate.total ≠ 0 :=
  sub_ne_zero.2 (circlePoint_ne K.total_lt K.total_lt')

/-- The member of the pencil with product zero. -/
def base : ℂ[X] := C (circlePoint K.total - circlePoint K.rotate.total)⁻¹ *
  (C (circlePoint K.total) * K.rotate.poly - C (circlePoint K.rotate.total) * K.poly)

/-- The direction of the pencil. -/
def slope : ℂ[X] := C (circlePoint K.total - circlePoint K.rotate.total)⁻¹ *
  (K.poly - K.rotate.poly)

/-- The member of the pencil with the product `w`. -/
def pencil (w : ℂ) : ℂ[X] := K.base + C w * K.slope

/-- The pencil starts at the polynomial of the even corners. -/
theorem pencil_total : K.pencil (circlePoint K.total) = K.poly := by
  have h := K.circlePoint_total_ne
  rw [pencil, base, slope, mul_left_comm, ← mul_add,
    show C (circlePoint K.total) * K.rotate.poly - C (circlePoint K.rotate.total) * K.poly +
      C (circlePoint K.total) * (K.poly - K.rotate.poly) =
      C (circlePoint K.total - circlePoint K.rotate.total) * K.poly by rw [C_sub]; ring,
    ← mul_assoc, ← C_mul, inv_mul_cancel₀ h, C_1, one_mul]

/-- The pencil does not change when the corners are read from the next one on. -/
theorem pencil_rotate (w : ℂ) : K.rotate.pencil w = K.pencil w := by
  have h : (circlePoint K.rotate.total - circlePoint K.total)⁻¹ =
      -(circlePoint K.total - circlePoint K.rotate.total)⁻¹ := by
    rw [← neg_sub, inv_neg]
  simp only [pencil, base, slope, K.poly_rotate_rotate, K.total_rotate_rotate,
    circlePoint_add_two_pi, h, C_neg]
  ring

/-- The pencil runs through the polynomial of the odd corners. -/
theorem pencil_rotate_total : K.pencil (circlePoint K.rotate.total) = K.rotate.poly := by
  rw [← pencil_rotate, pencil_total]

/-- The slope has smaller degree than the polynomials of the pencil. -/
theorem degree_slope_lt : K.slope.degree < n := by
  rw [slope, ← smul_eq_C_mul]
  refine (degree_smul_le _ _).trans_lt ?_
  have h := degree_sub_lt_left (p := K.poly) (q := K.rotate.poly) (by
    rw [degree_eq_natDegree K.monic_poly.ne_zero, degree_eq_natDegree K.rotate.monic_poly.ne_zero,
      K.natDegree_poly, K.rotate.natDegree_poly]) K.monic_poly.ne_zero (by
    rw [K.monic_poly.leadingCoeff, K.rotate.monic_poly.leadingCoeff])
  rwa [degree_eq_natDegree K.monic_poly.ne_zero, K.natDegree_poly] at h

/-- A member of the pencil is the first polynomial and a multiple of the slope. -/
theorem pencil_eq (w : ℂ) :
    K.pencil w = K.poly + C (w - circlePoint K.total) * K.slope := by
  rw [← K.pencil_total, pencil, pencil, C_sub]
  ring

/-- A multiple of the slope has smaller degree than the polynomial. -/
theorem degree_mul_slope_lt (c : ℂ) : (C c * K.slope).degree < K.poly.degree := by
  rw [← smul_eq_C_mul, degree_eq_natDegree K.monic_poly.ne_zero, K.natDegree_poly]
  exact (degree_smul_le _ _).trans_lt K.degree_slope_lt

/-- The members of the pencil are monic. -/
theorem monic_pencil (w : ℂ) : (K.pencil w).Monic := by
  rw [pencil_eq]
  exact K.monic_poly.add_of_left (K.degree_mul_slope_lt _)

/-- The members of the pencil have degree `n`. -/
theorem natDegree_pencil (w : ℂ) : (K.pencil w).natDegree = n := by
  rw [pencil_eq, natDegree_add_eq_left_of_degree_lt (K.degree_mul_slope_lt _), K.natDegree_poly]

/-- The value of a member of the pencil in terms of the two polynomials of corners. -/
theorem eval_pencil (w ζ : ℂ) :
    (circlePoint K.total - circlePoint K.rotate.total) * (K.pencil w).eval ζ =
      (w - circlePoint K.rotate.total) * K.poly.eval ζ -
        (w - circlePoint K.total) * K.rotate.poly.eval ζ := by
  have h := K.circlePoint_total_ne
  simp only [pencil, base, slope, eval_add, eval_mul, eval_C, eval_sub]
  field_simp
  ring

/-! ### The roots on the circle -/

/-- The product of the sines of half the distances of an angle from the even corners. -/
def sinProd (s : ℝ) : ℝ := ∏ i : Fin n, Real.sin ((s - K.θ (2 * i)) / 2)

/-- The value of the polynomial on the circle. -/
theorem eval_poly_circlePoint (s : ℝ) :
    K.poly.eval (circlePoint s) =
      (2 * I) ^ n * K.sinProd s * circlePoint ((n * s + K.total) / 2) := by
  have h : (n * s + K.total) / 2 = ∑ i : Fin n, (s + K.θ (2 * i)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, total]
    simp
  rw [eval_poly, h, circlePoint_sum, sinProd, ofReal_prod, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [circlePoint_sub, mul_assoc (2 * I), Finset.prod_mul_distrib (f := fun _ => 2 * I)]
  simp

/-- The real function whose zeros are the angles of the roots of a member of the pencil. -/
def sinPencil (φ s : ℝ) : ℝ :=
  Real.sin ((φ - K.rotate.total) / 2) * K.sinProd s -
    Real.sin ((φ - K.total) / 2) * K.rotate.sinProd s

/-- The zeros of the real function give roots. -/
theorem eval_pencil_eq_zero {φ s : ℝ} (h : K.sinPencil φ s = 0) :
    (K.pencil (circlePoint φ)).eval (circlePoint s) = 0 := by
  refine (mul_eq_zero.1 ?_).resolve_left K.circlePoint_total_ne
  have h' : ((Real.sin ((φ - K.rotate.total) / 2) : ℝ) : ℂ) * K.sinProd s -
    (Real.sin ((φ - K.total) / 2) : ℝ) * K.rotate.sinProd s = 0 := by
    exact_mod_cast h
  have e1 : circlePoint ((φ + K.rotate.total) / 2) * circlePoint ((n * s + K.total) / 2) =
      circlePoint ((φ + K.total) / 2) * circlePoint ((n * s + K.rotate.total) / 2) := by
    rw [← circlePoint_add, ← circlePoint_add]
    ring_nf
  rw [eval_pencil, circlePoint_sub, circlePoint_sub, eval_poly_circlePoint, eval_poly_circlePoint]
  linear_combination (2 * I) * (2 * I) ^ n * circlePoint ((φ + K.total) / 2) *
    circlePoint ((n * s + K.rotate.total) / 2) * h' +
    (2 * I) * (2 * I) ^ n * (Real.sin ((φ - K.rotate.total) / 2) : ℂ) * K.sinProd s * e1

/-- A corner is before another one a turn later. -/
theorem lt_add_turn {k l : ℕ} (h : k < l + 2 * n) : K.θ k < K.θ l + 2 * π :=
  K.add_turn l ▸ K.strictMono h

/-- On each side there is a zero of the real function. -/
theorem exists_sinPencil_eq_zero {φ : ℝ} (h0 : K.total ≤ φ) (h1 : φ ≤ K.rotate.total)
    (i : Fin n) : ∃ s ∈ Icc (K.θ (2 * i)) (K.θ (2 * i + 1)), K.sinPencil φ s = 0 := by
  have hc : Continuous (K.sinPencil φ) := by
    unfold sinPencil sinProd
    fun_prop
  have hle : K.θ (2 * i) ≤ K.θ (2 * i + 1) := (K.strictMono (Nat.lt_succ_self _)).le
  have hz0 : K.sinProd (K.θ (2 * i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hz1 : K.rotate.sinProd (K.θ (2 * i + 1)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [rotate])
  have hprod : K.rotate.sinProd (K.θ (2 * i)) * K.sinProd (K.θ (2 * i + 1)) ≤ 0 := by
    rw [sinProd, sinProd, ← Finset.prod_mul_distrib,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Finset.prod_nonneg fun j hj => ?_)
    · rw [show (K.θ (2 * i) - K.rotate.θ (2 * i)) / 2 = -((K.θ (2 * i + 1) - K.θ (2 * i)) / 2) by
        simp only [rotate]; ring, Real.sin_neg]
      nlinarith [sq_nonneg (Real.sin ((K.θ (2 * i + 1) - K.θ (2 * i)) / 2))]
    · have hne : (j : ℕ) ≠ i := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
      have hj' := j.2
      have hi' := i.2
      have hrot : K.rotate.θ (2 * j) = K.θ (2 * j + 1) := rfl
      rw [hrot]
      rcases lt_or_gt_of_ne hne with h | h
      · have a1 := K.strictMono (show 2 * (j : ℕ) + 1 < 2 * i by omega)
        have a2 := K.lt_add_turn (show 2 * (i : ℕ) < 2 * j + 1 + 2 * n by omega)
        have a3 := K.strictMono (show 2 * (j : ℕ) < 2 * i + 1 by omega)
        have a4 := K.lt_add_turn (show 2 * (i : ℕ) + 1 < 2 * j + 2 * n by omega)
        exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      · have a1 := K.strictMono (show 2 * (i : ℕ) < 2 * j + 1 by omega)
        have a2 := K.lt_add_turn (show 2 * (j : ℕ) + 1 < 2 * i + 2 * n by omega)
        have a3 := K.strictMono (show 2 * (i : ℕ) + 1 < 2 * j by omega)
        have a4 := K.lt_add_turn (show 2 * (j : ℕ) < 2 * i + 1 + 2 * n by omega)
        exact mul_nonneg_of_nonpos_of_nonpos
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  have s0 : 0 ≤ Real.sin ((φ - K.total) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [K.total_lt'])
  have s1 : Real.sin ((φ - K.rotate.total) / 2) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [K.total_lt'])
  have hsign : K.sinPencil φ (K.θ (2 * i)) * K.sinPencil φ (K.θ (2 * i + 1)) ≤ 0 := by
    rw [sinPencil, sinPencil, hz0, hz1]
    nlinarith [mul_nonneg (mul_nonneg s0 (neg_nonneg.2 s1)) (neg_nonneg.2 hprod)]
  rcases mul_nonpos_iff.1 hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Icc' hle hc.continuousOn ⟨hb, ha⟩
  · exact intermediate_value_Icc hle hc.continuousOn ⟨ha, hb⟩

/-- Angles on different sides of the same kind give different points. -/
theorem injective_circlePoint {s : Fin n → ℝ}
    (hs : ∀ i : Fin n, s i ∈ Icc (K.θ (2 * i)) (K.θ (2 * i + 1))) :
    Function.Injective fun i => circlePoint (s i) := by
  have key : ∀ i j : Fin n, i < j → circlePoint (s i) ≠ circlePoint (s j) := fun i j h => by
    have hj := j.2
    have a1 := K.strictMono (show 2 * (i : ℕ) + 1 < 2 * j by have := Fin.lt_def.1 h; omega)
    have a2 := K.lt_add_turn (show 2 * (j : ℕ) + 1 < 2 * i + 2 * n by omega)
    exact circlePoint_ne (by linarith [(hs i).2, (hs j).1]) (by linarith [(hs i).1, (hs j).2])
  intro i j h
  rcases lt_trichotomy i j with h' | h' | h'
  exacts [absurd h (key i j h'), h', absurd h.symm (key j i h')]

/-- **The roots on the sides**: a member of the pencil on the first arc has one root on each side
that starts at an even corner. -/
theorem exists_roots_pencil {w : ℂ} (hw : w ∈ arc K.total K.rotate.total) :
    ∃ s : Fin n → ℝ, (∀ i : Fin n, s i ∈ Icc (K.θ (2 * i)) (K.θ (2 * i + 1))) ∧
      (K.pencil w).roots = Finset.univ.val.map fun i => circlePoint (s i) := by
  obtain ⟨φ, hφ, rfl⟩ := hw
  choose s hs h0 using K.exists_sinPencil_eq_zero hφ.1 hφ.2
  refine ⟨s, hs, (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
    ((Multiset.nodup_map_iff_inj_on Finset.univ.nodup).2 fun i _ j _ h =>
      K.injective_circlePoint hs h)).2 fun r hr => ?_) ?_).symm⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hr
    exact (mem_roots (K.monic_pencil _).ne_zero).2 (K.eval_pencil_eq_zero (h0 i))
  · rw [Multiset.card_map]
    simpa [K.natDegree_pencil] using (K.pencil (circlePoint φ)).card_roots'

/-- The roots of the members of the pencil on the circle are on the circle. -/
theorem norm_eq_one_of_eval {w r : ℂ} (hw : ‖w‖ = 1) (hr : (K.pencil w).eval r = 0) :
    ‖r‖ = 1 := by
  have key : ∀ K' : PolygonAngles n, w ∈ arc K'.total K'.rotate.total →
      (K'.pencil w).eval r = 0 → ‖r‖ = 1 := fun K' h h0 => by
    obtain ⟨s, -, hs⟩ := K'.exists_roots_pencil h
    have := (mem_roots (K'.monic_pencil w).ne_zero).2 h0
    rw [hs] at this
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 this
    exact norm_circlePoint _
  obtain ⟨t, ht, rfl⟩ := exists_circlePoint_eq K.total hw
  rcases le_total t K.rotate.total with h | h
  · exact key K ⟨t, ⟨ht.1, h⟩, rfl⟩ hr
  · exact key K.rotate ⟨t, ⟨h, ht.2.le.trans K.total_rotate_rotate.ge⟩, rfl⟩
      ((K.pencil_rotate _).symm ▸ hr)

/-! ### The roots inside -/

/-- The two polynomials of corners have no common zero. -/
theorem eval_poly_ne_zero {r : ℂ} (h : K.poly.eval r = 0) : K.rotate.poly.eval r ≠ 0 := by
  rw [eval_poly, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  rw [eval_poly, Finset.prod_ne_zero_iff]
  intro j _ hj
  have hi' := i.2
  have hj' := j.2
  have he : circlePoint (K.θ (2 * i)) = circlePoint (K.θ (2 * j + 1)) :=
    (sub_eq_zero.1 hi).symm.trans (sub_eq_zero.1 hj)
  rcases Nat.lt_or_ge (2 * j + 1) (2 * i) with h | h
  · exact circlePoint_ne (K.strictMono h) (K.lt_add_turn (by omega)) he.symm
  · exact circlePoint_ne (K.strictMono (show 2 * (i : ℕ) < 2 * j + 1 by omega))
      (K.lt_add_turn (by omega)) he

/-- The slope and the member with product zero have no common zero. -/
theorem eval_slope_ne_zero_of_eval_base {r : ℂ} (h : K.base.eval r = 0) :
    K.slope.eval r ≠ 0 := fun h' => by
  have h0 : ∀ w, (K.pencil w).eval r = 0 := fun w => by simp [pencil, h, h']
  exact K.eval_poly_ne_zero (K.pencil_total ▸ h0 _) (K.pencil_rotate_total ▸ h0 _)

/-- The value of the polynomial at a point and at the point reflected in the circle. -/
theorem eval_poly_reflect {ζ : ℂ} (hζ : ζ ≠ 0) :
    K.poly.eval ζ = (-ζ) ^ n * circlePoint K.total * conj (K.poly.eval (conj ζ)⁻¹) := by
  have hc : (-ζ) ^ n = ∏ _i : Fin n, (-ζ) := by simp
  rw [eval_poly, eval_poly, total, circlePoint_sum, map_prod, hc, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub, map_inv₀, conj_conj, mul_sub, mul_assoc (-ζ) _ (conj _), circlePoint_mul_conj]
  field_simp
  ring

/-- The slope reflected in the circle is the member with product zero. -/
theorem eval_base_reflect {ζ : ℂ} (hζ : ζ ≠ 0) :
    K.base.eval ζ = (-ζ) ^ n * conj (K.slope.eval (conj ζ)⁻¹) := by
  have h := K.circlePoint_total_ne
  have h0 := K.eval_poly_reflect hζ
  have h1 := K.rotate.eval_poly_reflect hζ
  have c0 := circlePoint_mul_conj K.total
  have c1 := circlePoint_mul_conj K.rotate.total
  have h' : conj (circlePoint K.total) - conj (circlePoint K.rotate.total) ≠ 0 := by
    rw [← map_sub]
    exact (_root_.map_ne_zero _).2 h
  simp only [base, slope, eval_mul, eval_C, eval_sub, map_mul, map_inv₀, map_sub]
  rw [h0, h1]
  set x := conj (K.poly.eval (conj ζ)⁻¹)
  set y := conj (K.rotate.poly.eval (conj ζ)⁻¹)
  set a := circlePoint K.total
  set b := circlePoint K.rotate.total
  have e : (a * b * (y - x)) * (conj a - conj b) = (x - y) * (a - b) := by
    linear_combination (b * (y - x)) * c0 - (a * (y - x)) * c1
  field_simp
  linear_combination (-ζ) ^ n * e

/-- The member with product zero reflected in the circle is the slope. -/
theorem eval_slope_reflect {ζ : ℂ} (hζ : ζ ≠ 0) :
    K.slope.eval ζ = (-ζ) ^ n * conj (K.base.eval (conj ζ)⁻¹) := by
  have h := K.eval_base_reflect (ζ := (conj ζ)⁻¹) (inv_ne_zero ((_root_.map_ne_zero _).2 hζ))
  rw [map_inv₀, conj_conj, inv_inv] at h
  rw [h, map_mul, conj_conj, map_pow, map_neg, map_inv₀, conj_conj, ← mul_assoc, ← mul_pow,
    neg_mul_neg, mul_inv_cancel₀ hζ, one_pow, one_mul]

/-- The values at the centre. -/
theorem eval_zero : K.base.eval 0 = 0 ∧ K.slope.eval 0 = (-1) ^ n := by
  have h := K.circlePoint_total_ne
  have h0 : ∀ K' : PolygonAngles n, K'.poly.eval 0 = (-1) ^ n * circlePoint K'.total := fun K' => by
    rw [eval_poly, total, circlePoint_sum]
    simp [Finset.prod_neg]
  simp only [base, slope, eval_mul, eval_C, eval_sub, h0]
  constructor
  · ring
  · field_simp

/-- In the open disc the slope is larger than the member with product zero. -/
theorem norm_eval_base_lt {ζ : ℂ} (hζ : ‖ζ‖ < 1) : ‖K.base.eval ζ‖ < ‖K.slope.eval ζ‖ := by
  set D : ℝ → ℝ := fun t => ‖K.slope.eval (t * ζ)‖ - ‖K.base.eval (t * ζ)‖ with hD
  have hc : Continuous D := by
    have h1 : Continuous fun t : ℝ => (t : ℂ) * ζ := by fun_prop
    exact (K.slope.continuous.comp h1).norm.sub (K.base.continuous.comp h1).norm
  have h0 : 0 < D 0 := by simp [hD, K.eval_zero]
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, D t ≠ 0 := fun t ht h => by
    have ht1 : ‖(t : ℂ) * ζ‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg ζ]
    have hn : ‖K.slope.eval (t * ζ)‖ = ‖K.base.eval (t * ζ)‖ := sub_eq_zero.1 h
    have hs : K.slope.eval (t * ζ) ≠ 0 := fun hs => by
      rw [hs, norm_zero, eq_comm, norm_eq_zero] at hn
      exact K.eval_slope_ne_zero_of_eval_base hn hs
    refine ht1.ne (K.norm_eq_one_of_eval (w := -(K.base.eval (t * ζ) / K.slope.eval (t * ζ))) ?_ ?_)
    · rw [norm_neg, norm_div, hn, div_self]
      rw [← hn]
      exact norm_ne_zero_iff.2 hs
    · simp only [pencil, eval_add, eval_mul, eval_C]
      field_simp
      ring
  by_contra hlt
  have h1 : D 1 ≤ 0 := by simpa [hD] using hlt
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn ⟨h1, h0.le⟩
  exact hne t ht ht0

/-- On the circle the slope and the member with product zero have the same size. -/
theorem norm_eval_base_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ‖K.base.eval ζ‖ = ‖K.slope.eval ζ‖ := by
  have h0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; norm_num)
  have h1 : (conj ζ)⁻¹ = ζ := by
    rw [inv_eq_iff_eq_inv, Complex.inv_def, normSq_eq_norm_sq, hζ]
    simp
  rw [K.eval_base_reflect h0, h1, norm_mul, norm_pow, norm_neg, hζ, one_pow, one_mul,
    Complex.norm_conj]

/-- In the closed disc the slope does not vanish. -/
theorem eval_slope_ne_zero {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : K.slope.eval ζ ≠ 0 := by
  rcases hζ.lt_or_eq with h | h
  · exact norm_pos_iff.1 ((norm_nonneg _).trans_lt (K.norm_eval_base_lt h))
  · intro h0
    have := K.norm_eval_base_eq h
    rw [h0, norm_zero, norm_eq_zero] at this
    exact K.eval_slope_ne_zero_of_eval_base this h0

/-- **The roots inside**: a member of the pencil in the open disc has its roots there. -/
theorem norm_lt_of_eval {w r : ℂ} (hw : ‖w‖ < 1) (hr : (K.pencil w).eval r = 0) : ‖r‖ < 1 := by
  by_contra h
  push Not at h
  have hr0 : r ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h)
  have h' : ‖(conj r)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_conj]
    exact inv_le_one_of_one_le₀ h
  have hle : ‖K.base.eval (conj r)⁻¹‖ ≤ ‖K.slope.eval (conj r)⁻¹‖ :=
    h'.lt_or_eq.elim (fun h => (K.norm_eval_base_lt h).le) fun h => (K.norm_eval_base_eq h).le
  have hle' : ‖K.slope.eval r‖ ≤ ‖K.base.eval r‖ := by
    rw [K.eval_slope_reflect hr0, K.eval_base_reflect hr0, norm_mul, norm_mul, Complex.norm_conj,
      Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have he : K.base.eval r = -(w * K.slope.eval r) := by
    simp only [pencil, eval_add, eval_mul, eval_C] at hr
    linear_combination hr
  have hs : 0 < ‖K.slope.eval r‖ := norm_pos_iff.2 fun h0 =>
    K.eval_slope_ne_zero_of_eval_base (by rw [he, h0]; simp) h0
  rw [he, norm_neg, norm_mul] at hle'
  nlinarith

/-- A member of the pencil in the closed disc has its roots there. -/
theorem norm_le_of_eval {w r : ℂ} (hw : ‖w‖ ≤ 1) (hr : (K.pencil w).eval r = 0) : ‖r‖ ≤ 1 :=
  hw.lt_or_eq.elim (fun h => (K.norm_lt_of_eval h hr).le) fun h => (K.norm_eq_one_of_eval h hr).le

end PolygonAngles

end FurtherProofs.TautFoliation
