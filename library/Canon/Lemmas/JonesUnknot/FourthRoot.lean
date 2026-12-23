/-
The linking number of a link with two components and the Jones polynomial of an unlink.
-/
import Canon.Lemmas.LinkPoly.JonesAtOne
import Canon.Lemmas.LinkPoly.JonesUnique

/-!
# Links with two components whose Jones polynomial is that of the unlink, up to a unit

Let `x` be a complex number with `x ^ 4 = -1`.  The value of the Jones polynomial of a link at
`t ^ (1 / 2) = x` is real, since its complex conjugate satisfies the same skein relation.  If the
Jones polynomial of a link with two components is a unit times `t ^ (1 / 2) + t ^ (-1 / 2)`, then
its value and its derivative at `t = 1` show that the unit is `-t ^ (3 l / 2)`, where `l` is the
linking number, and the value at `x` is real only if `l` is divisible by four.

## Main results

* `JonesUnknot.star_jonesAt_eq`: the value of the Jones polynomial at `x` is real.
* `JonesUnknot.four_dvd_linkingNumber`: the linking number of such a link is divisible by four.
-/

open scoped Manifold

open Diagram LaurentPolynomial LinkPoly

namespace JonesUnknot

/-- The value of the Jones polynomial of a link at a complex number `x` with `x ^ 4 = -1` is
real. -/
theorem star_jonesAt_eq {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {P : PD}
    {o : P.Orientation} (h : P.IsDiagramOf o L) {x : ℂˣ} (hx : (x : ℂ) ^ 4 = -1) :
    star (jonesAt x P o) = jonesAt x P o := by
  have h1 : ((x⁻¹ : ℂˣ) : ℂ) = star (x : ℂ) := by
    rw [Units.val_inv_eq_inv_val]
    refine Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (n := 8) ?_ (by norm_num))
    linear_combination ((x : ℂ) ^ 4 - 1) * hx
  have h2 : ((x⁻¹ : ℂˣ) : ℂ) ^ 2 = -(x : ℂ) ^ 2 := by
    rw [Units.val_inv_eq_inv_val, inv_pow]
    exact inv_eq_of_mul_eq_one_left (by linear_combination -hx)
  choose D q hD using fun (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) =>
    PD.exists_isDiagramOf_link L
  have hi (n : ℕ) (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (hL : L.IsotopicB L') : jonesAt x (D n L) (q n L) = jonesAt x (D n L') (q n L') :=
    jonesAt_eq_of_isDiagramOf x ((hD n L).of_isotopic hL) (hD n L')
  have hs {V W Z : ℂ} (h : ((x⁻¹ : ℂˣ) : ℂ) ^ 2 * V - (x : ℂ) ^ 2 * W =
      ((x : ℂ) - ((x⁻¹ : ℂˣ) : ℂ)) * Z) : ((x⁻¹ : ℂˣ) : ℂ) ^ 2 * star V - (x : ℂ) ^ 2 * star W =
      ((x : ℂ) - ((x⁻¹ : ℂˣ) : ℂ)) * star Z := by
    have h3 := congrArg star h
    simp only [star_sub, star_mul', star_pow, h1, star_star] at h3
    rw [← h1, h2] at h3
    rw [h2]
    linear_combination -h3
  have hd (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) {Q : PD}
      {r : Q.Orientation} (hQ : Q.IsDiagramOf r L) :
      jonesAt x (D n L) (q n L) = jonesAt x Q r := jonesAt_eq_of_isDiagramOf x (hD n L) hQ
  have key := Knot.skein_unique (x⁻¹ ^ 2).isUnit (x ^ 2).isUnit
    (z := (x : ℂ) - ((x⁻¹ : ℂˣ) : ℂ)) (IsRegular.of_ne_zero fun h0 => pow_ne_zero 2 x.ne_zero
      (by linear_combination h2 / 2 + ((x : ℂ) + ((x⁻¹ : ℂˣ) : ℂ)) / 2 * h0)).left
    (F := fun n L => jonesAt x (D n L) (q n L)) (G := fun n L => star (jonesAt x (D n L) (q n L)))
    hi (fun n L L' hL => congrArg star (hi n L L' hL))
    (fun n m Lp Lm L0 P M Z hT hP hM hZ => by
      rw [hd n Lp hP, hd n Lm hM, hd m L0 hZ]
      exact jonesAt_skein x hT)
    (fun n m Lp Lm L0 P M Z hT hP hM hZ => by
      rw [hd n Lp hP, hd n Lm hM, hd m L0 hZ]
      exact hs (jonesAt_skein x hT)) (by
      rw [← eval₂_jones (Int.castRingHom ℂ), jones_eq_one_of_isDiagramOf_unknot (hD 0 Knot.unknot)]
      simp) n L
  rw [jonesAt_eq_of_isDiagramOf x h (hD n L), ← key]

/-- If the Jones polynomial of a link with two components is `c T ^ a (T + T⁻¹)`, where
`T = t ^ (1 / 2)`, then the linking number of the two components is divisible by four. -/
theorem four_dvd_linkingNumber {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} {P : PD}
    {o : P.Orientation} (h : P.IsDiagramOf o M) {c a : ℤ}
    (hj : jones P o = C c * T a * (T 1 + T (-1))) : 4 ∣ M.linkingNumber 0 1 := by
  classical
  have hn : P.numComponentsB = 2 := h.numComponents_eq
  have hc : c = -1 := by
    have h1 := congrArg (eval₂ (Int.castRingHom ℤ) (1 : ℤˣ)) hj
    rw [eval₂_jones, jonesAt_one P o (by omega), hn] at h1
    simp at h1
    omega
  have ha : a = 3 * M.linkingNumber 0 1 := by
    have h1 := two_mul_sum_coeff_jones P o (by omega)
    rw [← snd_eval₂_dualUnit, h.sum_sign_mixed_eq, hn, hj, hc, mul_add, mul_assoc, mul_assoc,
      ← T_add, ← T_add, map_add, eval₂_C_mul_T, eval₂_C_mul_T] at h1
    simp [Knot.Link.totalLinkingNumber, Fin.sum_univ_two, snd_dualUnit_zpow] at h1
    omega
  have hr := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  set x : ℂˣ := Units.mk0 _ (hr.ne_zero (by norm_num))
  have hx4 : (x : ℂ) ^ 4 = -1 :=
    (hr.pow (by norm_num) (show 8 = 4 * 2 by norm_num)).eq_neg_one_of_two_right
  have h1 := star_jonesAt_eq (n := 1) h hx4
  rw [← eval₂_jones (Int.castRingHom ℂ), hj, hc] at h1
  simp [eval₂_T] at h1
  have h2 : starRingEnd ℂ x = (x : ℂ)⁻¹ :=
    (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hr.pow_eq_one (by norm_num))).symm
  have h3 : (x : ℂ) + (x : ℂ)⁻¹ ≠ 0 := fun h0 => by
    have h4 : (x : ℂ) ^ 2 + 1 = 0 := by
      linear_combination (x : ℂ) * h0 - mul_inv_cancel₀ x.ne_zero
    norm_num [show (x : ℂ) ^ 4 = 1 by linear_combination ((x : ℂ) ^ 2 - 1) * h4] at hx4
  rw [h2, inv_inv, add_comm, inv_zpow'] at h1
  have h4 : (x : ℂ) ^ (a + a) = 1 := by
    rw [zpow_add₀ x.ne_zero]
    nth_rw 1 [← mul_left_cancel₀ h3 h1]
    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero a x.ne_zero)]
  have h5 := (hr.zpow_eq_one_iff_dvd (a + a)).1 h4
  omega

end JonesUnknot
