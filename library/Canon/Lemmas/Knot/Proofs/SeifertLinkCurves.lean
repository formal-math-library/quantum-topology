/-
The Seifert links of the 3-sphere as curves on the Clifford torus.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.MoveFibres

/-!
# Seifert links as curves on the Clifford torus

On the torus `|z₁| = |z₂|` of the 3-sphere the equation `z₁ ^ p = z₂ ^ q` between the directions of
`z₁` and `z₂` has solutions for all signs of `p` and `q`.  The link `S(p, q | X)` is the union of
these curves and of the circles named by `X`, for coprime `p` and `q` the curve
`z ↦ (z ^ q, z ^ p)/√2` and these circles.

## Main results

* `Knot.ambientIsotopic_seifertLink`
* `Knot.ambientIsotopic_seifertLink_of_isCoprime`
-/

open Set

noncomputable section

namespace Knot

/-- The powers of the primitive `k`-th root of unity on the circle. -/
private theorem coe_exp_two_pi_mul_div (k j : ℕ) :
    (Circle.exp (2 * Real.pi * j / k) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / k) ^ j := by
  rw [Circle.coe_exp, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- **Seifert links on the Clifford torus.**  For non-zero `p` and `q` of any signs the link
`S(p, q | X)` is ambient isotopic to the union of the curves `u ^ p = v ^ q` on the torus of the
points `(u, v)/√2`, `|u| = |v| = 1`, and of the circles `z₂ = 0`, if `0 ∈ X`, and `z₁ = 0`, if
`1 ∈ X`. -/
theorem ambientIsotopic_seifertLink {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (X : Set (Fin 2)) :
    AmbientIsotopic (seifertLink p q X)
      ({x | ∃ u v : Circle, u ^ p = v ^ q ∧ (⟨x.1 0, x.1 1⟩ : ℂ) = u / (√2 : ℝ) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = v / (√2 : ℝ)} ∪
        {x | 0 ∈ X ∧ x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | 1 ∈ X ∧ x.1 0 = 0 ∧ x.1 1 = 0}) := by
  obtain ⟨b, hb⟩ := Int.gcd_dvd_left p q
  obtain ⟨a, ha⟩ := Int.gcd_dvd_right p q
  have hk : 0 < Int.gcd p q := Int.gcd_pos_of_ne_zero_left q hp
  generalize Int.gcd p q = k at ha hb hk
  subst ha hb
  have hζ := Complex.isPrimitiveRoot_exp k hk.ne'
  obtain ⟨r₀, hr₀, h⟩ := exists_seifertLink_eq_fibreUnion (right_ne_zero_of_mul hq)
    (right_ne_zero_of_mul hp) hk X
  have hs : (0 : ℝ) < √2 := by positivity
  have hs' : (√2 : ℝ)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have hs₁ : (√2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))
  let r : unitInterval := ⟨(√2)⁻¹, (inv_pos.2 hs).le, hs₁.le⟩
  have hr : r ≠ 0 ∧ r ≠ 1 := ⟨fun h => (inv_pos.2 hs).ne' (congrArg Subtype.val h),
    fun h => hs₁.ne (congrArg Subtype.val h)⟩
  have key := ambientIsotopic_fibreUnion_of_angles a b (fun _ : Fin k => r₀) (fun _ => r)
    (fun _ => hr₀) (fun _ => hr) (fun j => Circle.exp (2 * Real.pi * (j : ℕ) / k))
    (fun i j hij => Fin.ext (hζ.pow_inj i.2 j.2 (by
      rw [← coe_exp_two_pi_mul_div, ← coe_exp_two_pi_mul_div]
      exact congrArg Subtype.val hij))) X
  rw [← h] at key
  refine (congrArg (AmbientIsotopic _) ?_).mp key
  have hr₁ : √(1 - (r : ℝ) ^ 2) = (√2)⁻¹ := by
    rw [show 1 - (r : ℝ) ^ 2 = (√2)⁻¹ ^ 2 by change 1 - (√2)⁻¹ ^ 2 = _; rw [hs']; norm_num,
      Real.sqrt_sq (inv_pos.2 hs).le]
  ext y
  obtain ⟨⟨t, u, v⟩, rfl⟩ := surjective_joinPoint y
  rw [joinPoint_mem_fibreUnion_iff (by rintro _ ⟨j, rfl⟩; exact hr), mem_union, mem_union, or_assoc]
  refine or_congr ?_ (joinPoint_axes X _).symm
  simp only [mem_ofPred_eq, coord_one_joinPoint, coord_two_joinPoint]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨rfl, hj⟩ := Prod.ext_iff.1 hj
    refine ⟨u, v, ?_, by rw [mul_comm, div_eq_mul_inv, ← Complex.ofReal_inv],
      by rw [hr₁, mul_comm, div_eq_mul_inv, ← Complex.ofReal_inv]⟩
    have hj₁ : (u ^ b / v ^ a) ^ k = 1 := by
      rw [show u ^ b / v ^ a = Circle.exp (2 * Real.pi * (j : ℕ) / k) from hj.symm]
      exact Subtype.ext (by
        rw [Circle.coe_pow, coe_exp_two_pi_mul_div, ← pow_mul, mul_comm (j : ℕ), pow_mul,
          hζ.pow_eq_one, one_pow, Circle.coe_one])
    rwa [div_pow, div_eq_one, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm b,
      mul_comm a] at hj₁
  · rintro ⟨u', v', huv, hu, hv⟩
    have ht : t = r := Subtype.ext (by
      have h₁ := congrArg norm hu
      rwa [norm_mul, norm_div, Circle.norm_coe, Circle.norm_coe, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg t.2.1, Real.norm_of_nonneg hs.le, one_div] at h₁)
    subst ht
    have hs₂ : ((√2)⁻¹ : ℝ) ≠ 0 := (inv_pos.2 hs).ne'
    obtain rfl : u = u' := Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs₂)
      (hu.trans (by rw [div_eq_mul_inv, mul_comm, Complex.ofReal_inv])))
    rw [hr₁] at hv
    obtain rfl : v = v' := Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs₂)
      (hv.trans (by rw [div_eq_mul_inv, mul_comm, Complex.ofReal_inv])))
    have hj₁ : ((u ^ b / v ^ a : Circle) : ℂ) ^ k = 1 := by
      rw [← Circle.coe_pow, div_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        mul_comm b, mul_comm a, huv, div_self', Circle.coe_one]
    have : NeZero k := ⟨hk.ne'⟩
    obtain ⟨j, hj, h₂⟩ := hζ.eq_pow_of_pow_eq_one hj₁
    exact ⟨⟨j, hj⟩, Prod.ext rfl (Subtype.ext ((coe_exp_two_pi_mul_div k j).trans h₂))⟩

/-- For coprime non-zero `p` and `q` the link `S(p, q | X)` is ambient isotopic to the union of the
torus knot `z ↦ (z ^ q, z ^ p)/√2` and of the circles `z₂ = 0`, if `0 ∈ X`, and `z₁ = 0`, if
`1 ∈ X`. -/
theorem ambientIsotopic_seifertLink_of_isCoprime {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : IsCoprime p q) (X : Set (Fin 2)) :
    AmbientIsotopic (seifertLink p q X)
      ({x | ∃ z : Circle, (⟨x.1 0, x.1 1⟩ : ℂ) = (z : ℂ) ^ q / (√2 : ℝ) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = (z : ℂ) ^ p / (√2 : ℝ)} ∪
        {x | 0 ∈ X ∧ x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | 1 ∈ X ∧ x.1 0 = 0 ∧ x.1 1 = 0}) := by
  refine (congrArg (AmbientIsotopic _) (congrArg (· ∪ _) (congrArg (· ∪ _) ?_))).mp
    (ambientIsotopic_seifertLink hp hq X)
  ext x
  constructor
  · rintro ⟨u, v, huv, hu, hv⟩
    obtain ⟨s, t, hst⟩ := hpq
    refine ⟨u ^ t * v ^ s, ?_, ?_⟩
    · rw [hu, ← Circle.coe_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm s q, zpow_mul _ q s,
        ← huv, ← zpow_mul, ← zpow_add, show t * q + p * s = 1 by linarith, zpow_one]
    · rw [hv, ← Circle.coe_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm t p, zpow_mul _ p t,
        huv, ← zpow_mul, ← zpow_add, show q * t + s * p = 1 by linarith, zpow_one]
  · rintro ⟨z, h₁, h₂⟩
    exact ⟨z ^ q, z ^ p, by rw [← zpow_mul, ← zpow_mul, mul_comm], by rw [h₁, Circle.coe_zpow],
      by rw [h₂, Circle.coe_zpow]⟩

end Knot
