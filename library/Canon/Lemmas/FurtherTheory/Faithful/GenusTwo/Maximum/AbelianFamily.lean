/-
The representations near a reducible one that is not central.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Kink
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ModuliChart

/-!
# Representations near a reducible one

Near a reducible representation that is not central every representation of the surface group of
genus two is conjugate to a member of a smooth family with six real parameters, of which the last
two vanish at the reducible ones.

## Main results

* `FurtherTheory.Faithful.Tip.exists_abelianRep`: the family.
* `FurtherTheory.Faithful.Tip.exists_mul_norm_snd_le`: the size of the commutators grows linearly
  with the last two parameters.
-/

open Quaternion Filter Topology Matrix FlatConnection QuantumRep.SUn Metric Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Tip

/-- The part of a quaternion that commutes with an imaginary one. -/
def commutingPart (v q : ℍ[ℝ]) : ℍ[ℝ] := (2⁻¹ : ℝ) • (q + (‖v‖ ^ 2)⁻¹ • (v * q * star v))

section

variable {v : ℍ[ℝ]} (hv : star v = -v) (h0 : v ≠ 0)
include hv h0

theorem commute_commutingPart (q : ℍ[ℝ]) : Commute v (commutingPart v q) := by
  have h1 : v * v = (-(‖v‖ ^ 2) : ℝ) := by
    have h2 := Quaternion.self_mul_star v
    rw [hv, mul_neg, Quaternion.normSq_eq_norm_mul_self] at h2
    rw [← neg_neg (v * v), h2, sq, Quaternion.coe_neg]
  have h3 : (‖v‖ ^ 2)⁻¹ * ‖v‖ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
  rw [Commute, SemiconjBy, commutingPart, hv, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc]
  congr 1
  have h4 : v * (v * q * -v) = ‖v‖ ^ 2 • (q * v) := by
    rw [mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, h1, Quaternion.coe_mul_eq_smul, smul_mul_assoc,
      neg_smul, neg_neg]
  have h5 : v * q * -v * v = ‖v‖ ^ 2 • (v * q) := by
    rw [mul_neg, neg_mul, mul_assoc (v * q), h1, ← Quaternion.coe_commutes,
      Quaternion.coe_mul_eq_smul, neg_smul, neg_neg]
  rw [h4, h5, smul_smul, smul_smul, h3, one_smul, one_smul, add_comm]

omit hv in
theorem norm_sub_commutingPart (q : ℍ[ℝ]) :
    ‖q - commutingPart v q‖ = 2⁻¹ * ‖v‖⁻¹ * ‖q * v - v * q‖ := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h1 : q - commutingPart v q = (2⁻¹ * (‖v‖ ^ 2)⁻¹ : ℝ) • ((q * v - v * q) * star v) := by
    have h2 : q * v * star v = ‖v‖ ^ 2 • q := by
      rw [mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
        ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]
    rw [sub_mul, h2, smul_sub, smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hn), mul_one,
      commutingPart, smul_add, smul_smul, ← sub_sub]
    congr 1
    rw [sub_eq_iff_eq_add, ← add_smul]
    norm_num
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, norm_star]
  field_simp

end

/-- **Conjugating the pairs by square roots changes the size of the commutators** by at most a
factor, near four commuting quaternions that are not all real. -/
theorem exists_norm_commutators_le {a₀ : Quadruple} (hs : IsSlit a₀) (hc : IsCommuting a₀)
    {i : Fin 2 × Fin 2} (h0 : a₀ i - star (a₀ i) ≠ 0) :
    ∃ C, ∀ᶠ a in 𝓝 a₀, ‖commutators a‖ ≤ C * ‖commutators (toRep a)‖ := by
  set V : Quadruple → ℍ[ℝ] := fun b => b i - star (b i) with hV
  have hVc : Continuous V := (continuous_apply i).sub (continuous_apply i).star
  have hVs : ∀ b, star (V b) = -V b := fun b => by simp [hV]
  set P : Quadruple → Quadruple := fun b x => commutingPart (V b) (b x) with hP
  have hVq : ∀ b q, q * V b - V b * q = (2 : ℝ) • (q * b i - b i * q) := fun b q => by
    simp only [hV, Quaternion.star_eq_two_re_sub, mul_sub, sub_mul, ← Quaternion.coe_commutes _ q,
      two_smul]
    abel
  have hbP : ∀ b, V b ≠ 0 → ‖b - P b‖ ≤ ‖V b‖⁻¹ * ‖commutators b‖ := fun b hb =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => by
      refine (norm_sub_commutingPart hb (b x)).trans_le ?_
      rw [hVq, norm_smul, Real.norm_two, mul_comm 2⁻¹, mul_assoc, ← mul_assoc 2⁻¹,
        inv_mul_cancel₀ two_ne_zero, one_mul]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (commutators b) (x, i)) (by positivity)
  have hPa : P a₀ = a₀ := by
    have h1 := hbP a₀ h0
    rw [commutators_eq_zero_iff.2 hc, norm_zero, mul_zero] at h1
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm
  have hPc : ContinuousAt P a₀ := continuousAt_pi.2 fun x => by
    have h1 := hVc.continuousAt (x := a₀)
    have h2 : ContinuousAt (fun b : Quadruple => b x) a₀ := (continuous_apply x).continuousAt
    exact ContinuousAt.const_smul (h2.add (((h1.norm.pow 2).inv₀
      (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))).smul ((h1.mul h2).mul h1.star))) (2⁻¹ : ℝ)
  have hPcomm : ∀ b, V b ≠ 0 → IsCommuting (P b) := fun b hb x y => by
    by_contra hxy
    have h1 := Quaternion.eq_coe_re_of_commute hxy (commute_commutingPart (hVs b) hb (b x))
      (commute_commutingPart (hVs b) hb (b y))
    exact hb (by rw [h1]; simp [hV])
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ :=
    ((contDiffAt_toCone hs).of_le (m := 1) (by simp)).exists_lipschitzOnWith
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := (contDiff_commutators.contDiffAt.of_le (m := 1)
    (by simp) : ContDiffAt ℝ 1 commutators a₀).exists_lipschitzOnWith
  have hT : Tendsto toRep (𝓝 a₀) (𝓝 a₀) := by
    have h1 := (contDiffAt_toRep hs).continuousAt.tendsto
    rwa [hc.toRep_eq hs] at h1
  have hPT : Tendsto P (𝓝 a₀) (𝓝 a₀) := by
    have h1 := hPc.tendsto
    rwa [hPa] at h1
  have h1 : ∀ᶠ b in 𝓝 a₀, ‖V a₀‖ / 2 < ‖V b‖ :=
    hVc.norm.continuousAt.eventually_const_lt (half_lt_self (norm_pos_iff.2 h0))
  refine ⟨K₂ * (K₁ * (‖V a₀‖ / 2)⁻¹), ?_⟩
  filter_upwards [ht₂, (hPT.comp hT).eventually ht₂, hT.eventually ht₁,
    (hPT.comp hT).eventually ht₁, hT.eventually h1, eventually_isSlit hs,
    (hPT.comp hT).eventually (eventually_isSlit hs)] with a h2 h3 h4 h5 h6 h7 h8
  have hb : V (toRep a) ≠ 0 := norm_pos_iff.1 ((by positivity : 0 ≤ ‖V a₀‖ / 2).trans_lt h6)
  have h9 := hL₂.norm_sub_le h2 h3
  have h10 := hL₁.norm_sub_le h4 h5
  simp only [Function.comp_apply] at h8 h9 h10
  rw [commutators_eq_zero_iff.2 (hPcomm _ hb), sub_zero] at h9
  rw [toCone_toRep h7, (hPcomm _ hb).toCone_eq h8] at h10
  refine h9.trans ((mul_le_mul_of_nonneg_left (h10.trans (mul_le_mul_of_nonneg_left
    (hbP _ hb) K₁.2)) K₂.2).trans ?_)
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg _)) K₁.2) K₂.2
  exact inv_anti₀ (by positivity) h6.le

variable {ε c s : Fin 2 × Fin 2 → ℝ} {hε : ∀ x, ε x * ε x = 1} {x₀ : Fin 2 × Fin 2}

theorem abelianFamily_zero : abelianFamily c s 0 = fun x => flat (c x, s x, 0) :=
  funext fun x => by
    rw [abelianFamily, heights_zero]
    simp [arcPoint, side]

/-- The symmetries do not change the size of the commutators. -/
theorem norm_commutators_shift (a : Quadruple) :
    ‖commutators (shift hε x₀ a)‖ = ‖commutators a‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (x₀, x₀)) _ _ fun x => ?_
  have h1 : commutators (shift hε x₀ a) x = (ε x.1 * ε x.2) • commutators a (x + (x₀, x₀)) := by
    show ε x.1 • a (x.1 + x₀) * ε x.2 • a (x.2 + x₀) - ε x.2 • a (x.2 + x₀) * ε x.1 • a (x.1 + x₀) =
      (ε x.1 * ε x.2) • (a (x.1 + x₀) * a (x.2 + x₀) - a (x.2 + x₀) * a (x.1 + x₀))
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (ε x.2), ← smul_sub]
  have h2 : ‖ε x.1 * ε x.2‖ ^ 2 = 1 := by
    rw [Real.norm_eq_abs, sq_abs]
    linear_combination ε x.2 * ε x.2 * hε x.1 + hε x.2
  rw [h1, norm_smul, mul_pow, h2, one_mul, Equiv.coe_addRight]

theorem norm_imaginaryParts_conjQuad {k : ℍ[ℝ]} (hk : ‖k‖ = 1) (a : Quadruple) :
    ‖imaginaryParts (conjQuad k a)‖ = ‖imaginaryParts a‖ := by
  have h1 : ∀ p q, k * p * star k - k * q * star k = k * (p - q) * star k :=
    fun p q => by rw [mul_sub, sub_mul]
  simp only [PiLp.norm_eq_of_L2, imaginaryParts, conjQuad, star_conj, h1, norm_mul, norm_star, hk,
    one_mul, mul_one]

/-- **The commutators grow linearly** with the coordinates that vanish at the reducible
representations. -/
theorem exists_mul_norm_snd_le (hs : 0 < s (0, 0)) (hsl : IsSlit fun x => flat (c x, s x, 0)) :
    ∃ δ > 0, ∀ᶠ y in 𝓝 (0 : AbelianCoord),
      δ * ‖y.2‖ ≤ ‖commutators (toRep (abelianFamily c s y))‖ := by
  set a₀ : Quadruple := fun x => flat (c x, s x, 0) with ha₀
  obtain ⟨C, hC⟩ := exists_norm_commutators_le hsl (i := (0, 0))
    (fun x y => (commute_flat_iff _ _).2 (by simp)) fun h => hs.ne' (by
      simpa [ha₀] using congrArg (·.imI) h)
  have h0 := isRegularCoord_zero (c := c) hs
  have h1 := (contDiffAt_abelianFamily h0).continuousAt.tendsto
  rw [abelianFamily_zero, ← ha₀] at h1
  have h2 : ∀ᶠ y : AbelianCoord in 𝓝 0,
      s (0, 0) / 2 < side (c (0, 0)) (s (0, 0)) (y.1 (0, 0)) 0 :=
    (contDiffAt_firstSide h0).continuousAt.eventually_const_lt
      ((half_lt_self hs).trans_eq (by simp [side]))
  refine ⟨s (0, 0) / 2 / max C 1, by positivity, ?_⟩
  filter_upwards [h1.eventually hC, h2] with y h3 h4
  have h5 : ∀ j, ‖y.2 j‖ * (s (0, 0) / 2) ≤ ‖commutators (abelianFamily c s y)‖ := fun j => by
    have h6 : (commutators (abelianFamily c s y) ((0, 0), (1, j))).imK =
        2 * (side (c (0, 0)) (s (0, 0)) (y.1 (0, 0)) 0 * y.2 j) := by
      fin_cases j <;> simp [commutators, abelianFamily, arcPoint, heights] <;> ring
    have h7 := Quaternion.normSq_eq_norm_mul_self
      (commutators (abelianFamily c s y) ((0, 0), (1, j)))
    rw [Quaternion.normSq_def', h6] at h7
    refine le_trans ?_ (PiLp.norm_apply_le (commutators (abelianFamily c s y)) ((0, 0), (1, j)))
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y.2 j), mul_self_le_mul_self (by positivity) h4.le]
  have h6 : ‖y.2‖ * (s (0, 0) / 2) ≤ ‖commutators (abelianFamily c s y)‖ := by
    rw [← le_div_iff₀ (by positivity)]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
      (le_div_iff₀ (by positivity)).2 (h5 j)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (s (0, 0) / 2),
    mul_comm _ (max C 1)]
  exact h6.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

/-- **The family of representations near a reducible one** that is not central. -/
theorem exists_abelianRep (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1) (hs : 0 < s (0, 0))
    (hsl : IsSlit fun x => flat (c x, s x, 0)) {ρ₀ : Rep}
    (h₀ : quad ρ₀ = shift hε x₀ fun x => flat (c x, s x, 0)) :
    ∃ r > 0, ∃ G : AbelianCoord → Rep, G 0 = ρ₀ ∧ (∀ y ∈ ball (0 : AbelianCoord) r,
      IsRegularCoord c s y ∧ IsSlit (abelianFamily c s y) ∧
        quad (G y) = shift hε x₀ (toRep (abelianFamily c s y))) ∧
      ∀ N ∈ 𝓝 (0 : AbelianCoord), ∀ᶠ m in 𝓝 (Quotient.mk'' ρ₀ : SpecialUnitaryModuli 2 2 0),
        ∃ y ∈ N, Quotient.mk'' (G y) = m := by
  have hτ := isSymmetry_shift hε x₀
  set a₀ : Quadruple := fun x => flat (c x, s x, 0) with ha₀
  have hc : IsCommuting a₀ := fun x y => (commute_flat_iff _ _).2 (by simp)
  have hA0 : abelianFamily c s 0 = a₀ := abelianFamily_zero
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_isRegularCoord
    (c := c) hs).and ((contDiffAt_abelianFamily (isRegularCoord_zero hs)).continuousAt.eventually
      (hA0.symm ▸ eventually_isSlit hsl)))
  have : Nonempty Rep := ⟨ρ₀⟩
  let G : AbelianCoord → Rep := fun y =>
    Function.invFun quad (shift hε x₀ (toRep (abelianFamily c s y)))
  have hG : ∀ y ∈ ball (0 : AbelianCoord) r,
      quad (G y) = shift hε x₀ (toRep (abelianFamily c s y)) := fun y hy => by
    obtain ⟨h1, h2⟩ := hrs y hy
    have h3 : IsUnitary (abelianFamily c s y) := fun x => norm_arcPoint (hcs x) (h1.1 x).le
    exact Function.invFun_eq (exists_quad_eq ((hτ.isUnitary_iff _).2 (h3.toRep h2))
      ((hτ.relator_iff _ (h3.toRep h2)).2
        ((relator_toRep_eq_one_iff h3 h2).2 (altSum_abelianFamily h1))))
  refine ⟨r, hr, G, quad_injective ?_, fun y hy => ⟨(hrs y hy).1, (hrs y hy).2, hG y hy⟩,
    fun N hN => ?_⟩
  · rw [hG 0 (mem_ball_self hr), hA0, hc.toRep_eq hsl, h₀]
  -- the coordinates of a representation
  have h1 : Tendsto (fun ρ => (shift hε x₀).symm (quad ρ)) (𝓝 ρ₀) (𝓝 a₀) := by
    have h2 := ((shift hε x₀).symm.continuous.comp continuous_quad).tendsto ρ₀
    rwa [Function.comp_apply, h₀, (shift hε x₀).symm_apply_apply] at h2
  have h2 : Tendsto (fun ρ => toCone ((shift hε x₀).symm (quad ρ))) (𝓝 ρ₀) (𝓝 a₀) := by
    have h3 := (contDiffAt_toCone hsl).continuousAt.tendsto.comp h1
    rwa [hc.toCone_eq hsl] at h3
  have h4 : ∀ᶠ ρ in 𝓝 ρ₀, ∃ y ∈ N, (Quotient.mk'' (G y) : SpecialUnitaryModuli 2 2 0) =
      Quotient.mk'' ρ := by
    filter_upwards [h2.eventually (eventually_exists_abelianFamily hcs hs
      (inter_mem hN (ball_mem_nhds 0 hr))), h1.eventually (eventually_isSlit hsl)] with ρ h5 h6
    have h7 : IsUnitary ((shift hε x₀).symm (quad ρ)) := (hτ.isUnitary_iff _).1 (by
      rw [(shift hε x₀).apply_symm_apply]; exact isUnitary_quad ρ)
    have h8 : relator ((shift hε x₀).symm (quad ρ)) = 1 := (hτ.relator_iff _ h7).1 (by
      rw [(shift hε x₀).apply_symm_apply]; exact relator_quad ρ)
    obtain ⟨y, hy, k, hk, hyk⟩ := h5 (h7.toCone h6) ((relator_toRep_eq_one_iff (h7.toCone h6)
      h6.toCone).1 (by rwa [toRep_toCone h6]))
    refine ⟨y, hy.1, mk_eq_iff.2 ⟨k, hk, ?_⟩⟩
    rw [hG y hy.2, ← hτ.conjQuad, ← toRep_conjQuad hk, hyk, toRep_toCone h6,
      (shift hε x₀).apply_symm_apply]
  refine mem_of_superset (isOpenQuotientMap_mk.isOpenMap.image_mem_nhds h4) ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact hρ

end FurtherTheory.Faithful.Tip
