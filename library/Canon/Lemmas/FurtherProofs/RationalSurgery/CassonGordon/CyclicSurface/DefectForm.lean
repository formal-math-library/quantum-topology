/-
The Fourier values of the cup form on the defects of the triangulated Fermat surface.
-/
import Canon.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.CassonGordon.CyclicSurface.Shift
import Canon.Lemmas.FurtherProofs.RationalSurgery.SingularCohomology.SphereFactor
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The cup form of the Fermat surface on characters

The cup product of two classes depends on the difference of their defects' positions.  Its value
on the character `(α, β)` is `1 / (1 - β) - 1 / (1 - α)`, imaginary of the sign of `α - β` for
nontrivial `α`, `β` and zero otherwise.  So the rotation has on the classes of degree one the
signature `N - 2 i` on the `i`-th character, `i ≠ 0`, and zero on the trivial one.

## Main definitions

* `Knot.CassonGordon.CyclicSurface.defectForm`: the form on the defects.
* `Knot.CassonGordon.CyclicSurface.eigenSignature`: the signature of a character of the rotation.

## Main results

* `Knot.CassonGordon.CyclicSurface.sum_defectForm_mul`: the Fourier values.
* `Knot.CassonGordon.CyclicSurface.sum_characterSign`: the signs over one character of the
  rotation.
-/

open Set Function AlgebraicTopology FurtherProofs.RationalSurgery.AlgebraicTopology Finset

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon.CyclicSurface

open _root_.Knot.CassonGordon.CyclicSurface

variable {N : ℕ} [NeZero N]

/-- A function with sums zero concentrated at zero. -/
def centredDelta (x : ZMod N) : ℚ := (if x = 0 then 1 else 0) - 1 / N

/-- The values of a centred delta function. -/
theorem centred_single (y q : ZMod N × ZMod N) :
    centred (Pi.single y 1) q = centredDelta (q.1 - y.1) * centredDelta (q.2 - y.2) := by
  obtain ⟨a, c⟩ := q
  obtain ⟨u, v⟩ := y
  simp only [centred, LinearMap.coe_mk, AddHom.coe_mk, centredDelta, sub_eq_zero, Pi.single_apply,
    Prod.mk.injEq]
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  split_ifs <;> ring

/-- The centred delta function convolved with a character. -/
theorem sum_centredDelta_mul (α a : ZMod N) :
    ∑ y, (centredDelta (a - y) : ℂ) * ZMod.stdAddChar (α * y) =
      if α = 0 then 0 else ZMod.stdAddChar (α * a) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h := AddChar.sum_mulShift α (ZMod.isPrimitive_stdAddChar N)
  simp only [mul_comm _ α, ZMod.card] at h
  simp only [centredDelta, sub_eq_zero, Rat.cast_sub, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one,
    Rat.cast_zero, Rat.cast_div, Rat.cast_natCast, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, h]
  split_ifs with h0
  · simp [h0, hN]
  · simp

omit [NeZero N] in
/-- The shift moves the position of a delta function. -/
theorem single_comp_shift (v : ZMod N × ZMod N) (u w : ZMod N) :
    Pi.single v (1 : ℚ) ∘ shift u w = Pi.single (v - (u, w)) 1 := by
  funext q
  simp only [comp_apply, Pi.single_apply, shift, Equiv.prodCongr_apply, Prod.map,
    Equiv.coe_addRight, eq_sub_iff_add_eq]
  exact if_congr ⟨fun h => h, fun h => h⟩ rfl rfl

variable [Fact (1 < N)]

/-- The cup product of the classes with given defects. -/
def defectForm : LinearMap.BilinForm ℚ (ZMod N × ZMod N → ℚ) :=
  ((cupProductB (LinearMap.mul ℚ ℚ) (p := 1) (q := 1)).compl₁₂ classOf classOf).compr₂
    totalDegree

/-- Translations keep the form. -/
theorem defectForm_comp_shift (D E : ZMod N × ZMod N → ℚ) (u w : ZMod N) :
    defectForm (D ∘ shift u w) (E ∘ shift u w) = defectForm D E := by
  show totalDegree (cupProductB (LinearMap.mul ℚ ℚ) (classOf (D ∘ shift u w))
    (classOf (E ∘ shift u w))) = totalDegree (cupProductB (LinearMap.mul ℚ ℚ) (classOf D)
      (classOf E))
  rw [← map_translate_classOf, ← map_translate_classOf, ← singularCohomologyB.map_cupProductB,
    eq_totalDegree_smul_topClass (cupProductB (LinearMap.mul ℚ ℚ) (classOf D) (classOf E)),
    map_smul, map_translate_topClass, ← eq_totalDegree_smul_topClass]

/-- The form depends on the difference of the positions. -/
theorem defectForm_single (u v : ZMod N × ZMod N) :
    defectForm (Pi.single u 1) (Pi.single v 1) =
      defectForm (Pi.single (0 : ZMod N × ZMod N) 1) (Pi.single (v - u) 1) := by
  rw [← defectForm_comp_shift (Pi.single u 1) (Pi.single v 1) u.1 u.2, single_comp_shift,
    single_comp_shift, Prod.mk.eta, sub_self]

/-- Abel summation against a character. -/
theorem sum_cumulative_mul {g : ZMod N → ℚ} (hg : ∑ x, g x = 0) (u β : ZMod N) :
    (1 - ZMod.stdAddChar β) * ∑ c, (cumulative g (u - c) : ℂ) * ZMod.stdAddChar (β * c) =
      ∑ c, (g (u - c) : ℂ) * ZMod.stdAddChar (β * c) := by
  have h : ZMod.stdAddChar β * ∑ c, (cumulative g (u - c) : ℂ) * ZMod.stdAddChar (β * c) =
      ∑ c, (cumulative g (u - c + 1) : ℂ) * ZMod.stdAddChar (β * c) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun c => ?_
    rw [Equiv.coe_addRight, mul_add, mul_one, AddChar.map_add_eq_mul,
      show u - (c + 1) + 1 = u - c by ring]
    ring
  rw [sub_mul, one_mul, h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by
    rw [← sub_mul, ← Rat.cast_sub, cumulative_sub_cumulative hg]

/-- **The Fourier value of the form.** -/
def fourierFactor (α β : ZMod N) : ℂ :=
  if α = 0 ∨ β = 0 then 0 else (1 - ZMod.stdAddChar β)⁻¹ - (1 - ZMod.stdAddChar α)⁻¹

/-- **The form against a character.** -/
theorem sum_defectForm_mul (α β : ZMod N) :
    ∑ y, (defectForm (Pi.single (0 : ZMod N × ZMod N) 1) (Pi.single y 1) : ℂ) *
      ZMod.stdAddChar (α * y.1 + β * y.2) = fourierFactor α β := by
  set o : ZMod N → ZMod N → ℚ := fun a c => ofDefect (centred (Pi.single 0 1)) 0 a c
  have hform : ∀ y : ZMod N × ZMod N,
      defectForm (Pi.single (0 : ZMod N × ZMod N) 1) (Pi.single y 1) =
        ∑ a, ∑ c, o a c * (centredDelta (a - y.1) * centredDelta (c - y.2)) := fun y => by
    show totalDegree (cupProductB (LinearMap.mul ℚ ℚ) (classOf _) (classOf _)) = _
    rw [totalDegree_classOf_cup]
    simp only [centred_single, o]
  have hsum : ∑ y, (defectForm (Pi.single (0 : ZMod N × ZMod N) 1) (Pi.single y 1) : ℂ) *
      ZMod.stdAddChar (α * y.1 + β * y.2) =
      ∑ a, ∑ c, (o a c : ℂ) * ((∑ y, (centredDelta (a - y) : ℂ) * ZMod.stdAddChar (α * y)) *
        ∑ y, (centredDelta (c - y) : ℂ) * ZMod.stdAddChar (β * y)) := by
    simp only [hform, Rat.cast_sum, Rat.cast_mul, AddChar.map_add_eq_mul, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hsum]
  simp only [sum_centredDelta_mul]
  by_cases h : α = 0 ∨ β = 0
  · rw [fourierFactor, if_pos h]
    rcases h with rfl | rfl <;> simp
  obtain ⟨hα, hβ⟩ := not_or.1 h
  simp only [if_neg hα, if_neg hβ, fourierFactor, if_neg h]
  -- the two halves of the numbers on the edges of the first kind
  let d : ZMod N → ℚ := centredDelta
  have hd : ∑ x, d x = 0 := by
    simp [d, centredDelta, Finset.sum_sub_distrib, NeZero.ne N]
  have hd1 : ∀ γ : ZMod N, γ ≠ 0 → ∑ x, (d x : ℂ) * ZMod.stdAddChar (γ * x) = 1 := fun γ hγ => by
    have h1 := sum_centredDelta_mul (-γ) (0 : ZMod N)
    rw [if_neg (neg_ne_zero.2 hγ), mul_zero, AddChar.map_zero_eq_one] at h1
    rw [← h1]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by
      simp only [Equiv.neg_apply, d, zero_sub, neg_neg, neg_mul_neg]
  have hhalf : ∀ (γ δ : ZMod N), γ ≠ 0 → δ ≠ 0 →
      ∑ a, ∑ c, (cumulative (fun m => d a * d (-a - m)) (-a - c) : ℂ) *
        (ZMod.stdAddChar (γ * a) * ZMod.stdAddChar (δ * c)) = (1 - ZMod.stdAddChar δ)⁻¹ := by
    intro γ δ hγ hδ
    have hne : (1 : ℂ) - ZMod.stdAddChar δ ≠ 0 := sub_ne_zero.2 fun e => hδ
      (ZMod.injective_stdAddChar (by rw [← e, AddChar.map_zero_eq_one]))
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_comm, Finset.mul_sum]
    have hrow : ∀ a : ZMod N, (1 - ZMod.stdAddChar δ) *
        ∑ c, (cumulative (fun m => d a * d (-a - m)) (-a - c) : ℂ) *
          (ZMod.stdAddChar (γ * a) * ZMod.stdAddChar (δ * c)) =
        (d a : ℂ) * ZMod.stdAddChar (γ * a) * ∑ c, (d c : ℂ) * ZMod.stdAddChar (δ * c) := by
      intro a
      have h1 := sum_cumulative_mul (g := fun m => d a * d (-a - m)) (by
        rw [← Finset.mul_sum, Fintype.sum_equiv (Equiv.subLeft (-a)) (fun m => d (-a - m)) d
          fun m => rfl, hd, mul_zero]) (-a) δ
      simp only [sub_sub_cancel, Rat.cast_mul] at h1
      simp only [← mul_assoc, mul_right_comm _ (ZMod.stdAddChar (γ * a) : ℂ), ← Finset.sum_mul]
      simp only [mul_assoc]
      rw [← mul_assoc, h1]
      simp only [mul_assoc, ← Finset.mul_sum]
    simp only [hrow, hd1 δ hδ, mul_one, hd1 γ hγ]
  have ho : ∀ a c, o a c = cumulative (fun m => d a * d (-a - m)) (-a - c) -
      cumulative (fun m => d c * d (-c - m)) (-c - a) := fun a c => by
    simp only [o, ofDefect, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, centred_single,
      Prod.fst_zero, Prod.snd_zero, sub_zero, d]
    exact congrArg₂ (· - ·) rfl (congrArg₂ (fun g n => cumulative g n)
      (funext fun m => mul_comm _ _) (by ring))
  simp only [ho, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, hhalf α β hα hβ]
  rw [Finset.sum_comm, ← hhalf β α hβ hα]
  exact congrArg _ (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring)

omit [Fact (1 < N)] in
/-- The inverse of one minus a root of unity. -/
theorem inv_one_sub_stdAddChar {α : ZMod N} (hα : α ≠ 0) :
    let x := Real.pi * α.val / N
    0 < Real.sin x ∧ ((1 - ZMod.stdAddChar α)⁻¹ : ℂ).re = 1 / 2 ∧
      ((1 - ZMod.stdAddChar α)⁻¹ : ℂ).im = Real.cos x / (2 * Real.sin x) := by
  intro x
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hv : (0 : ℝ) < α.val := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => hα (by
    rw [← ZMod.natCast_zmod_val α, e, Nat.cast_zero]))
  have hlt : (α.val : ℝ) < N := Nat.cast_lt.2 (ZMod.val_lt α)
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [div_lt_iff₀ hN]
    exact mul_lt_mul_of_pos_left hlt Real.pi_pos)
  have he : ZMod.stdAddChar α = Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val α, ← Int.cast_natCast, ZMod.stdAddChar_coe]
    simp only [x]
    push_cast
    ring_nf
  have hre : (ZMod.stdAddChar α).re = Real.cos (2 * x) := by
    rw [he, Complex.exp_ofReal_mul_I_re]
  have him : (ZMod.stdAddChar α).im = Real.sin (2 * x) := by
    rw [he, Complex.exp_ofReal_mul_I_im]
  have hn : Complex.normSq (1 - ZMod.stdAddChar α) = 4 * Real.sin x ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him, Complex.one_re,
      Complex.one_im, Real.cos_two_mul, Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq x]
  refine ⟨hs, ?_, ?_⟩
  · rw [Complex.inv_re, hn, Complex.sub_re, hre, Complex.one_re, Real.cos_two_mul']
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq x]
  · rw [Complex.inv_im, hn, Complex.sub_im, him, Complex.one_im, Real.sin_two_mul]
    field_simp
    ring

/-- The sign of the Fourier value of the form. -/
def characterSign (α β : ZMod N) : ℤ :=
  if α = 0 ∨ β = 0 then 0 else (SignType.sign ((α.val : ℤ) - β.val) : SignType)

omit [Fact (1 < N)] in
/-- **The Fourier value is imaginary of the sign `α - β`.** -/
theorem sign_im_fourierFactor (α β : ZMod N) :
    (fourierFactor α β).re = 0 ∧
      ((SignType.sign (fourierFactor α β).im : SignType) : ℤ) = characterSign α β := by
  by_cases h : α = 0 ∨ β = 0
  · simp [fourierFactor, characterSign, h]
  obtain ⟨hα, hβ⟩ := not_or.1 h
  obtain ⟨ha, ha1, ha2⟩ := inv_one_sub_stdAddChar hα
  obtain ⟨hb, hb1, hb2⟩ := inv_one_sub_stdAddChar hβ
  rw [fourierFactor, if_neg h, characterSign, if_neg h, Complex.sub_re, Complex.sub_im, ha1, hb1,
    ha2, hb2, sub_self]
  refine ⟨rfl, ?_⟩
  set x := Real.pi * α.val / N
  set y := Real.pi * β.val / N
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsub : Real.cos y / (2 * Real.sin y) - Real.cos x / (2 * Real.sin x) =
      (2 * Real.sin x * Real.sin y)⁻¹ * Real.sin (x - y) := by
    rw [Real.sin_sub]
    field_simp
  rw [hsub, sign_mul, sign_pos (by positivity), one_mul]
  have hd : ∀ u v : ℕ, u < N → v < u → 0 < Real.sin (Real.pi * u / N - Real.pi * v / N) := by
    intro u v hu hvu
    rw [← sub_div, ← mul_sub]
    have h1 : (0 : ℝ) < (u : ℝ) - v := sub_pos.2 (Nat.cast_lt.2 hvu)
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hN]
    refine mul_lt_mul_of_pos_left ?_ Real.pi_pos
    have := (Nat.cast_lt (α := ℝ)).2 hu
    linarith [Nat.cast_nonneg (α := ℝ) v]
  rcases lt_trichotomy α.val β.val with hlt | heq | hgt
  · have h1 := hd _ _ (ZMod.val_lt β) hlt
    rw [← neg_sub y x, Real.sin_neg, sign_neg (neg_lt_zero.2 h1), sign_neg (by omega)]
  · simp [x, y, heq]
  · rw [sign_pos (hd _ _ (ZMod.val_lt α) hgt), sign_pos (by omega)]

/-- The signature of the `i`-th character of the rotation on the classes of degree one. -/
def eigenSignature (i : ZMod N) : ℤ := if i = 0 then 0 else (N : ℤ) - 2 * i.val

omit [Fact (1 < N)] in
/-- **The signs over one character of the rotation.** -/
theorem sum_characterSign (i : ZMod N) : ∑ β, characterSign (i + β) β = eigenSignature i := by
  rw [eigenSignature]
  split_ifs with hi
  · subst hi
    simp [characterSign]
  set a := i.val with ha
  have hapos : 0 < a := Nat.pos_of_ne_zero fun e => hi (by
    rw [← ZMod.natCast_zmod_val i, ← ha, e, Nat.cast_zero])
  have han : a < N := ZMod.val_lt i
  have hval : ∀ β, characterSign (i + β) β =
      (fun v : ℕ => if v = 0 ∨ v = N - a then (0 : ℤ) else if v < N - a then 1 else -1) β.val := by
    intro β
    have hv := ZMod.val_lt β
    have hadd := ZMod.val_add i β
    rw [← ha] at hadd
    simp only [characterSign]
    simp only [← ZMod.val_eq_zero]
    rw [hadd]
    rcases lt_or_ge (a + β.val) N with h | h
    · rw [Nat.mod_eq_of_lt h]
      split_ifs <;> first | rfl | omega | (rw [sign_pos (by omega)]; rfl)
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> first | rfl | omega | (rw [sign_neg (by omega)]; rfl)
  let g : ℕ → ℤ := fun v => if v = 0 ∨ v = N - a then 0 else if v < N - a then 1 else -1
  have htr : ∑ β : ZMod N, g β.val = ∑ v ∈ Finset.range N, g v :=
    Finset.sum_nbij' ZMod.val (fun m => (m : ZMod N))
      (fun x _ => Finset.mem_range.2 (ZMod.val_lt x)) (fun m _ => Finset.mem_univ _)
      (fun x _ => ZMod.natCast_zmod_val x)
      (fun m hm => ZMod.val_cast_of_lt (Finset.mem_range.1 hm)) fun x _ => rfl
  rw [Finset.sum_congr rfl fun β _ => hval β, htr,
    ← Finset.sum_range_add_sum_Ico g (Nat.sub_le N a),
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.sum_eq_sum_Ico_succ_bot (a := N - a) (by omega)]
  have h1 : ∀ v ∈ Finset.Ico (0 + 1) (N - a), g v = 1 := fun v hv => by
    rw [Finset.mem_Ico] at hv
    simp only [g]
    rw [if_neg (by omega), if_pos hv.2]
  have h2 : ∀ v ∈ Finset.Ico (N - a + 1) N, g v = -1 := fun v hv => by
    rw [Finset.mem_Ico] at hv
    simp only [g]
    rw [if_neg (by omega), if_neg (by omega)]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, show g 0 = 0 from if_pos (Or.inl rfl),
    show g (N - a) = 0 from if_pos (Or.inr rfl)]
  simp
  omega

end FurtherProofs.RationalSurgery.Knot.CassonGordon.CyclicSurface
