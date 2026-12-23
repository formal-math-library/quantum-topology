/-
The strands of a cable with a further pair and the arc between the two new ones.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Strands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A further pair of strands

A cable with a further pair has the old strands and the two new ones, at the ends of the arc of
the annulus born along the component.

## Main definitions and results

* `Lasagna.Strand.newPos`, `Lasagna.Strand.newNeg`: the two strands of `Strand.born`.
* `Lasagna.Strand.old_or_new`: there are no others.
* `Lasagna.contDiff_bornArc`, `Lasagna.bornArc_ends`, `Lasagna.bornArc_re`, `Lasagna.deriv_bornArc_half_re`: the arc.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Lasagna

variable {m : ℕ}

namespace Strand

variable (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The new strand directed like the component. -/
abbrev newPos : Strand (addPair k i) := born k i true

/-- The new strand directed against the component. -/
abbrev newNeg : Strand (addPair k i) := born k i false

/-- An old strand keeps component, place and direction. -/
theorem old_spec (a : Strand k) : (old i a).1 = a.1 ∧ (old i a).point = a.point ∧
    (old i a).direction = a.direction :=
  ⟨fst_old a, point_old a, direction_old a⟩

/-- The places of the new strands. -/
theorem point_new : (newPos k i).point = (copyRadius (k.1 i) : ℂ) ∧
    (newNeg k i).point = -(copyRadius (k.2 i) : ℂ) := ⟨rfl, rfl⟩

/-- The directions of the new strands. -/
theorem direction_new : (newPos k i).direction = 1 ∧ (newNeg k i).direction = -1 := ⟨rfl, rfl⟩

/-- Every strand is old or one of the new pair. -/
theorem old_or_new (a : Strand (addPair k i)) :
    (∃ b, old i b = a) ∨ a = newPos k i ∨ a = newNeg k i := by
  rcases old_or_born a with ⟨b, h⟩ | ⟨_ | _, h⟩
  exacts [.inl ⟨b, h.symm⟩, .inr (.inr h), .inr (.inl h)]

end Strand

variable (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The arc is smooth. -/
theorem contDiff_bornArc : ContDiff ℝ ∞ (bornArc k i) :=
  (Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_id).mul contDiff_const).add
    (contDiff_id.mul contDiff_const))).mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

/-- The modulus of the arc of a born annulus is positive. -/
theorem arcRadius_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (1 - s) * copyRadius (k.1 i) + s * copyRadius (k.2 i) := by
  rcases lt_or_eq_of_le hs.1 with h | rfl
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith [hs.2]) (Strand.copyRadius_pos _).le)
      (mul_pos h (Strand.copyRadius_pos _))
  · simpa using Strand.copyRadius_pos (k.1 i)

/-- The arc lies to the right before its middle and to the left after it. -/
theorem bornArc_re {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s < 1 / 2 → 0 < (bornArc k i s).re) ∧ (1 / 2 < s → (bornArc k i s).re < 0) := by
  have hr := arcRadius_pos k i hs
  have he : (bornArc k i s).re =
      ((1 - s) * copyRadius (k.1 i) + s * copyRadius (k.2 i)) * Real.cos (Real.pi * s) := by
    simp [bornArc, Complex.exp_re]
  constructor <;> intro h <;> rw [he]
  · exact mul_pos hr (Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos]⟩)
  · exact mul_neg_of_pos_of_neg hr (Real.cos_neg_of_pi_div_two_lt_of_lt
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hs.2]))

/-- The velocity of the arc at its middle has a negative real part. -/
theorem deriv_bornArc_half_re : (deriv (bornArc k i) (1 / 2)).re < 0 := by
  set a := copyRadius (k.1 i)
  set b := copyRadius (k.2 i)
  have hre : HasDerivAt (fun s : ℝ => (bornArc k i s).re)
      (-(Real.pi * ((a + b) / 2))) (1 / 2) := by
    have e : (fun s : ℝ => (bornArc k i s).re) =
        fun s => ((1 - s) * a + s * b) * Real.cos (Real.pi * s) :=
      funext fun s => by simp [bornArc, Complex.exp_re, a, b]
    rw [e]
    have h1 := (((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).mul_const a).add
      ((hasDerivAt_id (1 / 2 : ℝ)).mul_const b)
    have h2 := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul Real.pi).cos
    refine (h1.mul h2).congr_deriv ?_
    simp only [id, Pi.add_apply, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hd : HasDerivAt (bornArc k i) (deriv (bornArc k i) (1 / 2)) (1 / 2) :=
    (((contDiff_bornArc k i).differentiable (by simp)) _).hasDerivAt
  have := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hd).unique hre
  rw [Complex.reCLM_apply] at this
  rw [this]
  have ha := Strand.copyRadius_pos (k.1 i)
  have hb := Strand.copyRadius_pos (k.2 i)
  simp only [a, b]
  nlinarith [Real.pi_pos]

/-- The ends of the arc. -/
theorem bornArc_ends : bornArc k i 0 = (Strand.newPos k i).point ∧
    bornArc k i 1 = (Strand.newNeg k i).point := by
  constructor
  · simp [bornArc, Strand.point_new]
  · simp [bornArc, Strand.point_new, Complex.exp_pi_mul_I]

end Lasagna

end
