/-
Moves of plat data: shifts of the two kinds of strands, segments.
-/
import Canon.Lemmas.Kontsevich.Plat.DatumOrder
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moves of plat data

A plat datum (`Kontsevich.Plat.Datum`) consists of the places of a standard configuration, the
heights of the tips of the caps, the strands between the heights `-1` and `1`, and the
permutation of the strands.  This file gives the families of plat data along which the plat of a
closed braid is carried to the plat of a word path:

* the shift of the ascending strands to the negative and of the descending strands to the
  positive imaginary side, by a distance that depends on the time;
* the segment between two data with the same permutation.

For each family the data at all times satisfy the conditions of a plat (`Datum.IsPlat`) under
hypotheses that are convex or are checked on one datum, and the family is smooth.

## Main definitions

* `Kontsevich.Plat.Datum.shiftFamily`, `Kontsevich.Plat.Datum.segmentFamily`.

## Main results

* `Kontsevich.Plat.legPos_ne_of_lt`: the legs of different caps never meet when the pairs of
  places are ordered by a real linear form.
* `Kontsevich.Plat.Datum.IsPlat.shift`, `Kontsevich.Plat.Datum.IsPlat.segment`: the moved data
  are plat data.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Plat

open StrandChord.Plat

variable {n : ℕ}

/-! ### Legs of caps -/

/-- The value of a real linear form at a point of a leg of a cap is a convex combination of its
values at the two places of the pair. -/
theorem map_legPos (ℓ : ℂ →ₗ[ℝ] ℝ) (x : Fin (2 * n) → ℂ) (p : Fin (2 * n)) (s : ℝ) :
    ℓ (legPos x p s) =
      (1 + capProfile s) / 2 * ℓ (x p) + (1 - capProfile s) / 2 * ℓ (x (partner p)) := by
  have h : legPos x p s =
      ((1 + capProfile s) / 2) • x p + ((1 - capProfile s) / 2) • x (partner p) := by
    simp only [legPos, Complex.real_smul]
    push_cast
    ring
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- If the pairs of places are ordered by a real linear form, every point of a leg of a cap of
a lower pair has a smaller value than every point of a leg of a cap of a higher pair. -/
theorem map_legPos_lt (ℓ : ℂ →ₗ[ℝ] ℝ) {x : Fin (2 * n) → ℂ}
    (hx : ∀ p q, slot p < slot q → ℓ (x p) < ℓ (x q)) {p q : Fin (2 * n)}
    (hpq : slot p < slot q) (s s' : ℝ) : ℓ (legPos x p s) < ℓ (legPos x q s') := by
  have hp' : slot (partner p) < slot q := by rw [slot_partner]; exact hpq
  have hq' : slot p < slot (partner q) := by rw [slot_partner]; exact hpq
  have hpq' : slot (partner p) < slot (partner q) := by rw [slot_partner, slot_partner]; exact hpq
  have h1 := hx p q hpq
  have h2 := hx p (partner q) hq'
  have h3 := hx (partner p) q hp'
  have h4 := hx (partner p) (partner q) hpq'
  have c0 := capProfile_nonneg s
  have c1 := capProfile_le_one s
  have c0' := capProfile_nonneg s'
  have c1' := capProfile_le_one s'
  rw [map_legPos, map_legPos]
  have hA : (1 + capProfile s) / 2 * ℓ (x p) + (1 - capProfile s) / 2 * ℓ (x (partner p)) ≤
      max (ℓ (x p)) (ℓ (x (partner p))) := by
    nlinarith [le_max_left (ℓ (x p)) (ℓ (x (partner p))),
      le_max_right (ℓ (x p)) (ℓ (x (partner p)))]
  have hB : min (ℓ (x q)) (ℓ (x (partner q))) ≤
      (1 + capProfile s') / 2 * ℓ (x q) + (1 - capProfile s') / 2 * ℓ (x (partner q)) := by
    nlinarith [min_le_left (ℓ (x q)) (ℓ (x (partner q))),
      min_le_right (ℓ (x q)) (ℓ (x (partner q)))]
  have hC : max (ℓ (x p)) (ℓ (x (partner p))) < min (ℓ (x q)) (ℓ (x (partner q))) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  linarith

/-- **Ordered pairs have disjoint caps.** If the pairs of places are ordered by a real linear
form, the legs of the caps of two different pairs never meet, whatever the heights. -/
theorem legPos_ne_of_lt (ℓ : ℂ →ₗ[ℝ] ℝ) {x : Fin (2 * n) → ℂ}
    (hx : ∀ p q, slot p < slot q → ℓ (x p) < ℓ (x q)) {p q : Fin (2 * n)}
    (hpq : slot p ≠ slot q) (s s' : ℝ) : legPos x p s ≠ legPos x q s' := by
  intro h
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact (map_legPos_lt ℓ hx hlt s s').ne (congrArg ℓ h)
  · exact (map_legPos_lt ℓ hx hgt s' s).ne (congrArg ℓ h.symm)

namespace Datum

variable (D : Datum n)

/-! ### Shifts of the two kinds of strands -/

/-- The shift of the place `j` in a datum whose ascending strands are pushed to the negative and
whose descending strands are pushed to the positive imaginary side by `c`. -/
def shiftVec (c : ℝ) (j : Fin (2 * n)) : ℂ :=
  if (j : ℕ) % 2 = 0 then -((c : ℂ) * Complex.I) else (c : ℂ) * Complex.I

/-- The plat datum with the even places and their strands shifted by `-c i` and the odd places
and their strands shifted by `c i`. -/
def shift (c : ℝ) : Datum n where
  x := fun j => D.x j + shiftVec c j
  H := D.H
  Z := fun j t => D.Z j t + shiftVec c j
  τ := D.τ

/-- The shift does not change real parts. -/
theorem shiftVec_re (c : ℝ) (j : Fin (2 * n)) : (shiftVec c j).re = 0 := by
  unfold shiftVec
  split_ifs <;> simp

/-- The shift of a plat datum by the distance `0` is the datum. -/
@[simp]
theorem shift_zero : D.shift 0 = D := by
  have h : ∀ j : Fin (2 * n), shiftVec 0 j = 0 := fun j => by
    unfold shiftVec
    split_ifs <;> simp
  cases D
  simp [shift, h]

variable {D}

/-- **The shifted datum.** Let the pairs of places of a plat datum be ordered by their real
parts, and suppose that wherever an ascending and a descending strand have the same real part
the ascending one has the smaller imaginary part.  Then the datum with the ascending strands
shifted by `-c i` and the descending strands by `c i`, `c ≥ 0`, is a plat datum. -/
theorem IsPlat.shift (h : D.IsPlat) {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ p q, slot p < slot q → (D.x p).re < (D.x q).re)
    (hlow : ∀ t (j j' : Fin (2 * n)), (j : ℕ) % 2 = 0 → (j' : ℕ) % 2 = 1 →
      (D.Z j t).re = (D.Z j' t).re → (D.Z j t).im < (D.Z j' t).im) : (D.shift c).IsPlat where
  two_le_H := h.two_le_H
  smooth := fun j => (h.smooth j).add contDiff_const
  bot := fun j t ht => congrArg (· + shiftVec c j) (h.bot j t ht)
  top := fun j t ht => by
    have hp : shiftVec c (D.τ j) = shiftVec c j := by
      unfold shiftVec
      rw [h.parity j]
    change D.Z j t + shiftVec c j = D.x (D.τ j) + shiftVec c (D.τ j)
    rw [h.top j t ht, hp]
  injective := fun t j j' hjj' => by
    have he : D.Z j t + shiftVec c j = D.Z j' t + shiftVec c j' := hjj'
    -- strands of different kinds cannot meet: the ascending one would be higher
    have key : ∀ a b : Fin (2 * n), (a : ℕ) % 2 = 0 → (b : ℕ) % 2 = 1 →
        D.Z a t + shiftVec c a = D.Z b t + shiftVec c b → False := by
      intro a b ha hb hab
      have hre := congrArg Complex.re hab
      have him := congrArg Complex.im hab
      simp only [Complex.add_re, shiftVec_re, add_zero] at hre
      have hlt := hlow t a b ha hb hre
      have hb' : ¬(b : ℕ) % 2 = 0 := by omega
      simp only [shiftVec, ha, hb', if_true, if_false, Complex.add_im, Complex.neg_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero] at him
      linarith
    rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h0 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (j' : ℕ) with h0' | h1'
    · have hs : shiftVec c j = shiftVec c j' := by unfold shiftVec; rw [h0, h0']
      rw [hs] at he
      exact h.injective t (add_right_cancel he)
    · exact (key j j' h0 h1' he).elim
    · exact (key j' j h0' h1 he.symm).elim
    · have hs : shiftVec c j = shiftVec c j' := by unfold shiftVec; rw [h1, h1']
      rw [hs] at he
      exact h.injective t (add_right_cancel he)
  parity := h.parity
  cap_ne := fun p q hpq t _ _ _ => by
    refine legPos_ne_of_lt Complex.reLm (fun a b hab => ?_) hpq _ _
    change (D.x a + shiftVec c a).re < (D.x b + shiftVec c b).re
    rw [Complex.add_re, Complex.add_re, shiftVec_re, shiftVec_re, add_zero, add_zero]
    exact hx a b hab

variable (D)

/-- The family of the shifts of a plat datum by a distance that depends on the time. -/
def shiftFamily (c : ℝ → ℝ) : DatumFamily n where
  x := fun j u => D.x j + shiftVec (c u) j
  H := fun s _ => D.H s
  Z := fun j u t => D.Z j t + shiftVec (c u) j
  τ := D.τ

/-- The datum at a time of the family of shifts is the shift at that time. -/
theorem shiftFamily_datum (c : ℝ → ℝ) (u : ℝ) : (D.shiftFamily c).datum u = D.shift (c u) :=
  rfl

/-- The shift of a place depends smoothly on the distance. -/
theorem contDiff_shiftVec {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (j : Fin (2 * n)) :
    ContDiff ℝ ∞ fun u => shiftVec (c u) j := by
  have h : ContDiff ℝ ∞ fun u => ((c u : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp hc).mul contDiff_const
  unfold shiftVec
  split_ifs
  · exact h.neg
  · exact h

/-- The places of the family of shifts move smoothly. -/
theorem contDiff_shiftFamily_x {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (j : Fin (2 * n)) :
    ContDiff ℝ ∞ ((D.shiftFamily c).x j) :=
  contDiff_const.add (contDiff_shiftVec hc j)

variable {D} in
/-- The strands of the family of shifts are jointly smooth in the time and the height. -/
theorem IsPlat.contDiff_shiftFamily_Z (h : D.IsPlat) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (j : Fin (2 * n)) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (D.shiftFamily c).Z j p.1 p.2 :=
  ((h.smooth j).comp contDiff_snd).add ((contDiff_shiftVec hc j).comp contDiff_fst)

/-! ### The segment between two data -/

/-- The segment from the plat datum `D` to a plat datum `D'`: at the time `u` the places, the
heights of the tips and the strands are the convex combinations of those of `D` and `D'` with
the weight `Real.smoothTransition u` on `D'`; the permutation is that of `D`. -/
def segmentFamily (D' : Datum n) : DatumFamily n where
  x := fun j u => (1 - Real.smoothTransition u) • D.x j + Real.smoothTransition u • D'.x j
  H := fun s u => (1 - Real.smoothTransition u) * D.H s + Real.smoothTransition u * D'.H s
  Z := fun j u t => (1 - Real.smoothTransition u) • D.Z j t + Real.smoothTransition u • D'.Z j t
  τ := D.τ

/-- At the time `0` the segment from `D` to `D'` is at `D`. -/
theorem segmentFamily_datum_zero (D' : Datum n) : (D.segmentFamily D').datum 0 = D := by
  cases D
  simp [segmentFamily, DatumFamily.datum, Real.smoothTransition.zero]

/-- At the time `1` the segment from `D` to a datum `D'` with the same permutation is at
`D'`. -/
theorem segmentFamily_datum_one {D' : Datum n} (hτ : D'.τ = D.τ) :
    (D.segmentFamily D').datum 1 = D' := by
  cases D
  cases D'
  simp only at hτ
  simp [segmentFamily, DatumFamily.datum, Real.smoothTransition.one, hτ]

variable {D}

/-- **The segment between two plat data.** Let `D` and `D'` be plat data with the same
permutation whose pairs of places are ordered by their real parts, and suppose that at no height
the differences of the positions of two strands are opposite in `D` and in `D'`.  Then the
segment from `D` to `D'` consists of plat data. -/
theorem IsPlat.segment (h : D.IsPlat) {D' : Datum n} (h' : D'.IsPlat) (hτ : D'.τ = D.τ)
    (hx : ∀ p q, slot p < slot q → (D.x p).re < (D.x q).re)
    (hx' : ∀ p q, slot p < slot q → (D'.x p).re < (D'.x q).re)
    (hZ : ∀ t (j j' : Fin (2 * n)), j ≠ j' → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • (D.Z j t - D.Z j' t) + b • (D'.Z j t - D'.Z j' t) ≠ 0) (u : ℝ) :
    ((D.segmentFamily D').datum u).IsPlat := by
  have h0 : 0 ≤ 1 - Real.smoothTransition u := sub_nonneg.2 (Real.smoothTransition.le_one u)
  have h1 : 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg u
  refine
    { two_le_H := fun s => ?_
      smooth := fun j => ?_
      bot := fun j t ht => ?_
      top := fun j t ht => ?_
      injective := fun t j j' hjj' => ?_
      parity := h.parity
      cap_ne := fun p q hpq t _ _ _ => ?_ }
  · change 2 ≤ (1 - Real.smoothTransition u) * D.H s + Real.smoothTransition u * D'.H s
    nlinarith [h.two_le_H s, h'.two_le_H s]
  · change ContDiff ℝ ∞ fun t =>
      (1 - Real.smoothTransition u) • D.Z j t + Real.smoothTransition u • D'.Z j t
    exact ((h.smooth j).const_smul _).add ((h'.smooth j).const_smul _)
  · change (1 - Real.smoothTransition u) • D.Z j t + Real.smoothTransition u • D'.Z j t = _
    rw [h.bot j t ht, h'.bot j t ht]
    rfl
  · change (1 - Real.smoothTransition u) • D.Z j t + Real.smoothTransition u • D'.Z j t = _
    rw [h.top j t ht, h'.top j t ht, hτ]
    rfl
  · by_contra hne
    refine hZ t j j' hne _ _ h0 h1 (by ring) ?_
    have he : (1 - Real.smoothTransition u) • D.Z j t + Real.smoothTransition u • D'.Z j t =
        (1 - Real.smoothTransition u) • D.Z j' t + Real.smoothTransition u • D'.Z j' t := hjj'
    rw [smul_sub, smul_sub]
    linear_combination he
  · refine legPos_ne_of_lt Complex.reLm (fun a b hab => ?_) hpq _ _
    change ((1 - Real.smoothTransition u) • D.x a + Real.smoothTransition u • D'.x a).re <
      ((1 - Real.smoothTransition u) • D.x b + Real.smoothTransition u • D'.x b).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have ha := hx a b hab
    have hb := hx' a b hab
    rcases eq_or_lt_of_le h1 with he | hlt
    · rw [← he]
      simpa using ha
    · nlinarith [mul_pos hlt (sub_pos.2 hb), mul_nonneg h0 (sub_pos.2 ha).le]

variable (D)

/-- The places of the segment between two data move smoothly. -/
theorem contDiff_segmentFamily_x (D' : Datum n) (j : Fin (2 * n)) :
    ContDiff ℝ ∞ ((D.segmentFamily D').x j) :=
  ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
    (Real.smoothTransition.contDiff.smul contDiff_const)

/-- The heights of the tips of the segment between two data move smoothly. -/
theorem contDiff_segmentFamily_H (D' : Datum n) (s : Fin n) :
    ContDiff ℝ ∞ ((D.segmentFamily D').H s) :=
  ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    (Real.smoothTransition.contDiff.mul contDiff_const)

variable {D} in
/-- The strands of the segment between two plat data are jointly smooth in the time and the
height. -/
theorem IsPlat.contDiff_segmentFamily_Z (h : D.IsPlat) {D' : Datum n} (h' : D'.IsPlat)
    (j : Fin (2 * n)) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (D.segmentFamily D').Z j p.1 p.2 := by
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub hφ).smul ((h.smooth j).comp contDiff_snd)).add
    (hφ.smul ((h'.smooth j).comp contDiff_snd))

end Datum

end Plat

end Kontsevich

end
