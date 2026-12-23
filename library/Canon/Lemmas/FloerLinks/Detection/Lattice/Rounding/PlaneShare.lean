/-
Lemmas only: the indicator and the sign share of an acute sector in a plane.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Sign shares in a plane

An acute sector in a plane, turned so that it is closed upwards, is the upper quadrant, an upper
half plane, three quadrants or the plane.  In the shares `X` and `Z` of the upper sides its
indicator and its sign share are polynomials.

## Main results

* `FloerLinks.Lattice.abs_planeShareDX_le`: the slope of the sign share on an exposed axis.
* `FloerLinks.Lattice.le_planeShare_of_pure`: the share on the level `15 / 16` next to one sign.
* `FloerLinks.Lattice.planeShare_dir_ne_zero`: along the level the share is regular where both
  signs are near.
-/

noncomputable section

namespace FloerLinks.Lattice

/-- The share of a side on an axis of which the upper side has the share `X`. -/
def planeWeight (i : Bool) (X : ℝ) : ℝ := if i then X else 1 - X

/-- The indicator of a sector in a plane. -/
def planeFun (m : Bool → Bool → Bool) (X Z : ℝ) : ℝ :=
  ∑ i, ∑ j, if m i j then planeWeight i X * planeWeight j Z else 0

/-- The slope of the indicator in the first share. -/
def planeFunDX (m : Bool → Bool → Bool) (Z : ℝ) : ℝ :=
  ∑ i, ∑ j, if m i j then (if i then 1 else -1) * planeWeight j Z else 0

/-- The sign share of a sector in a plane, from the signs of its faces on either axis. -/
def planeShare (m : Bool → Bool → Bool) (σ τ : Bool → Bool → ℝ) (X Z : ℝ) : ℝ :=
  ∑ i, ∑ j, if m i j then
    (if m (!i) j then 0 else σ i j * (planeWeight i X * planeWeight (!i) X * planeWeight j Z)) +
      (if m i (!j) then 0 else τ i j * (planeWeight i X * planeWeight j Z * planeWeight (!j) Z))
  else 0

/-- The slope of the sign share in the first share. -/
def planeShareDX (m : Bool → Bool → Bool) (σ τ : Bool → Bool → ℝ) (X Z : ℝ) : ℝ :=
  ∑ i, ∑ j, if m i j then
    (if m (!i) j then 0 else σ i j * ((1 - 2 * X) * planeWeight j Z)) +
      (if m i (!j) then 0 else
        τ i j * ((if i then 1 else -1) * planeWeight j Z * planeWeight (!j) Z))
  else 0

/-- A face on the first axis weighted on both sides. -/
def IsPlaneWeighted (m : Bool → Bool → Bool) (X Z : ℝ) (i j : Bool) : Prop :=
  m i j = true ∧ m (!i) j = false ∧ X ∈ Set.Ioo 0 1 ∧ 0 < planeWeight j Z

/-- All weighted faces have the sign `b`. -/
def IsPlanePure (m : Bool → Bool → Bool) (σ τ : Bool → Bool → ℝ) (X Z b : ℝ) : Prop :=
  (∀ i j, IsPlaneWeighted m X Z i j → σ i j = b) ∧
    ∀ i j, IsPlaneWeighted (fun i j => m j i) Z X j i → τ i j = b

/-- The sector is closed upwards and not empty. -/
structure IsUpSector (m : Bool → Bool → Bool) : Prop where
  /-- It holds the upper quadrant. -/
  top : m true true = true
  /-- It is closed upwards on the first axis. -/
  left : ∀ j, m false j = true → m true j = true
  /-- It is closed upwards on the second axis. -/
  right : ∀ i, m i false = true → m i true = true

variable {m : Bool → Bool → Bool} {σ τ : Bool → Bool → ℝ} {X Z b : ℝ}

/-- Exchanging the axes keeps upward closedness. -/
theorem IsUpSector.swap (h : IsUpSector m) : IsUpSector fun i j => m j i :=
  ⟨h.top, h.right, h.left⟩

/-- Exchanging the axes keeps the indicator. -/
theorem planeFun_swap : planeFun (fun i j => m j i) Z X = planeFun m X Z := by
  rw [planeFun, planeFun, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- Exchanging the axes keeps the sign share. -/
theorem planeShare_swap :
    planeShare (fun i j => m j i) (fun i j => τ j i) (fun i j => σ j i) Z X =
      planeShare m σ τ X Z := by
  rw [planeShare, planeShare, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The slope of the indicator. -/
theorem hasDerivAt_planeFun (m : Bool → Bool → Bool) (X Z : ℝ) :
    HasDerivAt (fun X => planeFun m X Z) (planeFunDX m Z) X := by
  have hw : ∀ i, HasDerivAt (planeWeight i) (if i then 1 else -1) X := fun i => by
    cases i
    · exact (hasDerivAt_id X).const_sub 1
    · exact hasDerivAt_id X
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  cases m i j
  · simpa using hasDerivAt_const X (0 : ℝ)
  · simpa using (hw i).mul_const (planeWeight j Z)

/-- The slope of the sign share. -/
theorem hasDerivAt_planeShare (m : Bool → Bool → Bool) (σ τ : Bool → Bool → ℝ) (X Z : ℝ) :
    HasDerivAt (fun X => planeShare m σ τ X Z) (planeShareDX m σ τ X Z) X := by
  have hw : ∀ i, HasDerivAt (planeWeight i) (if i then 1 else -1) X := fun i => by
    cases i
    · exact (hasDerivAt_id X).const_sub 1
    · exact hasDerivAt_id X
  have hp : ∀ i, HasDerivAt (fun X => planeWeight i X * planeWeight (!i) X) (1 - 2 * X) X :=
    fun i => ((hw i).mul (hw (!i))).congr_deriv (by cases i <;> simp [planeWeight] <;> ring)
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  cases m i j
  · simpa using hasDerivAt_const X (0 : ℝ)
  simp only [if_true]
  refine HasDerivAt.add ?_ ?_
  · cases m (!i) j
    · simpa [mul_assoc] using ((hp i).mul_const (planeWeight j Z)).const_mul (σ i j)
    · simpa using hasDerivAt_const X (0 : ℝ)
  · cases m i (!j)
    · simpa [mul_assoc] using
        ((hw i).mul_const (planeWeight j Z * planeWeight (!j) Z)).const_mul (τ i j)
    · simpa using hasDerivAt_const X (0 : ℝ)

/-- The slope of the share on an exposed axis is at most twice that of the indicator, and on a
free axis it vanishes next to one sign or at the ends. -/
theorem abs_planeShareDX_le (hm : IsUpSector m) (hσ : ∀ i j, |σ i j| ≤ 1)
    (hτ : ∀ i j, |τ i j| ≤ 1) (hX : X ∈ Set.Icc 0 1) (hZ : Z ∈ Set.Icc 0 1)
    (hfree : (∀ i j, m (!i) j = m i j) → X ∈ Set.Ioo 0 1 → ∃ b, IsPlanePure m σ τ X Z b) :
    X ∈ Set.Ioo 0 1 → |planeShareDX m σ τ X Z| ≤ 2 * planeFunDX m Z := by
  intro hX'
  obtain ⟨hX0, hX1⟩ := hX
  obtain ⟨hZ0, hZ1⟩ := hZ
  have hx := abs_le.2 (show -1 ≤ 1 - 2 * X ∧ 1 - 2 * X ≤ 1 from ⟨by linarith, by linarith⟩)
  have hmul : ∀ {s c d : ℝ}, |s| ≤ 1 → |c| ≤ d → |s * c| ≤ d := fun hs hc => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hc
  rcases h10 : m true false <;> rcases h01 : m false true <;> rcases h00 : m false false <;>
    first
    | exact absurd (h10.symm.trans (hm.left false h00)) Bool.false_ne_true
    | exact absurd (h01.symm.trans (hm.right false h00)) Bool.false_ne_true
    | simp only [planeShareDX, planeFunDX, Fintype.sum_bool, hm.top, h10, h01, h00, planeWeight,
        Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true, add_zero, zero_add]
  · refine (abs_add_le _ _).trans ?_
    have h₁ := hmul (hσ true true) (show |(1 - 2 * X) * Z| ≤ Z by
      rw [abs_mul, abs_of_nonneg hZ0]; exact mul_le_of_le_one_left hZ0 hx)
    have h₂ := hmul (hτ true true) (show |1 * Z * (1 - Z)| ≤ Z by
      rw [one_mul, abs_of_nonneg (mul_nonneg hZ0 (by linarith))]
      exact mul_le_of_le_one_right hZ0 (by linarith))
    linarith
  · -- a free axis with faces on the other
    obtain ⟨b, hb⟩ := hfree (fun i j => by
      cases i <;> cases j <;> simp [hm.top, h10, h01, h00]) hX'
    rcases hZ0.eq_or_lt with rfl | hZ0
    · simp
    rcases hZ1.eq_or_lt with rfl | hZ1
    · simp
    have e₁ := hb.2 true true ⟨hm.top, h10, ⟨hZ0, hZ1⟩, by simpa [planeWeight] using hX'.1⟩
    have e₂ := hb.2 false true ⟨h01, h00, ⟨hZ0, hZ1⟩, by simpa [planeWeight] using hX'.2⟩
    rw [e₁, e₂]
    ring_nf
    simp
  · refine (abs_add_le _ _).trans ?_
    have h₁ := hmul (hσ true true) (show |(1 - 2 * X) * Z| ≤ Z by
      rw [abs_mul, abs_of_nonneg hZ0]; exact mul_le_of_le_one_left hZ0 hx)
    have h₂ := hmul (hσ true false) (show |(1 - 2 * X) * (1 - Z)| ≤ 1 - Z by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hZ1)]
      exact mul_le_of_le_one_left (sub_nonneg.2 hZ1) hx)
    linarith
  · have h₁ := hmul (hσ true false) (show |(1 - 2 * X) * (1 - Z)| ≤ 1 - Z by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hZ1)]
      exact mul_le_of_le_one_left (sub_nonneg.2 hZ1) hx)
    have h₂ := hmul (hτ false true) (show |-1 * Z * (1 - Z)| ≤ 1 - Z by
      rw [neg_one_mul, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hZ0 (by linarith))]
      exact mul_le_of_le_one_left (sub_nonneg.2 hZ1) hZ1)
    refine (abs_add_le _ _).trans ?_
    linarith
  · rw [abs_zero]
    linarith

/-- Next to the sign one only, on the level `15 / 16` the share is bounded from below. -/
theorem le_planeShare_of_pure (hm : IsUpSector m) (hX : X ∈ Set.Icc 0 1) (hZ : Z ∈ Set.Icc 0 1)
    (hF : planeFun m X Z = 15 / 16) (hp : IsPlanePure m σ τ X Z 1) :
    15 / 256 ≤ planeShare m σ τ X Z := by
  obtain ⟨hX0, hX1⟩ := hX
  obtain ⟨hZ0, hZ1⟩ := hZ
  have hσ : ∀ i j, m i j = true → m (!i) j = false → 0 < planeWeight j Z →
      σ i j * (planeWeight i X * planeWeight (!i) X) = X * (1 - X) := fun i j h h' hw => by
    have e : planeWeight i X * planeWeight (!i) X = X * (1 - X) := by
      cases i <;> simp [planeWeight, mul_comm]
    rcases hX0.eq_or_lt with rfl | hX0
    · rw [e]; simp
    rcases hX1.eq_or_lt with rfl | hX1
    · rw [e]; simp
    rw [hp.1 i j ⟨h, h', ⟨hX0, hX1⟩, hw⟩, one_mul, e]
  have hτ : ∀ i j, m i j = true → m i (!j) = false → 0 < planeWeight i X →
      τ i j * (planeWeight j Z * planeWeight (!j) Z) = Z * (1 - Z) := fun i j h h' hw => by
    have e : planeWeight j Z * planeWeight (!j) Z = Z * (1 - Z) := by
      cases j <;> simp [planeWeight, mul_comm]
    rcases hZ0.eq_or_lt with rfl | hZ0
    · rw [e]; simp
    rcases hZ1.eq_or_lt with rfl | hZ1
    · rw [e]; simp
    rw [hp.2 i j ⟨h, h', ⟨hZ0, hZ1⟩, hw⟩, one_mul, e]
  rcases h10 : m true false <;> rcases h01 : m false true <;> rcases h00 : m false false <;>
    first
    | exact absurd (h10.symm.trans (hm.left false h00)) Bool.false_ne_true
    | exact absurd (h01.symm.trans (hm.right false h00)) Bool.false_ne_true
    | (simp only [planeFun, Fintype.sum_bool, hm.top, h10, h01, h00, planeWeight, if_true,
        if_false, Bool.false_eq_true, add_zero] at hF
       simp only [planeShare, Fintype.sum_bool, hm.top, h10, h01, h00, Bool.not_true,
        Bool.not_false, if_true, if_false, Bool.false_eq_true, add_zero, zero_add])
  · have hx : 0 < X := by nlinarith
    have hz : 0 < Z := by nlinarith
    have e₁ := hσ true true hm.top h01 (by simpa [planeWeight] using hz)
    have e₂ := hτ true true hm.top h10 (by simpa [planeWeight] using hx)
    simp only [planeWeight, Bool.not_true, if_true, if_false, Bool.false_eq_true] at e₁ e₂ ⊢
    rw [show σ true true * (X * (1 - X) * Z) = X * (1 - X) * Z by linear_combination Z * e₁,
      show τ true true * (X * Z * (1 - Z)) = X * (Z * (1 - Z)) by linear_combination X * e₂]
    nlinarith [mul_nonneg (sub_nonneg.2 hX1) (sub_nonneg.2 hZ1)]
  · have hz : Z = 15 / 16 := by linarith
    subst hz
    have hh : ∀ i, m i true = true → m i false = false →
        τ i true * (planeWeight i X * planeWeight true (15 / 16) * planeWeight false (15 / 16)) =
          planeWeight i X * (15 / 256) := fun i h h' => by
      rcases (show 0 ≤ planeWeight i X by cases i <;> simp [planeWeight] <;> linarith).eq_or_lt
        with h0 | h0
      · rw [← h0]; ring
      · have := hτ i true h h' h0
        simp only [planeWeight, Bool.not_true, if_true, if_false, Bool.false_eq_true] at this ⊢
        linear_combination (if i = true then X else 1 - X) * this
    rw [hh _ hm.top h10, hh _ h01 h00]
    simp only [planeWeight, if_true, if_false, Bool.false_eq_true]
    linarith
  · have hx : X = 15 / 16 := by linarith
    subst hx
    have hh : ∀ j, m true j = true → m false j = false →
        σ true j * (planeWeight true (15 / 16) * planeWeight false (15 / 16) * planeWeight j Z) =
          planeWeight j Z * (15 / 256) := fun j h h' => by
      rcases (show 0 ≤ planeWeight j Z by cases j <;> simp [planeWeight] <;> linarith).eq_or_lt
        with h0 | h0
      · rw [← h0]; ring
      · have := hσ true j h h' h0
        simp only [planeWeight, Bool.not_true, if_true, if_false, Bool.false_eq_true] at this ⊢
        linear_combination (if j = true then Z else 1 - Z) * this
    rw [hh _ hm.top h01, hh _ h10 h00]
    simp only [planeWeight, if_true, if_false, Bool.false_eq_true]
    linarith
  · have hx : X < 1 := by nlinarith
    have hz : Z < 1 := by nlinarith
    have e₁ := hσ true false h10 h00 (by simpa [planeWeight] using hz)
    have e₂ := hτ false true h01 h00 (by simpa [planeWeight] using hx)
    simp only [planeWeight, Bool.not_true, if_true, if_false, Bool.false_eq_true] at e₁ e₂ ⊢
    rw [show σ true false * (X * (1 - X) * (1 - Z)) = X * (1 - X) * (1 - Z) by
        linear_combination (1 - Z) * e₁,
      show τ false true * ((1 - X) * Z * (1 - Z)) = (1 - X) * (Z * (1 - Z)) by
        linear_combination (1 - X) * e₂]
    nlinarith [mul_nonneg hX0 hZ0]
  · nlinarith

/-- Where both signs are near, a direction along the level raises or lowers the share. -/
theorem planeShare_dir_ne_zero (hm : IsUpSector m) (hσ : ∀ i j, σ i j = 1 ∨ σ i j = -1)
    (hτ : ∀ i j, τ i j = 1 ∨ τ i j = -1) (hX : X ∈ Set.Icc 0 1) (hZ : Z ∈ Set.Icc 0 1)
    (hneg : ¬IsPlanePure m σ τ X Z (-1)) (hpos : ¬IsPlanePure m σ τ X Z 1) {u u' : ℝ}
    (hu : u ≠ 0 ∨ u' ≠ 0)
    (hlevel : planeFunDX m Z * u + planeFunDX (fun i j => m j i) X * u' = 0) :
    planeShareDX m σ τ X Z * u +
      planeShareDX (fun i j => m j i) (fun i j => τ j i) (fun i j => σ j i) Z X * u' ≠ 0 := by
  obtain ⟨hX0, hX1⟩ := hX
  obtain ⟨hZ0, hZ1⟩ := hZ
  simp only [IsPlanePure, IsPlaneWeighted, Bool.forall_bool, planeWeight, Set.mem_Ioo] at hneg hpos
  rcases h10 : m true false <;> rcases h01 : m false true <;> rcases h00 : m false false <;>
    first
    | exact absurd (h10.symm.trans (hm.left false h00)) Bool.false_ne_true
    | exact absurd (h01.symm.trans (hm.right false h00)) Bool.false_ne_true
    | (simp only [hm.top, h10, h01, h00, Bool.not_true, Bool.not_false, if_true, if_false,
        Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, IsEmpty.forall_iff, true_and,
        and_true, sub_pos] at hneg hpos
       simp only [planeFunDX, Fintype.sum_bool, hm.top, h10, h01, h00, planeWeight, if_true,
        if_false, Bool.false_eq_true, add_zero] at hlevel
       simp only [planeShareDX, Fintype.sum_bool, hm.top, h10, h01, h00, planeWeight,
        Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true, add_zero, zero_add])
  · rcases hσ true true with e | e <;> rcases hτ true true with e' | e' <;>
      simp only [e, e'] at hneg hpos ⊢ <;> norm_num at hneg <;> norm_num at hpos
    all_goals
      intro h0
      obtain ⟨hx, hx', hz, hz'⟩ : 0 < X ∧ X < 1 ∧ 0 < Z ∧ Z < 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          linarith [hneg.1, hneg.2.1, hneg.2.2, hpos.1, hpos.2.1, hpos.2.2]
      have hk : X * (X + Z) * u' = 0 := by
        first
          | linear_combination h0 - (Z - 2 * X) * hlevel
          | linear_combination -h0 - (Z - 2 * X) * hlevel
      have hu0' : u' = 0 :=
        (mul_eq_zero.1 hk).resolve_left (mul_pos hx (add_pos hx hz)).ne'
      have hu0 : u = 0 :=
        (mul_eq_zero.1 (show Z * u = 0 by subst hu0'; linarith)).resolve_left hz.ne'
      exact hu.elim (· hu0) (· hu0')
  · rcases hτ true true with e | e <;> rcases hτ false true with e' | e' <;>
      simp only [e, e'] at hneg hpos ⊢ <;> norm_num at hneg <;> norm_num at hpos
    all_goals
      intro h0
      have hz : Z * (1 - Z) ≠ 0 := by
        obtain ⟨hz, hz', -⟩ := hneg
        exact mul_ne_zero hz.ne' (sub_pos.2 hz').ne'
      have hu0' : u' = 0 := by linear_combination hlevel
      subst hu0'
      refine hu.elim (fun hu => ?_) (· rfl)
      rcases mul_eq_zero.1 (show Z * (1 - Z) * u = 0 by
        first | linear_combination h0 / 2 | linear_combination -h0 / 2) with h | h
      exacts [hz h, hu h]
  · rcases hσ true true with e | e <;> rcases hσ true false with e' | e' <;>
      simp only [e, e'] at hneg hpos ⊢ <;> norm_num at hneg <;> norm_num at hpos
    all_goals
      intro h0
      have hx : X * (1 - X) ≠ 0 := by
        obtain ⟨hx, hx', -⟩ := hneg
        exact mul_ne_zero hx.ne' (sub_pos.2 hx').ne'
      have hu0 : u = 0 := by linear_combination hlevel
      subst hu0
      refine hu.elim (· rfl) (fun hu => ?_)
      rcases mul_eq_zero.1 (show X * (1 - X) * u' = 0 by
        first | linear_combination h0 / 2 | linear_combination -h0 / 2) with h | h
      exacts [hx h, hu h]
  · rcases hσ true false with e | e <;> rcases hτ false true with e' | e' <;>
      simp only [e, e'] at hneg hpos ⊢ <;> norm_num at hneg <;> norm_num at hpos
    all_goals
      intro h0
      obtain ⟨hx, hx', hz, hz'⟩ : 0 < X ∧ X < 1 ∧ 0 < Z ∧ Z < 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          linarith [hneg.1, hneg.2.1, hneg.2.2, hpos.1, hpos.2.1, hpos.2.2]
      have hk : (1 - X) * (2 - X - Z) * u' = 0 := by
        first
          | linear_combination h0 - (2 * X - 1 - Z) * hlevel
          | linear_combination -h0 - (2 * X - 1 - Z) * hlevel
      have hu0' : u' = 0 := (mul_eq_zero.1 hk).resolve_left
        (mul_pos (sub_pos.2 hx') (show 0 < 2 - X - Z by linarith)).ne'
      have hu0 : u = 0 := by
        subst hu0'
        exact (mul_eq_zero.1 (show (1 - Z) * u = 0 by linarith)).resolve_left (sub_pos.2 hz').ne'
      exact hu.elim (· hu0) (· hu0')
  · exact absurd trivial hneg

end FloerLinks.Lattice

end
