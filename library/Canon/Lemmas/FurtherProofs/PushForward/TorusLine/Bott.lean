/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusLine.Theta

/-!
# The line of degree one and the Bott class of the plane

Collapse the complement of an open square of the torus.  The pull-back of the projection to the
graph of Clifford multiplication in the plane is a line.  On the square which covers the torus it
has a section with the transitions of the line of degree one: the image of a vector of two theta
functions.  So the line of degree one is the trivial line plus the Bott class.

## Main results

* `KTheory.SpaceK.eq_one_add_bott`: the comparison.
-/

noncomputable section

open Matrix Topology
open scoped FourierTransform OnePoint unitInterval

namespace KTheory.SpaceK

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The standard spinors of the plane. -/
abbrev planeSpinors :=
  standardSpinors (k := 1) G (W := Fin 2 → ℝ) (ContinuousLinearEquiv.refl ℝ _)

/-- The projection to the graph of Clifford multiplication in the plane. -/
abbrev planeProjection : Matrix ((planeSpinors G).EvenIndex ⊕ (planeSpinors G).OddIndex)
    ((planeSpinors G).EvenIndex ⊕ (planeSpinors G).OddIndex)
    C(OnePoint (WithTrivialAction G (Fin 2 → ℝ)), ℂ) :=
  (planeSpinors G).isProperSymbol.graphProjection

theorem parity_iff : ∀ i : Fin (2 ^ 1), Matrix.spinorParity 1 i = true ↔ i = 0 := by
  decide

theorem not_parity_iff : ∀ i : Fin (2 ^ 1), ¬Matrix.spinorParity 1 i = true ↔ i = 1 := by
  decide

local instance : Unique (planeSpinors G).EvenIndex where
  default := ⟨0, (parity_iff 0).2 rfl⟩
  uniq i := Subtype.ext ((parity_iff i.1).1 i.2)

local instance : Unique (planeSpinors G).OddIndex where
  default := ⟨1, (not_parity_iff 1).2 rfl⟩
  uniq i := Subtype.ext ((not_parity_iff i.1).1 i.2)

theorem halfClifford_planeSpinors (v : Fin 2 → ℝ) :
    (planeSpinors G).halfClifford (WithTrivialAction.mk v) default default =
      v 1 + v 0 * Complex.I := by
  change (((v 1 : ℂ) + v 0 * Complex.I) • spinorGrading 0) 0 0 = _
  simp [spinorGrading, spinorParity]

variable {G}

/-- The vector with an even part `a` and an odd part `b`. -/
def planeVector (a b : ℂ) : (planeSpinors G).EvenIndex ⊕ (planeSpinors G).OddIndex → ℂ :=
  Sum.elim (fun _ => a) fun _ => b

theorem eq_planeVector (w : (planeSpinors G).EvenIndex ⊕ (planeSpinors G).OddIndex → ℂ) :
    w = planeVector (w (Sum.inl default)) (w (Sum.inr default)) := by
  ext (i | i)
  · exact congrArg (fun i => w (Sum.inl i)) (Unique.eq_default i)
  · exact congrArg (fun i => w (Sum.inr i)) (Unique.eq_default i)

/-- The image of the projection to the graph is a line. -/
theorem exists_smul_of_planeProjection (z : OnePoint (WithTrivialAction G (Fin 2 → ℝ)))
    {s w : (planeSpinors G).EvenIndex ⊕ (planeSpinors G).OddIndex → ℂ} (h0 : s ≠ 0)
    (hs : (planeProjection G).map (eval z) *ᵥ s = s)
    (hw : (planeProjection G).map (eval z) *ᵥ w = w) : ∃ t : ℂ, w = t • s := by
  induction z using OnePoint.rec with
  | infty =>
    have h1 {s : (planeSpinors G).EvenIndex ⊕ (planeSpinors G).OddIndex → ℂ}
        (hs : (planeProjection G).map (eval ∞) *ᵥ s = s) : s (Sum.inl default) = 0 := by
      have h2 : fromBlocks (0 : Matrix (planeSpinors G).EvenIndex (planeSpinors G).EvenIndex ℂ) 0 0
        (1 : Matrix (planeSpinors G).OddIndex _ ℂ) *ᵥ s = s := hs
      rw [← h2]
      simp [fromBlocks_mulVec]
    have h2 : s (Sum.inr default) ≠ 0 := fun h => h0 (by
      rw [eq_planeVector s, h1 hs, h]
      ext (i | i) <;> rfl)
    refine ⟨w (Sum.inr default) / s (Sum.inr default), ?_⟩
    rw [eq_planeVector w, eq_planeVector s, h1 hs, h1 hw]
    ext (i | i)
    · simp [planeVector]
    · simp [planeVector, h2]
  | coe x =>
    have h1 := congrFun ((planeSpinors G).isProperSymbol.eq_mulVec_of_graphValue hs) default
    have h2 := congrFun ((planeSpinors G).isProperSymbol.eq_mulVec_of_graphValue hw) default
    simp only [mulVec, dotProduct, Fintype.sum_unique] at h1 h2
    have h3 : s (Sum.inl default) ≠ 0 := fun h => h0 (by
      rw [eq_planeVector s, h1, h, mul_zero]
      ext (i | i) <;> rfl)
    refine ⟨w (Sum.inl default) / s (Sum.inl default), ?_⟩
    rw [eq_planeVector w, eq_planeVector s, h1, h2]
    ext (i | i)
    · simp [planeVector, h3]
    · simp only [planeVector, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
      field_simp

/-- The vectors with a nonzero image at a point of the plane. -/
theorem planeProjection_mulVec_ne_zero (v : Fin 2 → ℝ) {a b : ℂ}
    (h : a + (v 1 - v 0 * Complex.I) * b ≠ 0) :
    (planeProjection G).map (eval ((WithTrivialAction.mk v : WithTrivialAction G (Fin 2 → ℝ)) :
      OnePoint (WithTrivialAction G (Fin 2 → ℝ)))) *ᵥ planeVector a b ≠ 0 := fun h1 => h (by
  have h2 : (((planeSpinors G).halfClifford (WithTrivialAction.mk v))ᴴ *ᵥ fun _ => b) default =
      star ((v 1 : ℂ) + v 0 * Complex.I) * b :=
    (Fintype.sum_unique fun i => star ((planeSpinors G).halfClifford (WithTrivialAction.mk v) i
      default) * b).trans (congrArg (star · * b) (halfClifford_planeSpinors G v))
  have h3 : a + (((planeSpinors G).halfClifford (WithTrivialAction.mk v))ᴴ *ᵥ fun _ => b) default =
    0 := congrFun ((planeSpinors G).isProperSymbol.add_eq_zero_of_graphValue h1) default
  rw [h2] at h3
  simpa [sub_eq_add_neg] using h3)

/-- The vectors with a nonzero image at infinity. -/
theorem planeProjection_infty_mulVec_ne_zero {a b : ℂ} (h : b ≠ 0) :
    (planeProjection G).map (eval ∞) *ᵥ planeVector a b ≠ 0 := fun h1 => h (by
  have h2 : fromBlocks (0 : Matrix (planeSpinors G).EvenIndex (planeSpinors G).EvenIndex ℂ) 0 0
    (1 : Matrix (planeSpinors G).OddIndex _ ℂ) *ᵥ planeVector a b = 0 := h1
  have h3 := congrFun h2 (Sum.inr default)
  simpa [fromBlocks_mulVec, planeVector] using h3)

/-- A homeomorphism of the unit interval that takes `a` to one half. -/
def middle (a s : ℝ) : ℝ :=
  s * (1 - a) / (s * (1 - a) + (1 - s) * a)

section

variable {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)

include ha

theorem middle_pos {s : ℝ} (hs : s ∈ I) : 0 < s * (1 - a) + (1 - s) * a := by
  rcases hs.1.eq_or_lt with rfl | h
  · simpa using ha.1
  · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.2 ha.2))
      (mul_nonneg (sub_nonneg.2 hs.2) ha.1.le)

theorem middle_mem {s : ℝ} (hs : s ∈ I) : middle a s ∈ I :=
  ⟨div_nonneg (mul_nonneg hs.1 (sub_nonneg.2 ha.2.le)) (middle_pos ha hs).le,
    (div_le_one (middle_pos ha hs)).2 (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.2 hs.2) ha.1.le))⟩

theorem middle_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : middle a s ∈ Set.Ioo (0 : ℝ) 1 :=
  have h := middle_pos ha (Set.Ioo_subset_Icc_self hs)
  ⟨div_pos (mul_pos hs.1 (sub_pos.2 ha.2)) h,
    (div_lt_one h).2 (lt_add_of_pos_right _ (mul_pos (sub_pos.2 hs.2) ha.1))⟩

theorem middle_sub {s : ℝ} (hs : s ∈ I) :
    2 * (s * (1 - a) + (1 - s) * a) * (middle a s - 1 / 2) = s - a := by
  have h : middle a s * _ = _ := div_mul_cancel₀ (s * (1 - a)) (middle_pos ha hs).ne'
  linear_combination 2 * h

theorem middle_one : middle a 1 = 1 := by
  have h := (sub_pos.2 ha.2).ne'
  simp [middle, h]

theorem continuous_middle : Continuous fun s : I => middle a s :=
  Continuous.div (by fun_prop) (by fun_prop) fun s => (middle_pos ha s.2).ne'

end

theorem middle_zero (a : ℝ) : middle a 0 = 0 := by
  simp [middle]

/-- A vector of two functions on the square with the transitions of the line of degree one. -/
def squareSection (a s t : ℝ) : (planeSpinors G).EvenIndex ⊕ (planeSpinors G).OddIndex → ℂ :=
  (𝐞 ((s - 1 / 2 - middle a s) * middle a t) : ℂ) •
    planeVector ((𝐞 (middle a s) - 1) * (middle a t * (1 - middle a t)))
      (1 - middle a t + middle a t * 𝐞 (middle a s))

theorem squareSection_one_left {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    squareSection (G := G) a 1 t = squareSection a 0 t := by
  have h : (𝐞 1 : ℂ) = 1 := by
    have := fourierChar_intCast 1
    simpa using congrArg ((↑) : Circle → ℂ) this
  simp only [squareSection, middle_zero, middle_one ha, h, AddChar.map_zero_eq_one, Circle.coe_one]
  norm_num

theorem squareSection_one_right {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (s : ℝ) :
    squareSection (G := G) a s 1 = (𝐞 (s - 1 / 2) : ℂ) • squareSection a s 0 := by
  have h : (𝐞 (s - 1 / 2 - middle a s) : ℂ) * 𝐞 (middle a s) = 𝐞 (s - 1 / 2) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
  ext (i | i)
  · simp [squareSection, middle_zero, middle_one ha, planeVector]
  · simpa [squareSection, middle_zero, middle_one ha, planeVector] using h

theorem continuous_squareSection {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous fun x : I × I => squareSection (G := G) a x.1 x.2 := by
  have h := continuous_middle ha
  have h1 : Continuous fun x : I × I => middle a x.1 := h.comp continuous_fst
  have h2 : Continuous fun x : I × I => middle a x.2 := h.comp continuous_snd
  have h3 : Continuous fun x : I × I =>
    (𝐞 (((x.1 : ℝ) - 1 / 2 - middle a x.1) * middle a x.2) : ℂ) := by fun_prop
  refine h3.smul (continuous_pi fun i => ?_)
  rcases i with i | i
  · simp only [planeVector, Sum.elim_inl]
    fun_prop
  · simp only [planeVector, Sum.elim_inr]
    fun_prop

/-- The points of the interval with one image on the circle. -/
theorem fourierChar_sub_half {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I)
    (h : 𝐞 (s - 1 / 2) = 𝐞 (s' - 1 / 2)) : s' = s ∨ s = 0 ∧ s' = 1 ∨ s = 1 ∧ s' = 0 := by
  obtain ⟨m, hm⟩ := fourierChar_eq_iff.1 h
  have h1 : (m : ℝ) ≤ 1 := by linarith [hs.1, hs'.2]
  have h2 : (-1 : ℝ) ≤ m := by linarith [hs.2, hs'.1]
  have h3 : m ≤ 1 := by exact_mod_cast h1
  have h4 : -1 ≤ m := by exact_mod_cast h2
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · push_cast at hm
    exact Or.inr (Or.inr ⟨by linarith [hs.2, hs'.1], by linarith [hs.2, hs'.1]⟩)
  · exact Or.inl (by simpa using hm)
  · push_cast at hm
    exact Or.inr (Or.inl ⟨by linarith [hs.1, hs'.2], by linarith [hs.1, hs'.2]⟩)

/-- The transitions of the vector of functions. -/
theorem squareSection_eq {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {s s' t t' : ℝ} (hs : s ∈ I)
    (hs' : s' ∈ I) (ht : t ∈ I) (ht' : t' ∈ I) (h : 𝐞 (s - 1 / 2) = 𝐞 (s' - 1 / 2))
    (h' : 𝐞 (t - 1 / 2) = 𝐞 (t' - 1 / 2)) :
    squareSection (G := G) a s' t' = (𝐞 ((s - 1 / 2) * (t' - t)) : ℂ) • squareSection a s t := by
  have h1 : squareSection (G := G) a s' t' = squareSection a s t' := by
    rcases fourierChar_sub_half hs hs' h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact squareSection_one_left ha t'
    · exact (squareSection_one_left ha t').symm
  rw [h1]
  rcases fourierChar_sub_half ht ht' h' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp
  · rw [sub_zero, mul_one (s - 1 / 2), squareSection_one_right ha]
  · rw [squareSection_one_right ha, smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    simp

/-- The vector of functions is not orthogonal to the graph of Clifford multiplication. -/
theorem squareSection_add_ne_zero {X Y : ℝ} (hX : X ∈ Set.Ioo (0 : ℝ) 1)
    (hY : Y ∈ Set.Ioo (0 : ℝ) 1) {v : Fin 2 → ℝ} (h0 : 0 ≤ v 0 * (X - 1 / 2))
    (h1 : 0 ≤ v 1 * (Y - 1 / 2)) :
    (𝐞 X - 1 : ℂ) * (Y * (1 - Y)) + (v 1 - v 0 * Complex.I) * (1 - Y + Y * 𝐞 X) ≠ 0 := fun h => by
  set C := Real.cos (Real.pi * X)
  set S := Real.sin (Real.pi * X)
  have hS : 0 < S := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hX.1)
    (mul_lt_of_lt_one_right Real.pi_pos hX.2)
  have hC : v 0 * C ≤ 0 := by
    rcases lt_trichotomy X (1 / 2) with h2 | h2 | h2
    · exact mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonneg_left h0 (sub_neg.2 h2))
        (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
          (by nlinarith [Real.pi_pos, hX.1]) (by nlinarith [Real.pi_pos]))
    · have h3 : C = 0 := by rw [← Real.cos_pi_div_two, ← mul_one_div, ← h2]
      rw [h3, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (nonneg_of_mul_nonneg_left h0 (sub_pos.2 h2))
        (Real.cos_nonpos_of_pi_div_two_le_of_le
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hX.2]))
  have h2 : (𝐞 X : ℂ) = (C + S * Complex.I) * (C + S * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_add,
      Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  have h3 : ((C : ℂ) + S * Complex.I) * (C - S * Complex.I) = 1 := by
    have h3 : (C : ℂ) ^ 2 + S ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * X)
    linear_combination h3 - (S : ℂ) ^ 2 * Complex.I_sq
  rw [h2] at h
  have h4 : ((C + S * Complex.I) - (C - S * Complex.I)) * (Y * (1 - Y)) +
      (v 1 - v 0 * Complex.I) * ((1 - Y) * (C - S * Complex.I) + Y * (C + S * Complex.I)) = 0 := by
    linear_combination (C - S * Complex.I) * h - ((C + S * Complex.I) * (Y * (1 - Y)) +
      (v 1 - v 0 * Complex.I) * Y * (C + S * Complex.I)) * h3
  have h5 := congrArg Complex.im h4
  simp at h5
  have h6 : 0 < S * (Y * (1 - Y)) := mul_pos hS (mul_pos hY.1 (sub_pos.2 hY.2))
  have h7 := mul_nonneg h1 hS.le
  linarith

/-- The square covers the torus. -/
theorem isQuotientMap_square : IsQuotientMap fun x : I × I =>
    Prod.map 𝐞 𝐞 ((x.1 : ℝ) - 1 / 2, (x.2 : ℝ) - 1 / 2) := by
  refine IsQuotientMap.of_surjective_continuous (fun z => ?_) (by fun_prop)
  have h (z : Circle) : ∃ s : I, 𝐞 ((s : ℝ) - 1 / 2) = z := by
    obtain ⟨x, rfl⟩ := isOpenQuotientMap_fourierChar.surjective z
    refine ⟨⟨Int.fract (x + 1 / 2), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [eq_comm, fourierChar_eq_iff]
    refine ⟨-⌊x + 1 / 2⌋, ?_⟩
    push_cast
    rw [← Int.self_sub_floor]
    ring
  obtain ⟨s, hs⟩ := h z.1
  obtain ⟨t, ht⟩ := h z.2
  exact ⟨(s, t), Prod.ext hs ht⟩

section

variable {r : ℝ → ℝ} (hr : StrictMono r) (hb : ∀ t, |r t| < Real.pi)

include hb in
theorem add_half_mem (t : ℝ) : r t / (2 * Real.pi) + 1 / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := abs_lt.1 (hb t)
  have h1 : |r t / (2 * Real.pi)| < 1 / 2 := by
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    linarith [hb t]
  have h2 := abs_lt.1 h1
  exact ⟨by linarith, by linarith⟩

include hb in
theorem eq_add_half {s : ℝ} (hs : s ∈ I) {t : ℝ} (h : 𝐞 (s - 1 / 2) = Circle.exp (r t)) :
    s = r t / (2 * Real.pi) + 1 / 2 := by
  have h0 := add_half_mem hb t
  have h1 : 𝐞 (s - 1 / 2) = 𝐞 (r t / (2 * Real.pi) + 1 / 2 - 1 / 2) := by
    rw [h, Real.fourierChar_apply', add_sub_cancel_right, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  rcases fourierChar_sub_half hs (Set.Ioo_subset_Icc_self h0) h1 with h2 | h2 | h2
  · exact h2.symm
  · exact absurd h2.2 h0.2.ne
  · exact absurd h2.2 h0.1.ne'

include hr hb in
theorem mul_middle_nonneg (t : ℝ) :
    0 ≤ t * (middle (r 0 / (2 * Real.pi) + 1 / 2) (r t / (2 * Real.pi) + 1 / 2) - 1 / 2) := by
  have h0 := add_half_mem hb 0
  have ht := Set.Ioo_subset_Icc_self (add_half_mem hb t)
  refine (mul_nonneg_iff_of_pos_left (mul_pos two_pos (middle_pos h0 ht))).1 ?_
  rw [mul_left_comm, middle_sub h0 ht, add_sub_add_right_eq_sub, ← sub_div, ← mul_div_assoc]
  refine div_nonneg ?_ Real.two_pi_pos.le
  rcases le_total 0 t with h | h
  · exact mul_nonneg h (sub_nonneg.2 (hr.monotone h))
  · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (hr.monotone h))

end

/-- **The line of degree one and the Bott class.** -/
theorem eq_one_add_bott {ℓ : SpaceK G (Circle × Circle)}
    (hℓ : HasSection (Prod.map 𝐞 𝐞) (fun P Q : ℝ × ℝ => 𝐞 (P.1 * (Q.2 - P.2))) ℓ) {r : ℝ → ℝ}
    (hr : StrictMono r) (hb : ∀ t, |r t| < Real.pi)
    (c : C(Circle × Circle, OnePoint (WithTrivialAction G (Fin 2 → ℝ))))
    (h1 : ∀ v : Fin 2 → ℝ, c (Circle.exp (r (v 0)), Circle.exp (r (v 1))) =
      (WithTrivialAction.mk v : WithTrivialAction G (Fin 2 → ℝ)))
    (h2 : ∀ z, (∀ v : Fin 2 → ℝ, z ≠ (Circle.exp (r (v 0)), Circle.exp (r (v 1)))) → c z = ∞) :
    ℓ = one G _ + pullCollapse c
      (bottClass (k := 1) G (W := Fin 2 → ℝ) (ContinuousLinearEquiv.refl ℝ _)) := by
  let a := r 0 / (2 * Real.pi) + 1 / 2
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := add_half_mem hb 0
  let p (x : I × I) : Circle × Circle := Prod.map 𝐞 𝐞 ((x.1 : ℝ) - 1 / 2, (x.2 : ℝ) - 1 / 2)
  have hF (x : I × I) :
      (planeProjection G).map (eval (c (p x))) *ᵥ squareSection a x.1 x.2 ≠ 0 := by
    by_cases h : ∃ v : Fin 2 → ℝ, p x = (Circle.exp (r (v 0)), Circle.exp (r (v 1)))
    · obtain ⟨v, hv⟩ := h
      rw [hv, h1, squareSection, mulVec_smul]
      refine smul_ne_zero (Circle.coe_ne_zero _) (planeProjection_mulVec_ne_zero v ?_)
      have h3 := eq_add_half hb x.1.2 (Prod.ext_iff.1 hv).1
      have h4 := eq_add_half hb x.2.2 (Prod.ext_iff.1 hv).2
      rw [h3, h4]
      exact squareSection_add_ne_zero (middle_mem_Ioo ha (add_half_mem hb _))
        (middle_mem_Ioo ha (add_half_mem hb _)) (mul_middle_nonneg hr hb _)
        (mul_middle_nonneg hr hb _)
    · rw [h2 _ (not_exists.1 h), squareSection, mulVec_smul]
      refine smul_ne_zero (Circle.coe_ne_zero _)
        (planeProjection_infty_mulVec_ne_zero fun h3 => h ?_)
      obtain ⟨h4, h5⟩ := eq_neg_one_of_add_mul_eq_zero (middle_mem ha x.2.2).1
        (middle_mem ha x.2.2).2 h3
      have h6 : middle a x.1 = 1 / 2 := by
        obtain ⟨m, hm⟩ := fourierChar_eq_iff.1 (Circle.ext (fourierChar_half.trans h5.symm))
        obtain ⟨h6, h7⟩ := middle_mem ha x.1.2
        rw [hm] at h6 h7
        have h8 : (m : ℝ) < 1 := by linarith
        have h9 : (-1 : ℝ) < m := by linarith
        obtain rfl : m = 0 := by
          have h8 : m < 1 := by exact_mod_cast h8
          have h9 : -1 < m := by exact_mod_cast h9
          omega
        simpa using hm
      have h7 {s : ℝ} (hs : s ∈ I) (h : middle a s = 1 / 2) :
          𝐞 (s - 1 / 2) = Circle.exp (r 0) := by
        have h8 := middle_sub ha hs
        rw [h, sub_self, mul_zero, eq_comm, sub_eq_zero] at h8
        rw [h8, add_sub_cancel_right, Real.fourierChar_apply',
          mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact ⟨0, Prod.ext (h7 x.1.2 h6) (h7 x.2.2 h4)⟩
  have hP : IsIdempotentElem (planeProjection G) :=
    (planeSpinors G).isProperSymbol.isIdempotentElem_graphProjection
  have hE := isIdempotentElem_map_algHom hP (ContinuousMap.compRightAlgHom ℂ ℂ c)
  have hE' (x : I × I) : (planeProjection G).map (eval (c (p x))) *
      (planeProjection G).map (eval (c (p x))) = (planeProjection G).map (eval (c (p x))) := by
    rw [← Matrix.map_mul, hP.eq]
  have h3 : ℓ = ofIdem ((planeProjection G).map (ContinuousMap.compRightAlgHom ℂ ℂ c)) hE := by
    refine HasFrame.unique isQuotientMap_square (hℓ.comp
      (g := fun x : I × I => ((x.1 : ℝ) - 1 / 2, (x.2 : ℝ) - 1 / 2)) (by fun_prop))
      (hasSection_ofIdem isQuotientMap_square.continuous hE
        (s := fun x => (planeProjection G).map (eval (c (p x))) *ᵥ squareSection a x.1 x.2)
        ?_ hF (fun x => ?_) (fun x v => ?_) fun x y h => ?_)
    · exact Continuous.matrix_mulVec (continuous_matrix fun i j => (planeProjection G i
        j).continuous.comp (c.continuous.comp isQuotientMap_square.continuous))
        (continuous_squareSection ha)
    · exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ squareSection a x.1 x.2) (hE' x))
    · exact exists_smul_of_planeProjection (c (p x)) (hF x)
        ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ squareSection a x.1 x.2) (hE' x)))
        ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) (hE' x)))
    · have h4 := squareSection_eq (G := G) ha x.1.2 y.1.2 x.2.2 y.2.2 (Prod.ext_iff.1 h).1
        (Prod.ext_iff.1 h).2
      rw [← sub_sub_sub_cancel_right (y.2 : ℝ) x.2 (1 / 2)] at h4
      exact (congrArg₂ (fun z v => (planeProjection G).map (eval (c z)) *ᵥ v) h.symm h4).trans
        (mulVec_smul _ _ _)
  rw [h3, ← sub_eq_iff_eq_add']
  refine Eq.symm ((map_sub (pullCollapse c) _ _).trans (congrArg₂ (· - ·)
    ((map_idemClass _ _ _ _ _).trans (idemClass_eq_ofIdem ?_ _ _ _))
    ((map_idemClass _ _ _ _ _).trans ((idemClass_eq_ofIdem ?_ _ _ _).trans ?_))))
  · exact MonoidHom.ext fun g => (congrArg₂ (fromBlocks · 0 0 ·)
      (submatrix_one _ Subtype.val_injective) (submatrix_one _ Subtype.val_injective)).trans
      fromBlocks_one
  · exact MonoidHom.ext fun g => submatrix_one _ Subtype.val_injective
  · have hp := isQuotientMap_square
    exact (idemClass_of_eq _ _ IsIdempotentElem.one _ (intertwines_trivial _)
      (Matrix.map_one _ (map_zero _) (map_one _))).trans (HasFrame.unique hp
      (hasSection_ofIdem_one G hp.continuous IsIdempotentElem.one)
      (hasSection_one G hp.continuous))

end KTheory.SpaceK
