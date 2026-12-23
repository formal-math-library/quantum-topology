/-
Bounds for the fixed points of the integral operator of the Wirtinger–KZ system, and the
Wirtinger–KZ system of a tame string picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.WirtingerKZStep
import Canon.Lemmas.Kontsevich.Milnor.StringPictureEdges
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Wirtinger–KZ system of a tame string picture

A string picture is *tame* with respect to a weight `W`, a function of the height whose
integral over an interval of length `ℓ` is at most `D √ℓ`, if the form of a pair of edges is at
most `C W`, except for the two edges at a critical point, for which the form times the square
root of the distance to the critical level is at most `C W`.  For a fixed point `Θ` of the
integral operator `kzStep` of a tame picture, induction on the length of the word shows that
every coefficient is continuous along the edges, bounded by a constant that only depends on the
number of edges, on `C`, on `D`, on a bound of the lengths of the edges and on the length of the
word, and that the values on the two edges at a critical point differ by at most this constant
times the square root of the distance to the critical level.  This last estimate balances the
simple pole of the form of these two edges at the critical level, so that the right-hand side
of the system is dominated by a multiple of the weight.  Hence the fixed point solves the
Wirtinger–KZ system.

## Main definitions and statements

* `StringPicture.IsTame`: tame string pictures.
* `StringPicture.solConst`, `StringPicture.rateConst`: the constants.
* `StringPicture.IsTame.isKZBounded`: the bounds of the coefficients of a fixed point.
* `StringPicture.IsTame.norm_solRate_le`: the right-hand side is dominated by the weight.
* `StringPicture.IsTame.isWirtingerKZ`: a fixed point solves the Wirtinger–KZ system.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace Kontsevich

namespace Milnor

variable {m : ℕ}

/-- The constant `(2πi)⁻¹` has norm at most one. -/
theorem norm_two_pi_I_inv_le : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  refine inv_le_one_of_one_le₀ ?_
  nlinarith [Real.two_le_pi]

/-- The coefficients of a variable have norm at most one. -/
theorem norm_wordGen_le (i : Fin m) (w : List (Fin m)) : ‖wordGen i w‖ ≤ 1 := by
  unfold wordGen
  split_ifs <;> simp

namespace StringPicture

open Invariance

variable {N : StringPicture m}

/-! ### Edges before an edge -/

/-- An edge is not before itself. -/
theorem notMem_before_self (e : Fin N.c) : e ∉ N.before e := by
  simp [before]

/-- The edges before the edge after `e` are `e` and the edges before `e`. -/
theorem IsTip.before_next {e : Fin N.c} (he : N.IsTip e) :
    N.before (N.next e) = insert e (N.before e) := by
  ext e'
  simp only [before, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    he.strand_next]
  have h1 := he.val_next
  constructor
  · rintro ⟨hlt, hs⟩
    rw [Fin.lt_def, h1] at hlt
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
    · exact Or.inr ⟨h, hs⟩
    · exact Or.inl (Fin.ext h)
  · rintro (rfl | ⟨hlt, hs⟩)
    · exact ⟨by rw [Fin.lt_def, h1]; exact Nat.lt_succ_self _, rfl⟩
    · exact ⟨by rw [Fin.lt_def, h1]; exact Nat.lt_succ_of_lt hlt, hs⟩

/-- There is no edge before the first edge of a string. -/
theorem before_eq_empty (hmono : Monotone N.strand) {e : Fin N.c} (he : N.IsFirst e) :
    N.before e = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e' he'
  simp only [before, Finset.mem_filter, Finset.mem_univ, true_and] at he'
  obtain ⟨hlt, hs⟩ := he'
  have hg : (e : ℕ) - 1 < N.c := lt_of_le_of_lt (Nat.sub_le _ _) e.2
  have hpos : 0 < (e : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hlt
  refine he ⟨(e : ℕ) - 1, hg⟩ (by simp only; omega) ?_
  have h1 : N.strand e' ≤ N.strand ⟨(e : ℕ) - 1, hg⟩ :=
    hmono (Fin.le_def.2 (by simp only; omega))
  have h2 : N.strand ⟨(e : ℕ) - 1, hg⟩ ≤ N.strand e :=
    hmono (Fin.le_def.2 (by simp only; omega))
  exact le_antisymm h2 (hs ▸ h1)

/-- There are at most as many edges before an edge as edges. -/
theorem card_before_le (e : Fin N.c) : ((N.before e).card : ℝ) ≤ N.c := by
  have h := Finset.card_le_univ (N.before e)
  rw [Fintype.card_fin] at h
  exact_mod_cast h

/-- The sign of an edge has norm one. -/
theorem norm_dir (N : StringPicture m) (f : Fin N.c) : ‖N.dir f‖ = 1 := by
  unfold dir
  split_ifs <;> simp

open Classical in
/-- The cut-off right-hand side of the Wirtinger–KZ system, as a sum over the other edges. -/
theorem solRate_eq_sum (Θ : Fin N.c → ℝ → List (Fin m) → ℂ) (e : Fin N.c) (s : ℝ)
    (w : List (Fin m)) :
    N.solRate Θ e s w = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∑ f : Fin N.c, if f ≠ e ∧ N.Alive e s ∧ N.Alive f s then
        N.dir f * N.form (e, f) s * wordBracket (Θ e s) (Θ f s) w else 0 := by
  unfold solRate kzRate
  by_cases h : N.Alive e s
  · rw [if_pos h]
    simp only [h, true_and]
  · rw [if_neg h]
    simp only [h, false_and, and_false, if_false, Finset.sum_const_zero, mul_zero]

/-- The commutator of the series on two edges is continuous in the height, if the coefficients
of the shorter words are. -/
theorem continuous_wordBracket {Θ : Fin N.c → ℝ → List (Fin m) → ℂ} {w : List (Fin m)}
    (hnil : ∀ e t, Θ e t [] = 0)
    (hcut : ∀ u : List (Fin m), 0 < u.length → u.length < w.length →
      ∀ e, Continuous fun t => Θ e t u) (e f : Fin N.c) :
    Continuous fun s => wordBracket (Θ e s) (Θ f s) w := by
  have h : (fun s => wordBracket (Θ e s) (Θ f s) w) = fun s =>
      ∑ i ∈ Finset.Ioo 0 w.length, (Θ e s (w.take i) * Θ f s (w.drop i)
        - Θ f s (w.take i) * Θ e s (w.drop i)) :=
    funext fun s => wordBracket_eq_sum_Ioo (hnil e s) (hnil f s) w
  rw [h]
  refine continuous_finsetSum _ fun i hi => ?_
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := length_take_drop_of_mem_Ioo hi
  exact ((hcut _ h0 h1 e).mul (hcut _ h2 h3 f)).sub ((hcut _ h0 h1 f).mul (hcut _ h2 h3 e))

/-! ### Tame pictures -/

/-- A string picture is tame with respect to the weight `W` and the constants `C`, `D`, `L`:
the edges are numbered string after string, the first edge of a string descends, the edge after
a critical point starts at its level and the intervals of heights have length at most `L`; the
weight is not negative, integrable over every interval, and its integral over an interval of
length `ℓ` is at most `D √ℓ`; the form of a pair of different edges is continuous on their
common heights and at most `C W`, except for the two edges at a critical point, for which the
form times the square root of the distance to the critical level is at most `C W`. -/
structure IsTame (N : StringPicture m) (W : ℝ → ℝ) (C D L : ℝ) : Prop where
  /-- The edges are numbered string after string. -/
  strand_mono : Monotone N.strand
  /-- The first edge of a string descends. -/
  first_down : ∀ e, N.IsFirst e → N.up e = false
  /-- The edge after a critical point starts at the level of the critical point. -/
  start_next : ∀ e, N.IsTip e → N.startLevel (N.next e) = N.tipLevel e
  /-- The intervals of heights are not reversed. -/
  lo_le_hi : ∀ e, N.lo e ≤ N.hi e
  /-- The intervals of heights have length at most `L`. -/
  length_le : ∀ e, N.hi e - N.lo e ≤ L
  /-- The weight is not negative. -/
  weight_nonneg : ∀ s, 0 ≤ W s
  /-- The weight is integrable over every interval. -/
  intervalIntegrable_weight : ∀ x y, IntervalIntegrable W volume x y
  /-- The integral of the weight over an interval of length `ℓ` is at most `D √ℓ`. -/
  integral_weight_le : ∀ x y, |∫ s in x..y, W s| ≤ D * Real.sqrt |y - x|
  /-- The constant of the bounds of the forms is not negative. -/
  const_nonneg : 0 ≤ C
  /-- The form of a pair of different edges is continuous on their common heights. -/
  continuousOn_form : ∀ e f, e ≠ f →
    ContinuousOn (N.form (e, f)) {t | N.Alive e t ∧ N.Alive f t}
  /-- The form of a pair of different edges that are not the two edges at a critical point is
  at most `C W`. -/
  norm_form_le : ∀ e f s, e ≠ f → N.Alive e s → N.Alive f s → ¬ (N.IsTip e ∧ f = N.next e) →
    ¬ (N.IsTip f ∧ e = N.next f) → ‖N.form (e, f) s‖ ≤ C * W s
  /-- The form of the two edges at a critical point, times the square root of the distance to
  the critical level, is at most `C W`. -/
  norm_form_tip_le : ∀ e s, N.IsTip e → N.Alive e s → N.Alive (N.next e) s →
    ‖N.form (e, N.next e) s‖ * Real.sqrt |s - N.tipLevel e| ≤ C * W s

/-- The constant of the bound of the right-hand side of the Wirtinger–KZ system on the words of
length at most `n` by the weight, for a picture with `c` edges whose coefficients on the shorter
words are at most `K`. -/
def rateConst (c : ℕ) (C K : ℝ) (n : ℕ) : ℝ := c * (n * (2 * K ^ 2) * C)

/-- The constant of the bounds of the coefficients of the words of length at most `n` of a
fixed point of the integral operator of a tame picture with `c` edges. -/
def solConst (c : ℕ) (C D L : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + (c + 1) * (rateConst c C (solConst c C D L n) (n + 1) * D * Real.sqrt L)
      + 2 * (rateConst c C (solConst c C D L n) (n + 1) * D)

/-- The constant `rateConst` is not negative. -/
theorem rateConst_nonneg (c : ℕ) {C : ℝ} (hC : 0 ≤ C) (K : ℝ) (n : ℕ) :
    0 ≤ rateConst c C K n := by
  unfold rateConst
  positivity

/-- The constant `solConst` is not negative. -/
theorem solConst_nonneg (c : ℕ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (L : ℝ) (n : ℕ) :
    0 ≤ solConst c C D L n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    have h := rateConst_nonneg c hC (solConst c C D L n) (n + 1)
    unfold solConst
    positivity

/-- The coefficient of the word `w` of the family `Θ` is continuous in the height, at most `K`
on the closed intervals of heights of the edges, and its values on the two edges at a critical
point differ by at most `K` times the square root of the distance to the critical level. -/
structure IsKZBounded (N : StringPicture m) (Θ : Fin N.c → ℝ → List (Fin m) → ℂ) (K : ℝ)
    (w : List (Fin m)) : Prop where
  /-- The coefficient is continuous in the height. -/
  continuous : ∀ e, Continuous fun t => Θ e t w
  /-- The coefficient is at most `K` on the closed interval of heights of each edge. -/
  norm_le : ∀ e, ∀ t ∈ Icc (N.lo e) (N.hi e), ‖Θ e t w‖ ≤ K
  /-- The coefficients on the two edges at a critical point differ by at most `K` times the
  square root of the distance to the critical level. -/
  norm_sub_le : ∀ e, N.IsTip e → ∀ t,
    ‖Θ e t w - Θ (N.next e) t w‖ ≤ K * Real.sqrt |t - N.tipLevel e|

namespace IsTame

variable {W : ℝ → ℝ} {C D L K : ℝ} {Θ : Fin N.c → ℝ → List (Fin m) → ℂ} {w : List (Fin m)}
  {n : ℕ}

/-- The constant of the integrals of the weight of a tame picture is not negative. -/
theorem D_nonneg (hN : N.IsTame W C D L) : 0 ≤ D := by
  have h := hN.integral_weight_le 0 1
  rw [sub_zero, abs_one, Real.sqrt_one, mul_one] at h
  exact (abs_nonneg _).trans h

/-- The two ends of the interval of heights of an edge of a tame picture are at distance at
most `L`. -/
theorem abs_tipLevel_sub_startLevel_le (hN : N.IsTame W C D L) (e : Fin N.c) :
    |N.tipLevel e - N.startLevel e| ≤ L := by
  have h1 := hN.lo_le_hi e
  have h2 := hN.length_le e
  unfold tipLevel Picture.tipLevel startLevel
  split_ifs
  · rwa [abs_of_nonneg (sub_nonneg.2 h1)]
  · rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]

/-- A height of the closed interval of an edge of a tame picture is at distance at most `L`
from the start of the edge. -/
theorem abs_sub_startLevel_le (hN : N.IsTame W C D L) {e : Fin N.c} {t : ℝ}
    (ht : t ∈ Icc (N.lo e) (N.hi e)) : |t - N.startLevel e| ≤ L := by
  have h2 := hN.length_le e
  unfold startLevel
  split_ifs
  · rw [abs_of_nonneg (sub_nonneg.2 ht.1)]
    linarith [ht.2]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
    linarith [ht.1]

/-- A measurable function dominated by a multiple of the weight is integrable over every
interval. -/
theorem intervalIntegrable_of_norm_le (hN : N.IsTame W C D L) {g : ℝ → ℂ} {R : ℝ}
    (hg : Measurable g) (hle : ∀ s, ‖g s‖ ≤ R * W s) (x y : ℝ) :
    IntervalIntegrable g volume x y :=
  ((hN.intervalIntegrable_weight x y).const_mul R).mono_fun' hg.aestronglyMeasurable
    (Eventually.of_forall hle)

/-- The integral over an interval of length `ℓ` of a function dominated by `R` times the weight
is at most `R D √ℓ`. -/
theorem norm_integral_le (hN : N.IsTame W C D L) {g : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hle : ∀ s, ‖g s‖ ≤ R * W s) (x y : ℝ) :
    ‖∫ s in x..y, g s‖ ≤ R * D * Real.sqrt |y - x| := by
  have h1 := intervalIntegral.norm_integral_le_abs_of_norm_le (μ := volume) (a := x) (b := y)
    (Eventually.of_forall hle) ((hN.intervalIntegrable_weight x y).const_mul R)
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hR] at h1
  calc ‖∫ s in x..y, g s‖ ≤ R * |∫ s in x..y, W s| := h1
    _ ≤ R * (D * Real.sqrt |y - x|) :=
      mul_le_mul_of_nonneg_left (hN.integral_weight_le x y) hR
    _ = R * D * Real.sqrt |y - x| := by ring

/-- The cut-off right-hand side of the Wirtinger–KZ system of a tame picture is measurable in
the height, if the commutators are continuous. -/
theorem measurable_solRate (hN : N.IsTame W C D L)
    (hB : ∀ e f, Continuous fun s => wordBracket (Θ e s) (Θ f s) w) (e : Fin N.c) :
    Measurable fun s => N.solRate Θ e s w := by
  classical
  simp only [solRate_eq_sum]
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun f _ => ?_)
  by_cases hfe : f = e
  · simp only [hfe, ne_eq, not_true_eq_false, false_and, if_false]
    exact measurable_const
  · have hU : IsOpen {s | N.Alive e s ∧ N.Alive f s} :=
      (isOpen_Ioo (a := N.lo e) (b := N.hi e)).inter (isOpen_Ioo (a := N.lo f) (b := N.hi f))
    have hc : ContinuousOn
        (fun s => N.dir f * N.form (e, f) s * wordBracket (Θ e s) (Θ f s) w)
        {s | N.Alive e s ∧ N.Alive f s} :=
      (continuousOn_const.mul (hN.continuousOn_form e f (Ne.symm hfe))).mul
        (hB e f).continuousOn
    have h := hc.measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const
      hU.measurableSet
    have hfun : (fun s => if f ≠ e ∧ N.Alive e s ∧ N.Alive f s then
        N.dir f * N.form (e, f) s * wordBracket (Θ e s) (Θ f s) w else 0) =
        {s | N.Alive e s ∧ N.Alive f s}.piecewise
          (fun s => N.dir f * N.form (e, f) s * wordBracket (Θ e s) (Θ f s) w) fun _ => 0 := by
      funext s
      simp only [Set.piecewise, Set.mem_ofPred_eq, hfe, ne_eq, not_false_eq_true, true_and]
    rw [hfun]
    exact h

/-- The cut-off right-hand side of the Wirtinger–KZ system of a tame picture is dominated by the
weight, on a word whose proper cuts have bounded coefficients. -/
theorem norm_solRate_le_of_cuts (hN : N.IsTame W C D L) (hnil : ∀ e t, Θ e t [] = 0)
    (hn : w.length ≤ n) (hK : 0 ≤ K)
    (hcut : ∀ u : List (Fin m), 0 < u.length → u.length < w.length → N.IsKZBounded Θ K u)
    (e : Fin N.c) (s : ℝ) :
    ‖N.solRate Θ e s w‖ ≤ rateConst N.c C K n * W s := by
  classical
  have hW := hN.weight_nonneg s
  have hC := hN.const_nonneg
  have hxK : ∀ g, N.Alive g s → ∀ u : List (Fin m), 0 < u.length → u.length < w.length →
      ‖Θ g s u‖ ≤ K := fun g hg u h0 h1 => (hcut u h0 h1).norm_le g s ⟨hg.1.le, hg.2.le⟩
  have hterm : ∀ f : Fin N.c, ‖(if f ≠ e ∧ N.Alive e s ∧ N.Alive f s then
      N.dir f * N.form (e, f) s * wordBracket (Θ e s) (Θ f s) w else 0)‖ ≤
      n * (2 * K ^ 2) * C * W s := by
    intro f
    split_ifs with h
    · obtain ⟨hfe, hes, hfs⟩ := h
      rw [norm_mul, norm_mul, norm_dir, one_mul]
      by_cases hA : N.IsTip e ∧ f = N.next e
      · obtain ⟨hte, rfl⟩ := hA
        have hB := norm_wordBracket_le_of_sub (hnil e s) (hnil (N.next e) s) hn hK
          (δ := K * Real.sqrt |s - N.tipLevel e|) (by positivity) (hxK e hes)
          fun u h0 h1 => (hcut u h0 h1).norm_sub_le e hte s
        have hF := hN.norm_form_tip_le e s hte hes hfs
        calc ‖N.form (e, N.next e) s‖ * ‖wordBracket (Θ e s) (Θ (N.next e) s) w‖
            ≤ ‖N.form (e, N.next e) s‖ * (n * (2 * K * (K * Real.sqrt |s - N.tipLevel e|))) :=
              mul_le_mul_of_nonneg_left hB (norm_nonneg _)
          _ = n * (2 * K ^ 2) * (‖N.form (e, N.next e) s‖ * Real.sqrt |s - N.tipLevel e|) := by
              ring
          _ ≤ n * (2 * K ^ 2) * (C * W s) := mul_le_mul_of_nonneg_left hF (by positivity)
          _ = n * (2 * K ^ 2) * C * W s := by ring
      · by_cases hA' : N.IsTip f ∧ e = N.next f
        · obtain ⟨htf, rfl⟩ := hA'
          have hB := norm_wordBracket_le_of_sub (hnil (N.next f) s) (hnil f s) hn hK
            (δ := K * Real.sqrt |s - N.tipLevel f|) (by positivity) (hxK (N.next f) hes)
            fun u h0 h1 => by
              rw [norm_sub_rev]
              exact (hcut u h0 h1).norm_sub_le f htf s
          have hF := hN.norm_form_tip_le f s htf hfs hes
          rw [form_swap]
          calc ‖N.form (f, N.next f) s‖ * ‖wordBracket (Θ (N.next f) s) (Θ f s) w‖
              ≤ ‖N.form (f, N.next f) s‖ * (n * (2 * K * (K * Real.sqrt |s - N.tipLevel f|))) :=
                mul_le_mul_of_nonneg_left hB (norm_nonneg _)
            _ = n * (2 * K ^ 2) * (‖N.form (f, N.next f) s‖ * Real.sqrt |s - N.tipLevel f|) := by
                ring
            _ ≤ n * (2 * K ^ 2) * (C * W s) := mul_le_mul_of_nonneg_left hF (by positivity)
            _ = n * (2 * K ^ 2) * C * W s := by ring
        · have hB := norm_wordBracket_le (hnil e s) (hnil f s) hn hK (hxK e hes) (hxK f hfs)
          have hF := hN.norm_form_le e f s (Ne.symm hfe) hes hfs hA hA'
          calc ‖N.form (e, f) s‖ * ‖wordBracket (Θ e s) (Θ f s) w‖
              ≤ C * W s * (n * (2 * K ^ 2)) :=
                mul_le_mul hF hB (norm_nonneg _) (mul_nonneg hC hW)
            _ = n * (2 * K ^ 2) * C * W s := by ring
    · rw [norm_zero]
      positivity
  rw [solRate_eq_sum, norm_mul]
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * ‖∑ f : Fin N.c, if f ≠ e ∧ N.Alive e s ∧ N.Alive f s
        then N.dir f * N.form (e, f) s * wordBracket (Θ e s) (Θ f s) w else 0‖
      ≤ 1 * ∑ _f : Fin N.c, n * (2 * K ^ 2) * C * W s :=
        mul_le_mul norm_two_pi_I_inv_le ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun f _ => hterm f)) (norm_nonneg _) zero_le_one
    _ = rateConst N.c C K n * W s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rateConst]
        ring

/-- The induction step of the bounds of a fixed point of the integral operator of a tame
picture: from the proper cuts of a word to the word. -/
theorem isKZBounded_of_cuts (hN : N.IsTame W C D L) (hΘ : ∀ e t w, N.kzStep Θ e t w = Θ e t w)
    (hn : w.length ≤ n) (hK : 0 ≤ K)
    (hcut : ∀ u : List (Fin m), 0 < u.length → u.length < w.length → N.IsKZBounded Θ K u) :
    N.IsKZBounded Θ (1 + (N.c + 1) * (rateConst N.c C K n * D * Real.sqrt L)
      + 2 * (rateConst N.c C K n * D)) w := by
  have hnil : ∀ e t, Θ e t [] = 0 := fun e t => by rw [← hΘ, kzStep_nil]
  have hR : 0 ≤ rateConst N.c C K n := rateConst_nonneg _ hN.const_nonneg _ _
  have hD : 0 ≤ D := hN.D_nonneg
  have hB : ∀ e f, Continuous fun s => wordBracket (Θ e s) (Θ f s) w :=
    continuous_wordBracket hnil fun u h0 h1 e => (hcut u h0 h1).continuous e
  have hle : ∀ e s, ‖N.solRate Θ e s w‖ ≤ rateConst N.c C K n * W s :=
    hN.norm_solRate_le_of_cuts hnil hn hK hcut
  have hint : ∀ e x y, IntervalIntegrable (fun s => N.solRate Θ e s w) volume x y :=
    fun e x y => hN.intervalIntegrable_of_norm_le (hN.measurable_solRate hB e) (hle e) x y
  have hI : ∀ e x y, ‖∫ s in x..y, N.solRate Θ e s w‖ ≤
      rateConst N.c C K n * D * Real.sqrt |y - x| :=
    fun e x y => hN.norm_integral_le hR (hle e) x y
  have hRD : 0 ≤ rateConst N.c C K n * D := mul_nonneg hR hD
  have hRDL : 0 ≤ rateConst N.c C K n * D * Real.sqrt L := mul_nonneg hRD (Real.sqrt_nonneg _)
  refine ⟨fun e => ?_, fun e t ht => ?_, fun e he t => ?_⟩
  · have h : (fun t => Θ e t w) = fun t => (wordGen (N.strand e) w
        + (∑ e' ∈ N.before e, ∫ s in N.startLevel e'..N.tipLevel e', N.solRate Θ e' s w))
        + ∫ s in N.startLevel e..t, N.solRate Θ e s w := funext fun t => (hΘ e t w).symm
    rw [h]
    exact continuous_const.add (intervalIntegral.continuous_primitive (hint e) _)
  · rw [← hΘ e t w]
    have h1 : ‖wordGen (N.strand e) w‖ ≤ 1 := norm_wordGen_le _ _
    have h2 : ‖∑ e' ∈ N.before e, ∫ s in N.startLevel e'..N.tipLevel e', N.solRate Θ e' s w‖
        ≤ N.c * (rateConst N.c C K n * D * Real.sqrt L) := by
      refine (norm_sum_le _ _).trans ?_
      have h : ∀ e' ∈ N.before e, ‖∫ s in N.startLevel e'..N.tipLevel e', N.solRate Θ e' s w‖ ≤
          rateConst N.c C K n * D * Real.sqrt L := fun e' _ => (hI e' _ _).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hN.abs_tipLevel_sub_startLevel_le e')) hRD)
      refine (Finset.sum_le_sum h).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_before_le e) hRDL
    have h3 : ‖∫ s in N.startLevel e..t, N.solRate Θ e s w‖ ≤
        rateConst N.c C K n * D * Real.sqrt L := (hI e _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hN.abs_sub_startLevel_le ht)) hRD)
    have h4 := norm_add₃_le (a := wordGen (N.strand e) w)
      (b := ∑ e' ∈ N.before e, ∫ s in N.startLevel e'..N.tipLevel e', N.solRate Θ e' s w)
      (c := ∫ s in N.startLevel e..t, N.solRate Θ e s w)
    unfold kzStep
    linarith
  · rw [← hΘ e t w, ← hΘ (N.next e) t w]
    unfold kzStep
    rw [he.before_next, Finset.sum_insert (notMem_before_self e), he.strand_next,
      hN.start_next e he]
    have e1 : ∀ A S I₁ I₂ I₃ : ℂ, A + S + I₁ - (A + (I₂ + S) + I₃) = I₁ - I₂ - I₃ := by
      intros
      ring
    rw [e1, intervalIntegral.integral_interval_sub_left (hint e _ _) (hint e _ _)]
    have h5 := hI e (N.tipLevel e) t
    have h6 := hI (N.next e) (N.tipLevel e) t
    have h7 := norm_sub_le (∫ s in N.tipLevel e..t, N.solRate Θ e s w)
      (∫ s in N.tipLevel e..t, N.solRate Θ (N.next e) s w)
    have h8 : 0 ≤ (1 + (N.c + 1) * (rateConst N.c C K n * D * Real.sqrt L)) *
        Real.sqrt |t - N.tipLevel e| := by positivity
    linarith

/-- The bounds of the coefficients of a fixed point of the integral operator of a tame picture:
every coefficient on a word of length at most `n` is continuous, bounded and Hölder continuous
across the critical points, with the constant `solConst`. -/
theorem isKZBounded (hN : N.IsTame W C D L) (hΘ : ∀ e t w, N.kzStep Θ e t w = Θ e t w) :
    ∀ (n : ℕ) (w : List (Fin m)), w.length ≤ n → N.IsKZBounded Θ (solConst N.c C D L n) w := by
  have hnil : ∀ e t, Θ e t [] = 0 := fun e t => by rw [← hΘ, kzStep_nil]
  intro n
  induction n with
  | zero =>
    intro w hw
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    refine ⟨fun e => ?_, fun e t _ => ?_, fun e _ t => ?_⟩
    · simp only [hnil]
      exact continuous_const
    · rw [hnil, norm_zero]
      exact le_rfl
    · rw [hnil, hnil, sub_zero, norm_zero]
      exact mul_nonneg le_rfl (Real.sqrt_nonneg _)
  | succ n ih =>
    intro w hw
    exact hN.isKZBounded_of_cuts hΘ hw (solConst_nonneg _ hN.const_nonneg hN.D_nonneg _ _)
      fun u _ h1 => ih u (by omega)

/-- The coefficients of a fixed point of the integral operator of a tame picture are continuous
in the height. -/
theorem continuous_apply (hN : N.IsTame W C D L) (hΘ : ∀ e t w, N.kzStep Θ e t w = Θ e t w)
    (e : Fin N.c) (w : List (Fin m)) : Continuous fun t => Θ e t w :=
  (hN.isKZBounded hΘ w.length w le_rfl).continuous e

/-- The commutators of the series of a fixed point of the integral operator of a tame picture
on two edges are continuous in the height. -/
theorem continuous_wordBracket_apply (hN : N.IsTame W C D L)
    (hΘ : ∀ e t w, N.kzStep Θ e t w = Θ e t w) (w : List (Fin m)) (e f : Fin N.c) :
    Continuous fun s => wordBracket (Θ e s) (Θ f s) w :=
  continuous_wordBracket (fun e t => by rw [← hΘ, kzStep_nil])
    (fun u _ _ e => hN.continuous_apply hΘ e u) e f

/-- The cut-off right-hand side of the Wirtinger–KZ system of a tame picture, at a fixed point
of the integral operator, is dominated by a multiple of the weight. -/
theorem norm_solRate_le (hN : N.IsTame W C D L) (hΘ : ∀ e t w, N.kzStep Θ e t w = Θ e t w)
    (e : Fin N.c) (s : ℝ) (w : List (Fin m)) :
    ‖N.solRate Θ e s w‖ ≤
      rateConst N.c C (solConst N.c C D L w.length) w.length * W s :=
  hN.norm_solRate_le_of_cuts (fun e t => by rw [← hΘ, kzStep_nil]) le_rfl
    (solConst_nonneg _ hN.const_nonneg hN.D_nonneg _ _)
    (fun u _ h1 => hN.isKZBounded hΘ w.length u h1.le) e s

/-- The cut-off right-hand side of the Wirtinger–KZ system of a tame picture, at a fixed point
of the integral operator, is measurable in the height. -/
theorem measurable_solRate_apply (hN : N.IsTame W C D L)
    (hΘ : ∀ e t w, N.kzStep Θ e t w = Θ e t w) (e : Fin N.c) (w : List (Fin m)) :
    Measurable fun s => N.solRate Θ e s w :=
  hN.measurable_solRate (hN.continuous_wordBracket_apply hΘ w) e

/-- The cut-off right-hand side of the Wirtinger–KZ system of a tame picture, at a fixed point
of the integral operator, is integrable over every interval. -/
theorem intervalIntegrable_solRate (hN : N.IsTame W C D L)
    (hΘ : ∀ e t w, N.kzStep Θ e t w = Θ e t w) (e : Fin N.c) (w : List (Fin m)) (x y : ℝ) :
    IntervalIntegrable (fun s => N.solRate Θ e s w) volume x y :=
  hN.intervalIntegrable_of_norm_le (hN.measurable_solRate_apply hΘ e w)
    (fun s => hN.norm_solRate_le hΘ e s w) x y

/-- At a height of an edge that is not an end of the interval of heights of any edge, the
cut-off right-hand side of the Wirtinger–KZ system of a tame picture is continuous, if the
commutators are. -/
theorem continuousAt_solRate (hN : N.IsTame W C D L)
    (hB : ∀ e f, Continuous fun s => wordBracket (Θ e s) (Θ f s) w) {e : Fin N.c} {t : ℝ}
    (ht : N.Alive e t) (hreg : ∀ f, t ≠ N.lo f ∧ t ≠ N.hi f) :
    ContinuousAt (fun s => N.solRate Θ e s w) t := by
  classical
  have hG : ContinuousAt (fun s => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∑ f : Fin N.c, if f ≠ e ∧ N.Alive f t then
        N.dir f * N.form (e, f) s * wordBracket (Θ e s) (Θ f s) w else 0) t := by
    refine continuousAt_const.mul (tendsto_finsetSum _ fun f _ => ?_)
    by_cases h : f ≠ e ∧ N.Alive f t
    · simp only [if_pos h]
      have hU : IsOpen {s | N.Alive e s ∧ N.Alive f s} :=
        (isOpen_Ioo (a := N.lo e) (b := N.hi e)).inter (isOpen_Ioo (a := N.lo f) (b := N.hi f))
      have hF : ContinuousAt (N.form (e, f)) t :=
        (hN.continuousOn_form e f (Ne.symm h.1)).continuousAt (hU.mem_nhds ⟨ht, h.2⟩)
      exact (continuousAt_const.mul hF).mul (hB e f).continuousAt
    · simp only [if_neg h]
      exact continuousAt_const
  refine hG.congr ?_
  have h2 : ∀ f : Fin N.c, ∀ᶠ s in 𝓝 t, (N.Alive f s ↔ N.Alive f t) := by
    intro f
    by_cases hf : N.Alive f t
    · filter_upwards [(isOpen_Ioo (a := N.lo f) (b := N.hi f)).mem_nhds hf] with s hs
      exact iff_of_true hs hf
    · have h3 : t < N.lo f ∨ N.hi f < t := by
        rcases lt_or_gt_of_ne (hreg f).1 with h | h
        · exact Or.inl h
        · exact Or.inr (lt_of_le_of_ne (not_lt.1 fun h' => hf ⟨h, h'⟩) (hreg f).2.symm)
      rcases h3 with h3 | h3
      · filter_upwards [Iio_mem_nhds h3] with s hs
        exact iff_of_false (fun h' => lt_asymm h'.1 hs) hf
      · filter_upwards [Ioi_mem_nhds h3] with s hs
        exact iff_of_false (fun h' => lt_asymm h'.2 hs) hf
  filter_upwards [eventually_all.2 h2] with s hall
  simp only [solRate, kzRate, hall, if_pos ht]

/-- A fixed point of the integral operator of a tame picture solves the Wirtinger–KZ system of
the picture. -/
theorem isWirtingerKZ (hN : N.IsTame W C D L) (hΘ : ∀ e t w, N.kzStep Θ e t w = Θ e t w) :
    N.IsWirtingerKZ Θ := by
  refine ⟨fun e t _ => by rw [← hΘ, kzStep_nil],
    fun e w => (hN.continuous_apply hΘ e w).continuousOn, fun e he => funext fun w => ?_,
    fun e he => funext fun w => ?_, fun e t ht hreg w => ?_⟩
  · have h : N.startLevel e = N.hi e := by
      simp [startLevel, hN.first_down e he]
    rw [← hΘ]
    unfold kzStep
    rw [before_eq_empty hN.strand_mono he, Finset.sum_empty, add_zero, h,
      intervalIntegral.integral_same, add_zero]
  · have h := (hN.isKZBounded hΘ w.length w le_rfl).norm_sub_le e he (N.tipLevel e)
    rw [sub_self, abs_zero, Real.sqrt_zero, mul_zero] at h
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm
  · have h : (fun t => Θ e t w) = fun t => (wordGen (N.strand e) w
        + (∑ e' ∈ N.before e, ∫ s in N.startLevel e'..N.tipLevel e', N.solRate Θ e' s w))
        + ∫ s in N.startLevel e..t, N.solRate Θ e s w := funext fun t => (hΘ e t w).symm
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hN.intervalIntegrable_solRate hΘ e w (N.startLevel e) t)
      (hN.measurable_solRate_apply hΘ e w).stronglyMeasurable.stronglyMeasurableAtFilter
      (hN.continuousAt_solRate (hN.continuous_wordBracket_apply hΘ w) ht hreg)
    have h2 : N.solRate Θ e t w = N.kzRate Θ e t w := if_pos ht
    rw [h, ← h2]
    exact h1.const_add _

end IsTame

end StringPicture

end Milnor

end Kontsevich

end
