/-
The code of the projection of the twisted edge.
-/
import Canon.Lemmas.Knot.CassonGordon.TwistCrossings
import Canon.Lemmas.Knot.CassonGordon.TwistSlots
import Canon.Lemmas.Diagram.SlotMarking

/-!
# The diagram of the twisted edge

The passages of the twisted edge through the crossings of its projection, in increasing order of
the parameter, are those of `Knot.TwistSlot`: two in the second slab near the parameter `0`, the
passages through the band near `π / 2`, two near `π` and the band again, backwards, near `3π / 2`.

## Main results

* `Knot.TwistModel.crossingParam`: the parameters of the passages.
* `Knot.TwistModel.isDiagramOf_twistedKnot`: a code with these passages is a diagram of the knot.
-/

open scoped Manifold ContDiff Topology
open Real Set Filter

noncomputable section

namespace Knot.TwistModel

variable {n : ℤ}

/-- A transition value strictly between `0` and `1` comes from a point strictly between them. -/
theorem mem_Ioo_of_smoothTransition {x : ℝ} (h : smoothTransition x ∈ Ioo (0 : ℝ) 1) :
    x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩ <;> by_contra hx
  · rw [smoothTransition.zero_of_nonpos (not_lt.1 hx)] at h
    exact lt_irrefl _ h.1
  · rw [smoothTransition.one_of_one_le (not_lt.1 hx)] at h
    exact lt_irrefl _ h.2

/-- A transition value strictly between `0` and `1` is taken once. -/
theorem smoothTransition_eq_imp {x y : ℝ} (h : smoothTransition x ∈ Ioo (0 : ℝ) 1)
    (he : smoothTransition x = smoothTransition y) : x = y := by
  have hx := mem_Ioo_of_smoothTransition h
  have hy := mem_Ioo_of_smoothTransition (he ▸ h)
  rcases lt_trichotomy x y with hl | hl | hl
  · exact absurd he (smoothTransition_lt_of_lt hx.1.le hy.2.le hl).ne
  · exact hl
  · exact absurd he (smoothTransition_lt_of_lt hy.1.le hx.2.le hl).ne'

/-- The turn, in units of a full one, reached at a given cosine in the first slab. -/
def bottomLevel (C : ℝ) : ℝ := smoothTransition (-20 * C / (1 + 100 * C ^ 2) + 1 / 2)

/-- The turn, in units of a full one, reached at a given sine in the second slab. -/
def sideLevel (S : ℝ) : ℝ := smoothTransition (5 * sideX S - 19 / 2)

theorem bottomLevel_cos (t : ℝ) :
    smoothTransition (edgeSin t + 1 / 2) = bottomLevel (cos t) := by
  rw [edgeSin, sq_width, bottomLevel]

theorem sideLevel_sin (t : ℝ) :
    smoothTransition (5 * (edgeRadius t * edgeCos t) - 19 / 2) = sideLevel (sin t) := by
  rw [edge_zero_eq_sideX, sideLevel]

theorem sideTurn_eq (t : ℝ) : sideTurn t = -(2 * π) * sideLevel (sin t) := by
  rw [sideTurn, sideLevel_sin]

theorem exists_bottomLevel_eq {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ C ∈ Ioo (-(1 / 10 : ℝ)) (1 / 10), bottomLevel C = v := by
  have hc : Continuous bottomLevel := by
    unfold bottomLevel
    exact smoothTransition.continuous.comp
      (((continuous_const.mul continuous_id).div (by fun_prop) fun C => by positivity).add
        continuous_const)
  refine intermediate_value_Ioo' (by norm_num) hc.continuousOn ⟨?_, ?_⟩
  · rw [bottomLevel, smoothTransition.zero_of_nonpos (by norm_num)]
    exact hv.1
  · rw [bottomLevel, smoothTransition.one_of_one_le (by norm_num)]
    exact hv.2

theorem sideX_bounds : sideX (4 / 25) ≤ 19 / 10 ∧ 21 / 10 ≤ sideX (-(4 / 25)) := by
  have h9 : (9 : ℝ) ≤ √(101 - 100 * (4 / 25) ^ 2) := le_sqrt_of_sq_le (by norm_num)
  have h11 : √(101 - 100 * (4 / 25 : ℝ) ^ 2) ≤ 11 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [sideX, sideX, neg_sq]
  constructor <;> norm_num at h9 h11 ⊢ <;> linarith

theorem continuousOn_sideLevel :
    ContinuousOn sideLevel (Icc (-(4 / 25)) (4 / 25)) := fun S hS =>
  (smoothTransition.continuous.continuousAt.comp
    (((hasDerivAt_sideX (by nlinarith [hS.1, hS.2])).continuousAt.const_mul 5).sub
      continuousAt_const)).continuousWithinAt

theorem exists_sideLevel_eq {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ S ∈ Ioo (-(4 / 25 : ℝ)) (4 / 25), sideLevel S = v := by
  refine intermediate_value_Ioo' (by norm_num) continuousOn_sideLevel ⟨?_, ?_⟩
  · rw [sideLevel, smoothTransition.zero_of_nonpos (by linarith [sideX_bounds.1])]
    exact hv.1
  · rw [sideLevel, smoothTransition.one_of_one_le (by linarith [sideX_bounds.2])]
    exact hv.2

theorem bottomLevel_injective {a b : ℝ} (ha : a ^ 2 < 1 / 100) (hb : b ^ 2 < 1 / 100)
    (hl : bottomLevel a ∈ Ioo (0 : ℝ) 1) (he : bottomLevel a = bottomLevel b) : a = b := by
  have h := smoothTransition_eq_imp hl he
  have h' : -20 * a / (1 + 100 * a ^ 2) = -20 * b / (1 + 100 * b ^ 2) := by linarith
  rw [div_eq_div_iff (by positivity) (by positivity)] at h'
  have : (a - b) * (1 - 100 * (a * b)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · nlinarith [sq_nonneg (a - b)]

theorem sideLevel_injective {a b : ℝ} (ha : a ∈ Icc (-(4 / 25 : ℝ)) (4 / 25))
    (hb : b ∈ Icc (-(4 / 25 : ℝ)) (4 / 25))
    (hl : sideLevel a ∈ Ioo (0 : ℝ) 1) (he : sideLevel a = sideLevel b) : a = b := by
  refine strictAntiOn_sideX.injOn ha hb ?_
  linarith [smoothTransition_eq_imp hl he]

open Classical in
/-- The cosine at which the first slab has turned by a given part of a full turn. -/
def bottomCos (v : ℝ) : ℝ :=
  if h : v ∈ Ioo (0 : ℝ) 1 then (exists_bottomLevel_eq h).choose else 0

open Classical in
/-- The sine at which the second slab has turned by a given part of a full turn. -/
def sideSin (v : ℝ) : ℝ :=
  if h : v ∈ Ioo (0 : ℝ) 1 then (exists_sideLevel_eq h).choose else 0

theorem bottomCos_mem (v : ℝ) : bottomCos v ∈ Ioo (-(1 / 10 : ℝ)) (1 / 10) := by
  rw [bottomCos]
  split_ifs with h
  · exact (exists_bottomLevel_eq h).choose_spec.1
  · norm_num

theorem bottomLevel_bottomCos {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) : bottomLevel (bottomCos v) = v := by
  rw [bottomCos, dif_pos h]
  exact (exists_bottomLevel_eq h).choose_spec.2

theorem sideSin_mem (v : ℝ) : sideSin v ∈ Ioo (-(4 / 25 : ℝ)) (4 / 25) := by
  rw [sideSin]
  split_ifs with h
  · exact (exists_sideLevel_eq h).choose_spec.1
  · norm_num

theorem sideLevel_sideSin {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) : sideLevel (sideSin v) = v := by
  rw [sideSin, dif_pos h]
  exact (exists_sideLevel_eq h).choose_spec.2

theorem sideSin_lt : sideSin (3 / 4) < sideSin (1 / 4) := by
  by_contra hle
  rw [not_lt] at hle
  have h1 := sideLevel_sideSin (v := 3 / 4) (by norm_num)
  have h2 := sideLevel_sideSin (v := 1 / 4) (by norm_num)
  have hx := strictAntiOn_sideX.antitoneOn (Ioo_subset_Icc_self (sideSin_mem (1 / 4)))
    (Ioo_subset_Icc_self (sideSin_mem (3 / 4))) hle
  have := smoothTransition.monotone (show 5 * sideX (sideSin (3 / 4)) - 19 / 2 ≤
    5 * sideX (sideSin (1 / 4)) - 19 / 2 by linarith)
  rw [sideLevel] at h1 h2
  linarith

theorem bottomCos_lt {v w : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) (h : v < w) :
    bottomCos w < bottomCos v := by
  by_contra hle
  rw [not_lt] at hle
  have ha := bottomCos_mem v
  have hb := bottomCos_mem w
  have hu : -20 * bottomCos w / (1 + 100 * bottomCos w ^ 2) ≤
      -20 * bottomCos v / (1 + 100 * bottomCos v ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ 1 - 100 * (bottomCos v * bottomCos w) := by
      nlinarith [mul_pos (sub_pos.2 ha.1) (sub_pos.2 hb.2), mul_pos (sub_pos.2 ha.2)
        (sub_pos.2 hb.1)]
    nlinarith [mul_nonneg (sub_nonneg.2 hle) h1]
  have := smoothTransition.monotone
    (show -20 * bottomCos w / (1 + 100 * bottomCos w ^ 2) + 1 / 2 ≤
      -20 * bottomCos v / (1 + 100 * bottomCos v ^ 2) + 1 / 2 by linarith)
  have h1 := bottomLevel_bottomCos hv
  have h2 := bottomLevel_bottomCos hw
  rw [bottomLevel] at h1 h2
  linarith

/-- The part of a full turn at the passage number `k` through the band. -/
def bandLevel (n : ℤ) (k : ℕ) : ℝ := (2 * k + 1) / (2 * TwistSlot.band n)

theorem bandLevel_mem {k : ℕ} (h : k < TwistSlot.band n) : bandLevel n k ∈ Ioo (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < TwistSlot.band n := by
    exact_mod_cast (Nat.zero_le k).trans_lt h
  have hk : (k : ℝ) + 1 ≤ TwistSlot.band n := by exact_mod_cast h
  refine ⟨by rw [bandLevel]; positivity, ?_⟩
  rw [bandLevel, div_lt_one (by positivity)]
  linarith

theorem bandLevel_lt {k l : ℕ} (hl : l < TwistSlot.band n) (h : k < l) :
    bandLevel n k < bandLevel n l := by
  have hN : (0 : ℝ) < TwistSlot.band n := by exact_mod_cast (Nat.zero_le l).trans_lt hl
  have : (k : ℝ) < l := by exact_mod_cast h
  rw [bandLevel, bandLevel]
  gcongr

/-- The sine of the passage number `j` through the second slab. -/
def clasp (j : ℕ) : ℝ := sideSin (if j = 0 then 3 / 4 else 1 / 4)

/-- The cosine of the passage number `k` through the band. -/
def band (n : ℤ) (k : ℕ) : ℝ := bottomCos (bandLevel n k)

/-- The parameters of the passages through the crossings. -/
def crossingParam (n : ℤ) (i : ℕ) : ℝ :=
  if i < 2 then arcsin (clasp i)
  else if i < TwistSlot.band n + 2 then arccos (band n (i - 2))
  else if i < TwistSlot.band n + 4 then π - arcsin (clasp (TwistSlot.band n + 3 - i))
  else 2 * π - arccos (band n (2 * TwistSlot.band n + 3 - i))

theorem clasp_bounds (j : ℕ) : -1 ≤ clasp j ∧ clasp j ≤ 1 := by
  have h : clasp j ∈ Ioo (-(4 / 25 : ℝ)) (4 / 25) := sideSin_mem _
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem band_bounds (n : ℤ) (k : ℕ) : -1 ≤ band n k ∧ band n k ≤ 1 := by
  have h : band n k ∈ Ioo (-(1 / 10 : ℝ)) (1 / 10) := bottomCos_mem _
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem arcsin_clasp_mem (j : ℕ) : arcsin (clasp j) ∈ Ioo (-(π / 6)) (π / 6) := by
  have h := sideSin_mem (if j = 0 then 3 / 4 else 1 / 4)
  rw [← clasp] at h
  have h1 : sin (π / 6) = 1 / 2 := sin_pi_div_six
  have hm : π / 6 ∈ Ioc (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  refine ⟨?_, ?_⟩
  · rw [lt_arcsin_iff_sin_lt' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_neg, h1]
    linarith [h.1]
  · rw [arcsin_lt_iff_lt_sin' hm, h1]
    linarith [h.2]

theorem arccos_band_mem (n : ℤ) (k : ℕ) : arccos (band n k) ∈ Ioo (π / 3) (2 * π / 3) := by
  have h := bottomCos_mem (bandLevel n k)
  rw [← band] at h
  have h1 : sin (π / 6) = 1 / 2 := sin_pi_div_six
  have hm : π / 6 ∈ Ioc (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have a : arcsin (band n k) < π / 6 := by
    rw [arcsin_lt_iff_lt_sin' hm, h1]; linarith [h.2]
  have b : -(π / 6) < arcsin (band n k) := by
    rw [lt_arcsin_iff_sin_lt' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_neg, h1]
    linarith [h.1]
  rw [arccos_eq_pi_div_two_sub_arcsin]
  constructor <;> linarith

theorem cases_slot {i : ℕ} (h : i < TwistSlot.count n) :
    i < 2 ∨ (∃ k < TwistSlot.band n, i = k + 2) ∨ (∃ j < 2, i = TwistSlot.band n + 3 - j) ∨
      ∃ k < TwistSlot.band n, i = 2 * TwistSlot.band n + 3 - k := by
  simp only [TwistSlot.count] at h
  rcases lt_or_ge i 2 with h0 | h0
  · exact Or.inl h0
  rcases lt_or_ge i (TwistSlot.band n + 2) with h1 | h1
  · exact Or.inr (Or.inl ⟨i - 2, by omega, by omega⟩)
  rcases lt_or_ge i (TwistSlot.band n + 4) with h2 | h2
  · exact Or.inr (Or.inr (Or.inl ⟨TwistSlot.band n + 3 - i, by omega, by omega⟩))
  exact Or.inr (Or.inr (Or.inr ⟨2 * TwistSlot.band n + 3 - i, by omega, by omega⟩))

theorem crossingParam_first {j : ℕ} (hj : j < 2) : crossingParam n j = arcsin (clasp j) :=
  if_pos hj

theorem crossingParam_band {k : ℕ} (hk : k < TwistSlot.band n) :
    crossingParam n (k + 2) = arccos (band n k) := by
  rw [crossingParam, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]

theorem crossingParam_second {j : ℕ} (hj : j < 2) :
    crossingParam n (TwistSlot.band n + 3 - j) = π - arcsin (clasp j) := by
  rw [crossingParam, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show TwistSlot.band n + 3 - (TwistSlot.band n + 3 - j) = j by omega]

theorem crossingParam_back {k : ℕ} (hk : k < TwistSlot.band n) :
    crossingParam n (2 * TwistSlot.band n + 3 - k) = 2 * π - arccos (band n k) := by
  rw [crossingParam, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show 2 * TwistSlot.band n + 3 - (2 * TwistSlot.band n + 3 - k) = k by omega]

theorem band_lt {k l : ℕ} (hl : l < TwistSlot.band n) (h : k < l) : band n l < band n k :=
  bottomCos_lt (bandLevel_mem (h.trans hl)) (bandLevel_mem hl) (bandLevel_lt hl h)

theorem crossingParam_lt {i j : ℕ} (hj : j < TwistSlot.count n) (h : i < j) :
    crossingParam n i < crossingParam n j := by
  have hpi := pi_pos
  rcases cases_slot (h.trans hj) with hi | ⟨k, hk, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨k, hk, rfl⟩ <;>
    rcases cases_slot hj with hj' | ⟨l, hl, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨l, hl, rfl⟩
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    rw [crossingParam_first (by norm_num), crossingParam_first (by norm_num)]
    exact arcsin_lt_arcsin (clasp_bounds 0).1 (by simpa [clasp] using sideSin_lt) (clasp_bounds 1).2
  · rw [crossingParam_first hi, crossingParam_band hl]
    linarith [(arcsin_clasp_mem i).2, (arccos_band_mem n l).1]
  · rw [crossingParam_first hi, crossingParam_second hb]
    linarith [(arcsin_clasp_mem i).2, (arcsin_clasp_mem b).2]
  · rw [crossingParam_first hi, crossingParam_back hl]
    linarith [(arcsin_clasp_mem i).2, (arccos_band_mem n l).2]
  · omega
  · rw [crossingParam_band hk, crossingParam_band hl]
    exact arccos_lt_arccos (band_bounds n l).1 (band_lt hl (by omega)) (band_bounds n k).2
  · rw [crossingParam_band hk, crossingParam_second hb]
    linarith [(arccos_band_mem n k).2, (arcsin_clasp_mem b).2]
  · rw [crossingParam_band hk, crossingParam_back hl]
    linarith [(arccos_band_mem n k).2, (arccos_band_mem n l).2]
  · omega
  · omega
  · obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 0 := by omega
    rw [crossingParam_second (by norm_num), crossingParam_second (by norm_num)]
    have := arcsin_lt_arcsin (show -1 ≤ sideSin (3 / 4) by linarith [(sideSin_mem (3 / 4)).1])
      sideSin_lt (by linarith [(sideSin_mem (1 / 4)).2])
    simp only [clasp, one_ne_zero, if_false, if_true]
    linarith
  · rw [crossingParam_second ha, crossingParam_back hl]
    linarith [(arcsin_clasp_mem a).1, (arccos_band_mem n l).2]
  · omega
  · omega
  · omega
  · rw [crossingParam_back hk, crossingParam_back hl]
    have := arccos_lt_arccos (band_bounds n k).1 (band_lt hk (show l < k by omega))
      (band_bounds n l).2
    linarith

theorem crossingParam_mem {i : ℕ} (h : i < TwistSlot.count n) :
    crossingParam n i ∈ Ioo (-(π / 6)) (5 * π / 3) := by
  have hpi := pi_pos
  rcases cases_slot h with hi | ⟨k, hk, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [crossingParam_first hi]
    exact ⟨(arcsin_clasp_mem i).1, by linarith [(arcsin_clasp_mem i).2]⟩
  · rw [crossingParam_band hk]
    constructor <;> linarith [(arccos_band_mem n k).1, (arccos_band_mem n k).2]
  · rw [crossingParam_second ha]
    constructor <;> linarith [(arcsin_clasp_mem a).1, (arcsin_clasp_mem a).2]
  · rw [crossingParam_back hk]
    constructor <;> linarith [(arccos_band_mem n k).1, (arccos_band_mem n k).2]

theorem cos_sin_band (n : ℤ) (k : ℕ) :
    cos (arccos (band n k)) = band n k ∧ 0 < sin (arccos (band n k)) ∧
      InBottom (arccos (band n k)) := by
  have h := bottomCos_mem (bandLevel n k)
  rw [← band] at h
  have hc := cos_arccos (by linarith [h.1]) (by linarith [h.2] : band n k ≤ 1)
  refine ⟨hc, sin_pos_of_pos_of_lt_pi ?_ ?_, ?_⟩
  · linarith [(arccos_band_mem n k).1, pi_pos]
  · linarith [(arccos_band_mem n k).2, pi_pos]
  · rw [InBottom, hc]
    nlinarith [h.1, h.2]

theorem cos_bandTurn {k : ℕ} (hk : k < TwistSlot.band n) :
    cos (2 * π * n * bandLevel n k) = 0 ∧
      sin (2 * π * n * bandLevel n k) = if (Even k ↔ 0 < n) then 1 else -1 := by
  have hsN : sin (((2 * k + 1 : ℕ) : ℝ) * (π / 2)) = if Even k then (1 : ℝ) else -1 := by
    rw [show ((2 * k + 1 : ℕ) : ℝ) * (π / 2) = (k : ℝ) * π + π / 2 by push_cast; ring,
      sin_add_pi_div_two, cos_nat_mul_pi]
    rcases Nat.even_or_odd k with h | h
    · rw [h.neg_one_pow, if_pos h]
    · rw [h.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 h)]
  have hcN : cos (((2 * k + 1 : ℕ) : ℝ) * (π / 2)) = 0 :=
    cos_eq_zero_iff.2 ⟨k, by push_cast; ring⟩
  have hN : (0 : ℝ) < TwistSlot.band n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hband : ((TwistSlot.band n : ℕ) : ℝ) = |2 * (n : ℝ)| := by
    rw [TwistSlot.band, Nat.cast_natAbs, Int.cast_abs]; push_cast; rfl
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hn' : (n : ℝ) < 0 := by exact_mod_cast hn
    have h : 2 * π * n * bandLevel n k = -(((2 * k + 1 : ℕ) : ℝ) * (π / 2)) := by
      rw [bandLevel, hband, abs_of_neg (by linarith)]
      have := hn'.ne
      field_simp
      push_cast
      ring
    rw [h, cos_neg, sin_neg, hcN, hsN]
    refine ⟨rfl, ?_⟩
    simp only [not_lt.2 hn.le, iff_false]
    split_ifs <;> norm_num
  · simp [TwistSlot.band] at hk
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : 2 * π * n * bandLevel n k = ((2 * k + 1 : ℕ) : ℝ) * (π / 2) := by
      rw [bandLevel, hband, abs_of_pos (by linarith)]
      field_simp
      push_cast
      ring
    rw [h, hcN, hsN]
    simp [hn]

theorem cos_sin_clasp {j : ℕ} (t : ℝ) (h : sin t = clasp j) (hj : j < 2) :
    cos (sideTurn t) = 0 ∧ sin (sideTurn t) = if j = 0 then 1 else -1 := by
  rw [sideTurn_eq, h]
  interval_cases j
  · rw [clasp, if_pos rfl, sideLevel_sideSin (by norm_num),
      show -(2 * π) * (3 / 4 : ℝ) = π / 2 - 2 * π by ring, cos_sub_two_pi, sin_sub_two_pi,
      cos_pi_div_two, sin_pi_div_two]
    simp
  · rw [clasp, if_neg one_ne_zero, sideLevel_sideSin (by norm_num),
      show -(2 * π) * (1 / 4 : ℝ) = -(π / 2) by ring, cos_neg, sin_neg, cos_pi_div_two,
      sin_pi_div_two]
    simp

theorem inSide_clasp {j : ℕ} {t : ℝ} (h : sin t = clasp j) :
    InSide t ∧ 5 * (edgeRadius t * edgeCos t) - 19 / 2 ∈ Ioo (0 : ℝ) 1 := by
  have hS : clasp j ∈ Ioo (-(4 / 25 : ℝ)) (4 / 25) := sideSin_mem _
  have hv : sideLevel (clasp j) ∈ Ioo (0 : ℝ) 1 := by
    have hv' : (if j = 0 then 3 / 4 else 1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by split_ifs <;> norm_num
    rw [clasp, sideLevel_sideSin hv']
    exact hv'
  have hu := mem_Ioo_of_smoothTransition hv
  rw [← h, ← edge_zero_eq_sideX] at hu
  refine ⟨⟨abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩, hu⟩
  nlinarith [sin_sq_add_cos_sq t, h ▸ hS.1, h ▸ hS.2]

theorem partner_cases (n : ℤ) :
    (∀ j < 2, TwistSlot.partner n j = TwistSlot.band n + 3 - j) ∧
    (∀ k < TwistSlot.band n, TwistSlot.partner n (k + 2) = 2 * TwistSlot.band n + 3 - k) ∧
    (∀ j < 2, TwistSlot.partner n (TwistSlot.band n + 3 - j) = j) ∧
    ∀ k < TwistSlot.band n, TwistSlot.partner n (2 * TwistSlot.band n + 3 - k) = k + 2 := by
  refine ⟨fun j hj => ?_, fun k hk => ?_, fun j hj => ?_, fun k hk => ?_⟩ <;>
    simp only [TwistSlot.partner] <;> split_ifs <;> omega

theorem isOver_cases (n : ℤ) :
    (∀ j < 2, TwistSlot.isOver n j = decide (j = 1) ∧ TwistSlot.isPositive n j = true) ∧
    (∀ k < TwistSlot.band n, TwistSlot.isOver n (k + 2) = decide ¬(Even k ↔ 0 < n) ∧
      TwistSlot.isPositive n (k + 2) = decide (n < 0)) ∧
    (∀ j < 2, TwistSlot.isOver n (TwistSlot.band n + 3 - j) = decide (j = 0) ∧
      TwistSlot.isPositive n (TwistSlot.band n + 3 - j) = true) ∧
    ∀ k < TwistSlot.band n, TwistSlot.isOver n (2 * TwistSlot.band n + 3 - k) =
        decide (Even k ↔ 0 < n) ∧
      TwistSlot.isPositive n (2 * TwistSlot.band n + 3 - k) = decide (n < 0) := by
  refine ⟨fun j hj => ?_, fun k hk => ?_, fun j hj => ?_, fun k hk => ?_⟩ <;>
    simp only [TwistSlot.isOver, TwistSlot.isPositive]
  · simp [hj]
  · simp only [show ¬k + 2 < 2 by omega, show k + 2 < TwistSlot.band n + 2 by omega, if_true,
      if_false, and_true]
    have he : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
    simp only [he]
    by_cases h1 : Even k <;> by_cases h2 : 0 < n <;> simp [h1, h2]
  · simp only [show ¬TwistSlot.band n + 3 - j < 2 by omega,
      show ¬TwistSlot.band n + 3 - j < TwistSlot.band n + 2 by omega,
      show TwistSlot.band n + 3 - j < TwistSlot.band n + 4 by omega, if_true, if_false, and_true,
      decide_eq_decide]
    omega
  · simp only [show ¬2 * TwistSlot.band n + 3 - k < 2 by omega,
      show ¬2 * TwistSlot.band n + 3 - k < TwistSlot.band n + 2 by omega,
      show ¬2 * TwistSlot.band n + 3 - k < TwistSlot.band n + 4 by omega, if_false, and_true]
    have he : Even (2 * TwistSlot.band n + 3 - k) ↔ ¬Even k := by
      rw [Nat.even_sub (by omega)]
      simp [Nat.even_add, show ¬Even 3 by decide]
    simp only [he]
    by_cases h1 : Even k <;> by_cases h2 : 0 < n <;> simp [h1, h2]

theorem isOver_partner {i : ℕ} (h : i < TwistSlot.count n) :
    TwistSlot.isOver n (TwistSlot.partner n i) = !TwistSlot.isOver n i ∧
      TwistSlot.isPositive n (TwistSlot.partner n i) = TwistSlot.isPositive n i := by
  obtain ⟨p1, p2, p3, p4⟩ := partner_cases n
  obtain ⟨o1, o2, o3, o4⟩ := isOver_cases n
  rcases cases_slot h with hi | ⟨k, hk, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [p1 i hi, (o3 i hi).1, (o1 i hi).1, (o3 i hi).2, (o1 i hi).2]
    interval_cases i <;> simp
  · rw [p2 k hk, (o4 k hk).1, (o2 k hk).1, (o4 k hk).2, (o2 k hk).2]
    simp
  · rw [p3 a ha, (o1 a ha).1, (o3 a ha).1, (o1 a ha).2, (o3 a ha).2]
    interval_cases a <;> simp
  · rw [p4 k hk, (o2 k hk).1, (o4 k hk).1, (o2 k hk).2, (o4 k hk).2]
    simp

/-- The crossing at an upper passage. -/
theorem upper_passage {i : ℕ} (hi : i < TwistSlot.count n)
    (hov : TwistSlot.isOver n i = true) :
    let s := crossingParam n i
    let t := crossingParam n (TwistSlot.partner n i)
    twistedEdge n s 0 = twistedEdge n t 0 ∧ twistedEdge n s 1 = twistedEdge n t 1 ∧
      twistedEdge n t 2 < twistedEdge n s 2 ∧
      (TwistSlot.isPositive n i = true → 0 < deriv (twistedEdge n) s 0 * deriv (twistedEdge n) t 1 -
        deriv (twistedEdge n) s 1 * deriv (twistedEdge n) t 0) ∧
      (TwistSlot.isPositive n i = false → deriv (twistedEdge n) s 0 * deriv (twistedEdge n) t 1 -
        deriv (twistedEdge n) s 1 * deriv (twistedEdge n) t 0 < 0) := by
  intro s t
  obtain ⟨p1, p2, p3, p4⟩ := partner_cases n
  obtain ⟨o1, o2, o3, o4⟩ := isOver_cases n
  have side : ∀ {j : ℕ} (_ : j < 2) (u v : ℝ), sin u = clasp j → sin v = sin u → cos v = -cos u →
      0 < edgeRadius u * edgeSin u * (if j = 0 then 1 else -1) →
      twistedEdge n u 0 = twistedEdge n v 0 ∧ twistedEdge n u 1 = twistedEdge n v 1 ∧
      twistedEdge n v 2 < twistedEdge n u 2 ∧
      0 < deriv (twistedEdge n) u 0 * deriv (twistedEdge n) v 1 -
        deriv (twistedEdge n) u 1 * deriv (twistedEdge n) v 0 := by
    intro j hj u v h1 h2 h3 h4
    obtain ⟨hB, hu⟩ := inSide_clasp h1
    obtain ⟨c0, c1⟩ := cos_sin_clasp u h1 hj
    exact side_crossing hB h2 h3 hu c0 (by rw [c1]; exact h4)
  have bottom : ∀ {k : ℕ} (_ : k < TwistSlot.band n) (u v : ℝ), cos u = band n k →
      cos v = cos u → sin v = -sin u →
      sin u * (if (Even k ↔ 0 < n) then 1 else -1) < 0 →
      twistedEdge n u 0 = twistedEdge n v 0 ∧ twistedEdge n u 1 = twistedEdge n v 1 ∧
      twistedEdge n v 2 < twistedEdge n u 2 ∧
      (deriv (twistedEdge n) u 0 * deriv (twistedEdge n) v 1 -
        deriv (twistedEdge n) u 1 * deriv (twistedEdge n) v 0) * n < 0 := by
    intro k hk u v h1 h2 h3 h4
    have hn : n ≠ 0 := fun h => by simp [h, TwistSlot.band] at hk
    have hl : bottomLevel (cos u) = bandLevel n k := by
      rw [h1, band, bottomLevel_bottomCos (bandLevel_mem hk)]
    have hA : InBottom u := by
      rw [InBottom, h1]
      have := bottomCos_mem (bandLevel n k)
      rw [← band] at this
      nlinarith [this.1, this.2]
    refine bottom_crossing hn hA h2 h3 (mem_Ioo_of_smoothTransition ?_) ?_ ?_
    · rw [bottomLevel_cos, hl]; exact bandLevel_mem hk
    · rw [bottomLevel_cos, hl]; exact (cos_bandTurn hk).1
    · rw [bottomLevel_cos, hl, (cos_bandTurn hk).2]; exact h4
  have hy : ∀ u, edgeRadius u * edgeSin u = -(20 * edgeRadius u / width u ^ 2) * cos u := by
    intro u; rw [edgeSin]; ring
  have hpos : ∀ u, 0 < 20 * edgeRadius u / width u ^ 2 := by
    intro u
    have := one_le_edgeRadius u
    have := width_pos u
    positivity
  rcases cases_slot hi with hi' | ⟨k, hk, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [(o1 i hi').1] at hov
    obtain rfl : i = 1 := by simpa using hov
    simp only [s, t, p1 1 hi', crossingParam_first hi', crossingParam_second hi', (o1 1 hi').2,
      forall_const, IsEmpty.forall_iff, and_true, reduceCtorEq]
    have hb := arcsin_clasp_mem 1
    refine side hi' _ _ (sin_arcsin (clasp_bounds 1).1 (clasp_bounds 1).2) (sin_pi_sub _)
      (cos_pi_sub _) ?_
    have hc : 0 < cos (arcsin (clasp 1)) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], by linarith [hb.2, pi_pos]⟩
    simp only [one_ne_zero, if_false, hy]
    nlinarith [mul_pos (hpos (arcsin (clasp 1))) hc]
  · rw [(o2 k hk).1, decide_eq_true_eq] at hov
    obtain ⟨hc, hs, -⟩ := cos_sin_band n k
    have := bottom hk (arccos (band n k)) (2 * π - arccos (band n k)) hc (cos_two_pi_sub _)
      (sin_two_pi_sub _) (by rw [if_neg hov]; linarith)
    obtain ⟨a, b, c, d⟩ := this
    simp only [s, t, p2 k hk, crossingParam_band hk, crossingParam_back hk, (o2 k hk).2,
      decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨a, b, c, fun h => ?_, fun h => ?_⟩
    · have : (n : ℝ) < 0 := by exact_mod_cast h
      nlinarith
    · have : (0 : ℝ) ≤ n := by exact_mod_cast not_lt.1 h
      by_contra hle
      nlinarith [mul_nonneg (not_lt.1 hle) this]
  · rw [(o3 a ha).1] at hov
    obtain rfl : a = 0 := by simpa using hov
    simp only [s, t, p3 0 ha, crossingParam_first ha, crossingParam_second ha, (o3 0 ha).2,
      forall_const, IsEmpty.forall_iff, and_true, reduceCtorEq]
    have hb := arcsin_clasp_mem 0
    refine side ha _ _ ?_ ?_ ?_ ?_
    · rw [sin_pi_sub, sin_arcsin (clasp_bounds 0).1 (clasp_bounds 0).2]
    · rw [sin_pi_sub]
    · rw [cos_pi_sub, neg_neg]
    have hc : 0 < cos (arcsin (clasp 0)) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], by linarith [hb.2, pi_pos]⟩
    simp only [if_true, hy, cos_pi_sub]
    nlinarith [mul_pos (hpos (π - arcsin (clasp 0))) hc]
  · rw [(o4 k hk).1, decide_eq_true_eq] at hov
    obtain ⟨hc, hs, -⟩ := cos_sin_band n k
    have := bottom hk (2 * π - arccos (band n k)) (arccos (band n k))
      (by rw [cos_two_pi_sub, hc]) (cos_two_pi_sub _).symm
      (by rw [sin_two_pi_sub, neg_neg]) (by rw [if_pos hov, sin_two_pi_sub]; linarith)
    obtain ⟨a, b, c, d⟩ := this
    simp only [s, t, p4 k hk, crossingParam_band hk, crossingParam_back hk, (o4 k hk).2,
      decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨a, b, c, fun h => ?_, fun h => ?_⟩
    · have : (n : ℝ) < 0 := by exact_mod_cast h
      nlinarith
    · have : (0 : ℝ) ≤ n := by exact_mod_cast not_lt.1 h
      by_contra hle
      nlinarith [mul_nonneg (not_lt.1 hle) this]

/-- Every double point is one of the listed crossings. -/
theorem exists_passage {s t : ℝ} (h0 : twistedEdge n s 0 = twistedEdge n t 0)
    (h1 : twistedEdge n s 1 = twistedEdge n t 1) (hne : ¬(sin s = sin t ∧ cos s = cos t)) :
    ∃ i < TwistSlot.count n,
      (sin s = sin (crossingParam n i) ∧ cos s = cos (crossingParam n i)) ∧
        sin t = sin (crossingParam n (TwistSlot.partner n i)) ∧
        cos t = cos (crossingParam n (TwistSlot.partner n i)) := by
  obtain ⟨p1, p2, p3, p4⟩ := partner_cases n
  rcases double_point h0 h1 hne with ⟨hA, hc, hs, hz⟩ | ⟨hB, hs, hc, hz⟩
  · rw [bottomLevel_cos] at hz
    obtain ⟨m, hm⟩ := cos_eq_zero_iff.1 hz
    set v := bottomLevel (cos s)
    have hv : v ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have hn : n ≠ 0 := by
      rintro rfl
      simp at hz
    have hmul : 4 * n * v = 2 * (m : ℝ) + 1 := by
      have hpi := pi_pos.ne'
      field_simp at hm
      linarith
    have hband : ((TwistSlot.band n : ℕ) : ℝ) = |2 * (n : ℝ)| := by
      rw [TwistSlot.band, Nat.cast_natAbs, Int.cast_abs]; push_cast; rfl
    obtain ⟨k, hk, hvk⟩ : ∃ k < TwistSlot.band n, v = bandLevel n k := by
      rcases lt_or_gt_of_ne hn with hn' | hn'
      · have hn'' : (n : ℝ) < 0 := by exact_mod_cast hn'
        have hl : m < 0 := by
          by_contra h
          have : (0 : ℝ) ≤ m := by exact_mod_cast not_lt.1 h
          nlinarith [hv.1]
        have hu : 2 * n ≤ m := by
          by_contra h
          have : (m : ℝ) + 1 ≤ 2 * n := by exact_mod_cast Int.lt_iff_add_one_le.1 (not_le.1 h)
          nlinarith [hv.2]
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m - 1 by omega)
        refine ⟨k, by simp only [TwistSlot.band]; omega, ?_⟩
        have hk' : (k : ℝ) = -(m : ℝ) - 1 := by exact_mod_cast hk.symm
        rw [bandLevel, hband, abs_of_neg (by linarith), eq_div_iff (by linarith), hk']
        linarith
      · have hn'' : (0 : ℝ) < n := by exact_mod_cast hn'
        have hl : 0 ≤ m := by
          by_contra h
          have : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.lt_iff_add_one_le.1 (not_le.1 h)
          nlinarith [hv.1]
        have hu : m < 2 * n := by
          by_contra h
          have : 2 * (n : ℝ) ≤ m := by exact_mod_cast not_lt.1 h
          nlinarith [hv.2]
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hl
        refine ⟨k, by simp only [TwistSlot.band]; omega, ?_⟩
        have hk' : (k : ℝ) = (m : ℝ) := by exact_mod_cast hk.symm
        rw [bandLevel, hband, abs_of_pos (by linarith), eq_div_iff (by linarith), hk']
        linarith
    obtain ⟨bc, bs, bA⟩ := cos_sin_band n k
    have hC : cos s = band n k := by
      refine bottomLevel_injective hA (bc ▸ bA) (by show v ∈ _; rw [hvk]; exact bandLevel_mem hk) ?_
      rw [band, bottomLevel_bottomCos (bandLevel_mem hk)]
      exact hvk
    have hS : sin s ^ 2 = sin (arccos (band n k)) ^ 2 := by
      rw [sin_sq, sin_sq, hC, bc]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hS with h | h
    · refine ⟨k + 2, by simp only [TwistSlot.count]; omega, ?_⟩
      rw [p2 k hk, crossingParam_band hk, crossingParam_back hk, sin_two_pi_sub, cos_two_pi_sub,
        bc, hc, hs, h, hC]
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · refine ⟨2 * TwistSlot.band n + 3 - k, by simp only [TwistSlot.count]; omega, ?_⟩
      rw [p4 k hk, crossingParam_band hk, crossingParam_back hk, sin_two_pi_sub, cos_two_pi_sub,
        bc, hc, hs, h, hC]
      exact ⟨⟨rfl, rfl⟩, neg_neg _, rfl⟩
  · rw [sideTurn_eq, neg_mul, cos_neg] at hz
    obtain ⟨m, hm⟩ := cos_eq_zero_iff.1 hz
    set v := sideLevel (sin s)
    have hv : v ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have hmul : 4 * v = 2 * (m : ℝ) + 1 := by
      have hpi := pi_pos.ne'
      field_simp at hm
      linarith
    have hm0 : 0 ≤ m := by
      by_contra h
      have : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.lt_iff_add_one_le.1 (not_le.1 h)
      nlinarith [hv.1]
    have hm1 : m ≤ 1 := by
      by_contra h
      have : (2 : ℝ) ≤ m := by exact_mod_cast Int.lt_iff_add_one_le.1 (not_le.1 h)
      nlinarith [hv.2]
    obtain ⟨j, hj, hS⟩ : ∃ j < 2, sin s = clasp j := by
      have hsS := sin_mem_of_inSide hB
      have hv' : v = 1 / 4 ∨ v = 3 / 4 := by
        interval_cases m <;> push_cast at hmul <;> [left; right] <;> linarith
      rcases hv' with h | h
      · refine ⟨1, by norm_num, sideLevel_injective hsS (Ioo_subset_Icc_self (sideSin_mem _))
          (show v ∈ Ioo (0 : ℝ) 1 by rw [h]; norm_num) ?_⟩
        rw [clasp, if_neg one_ne_zero, sideLevel_sideSin (by norm_num)]
        exact h
      · refine ⟨0, by norm_num, sideLevel_injective hsS (Ioo_subset_Icc_self (sideSin_mem _))
          (show v ∈ Ioo (0 : ℝ) 1 by rw [h]; norm_num) ?_⟩
        rw [clasp, if_pos rfl, sideLevel_sideSin (by norm_num)]
        exact h
    have hm' := arcsin_clasp_mem j
    have hsin : sin (arcsin (clasp j)) = clasp j := sin_arcsin
      (hS ▸ neg_one_le_sin s) (hS ▸ sin_le_one s)
    have hC : cos s ^ 2 = cos (arcsin (clasp j)) ^ 2 := by rw [cos_sq', cos_sq', hS, hsin]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hC with h | h
    · refine ⟨j, by simp only [TwistSlot.count]; omega, ?_⟩
      rw [p1 j hj, crossingParam_first hj, crossingParam_second hj, sin_pi_sub, cos_pi_sub, hs, hc,
        hsin, hS, h]
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · refine ⟨TwistSlot.band n + 3 - j, by simp only [TwistSlot.count]; omega, ?_⟩
      rw [p3 j hj, crossingParam_first hj, crossingParam_second hj, sin_pi_sub, cos_pi_sub, hs, hc,
        hsin, hS, h]
      exact ⟨⟨rfl, rfl⟩, rfl, neg_neg _⟩

/-- **A code with the passages of the twist knot is a diagram of the twisted edge.** -/
theorem isDiagramOf_twistedKnot {P : Diagram.PD} {o : P.Orientation}
    {slot : P.Dart → Fin (TwistSlot.count n)}
    (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpartner : ∀ c, (slot (c, 1)).val = TwistSlot.partner n (slot (c, 0)).val)
    (hover : ∀ c, P.oddOver c = TwistSlot.isOver n (slot (c, 1)).val)
    (hsign : ∀ c, (o.out (c, 0) == o.out (c, 1)) =
      (TwistSlot.isOver n (slot (c, 0)).val == TwistSlot.isPositive n (slot (c, 0)).val))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i)
    (hedge : ∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
      ((slot d).val + 1 = TwistSlot.count n ∧ (slot (P.edge d)).val = 0))
    (hloops : P.loops = 0) (hcr : 0 < P.numCrossings) :
    P.IsDiagramOf o (twistedKnot n) := by
  refine Diagram.PD.isDiagramOf_of_slots (twistedKnot n)
    (x := fun t => twistedEdge n t 0) (y := fun t => twistedEdge n t 1)
    (z := fun t => twistedEdge n t 2) (dx := fun t => deriv (twistedEdge n) t 0)
    (dy := fun t => deriv (twistedEdge n) t 1) (fun t => ?_)
    (fun t => hasDerivAt_twistedEdge_apply n t 0) (fun t => hasDerivAt_twistedEdge_apply n t 1)
    (planar_velocity_ne_zero n) (p := fun i => crossingParam n i.val)
    (fun i j h => crossingParam_lt j.2 h) (fun i j => ?_)
    (τ := fun i => ⟨TwistSlot.partner n i.val, TwistSlot.partner_lt i.2⟩)
    (fun i => Fin.ext (TwistSlot.partner_partner i.2)) (fun s t hx hy hne => ?_)
    (ov := fun i => TwistSlot.isOver n i.val) (sgn := fun i => TwistSlot.isPositive n i.val)
    (fun i => (isOver_partner i.2).1) (fun i => (isOver_partner i.2).2)
    (fun i hi => ⟨(upper_passage i.2 hi).1, (upper_passage i.2 hi).2.1⟩)
    (fun i hi => (upper_passage i.2 hi).2.2.1) (fun i hi => (upper_passage i.2 hi).2.2.2)
    hopp (fun c => Fin.ext (hpartner c)) hover hsign hinj hsurj hedge hloops hcr
  · show twistedEdge n t = _
    ext i
    fin_cases i <;> rfl
  · linarith [(crossingParam_mem i.2).2, (crossingParam_mem j.2).1, pi_pos]
  · obtain ⟨i, hi, h⟩ := exists_passage hx hy hne
    exact ⟨⟨i, hi⟩, h⟩

end Knot.TwistModel
