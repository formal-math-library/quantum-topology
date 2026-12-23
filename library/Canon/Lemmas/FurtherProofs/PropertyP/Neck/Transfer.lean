/-
Functions on one sheet of the product of a circle and a surface of genus two, near the holes of the
other one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Descent
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Ring

/-!
# Functions near the holes

Let a function on one sheet be constant near the hole at zero.  On the other sheet there is a
function which agrees with it on the ring, is constant off the translates of the ring and on which
the translations act like the elements of the group.

## Main definitions

* `FurtherProofs.PropertyP.ringTransfer ρ d c F`: the function on the other sheet.

## Main results

* `FurtherProofs.PropertyP.isSheetSection_ringTransfer`, `contDiffOn_ringTransfer`
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type*} [CommGroup G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The point of the fundamental square about zero which belongs to a point of the plane. -/
def squarePoint (x : ℝ × ℂ) : ℝ × ℂ := x - latticeVector 0 (round x.2.re) (round x.2.im)

open Classical in
/-- The function which agrees with the function `F` of the other sheet on the ring, and is the
constant `c` off the translates of the ring. -/
def ringTransfer (ρ : G →* (V ≃L[ℝ] V)) (d : Fin 3 → G) (c : V) (F : ℝ × ℂ → V) (x : ℝ × ℂ) : V :=
  if (squarePoint x).2 ∈ gluingRing then
    ρ (deckElement d 0 (round x.2.re) (round x.2.im)) (F (ringMap (squarePoint x)))
  else c

variable {ρ : G →* (V ≃L[ℝ] V)} {d d' : Fin 3 → G} {c : V} {F : ℝ × ℂ → V}

theorem round_eq_of_abs_lt {r : ℝ} {m : ℤ} (h : |r - m| < 1 / 2) : round r = m := by
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith [abs_lt.1 h]

theorem squarePoint_eq {x : ℝ × ℂ} {n k : ℤ} (h1 : |x.2.re - n| < 1 / 2)
    (h2 : |x.2.im - k| < 1 / 2) : squarePoint x = x - latticeVector 0 n k := by
  rw [squarePoint, round_eq_of_abs_lt h1, round_eq_of_abs_lt h2]

/-- **The function on the ring.** -/
theorem ringTransfer_eq {t : ℝ} {z : ℂ} (hz : z ∈ gluingRing) :
    ringTransfer ρ d c F (t, z) = F (t, ringInversion z) := by
  have h := max_lt_iff.1 (max_lt_of_mem_gluingRing hz)
  have h1 : round z.re = 0 := round_eq_of_abs_lt (by simpa using h.1)
  have h2 : round z.im = 0 := round_eq_of_abs_lt (by simpa using h.2)
  have h3 : squarePoint (t, z) = (t, z) := by
    simp [squarePoint, h1, h2, latticeVector_eq]
  rw [ringTransfer, h3, if_pos hz]
  simp only [h1, h2, deckElement, zpow_zero, mul_one, map_one]
  rfl

/-- Invariant sets of values. -/
theorem ringTransfer_mem {P : Set V} (hc : c ∈ P) (hP : ∀ g, ∀ v ∈ P, ρ g v ∈ P)
    (hF : ∀ x ∈ sheet, F x ∈ P) (x : ℝ × ℂ) : ringTransfer ρ d c F x ∈ P := by
  rw [ringTransfer]
  split_ifs with h
  · exact hP _ _
      (hF (ringMap (squarePoint x)) (mem_sheet_of_mem_gluingRing (ringInversion_mem h) _))
  · exact hc

/-- The translations of the plane. -/
theorem ringTransfer_add (hc : ∀ g, ρ g c = c) (x : ℝ × ℂ) (n k : ℤ) :
    ringTransfer ρ d c F (x + latticeVector 0 n k) =
      ρ (deckElement d 0 n k) (ringTransfer ρ d c F x) := by
  have h1 : round (x + latticeVector 0 n k).2.re = round x.2.re + n := by simp [latticeVector]
  have h2 : round (x + latticeVector 0 n k).2.im = round x.2.im + k := by simp [latticeVector]
  have h3 : squarePoint (x + latticeVector 0 n k) = squarePoint x := by
    have h := latticeVector_add 0 (round x.2.re) (round x.2.im) 0 n k
    rw [add_zero] at h
    rw [squarePoint, squarePoint, h1, h2, h]
    abel
  have h4 : deckElement d 0 (round x.2.re + n) (round x.2.im + k) =
      deckElement d 0 n k * deckElement d 0 (round x.2.re) (round x.2.im) := by
    simp only [deckElement, zpow_add, zpow_zero, one_mul]
    rw [mul_mul_mul_comm, mul_comm]
  rw [ringTransfer, ringTransfer, h1, h2, h3, h4, map_mul]
  split_ifs
  · rfl
  · rw [hc]

/-- **The translations** act like the elements of the group. -/
theorem isSheetSection_ringTransfer (hc : ∀ g, ρ g c = c) (hd : d 0 = d' 0)
    (hF : ∀ x ∈ sheet, F (x + (1, 0)) = ρ (d 0) (F x)) :
    IsSheetSection ρ d' (ringTransfer ρ d' c F) where
  add_time x _ := by
    have h1 : squarePoint (x + (1, 0)) = squarePoint x + (1, 0) := by
      rw [squarePoint, squarePoint, Prod.snd_add, add_zero]
      abel
    have h2 : (squarePoint x + (1, 0)).2 = (squarePoint x).2 := by simp
    have h3 : ringMap (squarePoint x + (1, 0)) = ringMap (squarePoint x) + (1, 0) := by
      simp [ringMap]
    rw [ringTransfer, ringTransfer, h1, h2, h3, Prod.snd_add, add_zero]
    split_ifs with h
    · rw [hF (ringMap (squarePoint x)) (mem_sheet_of_mem_gluingRing (ringInversion_mem h) _), hd]
      have h4 := DFunLike.congr_fun (congrArg ρ (mul_comm (d' 0)
        (deckElement d' 0 (round x.2.re) (round x.2.im)))) (F (ringMap (squarePoint x)))
      rwa [map_mul, map_mul, eq_comm] at h4
    · rw [hc]
  add_one x _ := by
    simpa [latticeVector_eq, deckElement] using ringTransfer_add (F := F) hc x 1 0
  add_I x _ := by
    simpa [latticeVector_eq, deckElement] using ringTransfer_add (F := F) hc x 0 1

theorem mem_gluingRing_of_max_lt {z : ℂ} (h1 : 1 / 8 < max |z.re| |z.im|)
    (h2 : max |z.re| |z.im| < 1 / 4) : z ∈ gluingRing := by
  refine ⟨h1, ?_⟩
  have h3 : |z.re| ^ 2 ≤ max |z.re| |z.im| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have h4 : |z.im| ^ 2 ≤ max |z.re| |z.im| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  rw [sq_abs] at h3 h4
  rw [Complex.normSq_apply]
  nlinarith

/-- The function is constant off the holes if the given function is constant near its hole. -/
theorem ringTransfer_eventuallyEq (hc : ∀ g, ρ g c = c)
    (hFc : ∀ x : ℝ × ℂ, max |x.2.re| |x.2.im| ≤ 3 / 8 → F x = c) {x : ℝ × ℂ}
    (h : 1 / 4 ≤ max |x.2.re - round x.2.re| |x.2.im - round x.2.im|) :
    ringTransfer ρ d c F =ᶠ[𝓝 x] fun _ => c := by
  have hre : Continuous fun y : ℝ × ℂ => y.2.re := Complex.continuous_re.comp continuous_snd
  have him : Continuous fun y : ℝ × ℂ => y.2.im := Complex.continuous_im.comp continuous_snd
  filter_upwards [Metric.continuousAt_iff'.1 hre.continuousAt (1 / 12) (by norm_num),
    Metric.continuousAt_iff'.1 him.continuousAt (1 / 12) (by norm_num)] with y hy1 hy2
  rw [Real.dist_eq] at hy1 hy2
  rw [ringTransfer]
  split_ifs with h2
  · have h3 : 1 / 6 < max |(squarePoint y).2.re| |(squarePoint y).2.im| := by
      have h4 : ∀ {r s : ℝ}, |r - s| < 1 / 12 → 1 / 4 ≤ |s - round s| → 1 / 6 < |r - round r| :=
        fun {r s} hrs hs => by
          have h5 := hs.trans (round_le s (round r))
          have h6 := abs_sub_le s r (round r)
          rw [abs_sub_comm s r] at h6
          linarith
      have h5 : (squarePoint y).2 = ⟨y.2.re - round y.2.re, y.2.im - round y.2.im⟩ := by
        apply Complex.ext <;> simp [squarePoint, latticeVector]
      rw [h5]
      exact lt_max_iff.2 ((le_max_iff.1 h).imp (h4 hy1) (h4 hy2))
    rw [hFc, hc]
    show max |(ringInversion (squarePoint y).2).re| |(ringInversion (squarePoint y).2).im| ≤ 3 / 8
    have h4 := sq_max_le_normSq (squarePoint y).2
    have h5 := normSq_pos_of_mem_gluingRing h2
    rw [max_ringInversion, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith
  · rfl

/-- **The function is smooth** if the given function is constant near the hole. -/
theorem contDiffOn_ringTransfer (hc : ∀ g, ρ g c = c) (hF : ContDiffOn ℝ ∞ F sheet)
    (hFc : ∀ x : ℝ × ℂ, max |x.2.re| |x.2.im| ≤ 3 / 8 → F x = c) :
    ContDiffOn ℝ ∞ (ringTransfer ρ d c F) sheet := fun x hx => by
  refine ContDiffAt.contDiffWithinAt ?_
  have hre : Continuous fun y : ℝ × ℂ => y.2.re := Complex.continuous_re.comp continuous_snd
  have him : Continuous fun y : ℝ × ℂ => y.2.im := Complex.continuous_im.comp continuous_snd
  rcases lt_or_ge (max |x.2.re - round x.2.re| |x.2.im - round x.2.im|) (1 / 4) with h | h
  · generalize round x.2.re = m at h
    generalize round x.2.im = n at h
    have hcm : Continuous fun y : ℝ × ℂ => max |y.2.re - m| |y.2.im - n| :=
      ((hre.sub continuous_const).abs).max (him.sub continuous_const).abs
    have hring : ∀ y ∈ sheet, max |y.2.re - m| |y.2.im - n| < 1 / 4 →
        (y - latticeVector 0 m n).2 ∈ gluingRing := fun y hy hy4 => by
      refine mem_gluingRing_of_max_lt ?_ ?_
      · simpa [latticeVector] using hy m n
      · simpa [latticeVector] using hy4
    have hev : ringTransfer ρ d c F =ᶠ[𝓝 x] fun y =>
        ρ (deckElement d 0 m n) (F (ringMap (y - latticeVector 0 m n))) := by
      filter_upwards [isOpen_sheet.mem_nhds hx, (isOpen_lt hcm continuous_const).mem_nhds h]
        with y hy hy4
      have h4 := max_lt_iff.1 (show max |y.2.re - m| |y.2.im - n| < 1 / 4 from hy4)
      have h5 : round y.2.re = m := round_eq_of_abs_lt (h4.1.trans (by norm_num))
      have h6 : round y.2.im = n := round_eq_of_abs_lt (h4.2.trans (by norm_num))
      rw [ringTransfer, squarePoint, h5, h6, if_pos (hring y hy hy4)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h7 := hring x hx h
    refine (ρ _).contDiff.contDiffAt.comp x (ContDiffAt.comp x (hF.contDiffAt
      (isOpen_sheet.mem_nhds (mem_sheet_of_mem_gluingRing (ringInversion_mem h7) _)))
      (ContDiffAt.comp x (contDiffAt_ringMap h7) (contDiff_id.sub contDiff_const).contDiffAt))
  · exact (contDiffAt_const (c := c)).congr_of_eventuallyEq (ringTransfer_eventuallyEq hc hFc h)

end FurtherProofs.PropertyP
