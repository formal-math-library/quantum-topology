/-
The height of the points of a cylinder over the tube about a great circle at one time.
-/
import Canon.Lemmas.FurtherProofs.WebHomology.TorusHeight
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The height over a tube

At the time zero there is one of two great circles in the cylinder over the three-sphere.  The
cylinder without this circle and without the lines over the other one is a collar of the boundary of
a tube.  Over the middle torus of the sphere the height in this collar is that in the collar of the
torus, for small times.

## Main definitions

* `FurtherProofs.WebHomology.tubeSize`: sizes of vectors.
* `FurtherProofs.WebHomology.tubeHeight`: the height over the boundary of the tube.

## Main results

* `FurtherProofs.WebHomology.tubeHeight_eq`: the height over the middle torus.
* `FurtherProofs.WebHomology.isCompact_tubeHeight`: tubes are compact.
-/

open scoped ContDiff
open Set Real

noncomputable section

namespace FurtherProofs.WebHomology

open InstantonWeb (ThreeSphere)
open SeibergWitten.TorsionSide.Unknot
open TightWeb

/-- A size of the vectors in the product of the plane and the line, in terms of the squares of the
lengths of their two parts.  Only the first one matters if it is the larger one. -/
def tubeSize (a b : ℝ) : ℝ := a + b * smoothTransition ((b - a) / (b + a))

variable {a b c : ℝ}

theorem tubeSize_of_le (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ a) : tubeSize a b = a := by
  rw [tubeSize, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)), mul_zero, add_zero]

theorem le_tubeSize (hb : 0 ≤ b) : a ≤ tubeSize a b :=
  le_add_of_nonneg_right (mul_nonneg hb (smoothTransition.nonneg _))

theorem tubeSize_le (hb : 0 ≤ b) : tubeSize a b ≤ a + b :=
  add_le_add_right (mul_le_of_le_one_right hb (smoothTransition.le_one _)) a

theorem tubeSize_mul (hc : c ≠ 0) : tubeSize (c * a) (c * b) = c * tubeSize a b := by
  rw [tubeSize, tubeSize, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hc]
  ring

/-- The size is larger if the second part is longer. -/
theorem tubeSize_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ c) : tubeSize a b ≤ tubeSize a c := by
  rcases (add_nonneg hb ha).eq_or_lt with h0 | h0
  · obtain ⟨rfl, rfl⟩ : b = 0 ∧ a = 0 := ⟨by linarith, by linarith⟩
    rw [tubeSize_of_le le_rfl le_rfl le_rfl]
    exact le_tubeSize h
  refine add_le_add_right (mul_le_mul h (smoothTransition.monotone ?_) (smoothTransition.nonneg _)
    (hb.trans h)) a
  rw [div_le_div_iff₀ h0 (by linarith)]
  nlinarith

/-- The size is comparable with the sum of the squares. -/
theorem exists_le_tubeSize : ∃ r > 0, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → r * (a + b) ≤ tubeSize a b := by
  have h0 : 0 < smoothTransition (1 / 2) := smoothTransition.pos_of_pos (by norm_num)
  refine ⟨smoothTransition (1 / 2) / 4, by positivity, fun a b ha hb => ?_⟩
  have h1 := smoothTransition.le_one (1 / 2)
  rcases le_or_gt b (3 * a) with h | h
  · refine le_trans ?_ (le_tubeSize hb)
    nlinarith
  · have h2 : smoothTransition (1 / 2) ≤ smoothTransition ((b - a) / (b + a)) :=
      smoothTransition.monotone (by rw [div_le_div_iff₀ two_pos (by linarith)]; linarith)
    rw [tubeSize]
    nlinarith [mul_le_mul_of_nonneg_left h2 hb]

theorem tubeSize_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) : 0 < tubeSize a b := by
  obtain ⟨r, hr, h1⟩ := exists_le_tubeSize
  exact (mul_pos hr h).trans_le (h1 a b ha hb)

/-- The size is smooth off zero. -/
theorem contDiffAt_tubeSize {p : ℝ × ℝ} (h : p.2 + p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => tubeSize p.1 p.2) p := by
  unfold tubeSize
  exact contDiffAt_fst.add (contDiffAt_snd.mul (smoothTransition.contDiffAt.comp p
    ((contDiffAt_snd.sub contDiffAt_fst).div (contDiffAt_snd.add contDiffAt_fst) h)))

/-- The relative difference of two numbers. -/
private theorem div_le_div_of_le {c' : ℝ} (ha : 0 ≤ a) (hc : 0 < a + c) (h : c ≤ c') :
    (a - c') / (a + c') ≤ (a - c) / (a + c) := by
  rw [div_le_div_iff₀ (by linarith) hc]
  nlinarith

/-- The two complex coordinates of a point of the three-sphere, in one of the two orders. -/
def orderedMap (b : Bool) (x : ThreeSphere) : ℂ × ℂ :=
  bif b then (sphereMap x).swap else sphereMap x

theorem norm_orderedMap (b : Bool) (x : ThreeSphere) :
    ‖(orderedMap b x).1‖ ^ 2 + ‖(orderedMap b x).2‖ ^ 2 = 1 := by
  have h : ‖(sphereMap x).1‖ ^ 2 + ‖(sphereMap x).2‖ ^ 2 = 1 := norm_sq_add_norm_sq x
  cases b
  exacts [h, (add_comm _ _).trans h]

theorem continuous_orderedMap (b : Bool) : Continuous (orderedMap b) := by
  have h (i j : Fin 4) : Continuous fun x : ThreeSphere => (⟨x.1 i, x.1 j⟩ : ℂ) := by
    refine (Complex.equivRealProdCLM.symm.continuous.comp
      (g := Complex.equivRealProdCLM.symm) (f := fun x : ThreeSphere => (x.1 i, x.1 j)) ?_)
    fun_prop
  cases b
  exacts [(h 0 1).prodMk (h 2 3), (h 2 3).prodMk (h 0 1)]

/-- The square of the distance from the great circle at the time zero, for points over the
complement of the other great circle. -/
def tubeDistance (b : Bool) (p : ℝ × ThreeSphere) : ℝ :=
  tubeSize (‖(orderedMap b p.2).2‖ ^ 2) ((p.1 * ‖(orderedMap b p.2).1‖) ^ 2)

/-- The height of points of the cylinder over the boundary of a tube about one of the two great
circles at the time zero. -/
def tubeHeight (b : Bool) (p : ℝ × ThreeSphere) : ℝ :=
  (‖(orderedMap b p.2).1‖ ^ 2 - tubeDistance b p) / (‖(orderedMap b p.2).1‖ ^ 2 + tubeDistance b p)

theorem le_tubeDistance (b : Bool) (p : ℝ × ThreeSphere) :
    ‖(orderedMap b p.2).2‖ ^ 2 ≤ tubeDistance b p := le_tubeSize (sq_nonneg _)

theorem add_tubeDistance_pos (b : Bool) (p : ℝ × ThreeSphere) :
    0 < ‖(orderedMap b p.2).1‖ ^ 2 + tubeDistance b p := by
  linarith [le_tubeDistance b p, norm_orderedMap b p.2]

theorem continuous_tubeDistance (b : Bool) : Continuous (tubeDistance b) := by
  have h1 := (continuous_orderedMap b).comp (continuous_snd (X := ℝ))
  let g (p : ℝ × ThreeSphere) : ℝ × ℝ :=
    (‖(orderedMap b p.2).2‖ ^ 2, (p.1 * ‖(orderedMap b p.2).1‖) ^ 2)
  have hg : Continuous g := (h1.snd.norm.pow 2).prodMk ((continuous_fst.mul h1.fst.norm).pow 2)
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases h : (g p).2 + (g p).1 = 0
  · have h2 : tubeDistance b p ≤ 0 := (tubeSize_le (sq_nonneg _)).trans_eq ((add_comm _ _).trans h)
    have h3 (q) : 0 ≤ tubeDistance b q := (sq_nonneg _).trans (le_tubeDistance b q)
    rw [ContinuousAt, h2.antisymm (h3 p)]
    exact squeeze_zero h3 (fun q => tubeSize_le (sq_nonneg _))
      ((hg.fst.add hg.snd).tendsto' p 0 ((add_comm _ _).trans h))
  · exact ContinuousAt.comp (g := fun q : ℝ × ℝ => tubeSize q.1 q.2)
      (contDiffAt_tubeSize h).continuousAt hg.continuousAt

theorem continuous_tubeHeight (b : Bool) : Continuous (tubeHeight b) := by
  have h1 := (continuous_orderedMap b).comp (continuous_snd (X := ℝ))
  exact ((h1.fst.norm.pow 2).sub (continuous_tubeDistance b)).div
    ((h1.fst.norm.pow 2).add (continuous_tubeDistance b)) fun p => (add_tubeDistance_pos b p).ne'

theorem tubeHeight_le (b : Bool) (p : ℝ × ThreeSphere) :
    tubeHeight b p ≤ bif b then -torusHeight p.2 else torusHeight p.2 := by
  have h1 := norm_orderedMap b p.2
  have h2 := div_le_div_of_le (sq_nonneg ‖(orderedMap b p.2).1‖) (by linarith) (le_tubeDistance b p)
  refine h2.trans_eq ?_
  rw [h1, div_one]
  cases b
  exacts [rfl, (neg_sub _ _).symm]

theorem tubeHeight_eq {b : Bool} {p : ℝ × ThreeSphere}
    (h : |p.1| * ‖(orderedMap b p.2).1‖ ≤ ‖(orderedMap b p.2).2‖) :
    tubeHeight b p = bif b then -torusHeight p.2 else torusHeight p.2 := by
  have h1 : tubeDistance b p = ‖(orderedMap b p.2).2‖ ^ 2 := by
    refine tubeSize_of_le (sq_nonneg _) (sq_nonneg _) (sq_le_sq' ?_ ?_)
    · rw [← neg_le_neg_iff, neg_neg]
      refine (neg_le_abs _).trans ?_
      rwa [abs_mul, abs_norm]
    · refine (le_abs_self _).trans ?_
      rwa [abs_mul, abs_norm]
  rw [tubeHeight, h1, norm_orderedMap, div_one]
  cases b
  exacts [rfl, (neg_sub _ _).symm]

theorem tubeHeight_anti {b : Bool} {s t : ℝ} (h : |s| ≤ |t|) (x : ThreeSphere) :
    tubeHeight b (t, x) ≤ tubeHeight b (s, x) := by
  refine div_le_div_of_le (sq_nonneg _) (add_tubeDistance_pos b (s, x))
    (tubeSize_mono (sq_nonneg _) (sq_nonneg _) ?_)
  rw [mul_pow, mul_pow, ← sq_abs s, ← sq_abs t]
  gcongr

theorem isCompact_tubeHeight (b : Bool) {r : ℝ} (hr : -1 < r) :
    IsCompact {p | r ≤ tubeHeight b p} := by
  obtain ⟨q, hq, h1⟩ := exists_le_tubeSize
  set R := √((1 - r) / ((1 + r) * q))
  refine .of_isClosed_subset ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ)
    (isClosed_le continuous_const (continuous_tubeHeight b)) fun p (hp : r ≤ _) =>
      ⟨abs_le.1 (abs_le_sqrt ?_), mem_univ _⟩
  have h2 := norm_orderedMap b p.2
  have h3 := h1 _ _ (sq_nonneg ‖(orderedMap b p.2).2‖) (sq_nonneg (p.1 * ‖(orderedMap b p.2).1‖))
  have h4 := add_tubeDistance_pos b p
  change _ ≤ tubeDistance b p at h3
  rw [tubeHeight, le_div_iff₀ h4] at hp
  have h5 := le_tubeDistance b p
  rw [le_div_iff₀ (by nlinarith)]
  have h6 : 0 < ‖(orderedMap b p.2).1‖ ^ 2 := by
    by_contra! h7
    nlinarith
  rw [mul_pow] at h3
  refine le_of_mul_le_mul_right ?_ h6
  calc _ = (1 + r) * (q * (p.1 ^ 2 * ‖(orderedMap b p.2).1‖ ^ 2)) := by ring
    _ ≤ (1 + r) * tubeDistance b p := by
      gcongr
      · linarith
      · nlinarith [sq_nonneg ‖(orderedMap b p.2).2‖]
    _ ≤ _ := by linarith

end FurtherProofs.WebHomology
