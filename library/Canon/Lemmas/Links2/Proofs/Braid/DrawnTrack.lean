import Canon.Braid.Representative
import Canon.Lemmas.Braid.Geometric
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.DrawnBraid

/-!
# Braids drawn with straight crossings are the geometric braids of their words

`Canon.SurgeryDiagram.drawnTrack` draws the strands of a braid word with straight crossings, at
each of which the strand in front is lifted by a given profile. `Braid.geometricBraid` draws the
same word with half turns. The straight line between the two drawings is an isotopy through
braids, so that the drawn strands form a braid in the class of the word.

The drawing has the places `1, …, n` and its lifted strands are in front, while the geometric
braid has the places `0, …, n - 1` and is seen from the side of the negative second coordinates.

## Main results

* `Published2.Links.DrawnTrack.mix_injective`: on the way from one drawing to the other the strands
  stay apart.
* `Published2.Links.DrawnTrack.isGeometricBraidOf`: the drawn strands are a braid in the class of
  the word.
-/

noncomputable section

open scoped ContDiff
open Real (smoothTransition)
open Canon.SurgeryDiagram Braid.BraidGroup

namespace Published2.Links.DrawnTrack

variable {m : ℕ} {h : ℝ → ℝ}

/-- The point of the plane of a drawn strand, in the coordinates of the geometric braids. -/
def drawnPoint (h : ℝ → ℝ) (w : List (Fin (m - 1) × Bool)) (k : Fin m) (u : ℝ) : ℂ :=
  ⟨drawnX w k u - 1, -drawnZ h w k u⟩

/-- The point at the time `v` of the straight way from the strand of the geometric braid to the
drawn one. -/
def mix (h : ℝ → ℝ) (w : List (Fin (m - 1) × Bool)) (v : ℝ) (k : Fin m) (u : ℝ) : ℂ :=
  (1 - v : ℝ) * Braid.strand w k u + (v : ℝ) * drawnPoint h w k u

theorem drawnPoint_cons_of_one_le (hh : IsLift h) (a : Fin (m - 1) × Bool)
    (w : List (Fin (m - 1) × Bool)) (k : Fin m) {u : ℝ} (hu : 1 ≤ u) :
    drawnPoint h (a :: w) k u = drawnPoint h w (adjSwap m a.1 k) (u - 1) := by
  apply Complex.ext
  · simp only [drawnPoint, drawnX, diagStep_of_one_le hu, sub_self, mul_zero, add_zero]
    rfl
  · simp only [drawnPoint, drawnZ, hh.eq_zero u (Or.inr hu), ite_self, add_zero]
    rfl

theorem mix_cons_of_one_le (hh : IsLift h) (a : Fin (m - 1) × Bool)
    (w : List (Fin (m - 1) × Bool)) (v : ℝ) (k : Fin m) {u : ℝ} (hu : 1 ≤ u) :
    mix h (a :: w) v k u = mix h w v (adjSwap m a.1 k) (u - 1) := by
  rw [mix, mix, Braid.strand_cons_of_one_le a w k hu, drawnPoint_cons_of_one_le hh a w k hu]

theorem drawnPoint_cons_of_le_one (hh : IsLift h) (a : Fin (m - 1) × Bool)
    (w : List (Fin (m - 1) × Bool)) (k : Fin m) {u : ℝ} (hu : u ≤ 1) :
    drawnPoint h (a :: w) k u =
      ⟨k + ((adjSwap m a.1 k : ℝ) - k) * diagStep u, -if k = frontPos a then h u else 0⟩ := by
  apply Complex.ext
  · simp only [drawnPoint, drawnX, drawnX_above w _ (sub_nonpos.2 hu)]
    change ((adjSwap m a.1 k : Fin m) : ℝ) + 1 +
      ((k : ℝ) - (adjSwap m a.1 k : Fin m)) * (1 - diagStep u) - 1 = _
    ring
  · simp only [drawnPoint, drawnZ, drawnZ_above hh w _ (sub_nonpos.2 hu), zero_add]

/-- The distance across the plane of the two strands of a letter from the middle of it, on the way
from half turns to straight crossings. -/
def halfWidth (v u : ℝ) : ℝ :=
  (1 - v) * (Real.cos (Real.pi * smoothTransition u) / 2) + v * (1 / 2 - diagStep u)

theorem abs_halfWidth_le {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    |halfWidth v u| ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := diagStep_mem u
  have c0 := Real.neg_one_le_cos (Real.pi * smoothTransition u)
  have c1 := Real.cos_le_one (Real.pi * smoothTransition u)
  obtain ⟨hv0, hv1⟩ := hv
  rw [abs_le, halfWidth]
  constructor <;> nlinarith

theorem diagStep_lt_half {u : ℝ} (hu : u < 1 / 2) : diagStep u < 1 / 2 := by
  have hS := Real.smoothTransition_lt_half hu
  have h0 : 0 ≤ stepWindow u := smoothTransition.nonneg _
  have h1 : stepWindow u ≤ 1 := smoothTransition.le_one _
  unfold diagStep
  rcases h0.eq_or_lt with h | h
  · simpa [← h] using hS
  · nlinarith [mul_pos h (sub_pos.2 hu), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hS).le]

theorem half_lt_diagStep {u : ℝ} (hu : 1 / 2 < u) : 1 / 2 < diagStep u := by
  have hS := Real.half_lt_smoothTransition hu
  have h0 : 0 ≤ stepWindow u := smoothTransition.nonneg _
  have h1 : stepWindow u ≤ 1 := smoothTransition.le_one _
  unfold diagStep
  rcases h0.eq_or_lt with h | h
  · simpa [← h] using hS
  · nlinarith [mul_pos h (sub_pos.2 hu), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hS).le]

theorem halfWidth_eq_zero {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) {u : ℝ} (h : halfWidth v u = 0) :
    u = 1 / 2 := by
  obtain ⟨hv0, hv1⟩ := hv
  have hpi := Real.pi_pos
  rw [halfWidth] at h
  rcases lt_trichotomy u (1 / 2) with hu | hu | hu
  · have hc : 0 < Real.cos (Real.pi * smoothTransition u) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [smoothTransition.nonneg u],
        by nlinarith [Real.smoothTransition_lt_half hu]⟩
    have hd := diagStep_lt_half hu
    rcases hv0.eq_or_lt with rfl | hv
    · linarith
    · nlinarith [mul_pos hv (sub_pos.2 hd), mul_nonneg (sub_nonneg.2 hv1) hc.le]
  · exact hu
  · have hc : Real.cos (Real.pi * smoothTransition u) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.half_lt_smoothTransition hu])
        (by nlinarith [smoothTransition.le_one u])
    have hd := half_lt_diagStep hu
    rcases hv0.eq_or_lt with rfl | hv
    · linarith
    · nlinarith [mul_pos hv (sub_pos.2 hd), mul_nonneg (sub_nonneg.2 hv1) (neg_pos.2 hc).le]

theorem re_exp_turnAngle (b : Bool) (u : ℝ) :
    (Complex.exp (Braid.turnAngle b u * Complex.I)).re =
      Real.cos (Real.pi * smoothTransition u) := by
  rw [Complex.exp_ofReal_mul_I_re, Braid.turnAngle]
  cases b
  · simp
  · simp [neg_mul]

theorem mix_left_re (hh : IsLift h) (a : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool))
    (v : ℝ) {k : Fin m} (hk : k.val = a.1.val) {u : ℝ} (hu : u ≤ 1) :
    (mix h (a :: w) v k u).re = a.1.val + 1 / 2 - halfWidth v u := by
  have hq : ((adjSwap m a.1 k : Fin m) : ℝ) = a.1.val + 1 := by
    exact_mod_cast Braid.adjSwap_val_left a.1 hk
  rw [mix, Braid.strand_cons_of_le a w k hu, drawnPoint_cons_of_le_one hh a w k hu,
    Braid.halfTurn_left a hk, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.sub_re, hq, hk, halfWidth]
  have := re_exp_turnAngle a.2 u
  simp [this]
  ring

theorem mix_right_re (hh : IsLift h) (a : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool))
    (v : ℝ) {k : Fin m} (hk : k.val = a.1.val + 1) {u : ℝ} (hu : u ≤ 1) :
    (mix h (a :: w) v k u).re = a.1.val + 1 / 2 + halfWidth v u := by
  have hq : ((adjSwap m a.1 k : Fin m) : ℝ) = a.1.val := by
    exact_mod_cast Braid.adjSwap_val_right a.1 hk
  rw [mix, Braid.strand_cons_of_le a w k hu, drawnPoint_cons_of_le_one hh a w k hu,
    Braid.halfTurn_right a hk, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.add_re, hq, hk, halfWidth]
  have := re_exp_turnAngle a.2 u
  simp [this]
  ring

theorem mix_other_re (hh : IsLift h) (a : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool))
    (v : ℝ) {k : Fin m} (hk : k.val ≠ a.1.val) (hk' : k.val ≠ a.1.val + 1) {u : ℝ} (hu : u ≤ 1) :
    (mix h (a :: w) v k u).re = k.val := by
  have hq : ((adjSwap m a.1 k : Fin m) : ℝ) = k.val := by
    exact_mod_cast Braid.adjSwap_val_other a.1 hk hk'
  rw [mix, Braid.strand_cons_of_le a w k hu, drawnPoint_cons_of_le_one hh a w k hu,
    Braid.halfTurn_other a hk hk', Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hq]
  simp
  ring

/-- In the middle of a crossing the two strands are on different sides. -/
theorem mix_half_im_ne (hh : IsLift h) (a : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool))
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) {k k' : Fin m} (hk : k.val = a.1.val)
    (hk' : k'.val = a.1.val + 1) :
    (mix h (a :: w) v k (1 / 2)).im ≠ (mix h (a :: w) v k' (1 / 2)).im := by
  obtain ⟨hv0, hv1⟩ := hv
  have hpos : 0 ≤ v * h (1 / 2) := mul_nonneg hv0 hh.pos_half.le
  have hsum : 1 - v + v * h (1 / 2) ≠ 0 := fun e => by
    obtain rfl : v = 1 := by linarith
    simpa using hh.pos_half.ne' (by linarith)
  obtain rfl : k = Canon.BraidGroup.left a.1 := Fin.ext hk
  obtain rfl : k' = Canon.BraidGroup.right a.1 := Fin.ext hk'
  have hne : Canon.BraidGroup.left a.1 ≠ Canon.BraidGroup.right a.1 := fun e => by
    simpa [hk, hk'] using congrArg Fin.val e
  have hu : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [mix, mix, Braid.strand_cons_of_le a w _ hu, Braid.strand_cons_of_le a w _ hu,
    drawnPoint_cons_of_le_one hh a w _ hu, drawnPoint_cons_of_le_one hh a w _ hu,
    Braid.halfTurn_left a hk, Braid.halfTurn_right a hk']
  obtain ⟨i, b⟩ := a
  have him := Complex.exp_ofReal_mul_I_im (Braid.turnAngle b (1 / 2))
  generalize Complex.exp (Braid.turnAngle b (1 / 2) * Complex.I) = z at him ⊢
  intro e
  refine hsum ?_
  cases b
  · rw [Braid.turnAngle_false_half, Real.sin_pi_div_two] at him
    simp [frontPos, hne.symm, him] at e
    linarith
  · rw [Braid.turnAngle_true_half, Real.sin_neg, Real.sin_pi_div_two] at him
    simp [frontPos, hne, him] at e
    linarith

/-- The places of a letter are next to each other. -/
theorem place_ne {i k : ℕ} (hk : k ≠ i) (hk' : k ≠ i + 1) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (k : ℝ) ≠ i + 1 / 2 + x := fun e => by
  obtain ⟨h0, h1⟩ := abs_le.1 hx
  have h2 : i ≤ k := by exact_mod_cast (by linarith : (i : ℝ) ≤ k)
  have h3 : k ≤ i + 1 := by exact_mod_cast (by linarith : (k : ℝ) ≤ i + 1)
  omega

/-- On the straight way from the geometric braid of a word to the drawn one the strands stay
apart. -/
theorem mix_injective (hh : IsLift h) (w : List (Fin (m - 1) × Bool)) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) : Function.Injective fun k => mix h w v k u := by
  induction w generalizing u with
  | nil =>
    intro k k' e
    have : (k.val : ℝ) = k'.val := by
      simpa [mix, drawnPoint, drawnX, ← add_mul] using congrArg Complex.re e
    exact Fin.ext (by exact_mod_cast this)
  | cons a w ih =>
    rcases le_total 1 u with hu | hu
    · intro k k' e
      simp only [mix_cons_of_one_le hh a w v _ hu] at e
      exact (adjSwap m a.1).injective (ih _ e)
    have hb := abs_halfWidth_le hv u
    have hlr : ∀ {k k' : Fin m}, k.val = a.1.val → k'.val = a.1.val + 1 →
        mix h (a :: w) v k u ≠ mix h (a :: w) v k' u := fun {k k'} hk hk' e => by
      have hre := congrArg Complex.re e
      rw [mix_left_re hh a w v hk hu, mix_right_re hh a w v hk' hu] at hre
      obtain rfl := halfWidth_eq_zero hv (u := u) (by linarith)
      exact mix_half_im_ne hh a w hv hk hk' (congrArg Complex.im e)
    have ho : ∀ {k k' : Fin m}, k.val = a.1.val ∨ k.val = a.1.val + 1 → k'.val ≠ a.1.val →
        k'.val ≠ a.1.val + 1 → mix h (a :: w) v k u ≠ mix h (a :: w) v k' u :=
      fun {k k'} hk h1 h2 e => by
        have hre := congrArg Complex.re e
        rw [mix_other_re hh a w v h1 h2 hu] at hre
        rcases hk with hk | hk
        · rw [mix_left_re hh a w v hk hu, sub_eq_add_neg] at hre
          exact place_ne h1 h2 (by rwa [abs_neg]) hre.symm
        · rw [mix_right_re hh a w v hk hu] at hre
          exact place_ne h1 h2 hb hre.symm
    intro k k' e
    simp only at e
    by_cases hk : k.val = a.1.val <;> by_cases hk' : k'.val = a.1.val
    · exact Fin.ext (hk.trans hk'.symm)
    · by_cases hr : k'.val = a.1.val + 1
      · exact absurd e (hlr hk hr)
      · exact absurd e (ho (.inl hk) hk' hr)
    · by_cases hr : k.val = a.1.val + 1
      · exact absurd e.symm (hlr hk' hr)
      · exact absurd e.symm (ho (.inl hk') hk hr)
    · by_cases hr : k.val = a.1.val + 1 <;> by_cases hr' : k'.val = a.1.val + 1
      · exact Fin.ext (hr.trans hr'.symm)
      · exact absurd e (ho (.inr hr) hk' hr')
      · exact absurd e.symm (ho (.inr hr') hk hr)
      · have hre := congrArg Complex.re e
        rw [mix_other_re hh a w v hk hr hu, mix_other_re hh a w v hk' hr' hu] at hre
        exact Fin.ext (by exact_mod_cast hre)

/-- The drawn strands stay between the first and the last place, and only one of them is lifted at
a time. -/
theorem drawnPoint_mem (hh : IsLift h) (h1 : ∀ u, h u < 1) (w : List (Fin (m - 1) × Bool))
    (k : Fin m) (u : ℝ) : 0 ≤ (drawnPoint h w k u).re ∧ (drawnPoint h w k u).re ≤ m - 1 ∧
      |(drawnPoint h w k u).im| < 1 := by
  have hm : ∀ j : Fin m, (0 : ℝ) ≤ j ∧ (j : ℝ) ≤ m - 1 := fun j =>
    ⟨Nat.cast_nonneg _, by linarith [(by exact_mod_cast j.2 : (j : ℝ) + 1 ≤ m)]⟩
  induction w generalizing k u with
  | nil => simpa [drawnPoint, drawnX, drawnZ] using hm k
  | cons a w ih =>
    rcases le_total 1 u with hu | hu
    · rw [drawnPoint_cons_of_one_le hh a w k hu]
      exact ih _ _
    obtain ⟨hd0, hd1⟩ := diagStep_mem u
    obtain ⟨hk0, hk1⟩ := hm k
    obtain ⟨hq0, hq1⟩ := hm (adjSwap m a.1 k)
    rw [drawnPoint_cons_of_le_one hh a w k hu]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [abs_neg]
    split_ifs
    · rw [abs_of_nonneg (hh.nonneg u)]
      exact h1 u
    · simp

theorem contDiff_mix (hh : IsLift h) (w : List (Fin (m - 1) × Bool)) (k : Fin m) (c : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => mix h w p.1 k (c * p.2) := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => c * p.2 := contDiff_const.mul contDiff_snd
  have hd : ContDiff ℝ ∞ (drawnPoint h w k) := by
    have : drawnPoint h w k = fun u => ((drawnX w k u - 1 : ℝ) : ℂ) +
        ((-drawnZ h w k u : ℝ) : ℂ) * Complex.I := funext fun u => by
      rw [← Complex.mk_eq_add_mul_I]; rfl
    rw [this]
    exact (Complex.ofRealCLM.contDiff.comp ((contDiff_drawnX w k).sub contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_drawnZ hh w k).neg).mul contDiff_const)
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
    ((Braid.contDiff_strand w k).comp hu)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hd.comp hu))

theorem drawnPoint_of_nonpos (hh : IsLift h) (w : List (Fin (m - 1) × Bool)) (k : Fin m) {u : ℝ}
    (hu : u ≤ 0) : drawnPoint h w k u = k.val := by
  apply Complex.ext <;> simp [drawnPoint, drawnX_above w k hu, drawnZ_above hh w k hu]

theorem drawnPoint_length (hh : IsLift h) (w : List (Fin (m - 1) × Bool)) (k : Fin m) :
    drawnPoint h w k w.length = Braid.strand w k w.length := by
  induction w generalizing k with
  | nil => simpa using drawnPoint_of_nonpos hh [] k le_rfl
  | cons a w ih =>
    have h1 : (1 : ℝ) ≤ (a :: w).length := by simp
    rw [drawnPoint_cons_of_one_le hh a w k h1, Braid.strand_cons_of_one_le a w k h1]
    simpa using ih (adjSwap m a.1 k)

theorem isLift_mul (hh : IsLift h) {c : ℝ} (hc : 0 < c) : IsLift fun u => c * h u where
  contDiff := contDiff_const.mul hh.contDiff
  nonneg u := mul_nonneg hc.le (hh.nonneg u)
  pos_half := mul_pos hc hh.pos_half
  eq_zero u hu := by simp [hh.eq_zero u hu]

theorem drawnZ_mul (c : ℝ) (w : List (Fin (m - 1) × Bool)) (k : Fin m) (u : ℝ) :
    drawnZ (fun u => c * h u) w k u = c * drawnZ h w k u := by
  induction w generalizing k u with
  | nil => simp [drawnZ]
  | cons a w ih => simp [drawnZ, ih, mul_add]

/-- The drawn strands of a word form a braid in the class of the word: moved into the box of the
geometric braids, with heights made small enough by a factor `c`, they are isotopic through braids
to the geometric braid of the word. -/
theorem isGeometricBraidOf (hh : IsLift h) {c : ℝ} (hc : 0 < c) (h1 : ∀ u, c * h u < 1)
    (w : List (Fin (m - 1) × Bool)) :
    Braid.IsGeometricBraidOf (mk m (FreeGroup.mk w))
      {p | ∃ (k : Fin m) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[((drawnTrack hh w).point k (w.length * s)).1 - 1,
          -(c * ((drawnTrack hh w).point k (w.length * s)).2), 1 - s]} := by
  have hh' := isLift_mul hh hc
  refine ⟨w, fun v k s => mix (fun u => c * h u) w v k (w.length * s), rfl,
    fun k => contDiff_mix hh' w k _, fun v _ k => ⟨?_, ?_⟩,
    fun v hv s _ => mix_injective hh' w hv _, fun v hv s _ k => ?_, ?_, ?_⟩
  · simp [mix, drawnPoint_of_nonpos hh', ← add_mul]
  · simp [mix, drawnPoint_length hh', ← add_mul]
  · obtain ⟨a0, a1⟩ := Braid.strand_re_mem w k (w.length * s)
    have a2 := abs_le.1 (Braid.strand_abs_im_le w k (w.length * s))
    obtain ⟨b0, b1, b2⟩ := drawnPoint_mem hh' h1 w k (w.length * s)
    have b3 := abs_lt.1 b2
    obtain ⟨hv0, hv1⟩ := hv
    simp only [mix, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    refine ⟨by nlinarith, by nlinarith, abs_lt.2 ⟨?_, ?_⟩⟩
    · rcases hv0.eq_or_lt with rfl | hv
      · linarith
      · nlinarith
    · rcases hv0.eq_or_lt with rfl | hv
      · linarith
      · nlinarith
  · simp [mix, Braid.geometricBraid]
  · simp [mix, drawnTrack, drawnPoint, drawnZ_mul]

end Published2.Links.DrawnTrack
