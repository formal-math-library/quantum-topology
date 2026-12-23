/-
The smooth handlebody as the product of a disc with holes and an interval.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.ChordDoubles
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Surface.StandardModel

/-!
# Unfolding the smooth handlebody to a product

The smooth handlebody is carried onto the product of the disc with holes and `[-1, 1]`, the
rim going to the middle of the walls.  The map moves points only in narrow radial collars of the
boundary circles, so a point over a place away from a hole stays away from the wall of that hole.

## Main results

* `HandleCalculus.DiagramModels.exists_lensBox`: the map.
-/

open Set Filter Topology Surface.StandardModel Manifold3
open Surface (holeCentre holeRadius holeRadius_pos)

noncomputable section

namespace HandleCalculus.DiagramModels

variable {g : ℕ}

/-- The distance into the disc with holes from the rim, or from the boundary of a hole. -/
def boundaryGap (g : ℕ) : Option (Fin g) → ℂ → ℝ
  | none, z => 1 - ‖z‖
  | some k, z => ‖z - holeCentre g k‖ - holeRadius g

/-- The level in the collar of one boundary circle: one on it, zero from half a radius on. -/
def collarLevel (g : ℕ) (o : Option (Fin g)) (z : ℂ) : ℝ :=
  max 0 (1 - boundaryGap g o z / (holeRadius g / 2))

/-- The direction in which the distance from one boundary circle grows. -/
def boundaryDir (g : ℕ) : Option (Fin g) → ℂ → ℂ
  | none, z => -((max ‖z‖ (1 / 2))⁻¹ • z)
  | some k, z => (max ‖z - holeCentre g k‖ (holeRadius g))⁻¹ • (z - holeCentre g k)

/-- The level in all collars. -/
def levelSum (g : ℕ) (z : ℂ) : ℝ :=
  ∑ o, collarLevel g o z

/-- The move along the collars which multiplies the levels by `1 - a`. -/
def collarMove (g : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  z + (holeRadius g / 2 * a) • ∑ o, collarLevel g o z • boundaryDir g o z

/-- A place is in the disc with holes exactly when its distances into it are nonnegative. -/
theorem boundaryGap_nonneg_iff {z : ℂ} :
    0 ≤ profile g z.re z.im ↔ ∀ o, 0 ≤ boundaryGap g o z := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hk : ∀ k : Fin g, hole g k z.re z.im = ‖z - holeCentre g k‖ ^ 2 - holeRadius g ^ 2 :=
    fun k => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [hole, holeCentre, holeRadius]
      ring
  rw [profile_nonneg_iff, Option.forall]
  refine and_congr ?_ (forall_congr' fun k => ?_)
  · rw [show 1 - z.re ^ 2 - z.im ^ 2 = 1 - ‖z‖ ^ 2 by rw [hn]; ring, boundaryGap, sub_nonneg,
      sub_nonneg, sq_le_one_iff₀ (norm_nonneg z)]
  · rw [hk, boundaryGap, sub_nonneg, sub_nonneg,
      sq_le_sq₀ (holeRadius_pos k).le (norm_nonneg _)]

/-- The profile vanishes exactly where some distance vanishes. -/
theorem profile_eq_zero_iff_gap {z : ℂ} :
    profile g z.re z.im = 0 ↔ ∃ o, boundaryGap g o z = 0 := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hk : ∀ k : Fin g, hole g k z.re z.im = ‖z - holeCentre g k‖ ^ 2 - holeRadius g ^ 2 :=
    fun k => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [hole, holeCentre, holeRadius]
      ring
  rw [profile_eq_zero_iff, Option.exists]
  refine or_congr ?_ (exists_congr fun k => ?_)
  · rw [show 1 - z.re ^ 2 - z.im ^ 2 = 1 - ‖z‖ ^ 2 by rw [hn]; ring, boundaryGap, sub_eq_zero,
      sub_eq_zero, eq_comm, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, eq_comm]
  · rw [hk, boundaryGap, sub_eq_zero, sub_eq_zero,
      sq_eq_sq₀ (norm_nonneg _) (holeRadius_pos k).le]

/-- The collars are apart. -/
theorem le_boundaryGap_add {o o' : Option (Fin g)} (h : o ≠ o') (z : ℂ) :
    holeRadius g ≤ boundaryGap g o z + boundaryGap g o' z := by
  have hrim : ∀ k, holeRadius g ≤ boundaryGap g (some k) z + boundaryGap g none z := fun k => by
    have h1 := norm_sub_norm_le z (z - holeCentre g k)
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs] at h1
    have := abs_centre_le k
    simp only [boundaryGap]
    linarith [holeRadius_pos k]
  match o, o', h with
  | none, none, h => exact absurd rfl h
  | none, some k, _ => linarith [hrim k]
  | some k, none, _ => exact hrim k
  | some k, some l, h =>
    have hs : 3 * holeRadius g < |holeCentre g k - holeCentre g l| :=
      three_radius_lt_abs_centre_sub fun e => h (congrArg some e)
    have h1 := norm_sub_le (z - (holeCentre g l : ℂ)) (z - holeCentre g k)
    rw [sub_sub_sub_cancel_left, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    simp only [boundaryGap]
    linarith [holeRadius_pos k]

/-- The common radius of a positive number of holes is positive and at most a third. -/
theorem holeRadius_bounds (hg : 0 < g) : 0 < holeRadius g ∧ holeRadius g ≤ 1 / 3 := by
  refine ⟨holeRadius_pos ⟨0, hg⟩, ?_⟩
  have := abs_centre_le (⟨0, hg⟩ : Fin g)
  linarith [abs_nonneg (holeCentre g ⟨0, hg⟩)]

theorem collarLevel_nonneg (o : Option (Fin g)) (z : ℂ) : 0 ≤ collarLevel g o z :=
  le_max_left _ _

/-- A positive level is affine in the distance. -/
theorem collarLevel_of_pos {o : Option (Fin g)} {z : ℂ} (h : 0 < collarLevel g o z) :
    collarLevel g o z = 1 - boundaryGap g o z / (holeRadius g / 2) :=
  (max_choice _ _).resolve_left h.ne'

/-- Only one level is positive. -/
theorem collarLevel_eq_zero (hg : 0 < g) {o o' : Option (Fin g)} {z : ℂ}
    (h : 0 < collarLevel g o z) (hne : o' ≠ o) : collarLevel g o' z = 0 := by
  obtain ⟨hr, -⟩ := holeRadius_bounds hg
  refine max_eq_left (sub_nonpos.2 ((one_le_div (by linarith)).2 ?_))
  have h1 := collarLevel_of_pos h
  have h2 : boundaryGap g o z < holeRadius g / 2 := by
    by_contra! hle
    have := (one_le_div (show 0 < holeRadius g / 2 by linarith)).2 hle
    linarith
  linarith [le_boundaryGap_add hne z]

/-- With a positive level the total is that level and the move is radial in that collar. -/
theorem levelSum_of_pos (hg : 0 < g) {o : Option (Fin g)} {z : ℂ} (h : 0 < collarLevel g o z) :
    levelSum g z = collarLevel g o z ∧ ∀ a, collarMove g a z =
      z + (holeRadius g / 2 * a * collarLevel g o z) • boundaryDir g o z := by
  constructor
  · exact Finset.sum_eq_single o (fun o' _ hne => collarLevel_eq_zero hg h hne)
      (fun hn => absurd (Finset.mem_univ o) hn)
  · intro a
    rw [collarMove, Finset.sum_eq_single o
      (fun o' _ hne => by rw [collarLevel_eq_zero hg h hne, zero_smul])
      (fun hn => absurd (Finset.mem_univ o) hn), smul_smul]

/-- Without a positive level nothing moves. -/
theorem collarMove_of_zero {z : ℂ} (h : ∀ o, collarLevel g o z = 0) (a : ℝ) :
    collarMove g a z = z := by
  simp [collarMove, h]

/-- The levels over the disc with holes. -/
theorem levelSum_spec (hg : 0 < g) {z : ℂ} (hz : 0 ≤ profile g z.re z.im) :
    0 ≤ levelSum g z ∧ levelSum g z ≤ 1 ∧ (levelSum g z = 1 ↔ profile g z.re z.im = 0) := by
  obtain ⟨hr, -⟩ := holeRadius_bounds hg
  have hgap := boundaryGap_nonneg_iff.1 hz
  refine ⟨Finset.sum_nonneg fun o _ => collarLevel_nonneg o z, ?_, ?_⟩
  · by_cases h : ∀ o, collarLevel g o z = 0
    · simp [levelSum, h]
    · obtain ⟨o, ho⟩ := not_forall.1 h
      have hpos := (collarLevel_nonneg o z).lt_of_ne' ho
      rw [(levelSum_of_pos hg hpos).1, collarLevel_of_pos hpos]
      have : 0 ≤ boundaryGap g o z / (holeRadius g / 2) := div_nonneg (hgap o) (by linarith)
      linarith
  · rw [profile_eq_zero_iff_gap]
    constructor
    · intro h1
      obtain ⟨o, ho⟩ : ∃ o, collarLevel g o z ≠ 0 := by
        by_contra! h
        simp [levelSum, h] at h1
      have hpos := (collarLevel_nonneg o z).lt_of_ne' ho
      rw [(levelSum_of_pos hg hpos).1, collarLevel_of_pos hpos, sub_eq_self, div_eq_zero_iff] at h1
      exact ⟨o, h1.resolve_right (by linarith)⟩
    · rintro ⟨o, ho⟩
      have h1 : collarLevel g o z = 1 := by simp [collarLevel, ho]
      rw [(levelSum_of_pos hg (h1.ge.trans_lt' one_pos)).1, h1]

/-- A radial step in a collar: the distance grows by the step and the direction stays. -/
theorem boundaryGap_step (hg : 0 < g) {o : Option (Fin g)} {z : ℂ}
    (hz : 0 ≤ boundaryGap g o z) (hz' : boundaryGap g o z ≤ holeRadius g / 2) {s : ℝ}
    (hs : 0 ≤ boundaryGap g o z + s) (hs' : boundaryGap g o z + s ≤ holeRadius g / 2) :
    boundaryGap g o (z + s • boundaryDir g o z) = boundaryGap g o z + s ∧
      boundaryDir g o (z + s • boundaryDir g o z) = boundaryDir g o z := by
  obtain ⟨hr, hr3⟩ := holeRadius_bounds hg
  cases o with
  | none =>
    simp only [boundaryGap] at hz hz' hs hs'
    have hn : 1 / 2 ≤ ‖z‖ := by linarith
    have hn0 : 0 < ‖z‖ := by linarith
    have hn' : 1 / 2 ≤ ‖z‖ - s := by linarith
    have e : z + s • boundaryDir g none z = ((‖z‖ - s) * ‖z‖⁻¹) • z := by
      simp only [boundaryDir, max_eq_left hn]
      rw [smul_neg, smul_smul, sub_mul, mul_inv_cancel₀ hn0.ne', sub_smul, one_smul, sub_eq_add_neg]
    have hnorm : ‖z + s • boundaryDir g none z‖ = ‖z‖ - s := by
      rw [e, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.2 hn0.le)),
        mul_assoc, inv_mul_cancel₀ hn0.ne', mul_one]
    refine ⟨by simp only [boundaryGap, hnorm]; ring, ?_⟩
    simp only [boundaryDir] at hnorm e ⊢
    rw [hnorm, e, max_eq_left hn, max_eq_left hn', smul_smul, ← mul_assoc,
      inv_mul_cancel₀ (by linarith : ‖z‖ - s ≠ 0), one_mul]
  | some k =>
    simp only [boundaryGap] at hz hz' hs hs'
    have hn : holeRadius g ≤ ‖z - holeCentre g k‖ := by linarith
    have hn0 : 0 < ‖z - (holeCentre g k : ℂ)‖ := by linarith
    have hn' : holeRadius g ≤ ‖z - holeCentre g k‖ + s := by linarith
    have e : z + s • boundaryDir g (some k) z - holeCentre g k =
        ((‖z - holeCentre g k‖ + s) * ‖z - holeCentre g k‖⁻¹) • (z - holeCentre g k) := by
      simp only [boundaryDir, max_eq_left hn]
      rw [smul_smul, add_mul, mul_inv_cancel₀ hn0.ne', add_smul, one_smul]
      ring
    have hnorm : ‖z + s • boundaryDir g (some k) z - holeCentre g k‖ =
        ‖z - holeCentre g k‖ + s := by
      rw [e, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.2 hn0.le)),
        mul_assoc, inv_mul_cancel₀ hn0.ne', mul_one]
    refine ⟨by simp only [boundaryGap, hnorm]; ring, ?_⟩
    simp only [boundaryDir] at hnorm e ⊢
    rw [hnorm, e, max_eq_left hn, max_eq_left hn', smul_smul, ← mul_assoc,
      inv_mul_cancel₀ (by linarith : ‖z - (holeCentre g k : ℂ)‖ + s ≠ 0), one_mul]

/-- A move multiplies the levels by `1 - a`; two moves compose. -/
theorem collarMove_spec (hg : 0 < g) {z : ℂ} (hz : 0 ≤ profile g z.re z.im) {a : ℝ}
    (ha : a ≤ 1) (hla : levelSum g z * (1 - a) ≤ 1) :
    0 ≤ profile g (collarMove g a z).re (collarMove g a z).im ∧
      (∀ o, collarLevel g o (collarMove g a z) = (1 - a) * collarLevel g o z) ∧
      levelSum g (collarMove g a z) = (1 - a) * levelSum g z ∧
      ∀ b, collarMove g b (collarMove g a z) = collarMove g (a + b * (1 - a)) z := by
  obtain ⟨hr, -⟩ := holeRadius_bounds hg
  have hgap := boundaryGap_nonneg_iff.1 hz
  by_cases h : ∀ o, collarLevel g o z = 0
  · simp only [collarMove_of_zero h, h, hz, levelSum, mul_zero, Finset.sum_const_zero,
      implies_true, and_self]
  obtain ⟨o, ho⟩ := not_forall.1 h
  have hpos := (collarLevel_nonneg o z).lt_of_ne' ho
  obtain ⟨hsum, hmove⟩ := levelSum_of_pos hg hpos
  set L := collarLevel g o z
  have hgapo : boundaryGap g o z = holeRadius g / 2 * (1 - L) := by
    have hL : L = 1 - boundaryGap g o z / (holeRadius g / 2) := collarLevel_of_pos hpos
    rw [hL]
    field_simp
    ring
  rw [hsum] at hla
  have hl0 : 0 ≤ L * (1 - a) := mul_nonneg hpos.le (sub_nonneg.2 ha)
  obtain ⟨hg1, hd1⟩ := boundaryGap_step hg (hgap o) (by nlinarith)
    (s := holeRadius g / 2 * a * L) (by nlinarith) (by nlinarith)
  set z' := collarMove g a z with hz'def
  rw [← hmove a, ← hz'def] at hg1 hd1
  have hLz' : collarLevel g o z' = (1 - a) * L := by
    rw [collarLevel, hg1, hgapo, max_eq_right] <;>
      rw [show (holeRadius g / 2 * (1 - L) + holeRadius g / 2 * a * L) / (holeRadius g / 2) =
        1 - L * (1 - a) by field_simp; ring] <;> nlinarith
  have hothers : ∀ o', o' ≠ o → holeRadius g / 2 ≤ boundaryGap g o' z' := fun o' hne => by
    have := le_boundaryGap_add hne z'
    rw [hg1, hgapo] at this
    nlinarith
  have hzero : ∀ o', o' ≠ o → collarLevel g o' z' = 0 := fun o' hne =>
    max_eq_left (sub_nonpos.2 ((one_le_div (by linarith)).2 (hothers o' hne)))
  have hlev : ∀ o', collarLevel g o' z' = (1 - a) * collarLevel g o' z := fun o' => by
    by_cases hne : o' = o
    · rw [hne]
      exact hLz'
    · rw [hzero o' hne, collarLevel_eq_zero hg hpos hne, mul_zero]
  refine ⟨boundaryGap_nonneg_iff.2 fun o' => ?_, hlev, ?_, fun b => ?_⟩
  · by_cases hne : o' = o
    · rw [hne, hg1, hgapo]
      nlinarith
    · linarith [hothers o' hne]
  · simp only [levelSum, hlev, ← Finset.mul_sum]
  · rw [collarMove, Finset.sum_eq_single o (fun o' _ hne => by rw [hzero o' hne, zero_smul])
      (fun hn => absurd (Finset.mem_univ o) hn), hLz', hd1, hmove (a + b * (1 - a)), hz'def,
      hmove a, add_assoc, smul_smul, ← add_smul]
    ring_nf

theorem continuous_collarMove (hg : 0 < g) : Continuous fun p : ℝ × ℂ => collarMove g p.1 p.2 := by
  obtain ⟨hr, -⟩ := holeRadius_bounds hg
  have hgap : ∀ o, Continuous (boundaryGap g o) := fun o => by
    cases o <;> unfold boundaryGap <;> fun_prop
  have hlev : ∀ o, Continuous (collarLevel g o) := fun o =>
    continuous_const.max (continuous_const.sub ((hgap o).div_const _))
  have hdir : ∀ o, Continuous (boundaryDir g o) := fun o => by
    cases o with
    | none =>
      exact (((continuous_norm.max continuous_const).inv₀ fun z =>
        (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne').smul continuous_id).neg
    | some k =>
      exact (((continuous_id.sub continuous_const).norm.max continuous_const).inv₀ fun z =>
        (lt_max_of_lt_right hr).ne').smul (continuous_id.sub continuous_const)
  exact continuous_snd.add ((continuous_const.mul continuous_fst).smul
    (continuous_finsetSum _ fun o _ =>
      ((hlev o).comp continuous_snd).smul ((hdir o).comp continuous_snd)))

theorem continuous_levelSum : Continuous (levelSum g) := by
  refine continuous_finsetSum _ fun o _ => ?_
  cases o <;> unfold collarLevel boundaryGap <;> fun_prop

/-- The place of a point of space in the plane. -/
def place (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨q 0, q 1⟩

theorem continuous_place : Continuous place :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0).prodMk (by fun_prop))

/-- The height in the product of a point of the smooth handlebody. -/
def boxHeight (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  q 2 / √(profile g (q 0) (q 1)) * min 1 (2 * (1 - levelSum g (place q)))

/-- The point of the product of a point of the smooth handlebody. -/
def boxMap (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (collarMove g (-(|boxHeight g q| / (2 - |boxHeight g q|))) (place q), boxHeight g q)

/-- The bounds of the height. -/
theorem boxHeight_spec (hg : 0 < g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ smoothHandlebody g) :
    |boxHeight g q| ≤ 1 ∧ |boxHeight g q| ≤ 2 * (1 - levelSum g (place q)) := by
  have hq' : q 2 ^ 2 ≤ profile g (q 0) (q 1) := hq
  obtain ⟨-, h1, -⟩ := levelSum_spec hg (z := place q) ((sq_nonneg (q 2)).trans hq')
  have hs : |q 2 / √(profile g (q 0) (q 1))| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (Real.abs_le_sqrt hq') (Real.sqrt_nonneg _)
  have hm : 0 ≤ min 1 (2 * (1 - levelSum g (place q))) := le_min zero_le_one (by linarith)
  have h : |boxHeight g q| ≤ min 1 (2 * (1 - levelSum g (place q))) := by
    rw [boxHeight, abs_mul, abs_of_nonneg hm]
    exact mul_le_of_le_one_left hm hs
  exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩

/-- **The smooth handlebody is the product of the disc with holes and an interval.**  The rim goes
to the middle of the walls, and a point at a place half a radius from a hole stays off it. -/
theorem exists_lensBox (hg : 0 < g) :
    ∃ h : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ, ContinuousOn h (smoothHandlebody g) ∧
      BijOn h (smoothHandlebody g) ({z : ℂ | 0 ≤ profile g z.re z.im} ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ q ∈ smoothHandlebody g,
        q ∈ carrier g ↔ profile g (h q).1.re (h q).1.im = 0 ∨ |(h q).2| = 1) ∧
      (∀ q ∈ smoothHandlebody g, q 2 = 0 → profile g (q 0) (q 1) = 0 → h q = (⟨q 0, q 1⟩, 0)) ∧
      ∀ q ∈ smoothHandlebody g, ∀ k : Fin g,
        (3 / 2 * holeRadius g) ^ 2 ≤ (q 0 - holeCentre g k) ^ 2 + q 1 ^ 2 →
          holeRadius g < ‖(h q).1 - holeCentre g k‖ := by
  obtain ⟨hr, -⟩ := holeRadius_bounds hg
  have hP : ∀ q ∈ smoothHandlebody g, 0 ≤ profile g (place q).re (place q).im :=
    fun q hq => (sq_nonneg (q 2)).trans hq
  -- the forward move
  have hfac : ∀ t : ℝ, |t| ≤ 1 →
      -(|t| / (2 - |t|)) ≤ 1 ∧ 1 - -(|t| / (2 - |t|)) = 2 / (2 - |t|) := fun t ht => by
    have h2 : (2 : ℝ) - |t| ≠ 0 := by linarith
    refine ⟨?_, by field_simp; ring⟩
    have : 0 ≤ |t| / (2 - |t|) := div_nonneg (abs_nonneg t) (by linarith)
    linarith
  have hfwd : ∀ q ∈ smoothHandlebody g,
      levelSum g (place q) * (1 - -(|boxHeight g q| / (2 - |boxHeight g q|))) ≤ 1 := fun q hq => by
    obtain ⟨h1, h2⟩ := boxHeight_spec hg hq
    rw [(hfac _ h1).2, ← mul_div_assoc, div_le_one (by linarith)]
    linarith
  have hmove : ∀ q ∈ smoothHandlebody g,
      collarMove g (|boxHeight g q| / 2) (boxMap g q).1 = place q := fun q hq => by
    obtain ⟨h1, -⟩ := boxHeight_spec hg hq
    obtain ⟨-, -, -, h4⟩ := collarMove_spec hg (hP q hq) (hfac _ h1).1 (hfwd q hq)
    rw [boxMap, h4, (hfac _ h1).2]
    have h2 : (2 : ℝ) - |boxHeight g q| ≠ 0 := by linarith
    rw [show -(|boxHeight g q| / (2 - |boxHeight g q|)) +
        |boxHeight g q| / 2 * (2 / (2 - |boxHeight g q|)) = 0 by field_simp; ring]
    simp [collarMove]
  refine ⟨boxMap g, ?_, ⟨fun q hq => ?_, fun q hq q' hq' he => ?_, fun p hp => ?_⟩,
    fun q hq => ?_, fun q hq h2 h0 => ?_, fun q hq k hk => ?_⟩
  · -- continuity
    have hcP : Continuous fun q : EuclideanSpace ℝ (Fin 3) => profile g (q 0) (q 1) := by
      unfold profile
      fun_prop
    have hcm : Continuous fun q => min 1 (2 * (1 - levelSum g (place q))) :=
      continuous_const.min (continuous_const.mul
        (continuous_const.sub (continuous_levelSum.comp continuous_place)))
    have hct : ContinuousOn (boxHeight g) (smoothHandlebody g) := by
      intro q hq
      by_cases hp : profile g (q 0) (q 1) = 0
      · have hl : levelSum g (place q) = 1 := (levelSum_spec hg (hP q hq)).2.2.2 hp
        have ht : boxHeight g q = 0 := by simp [boxHeight, hp]
        show Tendsto (boxHeight g) (𝓝[smoothHandlebody g] q) (𝓝 (boxHeight g q))
        rw [ht]
        refine squeeze_zero_norm' (a := fun y => 2 * (1 - levelSum g (place y)))
          (eventually_nhdsWithin_of_forall fun y hy => (boxHeight_spec hg hy).2) ?_
        have hc : Continuous fun y => 2 * (1 - levelSum g (place y)) :=
          continuous_const.mul (continuous_const.sub (continuous_levelSum.comp continuous_place))
        simpa [hl] using (hc.tendsto q).mono_left nhdsWithin_le_nhds
      · have hne : √(profile g (q 0) (q 1)) ≠ 0 :=
          (Real.sqrt_pos.2 ((hP q hq).lt_of_ne' hp)).ne'
        exact ((((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 2).continuousAt.div
          (Real.continuous_sqrt.comp hcP).continuousAt hne).mul
            hcm.continuousAt)).continuousWithinAt
    refine ((continuous_collarMove hg).comp_continuousOn
      (ContinuousOn.prodMk ((hct.abs.div (continuousOn_const.sub hct.abs) fun q hq =>
        (show (0 : ℝ) < 2 - |boxHeight g q| by linarith [(boxHeight_spec hg hq).1]).ne').neg)
        continuous_place.continuousOn)).prodMk hct
  · obtain ⟨h1, -⟩ := boxHeight_spec hg hq
    exact ⟨(collarMove_spec hg (hP q hq) (hfac _ h1).1 (hfwd q hq)).1, abs_le.1 h1⟩
  · have ht : boxHeight g q = boxHeight g q' := congrArg Prod.snd he
    have hw : place q = place q' := by
      rw [← hmove q hq, ← hmove q' hq', congrArg Prod.fst he, ht]
    have e0 : q 0 = q' 0 := congrArg Complex.re hw
    have e1 : q 1 = q' 1 := congrArg Complex.im hw
    have e2 : q 2 = q' 2 := by
      by_cases hp : profile g (q 0) (q 1) = 0
      · have a1 : q 2 ^ 2 ≤ profile g (q 0) (q 1) := hq
        have a2 : q' 2 ^ 2 ≤ profile g (q' 0) (q' 1) := hq'
        rw [← e0, ← e1, hp] at a2
        rw [hp] at a1
        rw [(sq_nonpos_iff _).1 a1, (sq_nonpos_iff _).1 a2]
      · have hne : √(profile g (q 0) (q 1)) ≠ 0 :=
          (Real.sqrt_pos.2 ((hP q hq).lt_of_ne' hp)).ne'
        have hl : levelSum g (place q) < 1 := by
          obtain ⟨-, h1, h3⟩ := levelSum_spec hg (hP q hq)
          exact h1.lt_of_ne fun e => hp (h3.1 e)
        have hm : min 1 (2 * (1 - levelSum g (place q))) ≠ 0 :=
          (lt_min one_pos (by linarith)).ne'
        simp only [boxHeight, ← hw, ← e0, ← e1] at ht
        exact (div_left_inj' hne).1 (mul_right_cancel₀ hm ht)
    ext i
    fin_cases i
    exacts [e0, e1, e2]
  · -- the preimage
    obtain ⟨z, t⟩ := p
    obtain ⟨hz, ht0⟩ := hp
    have ht : |t| ≤ 1 := abs_le.2 ht0
    change 0 ≤ profile g z.re z.im at hz
    obtain ⟨hl0, hl1, -⟩ := levelSum_spec hg hz
    obtain ⟨hw0, -, hwl, hcomp⟩ := collarMove_spec hg hz (a := |t| / 2) (by linarith)
      (by nlinarith [abs_nonneg t])
    set w := collarMove g (|t| / 2) z
    set m := min 1 (2 * (1 - levelSum g w)) with hmdef
    have htm : |t| ≤ m := le_min ht (by rw [hwl]; nlinarith [abs_nonneg t])
    have hm0 : 0 ≤ m := (abs_nonneg t).trans htm
    have hq : (!₂[w.re, w.im, t / m * √(profile g w.re w.im)] : EuclideanSpace ℝ (Fin 3)) ∈
        smoothHandlebody g := by
      show (t / m * √(profile g w.re w.im)) ^ 2 ≤ profile g w.re w.im
      rw [mul_pow, Real.sq_sqrt hw0]
      refine mul_le_of_le_one_left hw0 ((sq_le_one_iff_abs_le_one _).2 ?_)
      rw [abs_div, abs_of_nonneg hm0]
      exact div_le_one_of_le₀ htm hm0
    refine ⟨_, hq, ?_⟩
    have hplace : place !₂[w.re, w.im, t / m * √(profile g w.re w.im)] = w :=
      Complex.ext (by simp [place]) (by simp [place])
    have hbh : boxHeight g !₂[w.re, w.im, t / m * √(profile g w.re w.im)] = t := by
      unfold boxHeight
      simp only [hplace, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      by_cases hm : m = 0
      · rw [hm] at htm
        simp [abs_nonpos_iff.1 htm]
      · have hl : levelSum g w ≠ 1 := fun e => hm (by simp [hmdef, e])
        have hne : √(profile g w.re w.im) ≠ 0 := (Real.sqrt_pos.2 (hw0.lt_of_ne' fun e =>
          hl ((levelSum_spec hg hw0).2.2.2 e))).ne'
        rw [mul_div_cancel_right₀ _ hne, ← hmdef, div_mul_cancel₀ _ hm]
    rw [boxMap, hbh, hplace, hcomp]
    have h2 : (2 : ℝ) - |t| ≠ 0 := by linarith
    rw [show |t| / 2 + -(|t| / (2 - |t|)) * (1 - |t| / 2) = 0 by field_simp; ring]
    simp [collarMove]
  · -- the frontier
    obtain ⟨h1, h2⟩ := boxHeight_spec hg hq
    obtain ⟨hz, -, hzl, -⟩ := collarMove_spec hg (hP q hq) (hfac _ h1).1 (hfwd q hq)
    rw [(hfac _ h1).2] at hzl
    obtain ⟨hl0, hl1, hl01⟩ := levelSum_spec hg (hP q hq)
    show _ ↔ profile g (boxMap g q).1.re (boxMap g q).1.im = 0 ∨ |boxHeight g q| = 1
    rw [← (levelSum_spec hg (z := (boxMap g q).1) hz).2.2,
      show levelSum g (boxMap g q).1 = _ from hzl, div_mul_eq_mul_div,
      div_eq_one_iff_eq (by linarith)]
    have hq' : q 2 ^ 2 ≤ profile g (q 0) (q 1) := hq
    have hmem : q ∈ carrier g ↔ q 2 ^ 2 = profile g (q 0) (q 1) := Iff.rfl
    rw [hmem]
    by_cases hp : profile g (q 0) (q 1) = 0
    · have hL := hl01.2 hp
      refine iff_of_true (le_antisymm hq' (hp ▸ sq_nonneg _)) (.inl ?_)
      rw [hL]
      have : boxHeight g q = 0 := by simp [boxHeight, hp]
      simp [this]
    · have hpp : 0 < profile g (q 0) (q 1) := (hP q hq).lt_of_ne' hp
      have hs0 : 0 < √(profile g (q 0) (q 1)) := Real.sqrt_pos.2 hpp
      have hl : levelSum g (place q) < 1 := hl1.lt_of_ne fun e => hp (hl01.1 e)
      have hm : 0 < min 1 (2 * (1 - levelSum g (place q))) := lt_min one_pos (by linarith)
      have hiff : q 2 ^ 2 = profile g (q 0) (q 1) ↔
          |boxHeight g q| = min 1 (2 * (1 - levelSum g (place q))) := by
        rw [boxHeight, abs_mul, abs_of_pos hm, mul_eq_right₀ hm.ne', abs_div, abs_of_pos hs0,
          div_eq_one_iff_eq hs0.ne', ← sq_eq_sq₀ (abs_nonneg _) hs0.le, sq_abs,
          Real.sq_sqrt hpp.le]
      rw [hiff]
      constructor
      · intro e
        rcases min_choice 1 (2 * (1 - levelSum g (place q))) with h | h <;> rw [h] at e
        · exact .inr e
        · exact .inl (by linarith)
      · rintro (e | e)
        · refine le_antisymm (le_min h1 h2) ?_
          exact (min_le_right _ _).trans (by linarith)
        · exact le_antisymm (le_min h1 h2) (e ▸ min_le_left _ _)
  · have ht : boxHeight g q = 0 := by simp [boxHeight, h2]
    simp only [boxMap, ht, abs_zero, zero_div, neg_zero]
    simp [collarMove, place]
  · obtain ⟨h1, -⟩ := boxHeight_spec hg hq
    obtain ⟨-, hz, -, -⟩ := collarMove_spec hg (hP q hq) (hfac _ h1).1 (hfwd q hq)
    have hgap : holeRadius g / 2 ≤ boundaryGap g (some k) (place q) := by
      have : 3 / 2 * holeRadius g ≤ ‖place q - holeCentre g k‖ := by
        rw [← sq_le_sq₀ (by linarith) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
        simpa [place, sq] using hk
      simp only [boundaryGap]
      linarith
    have hL : collarLevel g (some k) (place q) = 0 :=
      max_eq_left (sub_nonpos.2 ((one_le_div (by linarith)).2 hgap))
    have h0 := hz (some k)
    rw [hL, mul_zero] at h0
    have hge : 1 ≤ boundaryGap g (some k) (boxMap g q).1 / (holeRadius g / 2) := by
      have := max_eq_left_iff.1 h0
      show 1 ≤ boundaryGap g (some k) (collarMove g _ (place q)) / _
      linarith
    rw [one_le_div (by linarith), boundaryGap] at hge
    linarith

end HandleCalculus.DiagramModels

end
