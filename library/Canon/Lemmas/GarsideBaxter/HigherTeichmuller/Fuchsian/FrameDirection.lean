/-
The point of the disc of a matrix of `SL₂(ℝ)` and the lines on its boundary.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.Endpoints
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.Compact

/-!
# Frames as points of the disc

A matrix `M` of `SL₂(ℝ)` gives the positive matrix `M Mᵀ` scaled to trace one, a point of a disc
whose boundary circle is the projective line: a line goes to the orthogonal projection onto it.
With `frameSq M = tr (M Mᵀ)` the points of `M` and of `M S` are at distance at most
`frameSq S / frameSq M`, so the steps of a sequence of frames that runs to infinity are small.

## Main definitions

* `GarsideBaxter.HigherTeichmuller.frameSq`: the sum of the squares of the entries.
* `GarsideBaxter.HigherTeichmuller.diskPoint`, `lineDirection`: the points of frames and lines.
* `GarsideBaxter.HigherTeichmuller.moveDisk`: the action on these points.

## Main statements

* `GarsideBaxter.HigherTeichmuller.dist_diskPoint_mul_le`: the estimate.
* `GarsideBaxter.HigherTeichmuller.exists_eq_lineDirection_of_tendsto`: frames that run to
  infinity can converge only to lines.
-/

open Matrix Filter Topology Projectivization GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

/-- The sum of the squares of the entries of a matrix of `SL₂(ℝ)`. -/
def frameSq (M : SL(2, ℝ)) : ℝ :=
  M.1 0 0 ^ 2 + M.1 0 1 ^ 2 + M.1 1 0 ^ 2 + M.1 1 1 ^ 2

/-- Two entries of `M Mᵀ` divided by its trace, the point of the disc of the frame `M`. -/
def diskPoint (M : SL(2, ℝ)) : ℝ × ℝ :=
  ((M.1 0 0 ^ 2 + M.1 0 1 ^ 2) / frameSq M, (M.1 0 0 * M.1 1 0 + M.1 0 1 * M.1 1 1) / frameSq M)

/-- The sum of the squares of the entries is at least `2`. -/
theorem two_le_frameSq (M : SL(2, ℝ)) : 2 ≤ frameSq M := by
  have h : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
  unfold frameSq
  nlinarith [sq_nonneg (M.1 0 0 - M.1 1 1), sq_nonneg (M.1 0 1 + M.1 1 0)]

/-- The sum of the squares of the entries is positive. -/
theorem frameSq_pos (M : SL(2, ℝ)) : 0 < frameSq M :=
  two_pos.trans_le (two_le_frameSq M)

/-- The sum of the squares of the entries is submultiplicative. -/
theorem frameSq_mul_le (M N : SL(2, ℝ)) : frameSq (M * N) ≤ frameSq M * frameSq N := by
  unfold frameSq
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [sq_nonneg (M.1 0 0 * N.1 1 0 - M.1 0 1 * N.1 0 0),
    sq_nonneg (M.1 0 0 * N.1 1 1 - M.1 0 1 * N.1 0 1),
    sq_nonneg (M.1 1 0 * N.1 1 0 - M.1 1 1 * N.1 0 0),
    sq_nonneg (M.1 1 0 * N.1 1 1 - M.1 1 1 * N.1 0 1)]

/-- A matrix and its inverse have the same sum of squares. -/
theorem frameSq_inv (M : SL(2, ℝ)) : frameSq M⁻¹ = frameSq M := by
  unfold frameSq
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp
  ring

/-- A matrix and its negative have the same sum of squares. -/
theorem frameSq_neg (M : SL(2, ℝ)) : frameSq (-M) = frameSq M := by
  simp [frameSq]

/-- A matrix and its negative have the same point of the disc. -/
theorem diskPoint_neg (M : SL(2, ℝ)) : diskPoint (-M) = diskPoint M := by
  simp [diskPoint, frameSq_neg]

/-- A factor on the right changes the sum of squares by a bounded factor. -/
theorem frameSq_le_mul_inv (M N : SL(2, ℝ)) : frameSq M ≤ frameSq (M * N) * frameSq N := by
  simpa [frameSq_inv] using frameSq_mul_le (M * N) N⁻¹

/-- The sum of squares of the powers of the stretch. -/
theorem frameSq_stretch_pow (n : ℕ) :
    frameSq (stretch ^ n) = 16 ^ n + ((1 : ℝ) / 16) ^ n := by
  unfold frameSq
  rw [coe_stretch_pow]
  simp [← pow_mul]
  rw [mul_comm n 2, pow_mul]
  norm_num

/-- The powers of the stretch grow at least like the powers of `16`. -/
theorem sixteen_pow_le_frameSq_stretch (n : ℕ) : (16 : ℝ) ^ n ≤ frameSq (stretch ^ n) := by
  rw [frameSq_stretch_pow]
  linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 16 by norm_num) n]

/-- The sum of squares is continuous. -/
theorem continuous_frameSq : Continuous frameSq := by
  have h : ∀ i j, Continuous fun M : SL(2, ℝ) => M.1 i j := fun i j =>
    continuous_subtype_val.matrix_elem i j
  unfold frameSq
  fun_prop

/-- The frames with a bounded sum of squares form a compact set. -/
theorem isCompact_setOf_frameSq_le (R : ℝ) : IsCompact {M : SL(2, ℝ) | frameSq M ≤ R} := by
  have h : IsClosedEmbedding ((↑) : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :=
    IsClosed.isClosedEmbedding_subtypeVal
      (isClosed_eq continuous_id.matrix_det continuous_const)
  refine (h.isCompact_preimage (isCompact_univ_pi fun _ : Fin 2 =>
    isCompact_univ_pi fun _ : Fin 2 =>
      isCompact_Icc (a := -(1 + R)) (b := 1 + R))).of_isClosed_subset
        (isClosed_le continuous_frameSq continuous_const) fun M (hM : frameSq M ≤ R) i _ j _ => ?_
  unfold frameSq at hM
  refine abs_le.1 ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- The sum of squares is bounded on a compact set of frames. -/
theorem exists_frameSq_le {C : Set SL(2, ℝ)} (hC : IsCompact C) :
    ∃ R, ∀ M ∈ C, frameSq M ≤ R :=
  let ⟨R, hR⟩ := hC.bddAbove_image continuous_frameSq.continuousOn
  ⟨R, fun M hM => hR ⟨M, hM, rfl⟩⟩

/-- Two quotients are near when their cross difference is small against the denominators. -/
theorem dist_div_le {x y t u r : ℝ} (ht : 0 < t) (hu : 0 < u) (hr : 0 < r) (hle : t ≤ u * r)
    (h : (y * t - x * u) ^ 2 ≤ r * t * u) : dist (x / t) (y / u) ≤ r / t := by
  rw [Real.dist_eq, div_sub_div _ _ ht.ne' hu.ne', abs_div, abs_of_pos (mul_pos ht hu),
    div_le_div_iff₀ (mul_pos ht hu) ht]
  have h' : |x * u - t * y| ≤ r * u := by
    refine abs_le_of_sq_le_sq ((le_of_eq (by ring)).trans (h.trans ?_)) (by positivity)
    calc r * t * u ≤ r * (u * r) * u := by gcongr
      _ = (r * u) ^ 2 := by ring
  calc |x * u - t * y| * t ≤ r * u * t := mul_le_mul_of_nonneg_right h' ht.le
    _ = r * (t * u) := by ring

/-- **Steps are small far out.** -/
theorem dist_diskPoint_mul_le (M S : SL(2, ℝ)) :
    dist (diskPoint M) (diskPoint (M * S)) ≤ frameSq S / frameSq M := by
  set a := M.1 0 0 ^ 2 + M.1 0 1 ^ 2 with ha
  set b := M.1 0 0 * M.1 1 0 + M.1 0 1 * M.1 1 1 with hb
  set d := M.1 1 0 ^ 2 + M.1 1 1 ^ 2 with hd
  set N := M * S with hN
  set a' := N.1 0 0 ^ 2 + N.1 0 1 ^ 2 with ha'
  set b' := N.1 0 0 * N.1 1 0 + N.1 0 1 * N.1 1 1 with hb'
  set d' := N.1 1 0 ^ 2 + N.1 1 1 ^ 2 with hd'
  have hdet : ∀ A : SL(2, ℝ), A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := fun A => by
    rw [← Matrix.det_fin_two]; exact A.2
  have h1 : a * d - b ^ 2 = 1 := by
    rw [ha, hb, hd]
    linear_combination (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 + 1) * hdet M
  have h2 : a' * d' - b' ^ 2 = 1 := by
    rw [ha', hb', hd']
    linear_combination (N.1 0 0 * N.1 1 1 - N.1 0 1 * N.1 1 0 + 1) * hdet N
  have h3 : d * a' + a * d' - 2 * b * b' = frameSq S := by
    rw [ha, hb, hd, ha', hb', hd', hN]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, frameSq]
    linear_combination (S.1 0 0 ^ 2 + S.1 0 1 ^ 2 + S.1 1 0 ^ 2 + S.1 1 1 ^ 2) *
      (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 + 1) * hdet M
  have hT : frameSq M = a + d := by simp only [frameSq, ha, hd]; ring
  have hT' : frameSq N = a' + d' := by simp only [frameSq, ha', hd']; ring
  have key : (a' * (a + d) - a * (a' + d')) ^ 2 + (b' * (a + d) - b * (a' + d')) ^ 2 =
      frameSq S * (a + d) * (a' + d') - (a + d) ^ 2 - (a' + d') ^ 2 := by
    linear_combination ((a + d) * (a' + d')) * h3 - (a' + d') ^ 2 * h1 - (a + d) ^ 2 * h2
  have hpos := frameSq_pos M
  have hpos' := frameSq_pos N
  have hle := frameSq_le_mul_inv M S
  rw [← hN] at hle
  have key' : ∀ x y : ℝ, y ^ 2 + x ^ 2 = (a' * (a + d) - a * (a' + d')) ^ 2 +
      (b' * (a + d) - b * (a' + d')) ^ 2 → y ^ 2 ≤ frameSq S * frameSq M * frameSq N :=
    fun x y h => by
      rw [hT, hT']
      linarith [h.trans key, sq_nonneg x, sq_nonneg (a + d), sq_nonneg (a' + d')]
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · refine dist_div_le hpos hpos' (frameSq_pos S) hle (key' (b' * (a + d) - b * (a' + d')) _ ?_)
    simp only [hT, hT']
    rfl
  · refine dist_div_le hpos hpos' (frameSq_pos S) hle (key' (a' * (a + d) - a * (a' + d')) _ ?_)
    simp only [hT, hT']
    exact add_comm _ _

/-- The projection onto the line, the point of a line on the circle. -/
def lineDirection : ℙ ℝ (Fin 2 → ℝ) → ℝ × ℝ :=
  Projectivization.lift (fun v => (v.1 0 ^ 2 / (v.1 0 ^ 2 + v.1 1 ^ 2),
      v.1 0 * v.1 1 / (v.1 0 ^ 2 + v.1 1 ^ 2))) fun v w t h => by
    have ht : t ≠ 0 := fun ht => v.2 (by rw [h, ht, zero_smul])
    have e : v.1 0 ^ 2 + v.1 1 ^ 2 = t ^ 2 * (w.1 0 ^ 2 + w.1 1 ^ 2) := by
      simp [h]; ring
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> simp only [h, Pi.smul_apply, smul_eq_mul]
    · rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]
    · rw [show t * w.1 0 * (t * w.1 1) = t ^ 2 * (w.1 0 * w.1 1) by ring,
        mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

/-- A non-zero vector of the plane has a positive squared length. -/
theorem sq_add_sq_pos {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 := by
  refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h => hv (funext fun i => ?_)
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- The point of the line of a vector. -/
theorem lineDirection_mk {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    lineDirection (mk ℝ v hv) =
      (v 0 ^ 2 / (v 0 ^ 2 + v 1 ^ 2), v 0 * v 1 / (v 0 ^ 2 + v 1 ^ 2)) :=
  rfl

/-- A point of the circle is the point of one line. -/
theorem lineDirection_injective : Function.Injective lineDirection := fun x y h => by
  induction x using Projectivization.ind with
  | h v hv =>
  induction y using Projectivization.ind with
  | h w hw =>
  have p := sq_add_sq_pos hv
  have q := sq_add_sq_pos hw
  rw [lineDirection_mk, lineDirection_mk, Prod.ext_iff] at h
  dsimp only at h
  rw [div_eq_div_iff p.ne' q.ne', div_eq_div_iff p.ne' q.ne'] at h
  rw [mk_eq_mk_iff']
  by_cases h0 : v 0 = 0
  · have hw0 : w 0 = 0 := by
      have := h.1
      rw [h0] at this
      have hv1 : v 1 ≠ 0 := fun e => hv (funext fun i => by fin_cases i <;> assumption)
      simpa [hv1] using this.symm
    have hw1 : w 1 ≠ 0 := fun e => hw (funext fun i => by fin_cases i <;> assumption)
    refine ⟨v 1 / w 1, funext fun i => ?_⟩
    fin_cases i <;> simp [h0, hw0, hw1]
  · have hw0 : w 0 ≠ 0 := fun e => by
      have := h.1
      rw [e] at this
      simp [h0] at this
      exact hw (funext fun i => by fin_cases i <;> assumption)
    refine ⟨v 0 / w 0, funext fun i => ?_⟩
    fin_cases i
    · simp [hw0]
    · have hc : (w 0 * w 1 * v 0 ^ 2 - v 0 * v 1 * w 0 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
        linear_combination (-(v 0 ^ 2)) * h.2 + (v 0 * v 1) * h.1
      have := (mul_eq_zero.1 hc).resolve_right p.ne'
      simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      have h' : v 0 * w 0 * (w 1 * v 0 - v 1 * w 0) = 0 := by linear_combination this
      linarith [(mul_eq_zero.1 h').resolve_left (mul_ne_zero h0 hw0)]

/-- A limit of frames that run to infinity is the point of a line. -/
theorem exists_eq_lineDirection_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {M : ι → SL(2, ℝ)}
    {q : ℝ × ℝ} (hM : Tendsto (fun i => frameSq (M i)) l atTop)
    (hq : Tendsto (fun i => diskPoint (M i)) l (𝓝 q)) : ∃ x, lineDirection x = q := by
  have hc : Continuous fun p : ℝ × ℝ => p.1 * (1 - p.1) - p.2 ^ 2 := by fun_prop
  have hlim : Tendsto (fun i => ((frameSq (M i))⁻¹) ^ 2) l (𝓝 0) := by
    simpa using hM.inv_tendsto_atTop.pow 2
  have h0 : q.1 * (1 - q.1) - q.2 ^ 2 = 0 := by
    refine tendsto_nhds_unique ((hc.tendsto q).comp hq) (hlim.congr fun i => ?_)
    have hd : (M i).1 0 0 * (M i).1 1 1 - (M i).1 0 1 * (M i).1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact (M i).2
    have hT := (frameSq_pos (M i)).ne'
    simp only [Function.comp_apply, diskPoint]
    field_simp
    unfold frameSq
    linear_combination (-((M i).1 0 0 * (M i).1 1 1 - (M i).1 0 1 * (M i).1 1 0) - 1) * hd
  by_cases h : q.1 = 0
  · have h2 : q.2 = 0 := by
      rw [h] at h0
      nlinarith
    exact ⟨mk ℝ ![0, 1] (by simp), by rw [lineDirection_mk]; simp [Prod.ext_iff, h, h2]⟩
  · refine ⟨mk ℝ ![q.1, q.2] (by simp [h]), ?_⟩
    have hs : q.1 ^ 2 + q.2 ^ 2 = q.1 := by linarith [h0]
    rw [lineDirection_mk]
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
    rw [hs]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp

/-- The numerator of the action on the points of the disc. -/
def moveNum (N : SL(2, ℝ)) (i j : Fin 2) (q : ℝ × ℝ) : ℝ :=
  N.1 i 0 * N.1 j 0 * q.1 + (N.1 i 0 * N.1 j 1 + N.1 i 1 * N.1 j 0) * q.2 +
    N.1 i 1 * N.1 j 1 * (1 - q.1)

/-- The action of a matrix on the points of the closed disc. -/
def moveDisk (N : SL(2, ℝ)) (q : ℝ × ℝ) : ℝ × ℝ :=
  (moveNum N 0 0 q / (moveNum N 0 0 q + moveNum N 1 1 q),
    moveNum N 0 1 q / (moveNum N 0 0 q + moveNum N 1 1 q))

/-- The action on the disc carries the point of a frame to the point of its translate. -/
theorem moveDisk_diskPoint (N M : SL(2, ℝ)) :
    moveDisk N (diskPoint M) = diskPoint (N * M) := by
  have hT := (frameSq_pos M).ne'
  have e : ∀ i j, moveNum N i j (diskPoint M) =
      ((N * M : SL(2, ℝ)).1 i 0 * (N * M : SL(2, ℝ)).1 j 0 +
        (N * M : SL(2, ℝ)).1 i 1 * (N * M : SL(2, ℝ)).1 j 1) / frameSq M := fun i j => by
    simp only [moveNum, diskPoint, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    field_simp
    unfold frameSq
    ring
  rw [moveDisk, e, e, e, ← add_div, div_div_div_cancel_right₀ hT, div_div_div_cancel_right₀ hT]
  simp only [diskPoint, frameSq]
  ring_nf

/-- The numerators of the action at the point of a line. -/
theorem moveNum_lineDirection (N : SL(2, ℝ)) {v : Fin 2 → ℝ} (hv : v ≠ 0) (i j : Fin 2) :
    moveNum N i j (lineDirection (mk ℝ v hv)) =
      ((N : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) i * ((N : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) j /
        (v 0 ^ 2 + v 1 ^ 2) := by
  have h := (sq_add_sq_pos hv).ne'
  simp only [moveNum, lineDirection_mk, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  field_simp
  ring

/-- The action on the disc carries the point of a line to that of its image. -/
theorem moveDisk_lineDirection (N : SL(2, ℝ)) (x : ℙ ℝ (Fin 2 → ℝ)) :
    moveDisk N (lineDirection x) = lineDirection (N • x) := by
  induction x using Projectivization.ind with
  | h v hv =>
  rw [smul_mk_eq, moveDisk, moveNum_lineDirection, moveNum_lineDirection, moveNum_lineDirection,
    lineDirection_mk, ← add_div, div_div_div_cancel_right₀ (sq_add_sq_pos hv).ne',
    div_div_div_cancel_right₀ (sq_add_sq_pos hv).ne']
  simp only [← sq]

/-- The action on the disc is continuous at the points of lines. -/
theorem continuousAt_moveDisk (N : SL(2, ℝ)) (x : ℙ ℝ (Fin 2 → ℝ)) :
    ContinuousAt (moveDisk N) (lineDirection x) := by
  induction x using Projectivization.ind with
  | h v hv =>
  have hne : moveNum N 0 0 (lineDirection (mk ℝ v hv)) +
      moveNum N 1 1 (lineDirection (mk ℝ v hv)) ≠ 0 := by
    rw [moveNum_lineDirection, moveNum_lineDirection, ← add_div, ← sq, ← sq]
    exact div_ne_zero (sq_add_sq_pos (mulVec_ne_zero N hv)).ne' (sq_add_sq_pos hv).ne'
  have hc : ∀ i j, Continuous (moveNum N i j) := fun i j => by unfold moveNum; fun_prop
  unfold moveDisk
  exact (((hc 0 0).continuousAt).div ((hc 0 0).add (hc 1 1)).continuousAt hne).prodMk
    (((hc 0 1).continuousAt).div ((hc 0 0).add (hc 1 1)).continuousAt hne)

end GarsideBaxter.HigherTeichmuller
