/-
The links of the two half-twisted bands of a Seifert surface in band position.
-/
import Canon.Lemmas.Knot.BandChart
import Canon.Lemmas.Knot.MergedCurve

/-!
# The links of the half-twisted bands

Let a link `L` be in band position for two different components: in the cube of half-side `7`
they are the lines `y = 1` and `y = -1` of the plane `z = 0`.  Replacing the segments `|x| < 3/2`
of the two lines by the two arcs

* `Knot.bandOverArc σ t = (t, -t / smoothAbs t, σ hill t)`, from the line `y = 1` to the line
  `y = -1`, and
* `Knot.bandUnderArc σ t = (t, t / smoothAbs t, -σ hill t)`, from the line `y = -1` to the line
  `y = 1`,

merges the two components into one.  For `σ = 1` the arcs are the images of the two strands of
the standard crossing under the chart of the band position, and for `σ = -1` the images of
their mirror images.

## Main definitions

* `Knot.IsBandMerge S A B PA PB σ G`: the closed curve `G` runs along the first arc, once around
  the closed curve `B`, along the second arc, and once around the closed curve `A`.
* `Knot.IsBandLink L i j e a c b d v σ K`: the link `K` is `L` with the components `i`, `j`
  merged in this way, the other components being kept.

## Main results

* `Knot.IsBandMerge.exists_cases`: the four pieces of the merged curve, with the values and the
  velocities; `Knot.IsBandMerge.exists_int_of_eq`, `Knot.IsBandMerge.deriv_ne_zero`,
  `Knot.IsBandMerge.mem_range_iff`: it is injective modulo its period, it has nonzero velocity,
  and its points.
* `Knot.IsBandPosition.exists_isBandLink`: the merged links exist, for every `σ ≠ 0` with
  `|σ| ≤ 1`, with the same parameters.
* `Knot.IsBandLink.mem_carrier_iff`, `Knot.IsBandLink.inter_image_standardBall`,
  `Knot.IsBandLink.diff_image_standardBall`: the points of the merged link, inside and outside
  the image of the standard ball under the chart of the band position.
* `Knot.IsBandLink.exists_deriv_eq_smul`: at common points the merged link runs in the
  direction of `L`.
* `Knot.IsBandLink.eq_of_notMem`: the merged links of two twists have the same parametrization
  outside the image of the standard ball.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Knot

open Skein

/-- The arc of the half-twisted band that runs from the line `y = 1` to the line `y = -1` of the
plane `z = 0`, at the height `σ hill t`: the curve `t ↦ (t, -t / smoothAbs t, σ hill t)`. -/
def bandOverArc (σ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t, -t / smoothAbs t, σ * hill t]

/-- The arc of the half-twisted band that runs from the line `y = -1` to the line `y = 1` of the
plane `z = 0`, at the height `-σ hill t`: the curve `t ↦ (t, t / smoothAbs t, -σ hill t)`. -/
def bandUnderArc (σ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t, t / smoothAbs t, -(σ * hill t)]

/-- For `σ = 1` the first arc is the image of the upper strand of the standard crossing. -/
theorem bandOverArc_one (t : ℝ) : bandOverArc 1 t = bandChart (overArc t) := by
  rw [bandChart_overArc, bandOverArc, one_mul]

/-- For `σ = 1` the second arc is the image of the lower strand of the standard crossing. -/
theorem bandUnderArc_one (t : ℝ) : bandUnderArc 1 t = bandChart (underArc t) := by
  rw [bandChart_underArc, bandUnderArc, one_mul]

/-- For `σ = -1` the first arc is the image of the mirror image of the upper strand. -/
theorem bandOverArc_neg_one (t : ℝ) : bandOverArc (-1) t = bandChart (mirrorMap (overArc t)) := by
  rw [bandChart_mirrorMap, bandChart_overArc, bandOverArc]
  ext k
  fin_cases k
  · rfl
  · rfl
  · change -1 * hill t = -hill t
    rw [neg_one_mul]

/-- For `σ = -1` the second arc is the image of the mirror image of the lower strand. -/
theorem bandUnderArc_neg_one (t : ℝ) :
    bandUnderArc (-1) t = bandChart (mirrorMap (underArc t)) := by
  rw [bandChart_mirrorMap, bandChart_underArc, bandUnderArc]
  ext k
  fin_cases k
  · rfl
  · rfl
  · change -(-1 * hill t) = - -hill t
    rw [neg_one_mul]

/-- The first arc is a smooth curve. -/
theorem contDiff_bandOverArc (σ : ℝ) : ContDiff ℝ ∞ (bandOverArc σ) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_id
  · exact contDiff_id.neg.div contDiff_smoothAbs fun t => (smoothAbs_pos t).ne'
  · exact contDiff_const.mul contDiff_hill

/-- The second arc is a smooth curve. -/
theorem contDiff_bandUnderArc (σ : ℝ) : ContDiff ℝ ∞ (bandUnderArc σ) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_id
  · exact contDiff_id.div contDiff_smoothAbs fun t => (smoothAbs_pos t).ne'
  · exact (contDiff_const.mul contDiff_hill).neg

/-- A smooth curve in `ℝ³` whose first coordinate is the parameter has nonzero velocity. -/
theorem deriv_ne_zero_of_apply_zero {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (h0 : ∀ t, γ t 0 = t) (t : ℝ) : deriv γ t ≠ 0 := by
  intro h
  have h1 : HasDerivAt γ (deriv γ t) t :=
    (hγ.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun s => γ s 0) (deriv γ t 0) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (fun s => γ s 0) 1 t := by
    simp only [h0]
    exact hasDerivAt_id t
  have h4 := h2.unique h3
  rw [h] at h4
  exact zero_ne_one h4

/-- Before the crossing the first arc runs along the line `y = 1`, `z = 0`. -/
theorem bandOverArc_of_nonpos (σ : ℝ) {t : ℝ} (ht : t ≤ 0) (h : 2 ≤ t * t) :
    bandOverArc σ t = !₂[t, 1, 0] := by
  obtain ⟨hk, hh⟩ := smoothAbs_eq_and_hill_eq_zero h
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at h
  rw [bandOverArc, hk, hh, abs_of_nonpos ht, div_self (neg_ne_zero.2 ht0), mul_zero]

/-- Past the crossing the first arc runs along the line `y = -1`, `z = 0`. -/
theorem bandOverArc_of_nonneg (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) (h : 2 ≤ t * t) :
    bandOverArc σ t = !₂[t, -1, 0] := by
  obtain ⟨hk, hh⟩ := smoothAbs_eq_and_hill_eq_zero h
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at h
  rw [bandOverArc, hk, hh, abs_of_nonneg ht, neg_div, div_self ht0, mul_zero]

/-- Before the crossing the second arc runs along the line `y = -1`, `z = 0`. -/
theorem bandUnderArc_of_nonpos (σ : ℝ) {t : ℝ} (ht : t ≤ 0) (h : 2 ≤ t * t) :
    bandUnderArc σ t = !₂[t, -1, 0] := by
  obtain ⟨hk, hh⟩ := smoothAbs_eq_and_hill_eq_zero h
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at h
  rw [bandUnderArc, hk, hh, abs_of_nonpos ht, div_neg, div_self ht0, mul_zero, neg_zero]

/-- Past the crossing the second arc runs along the line `y = 1`, `z = 0`. -/
theorem bandUnderArc_of_nonneg (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) (h : 2 ≤ t * t) :
    bandUnderArc σ t = !₂[t, 1, 0] := by
  obtain ⟨hk, hh⟩ := smoothAbs_eq_and_hill_eq_zero h
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at h
  rw [bandUnderArc, hk, hh, abs_of_nonneg ht, div_self ht0, mul_zero, neg_zero]

/-- The rounded absolute value of `t` is not `|t|` where `t² < 2`. -/
theorem abs_lt_smoothAbs {t : ℝ} (h : t * t < 2) : |t| < smoothAbs t := by
  refine lt_of_le_of_ne (abs_le_smoothAbs t) fun he => ?_
  have h1 := smoothAbs_mul_self t
  rw [← he, abs_mul_abs_self] at h1
  have h2 := Real.smoothTransition.pos_of_pos (show 0 < 2 - t * t by linarith)
  linarith

/-- The points of the two arcs lie in the cube of half-side `7` while `|t| ≤ 7`. -/
theorem abs_bandOverArc_le {σ t : ℝ} (hσ : |σ| ≤ 1) (ht : |t| ≤ 7) (k : Fin 3) :
    |bandOverArc σ t k| ≤ 7 := by
  fin_cases k
  · exact ht
  · change |-t / smoothAbs t| ≤ 7
    rw [abs_div, abs_neg, abs_of_pos (smoothAbs_pos t), div_le_iff₀ (smoothAbs_pos t)]
    nlinarith [abs_le_smoothAbs t, smoothAbs_pos t]
  · change |σ * hill t| ≤ 7
    rw [abs_mul, abs_of_nonneg (hill_nonneg t)]
    nlinarith [hill_le_one t, hill_nonneg t, abs_nonneg σ]

/-- The points of the two arcs lie in the cube of half-side `7` while `|t| ≤ 7`. -/
theorem abs_bandUnderArc_le {σ t : ℝ} (hσ : |σ| ≤ 1) (ht : |t| ≤ 7) (k : Fin 3) :
    |bandUnderArc σ t k| ≤ 7 := by
  fin_cases k
  · exact ht
  · change |t / smoothAbs t| ≤ 7
    rw [abs_div, abs_of_pos (smoothAbs_pos t), div_le_iff₀ (smoothAbs_pos t)]
    nlinarith [abs_le_smoothAbs t, smoothAbs_pos t]
  · change |-(σ * hill t)| ≤ 7
    rw [abs_neg, abs_mul, abs_of_nonneg (hill_nonneg t)]
    nlinarith [hill_le_one t, hill_nonneg t, abs_nonneg σ]

/-- Where `t² < 2` the first arc is off the lines `|y| = 1`. -/
theorem abs_bandOverArc_one_ne {σ t : ℝ} (h : t * t < 2) : |bandOverArc σ t 1| ≠ 1 := by
  change |-t / smoothAbs t| ≠ 1
  rw [abs_div, abs_neg, abs_of_pos (smoothAbs_pos t), Ne, div_eq_one_iff_eq (smoothAbs_pos t).ne']
  exact (abs_lt_smoothAbs h).ne

/-- Where `t² < 2` the second arc is off the lines `|y| = 1`. -/
theorem abs_bandUnderArc_one_ne {σ t : ℝ} (h : t * t < 2) : |bandUnderArc σ t 1| ≠ 1 := by
  change |t / smoothAbs t| ≠ 1
  rw [abs_div, abs_of_pos (smoothAbs_pos t), Ne, div_eq_one_iff_eq (smoothAbs_pos t).ne']
  exact (abs_lt_smoothAbs h).ne

/-- The two arcs do not meet, for `σ ≠ 0`. -/
theorem bandOverArc_ne_bandUnderArc {σ : ℝ} (hσ : σ ≠ 0) (s t : ℝ) :
    bandOverArc σ s ≠ bandUnderArc σ t := by
  intro h
  have h0 : s = t := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  subst h0
  have h1 : -s / smoothAbs s = s / smoothAbs s :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 : σ * hill s = -(σ * hill s) := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  rw [div_left_inj' (smoothAbs_pos s).ne'] at h1
  have hs : s = 0 := by linarith
  rw [hs, hill_zero, mul_one] at h2
  exact hσ (by linarith)

/-- Two reals that differ by an integer multiple of `P` and by less than `P` are equal. -/
private theorem eq_of_sub_eq_int_mul {P x y : ℝ} {m : ℤ} (h : x - y = m * P)
    (hlt : |x - y| < P) : x = y := by
  have hP : 0 < P := lt_of_le_of_lt (abs_nonneg _) hlt
  have hm : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [h, abs_mul, abs_of_pos hP] at hlt
    nlinarith
  rw [hm, Int.cast_zero, zero_mul] at h
  linarith

/-- The square root of two is a positive number below `3 / 2` with square `2`. -/
private theorem sqrt_two_bounds :
    0 < Real.sqrt 2 ∧ Real.sqrt 2 * Real.sqrt 2 = 2 ∧ Real.sqrt 2 < 3 / 2 := by
  refine ⟨Real.sqrt_pos.2 (by norm_num), Real.mul_self_sqrt (by norm_num), ?_⟩
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The numbers between `-√2` and `√2` have square less than `2`, the others at least `2`. -/
private theorem sq_bounds_of_sqrt_two {r : ℝ} (hr0 : 0 < r) (hr2 : r * r = 2) :
    (∀ x : ℝ, -r < x → x < r → x * x < 2) ∧ (∀ x : ℝ, r ≤ x → 2 ≤ x * x) ∧
      (∀ x : ℝ, x ≤ -r → 2 ≤ x * x) ∧ ∀ x : ℝ, x * x < 2 → -r < x ∧ x < r := by
  refine ⟨fun x h1 h2 => ?_, fun x h => ?_, fun x h => ?_, fun x h => ⟨?_, ?_⟩⟩
  · nlinarith [mul_pos (sub_pos.2 h2) (show 0 < x + r by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ x + r by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ -r - x by linarith) (show 0 ≤ r - x by linarith)]
  · by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_nonneg (show 0 ≤ -r - x by linarith) (show 0 ≤ r - x by linarith)]
  · by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_nonneg (sub_nonneg.2 hcon) (show 0 ≤ x + r by linarith)]

/-- The curve `G` merges the closed curves `A` and `B`, of periods `PA` and `PB`, through the
two arcs of the half-twisted band with twist `σ`.  The curve `A` runs along the line `y = 1` and
the curve `B` along the line `y = -1` of the plane `z = 0` for the parameters in `[-7, 7]`;
both are injective modulo their periods, they do not meet, and they lie in the set `S`, which
meets the cube of half-side `7` on the lines `|y| = 1` only.  The curve `G` has the period
`PA + PB`: it runs along the arc `Knot.bandOverArc σ`, then once around `B`, then along the arc
`Knot.bandUnderArc σ`, then once around `A`. -/
structure IsBandMerge (S : Set (EuclideanSpace ℝ (Fin 3)))
    (A B : ℝ → EuclideanSpace ℝ (Fin 3)) (PA PB σ : ℝ) (G : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Prop where
  /-- The curve `A` needs more than the time `14` for one round. -/
  lt_periodA : 14 < PA
  /-- The curve `B` needs more than the time `14` for one round. -/
  lt_periodB : 14 < PB
  /-- The curve `A` is smooth. -/
  contDiffA : ContDiff ℝ ∞ A
  /-- The curve `B` is smooth. -/
  contDiffB : ContDiff ℝ ∞ B
  /-- The merged curve is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- The curve `A` is closed. -/
  periodicA : Function.Periodic A PA
  /-- The curve `B` is closed. -/
  periodicB : Function.Periodic B PB
  /-- The merged curve is closed. -/
  periodic : Function.Periodic G (PA + PB)
  /-- The curve `A` runs along the line `y = 1`. -/
  lineA : ∀ t ∈ Icc (-7 : ℝ) 7, A t = !₂[t, 1, 0]
  /-- The curve `B` runs along the line `y = -1`. -/
  lineB : ∀ t ∈ Icc (-7 : ℝ) 7, B t = !₂[t, -1, 0]
  /-- The curve `A` is injective modulo its period. -/
  injA : ∀ s t, A s = A t → ∃ m : ℤ, s - t = m * PA
  /-- The curve `B` is injective modulo its period. -/
  injB : ∀ s t, B s = B t → ∃ m : ℤ, s - t = m * PB
  /-- The two curves do not meet. -/
  ne : ∀ s t, A s ≠ B t
  /-- The curve `A` lies in `S`. -/
  memA : ∀ t, A t ∈ S
  /-- The curve `B` lies in `S`. -/
  memB : ∀ t, B t ∈ S
  /-- In the cube the set `S` lies on the two lines. -/
  abs_eq_one : ∀ p ∈ S, (∀ k, |p k| ≤ 7) → |p 1| = 1
  /-- The twist is not zero. -/
  sigma_ne : σ ≠ 0
  /-- The twist is at most one. -/
  sigma_le : |σ| ≤ 1
  /-- The first piece of the merged curve is the first arc. -/
  eq_over : ∀ t ∈ Icc (-3 : ℝ) 3, G t = bandOverArc σ t
  /-- The second piece of the merged curve is a round of `B`. -/
  eq_loopB : ∀ t ∈ Icc (3 / 2 : ℝ) (PB - 3 / 2), G t = B t
  /-- The third piece of the merged curve is the second arc. -/
  eq_under : ∀ t ∈ Icc (PB - 3) (PB + 3), G t = bandUnderArc σ (t - PB)
  /-- The fourth piece of the merged curve is a round of `A`. -/
  eq_loopA : ∀ t ∈ Icc (PB + 3 / 2) (PB + PA - 3 / 2), G t = A (t - PB)

namespace IsBandMerge

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {A B G : ℝ → EuclideanSpace ℝ (Fin 3)}
  {PA PB σ : ℝ}

/-- Where `t² < 2` the first arc is off the set `S`. -/
theorem bandOverArc_notMem (h : IsBandMerge S A B PA PB σ G) {t : ℝ} (ht : t * t < 2) :
    bandOverArc σ t ∉ S := fun hS =>
  abs_bandOverArc_one_ne ht (h.abs_eq_one _ hS fun _ =>
    abs_bandOverArc_le h.sigma_le (by rw [abs_le]; constructor <;> nlinarith) _)

/-- Where `t² < 2` the second arc is off the set `S`. -/
theorem bandUnderArc_notMem (h : IsBandMerge S A B PA PB σ G) {t : ℝ} (ht : t * t < 2) :
    bandUnderArc σ t ∉ S := fun hS =>
  abs_bandUnderArc_one_ne ht (h.abs_eq_one _ hS fun _ =>
    abs_bandUnderArc_le h.sigma_le (by rw [abs_le]; constructor <;> nlinarith) _)

/-- The merged curve is the curve `B` on the whole interval `[√2, PB - √2]`. -/
theorem eqOn_loopB (h : IsBandMerge S A B PA PB σ G) :
    ∀ t ∈ Icc (Real.sqrt 2) (PB - Real.sqrt 2), G t = B t := by
  obtain ⟨hr0, hr2, hr32⟩ := sqrt_two_bounds
  generalize Real.sqrt 2 = r at hr0 hr2 hr32
  obtain ⟨-, hge, hle, -⟩ := sq_bounds_of_sqrt_two hr0 hr2
  have hPB := h.lt_periodB
  rintro t ⟨h1, h2⟩
  rcases le_or_gt t (3 / 2) with h3 | h3
  · rw [h.eq_over t ⟨by linarith, by linarith⟩, bandOverArc_of_nonneg σ (by linarith) (hge t h1),
      h.lineB t ⟨by linarith, by linarith⟩]
  rcases le_or_gt t (PB - 3 / 2) with h4 | h4
  · exact h.eq_loopB t ⟨h3.le, h4⟩
  · rw [h.eq_under t ⟨by linarith, by linarith⟩,
      bandUnderArc_of_nonpos σ (by linarith) (hle _ (by linarith)),
      ← h.lineB (t - PB) ⟨by linarith, by linarith⟩]
    exact h.periodicB.sub_eq t

/-- The merged curve is the curve `A`, shifted, on the whole interval
`[PB + √2, PB + PA - √2]`. -/
theorem eqOn_loopA (h : IsBandMerge S A B PA PB σ G) :
    ∀ t ∈ Icc (PB + Real.sqrt 2) (PB + PA - Real.sqrt 2), G t = A (t - PB) := by
  obtain ⟨hr0, hr2, hr32⟩ := sqrt_two_bounds
  generalize Real.sqrt 2 = r at hr0 hr2 hr32
  obtain ⟨-, hge, hle, -⟩ := sq_bounds_of_sqrt_two hr0 hr2
  have hPA := h.lt_periodA
  have hPB := h.lt_periodB
  rintro t ⟨h1, h2⟩
  rcases le_or_gt t (PB + 3 / 2) with h3 | h3
  · rw [h.eq_under t ⟨by linarith, by linarith⟩,
      bandUnderArc_of_nonneg σ (by linarith) (hge _ (by linarith)),
      h.lineA (t - PB) ⟨by linarith, by linarith⟩]
  rcases le_or_gt t (PB + PA - 3 / 2) with h4 | h4
  · exact h.eq_loopA t ⟨h3.le, h4⟩
  · rw [← h.periodic.sub_eq t, h.eq_over _ ⟨by linarith, by linarith⟩,
      bandOverArc_of_nonpos σ (by linarith) (hle _ (by linarith)),
      ← h.lineA _ ⟨by linarith, by linarith⟩,
      show t - PB = t - (PA + PB) + PA by ring, h.periodicA]

end IsBandMerge

namespace IsBandMerge

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {A B G : ℝ → EuclideanSpace ℝ (Fin 3)}
  {PA PB σ : ℝ}

/-- The merged curve takes the same value after any number of rounds. -/
theorem apply_add_int_mul (h : IsBandMerge S A B PA PB σ G) (t : ℝ) (m : ℤ) :
    G (t + m * (PA + PB)) = G t :=
  h.periodic.int_mul m t

/-- The merged curve has the same velocity after any number of rounds. -/
theorem deriv_add_int_mul (h : IsBandMerge S A B PA PB σ G) (t : ℝ) (m : ℤ) :
    deriv G (t + m * (PA + PB)) = deriv G t := by
  have hG : G = fun y => G (y + m * (PA + PB)) := funext fun y => (h.periodic.int_mul m y).symm
  conv_rhs => rw [hG]
  rw [deriv_comp_add_const]

/-- Every real number is, up to a multiple of `PA + PB`, a parameter of one of the four pieces
of the merged curve. -/
private theorem exists_int_cases {PA PB r : ℝ} (hr0 : 0 < r) (hr2 : r * r = 2)
    (hPA : 14 < PA) (hPB : 14 < PB) (s : ℝ) :
    ∃ (m : ℤ) (t : ℝ), s = t + m * (PA + PB) ∧
      (t * t < 2 ∨ t ∈ Icc r (PB - r) ∨ (t - PB) * (t - PB) < 2 ∨ t - PB ∈ Icc r (PA - r)) := by
  obtain ⟨hlt, -, -, -⟩ := sq_bounds_of_sqrt_two hr0 hr2
  obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ioc (by linarith : 0 < PA + PB) s (-r)
  rw [zsmul_eq_mul] at hm
  refine ⟨m, s - m * (PA + PB), by ring, ?_⟩
  generalize s - m * (PA + PB) = t at hm
  obtain ⟨ht1, ht2⟩ := hm
  rcases lt_or_ge t r with h1 | h1
  · exact Or.inl (hlt t ht1 h1)
  rcases le_or_gt t (PB - r) with h2 | h2
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  rcases lt_or_ge t (PB + r) with h3 | h3
  · exact Or.inr (Or.inr (Or.inl (hlt _ (by linarith) (by linarith))))
  · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

/-- **The four pieces of the merged curve.**  Every parameter `s` of the merged curve is, up to
a number of rounds, a parameter `t` of the first arc with `t² < 2`, or a parameter
`t ∈ [√2, PB - √2]` of the curve `B`, or, after the time `PB`, a parameter `t` of the second arc
with `t² < 2`, or a parameter `t ∈ [√2, PA - √2]` of the curve `A`; the merged curve has at `s`
the value and the velocity of that piece at `t`. -/
theorem exists_cases (h : IsBandMerge S A B PA PB σ G) (s : ℝ) :
    (∃ t, t * t < 2 ∧ (∃ m : ℤ, s = t + m * (PA + PB)) ∧ G s = bandOverArc σ t ∧
      deriv G s = deriv (bandOverArc σ) t) ∨
    (∃ t ∈ Icc (Real.sqrt 2) (PB - Real.sqrt 2), (∃ m : ℤ, s = t + m * (PA + PB)) ∧
      G s = B t ∧ deriv G s = deriv B t) ∨
    (∃ t, t * t < 2 ∧ (∃ m : ℤ, s = PB + t + m * (PA + PB)) ∧ G s = bandUnderArc σ t ∧
      deriv G s = deriv (bandUnderArc σ) t) ∨
    ∃ t ∈ Icc (Real.sqrt 2) (PA - Real.sqrt 2), (∃ m : ℤ, s = PB + t + m * (PA + PB)) ∧
      G s = A t ∧ deriv G s = deriv A t := by
  obtain ⟨hr0, hr2, hr32⟩ := sqrt_two_bounds
  have hPA := h.lt_periodA
  have hPB := h.lt_periodB
  obtain ⟨m, t, rfl, ht⟩ := exists_int_cases hr0 hr2 hPA hPB s
  rw [h.apply_add_int_mul, h.deriv_add_int_mul]
  have hE2 := h.eqOn_loopB
  have hE4 := h.eqOn_loopA
  have hG : Differentiable ℝ G := h.contDiff.differentiable (by norm_num)
  generalize Real.sqrt 2 = r at hr0 hr2 hr32 ht hE2 hE4 ⊢
  obtain ⟨-, -, -, hlt⟩ := sq_bounds_of_sqrt_two hr0 hr2
  rcases ht with ht | ht | ht | ht
  · left
    obtain ⟨h1, h2⟩ := hlt t ht
    refine ⟨t, ht, ⟨m, rfl⟩, h.eq_over t ⟨by linarith, by linarith⟩, ?_⟩
    have hloc : G =ᶠ[nhds t] bandOverArc σ := by
      filter_upwards [Ioo_mem_nhds (show (-3 : ℝ) < t by linarith)
        (show t < 3 by linarith)] with y hy
      exact h.eq_over y ⟨hy.1.le, hy.2.le⟩
    exact hloc.deriv_eq
  · right
    left
    refine ⟨t, ht, ⟨m, rfl⟩, hE2 t ht, ?_⟩
    have hu : UniqueDiffWithinAt ℝ (Icc r (PB - r)) t := uniqueDiffOn_Icc (by linarith) t ht
    rw [← hG.differentiableAt.derivWithin hu,
      ← (h.contDiffB.differentiable (by norm_num)).differentiableAt.derivWithin hu]
    exact derivWithin_congr hE2 (hE2 t ht)
  · right
    right
    left
    obtain ⟨h1, h2⟩ := hlt _ ht
    refine ⟨t - PB, ht, ⟨m, by ring⟩, h.eq_under t ⟨by linarith, by linarith⟩, ?_⟩
    have hloc : G =ᶠ[nhds t] fun y => bandUnderArc σ (y - PB) := by
      filter_upwards [Ioo_mem_nhds (show PB - 3 < t by linarith)
        (show t < PB + 3 by linarith)] with y hy
      exact h.eq_under y ⟨hy.1.le, hy.2.le⟩
    rw [hloc.deriv_eq, deriv_comp_sub_const]
  · right
    right
    right
    have ht' : t ∈ Icc (PB + r) (PB + PA - r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨t - PB, ht, ⟨m, by ring⟩, hE4 t ht', ?_⟩
    have hu : UniqueDiffWithinAt ℝ (Icc (PB + r) (PB + PA - r)) t :=
      uniqueDiffOn_Icc (by linarith) t ht'
    have hA' : DifferentiableAt ℝ (fun y => A (y - PB)) t :=
      ((h.contDiffA.differentiable (by norm_num)).comp (by fun_prop)).differentiableAt
    rw [← hG.differentiableAt.derivWithin hu, ← deriv_comp_sub_const A PB t,
      ← hA'.derivWithin hu]
    exact derivWithin_congr hE4 (hE4 t ht')

/-- The merged curve is injective modulo its period. -/
theorem exists_int_of_eq (h : IsBandMerge S A B PA PB σ G) {s s' : ℝ} (hs : G s = G s') :
    ∃ m : ℤ, s - s' = m * (PA + PB) := by
  obtain ⟨hr0, hr2, hr32⟩ := sqrt_two_bounds
  have hPA := h.lt_periodA
  have hPB := h.lt_periodB
  rcases h.exists_cases s with ⟨t, ht, ⟨m, hm⟩, e, -⟩ | ⟨t, ht, ⟨m, hm⟩, e, -⟩ |
    ⟨t, ht, ⟨m, hm⟩, e, -⟩ | ⟨t, ht, ⟨m, hm⟩, e, -⟩ <;>
  rcases h.exists_cases s' with ⟨t', ht', ⟨m', hm'⟩, e', -⟩ | ⟨t', ht', ⟨m', hm'⟩, e', -⟩ |
    ⟨t', ht', ⟨m', hm'⟩, e', -⟩ | ⟨t', ht', ⟨m', hm'⟩, e', -⟩ <;>
  rw [e, e'] at hs
  · have h0 : t = t' := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hs
    exact ⟨m - m', by rw [hm, hm', h0, Int.cast_sub]; ring⟩
  · exact absurd (hs ▸ h.memB t') (h.bandOverArc_notMem ht)
  · exact absurd hs (bandOverArc_ne_bandUnderArc h.sigma_ne _ _)
  · exact absurd (hs ▸ h.memA t') (h.bandOverArc_notMem ht)
  · exact absurd (hs ▸ h.memB t) (h.bandOverArc_notMem ht')
  · obtain ⟨k, hk⟩ := h.injB t t' hs
    have h0 : t = t' := by
      refine eq_of_sub_eq_int_mul hk ?_
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    exact ⟨m - m', by rw [hm, hm', h0, Int.cast_sub]; ring⟩
  · exact absurd (hs ▸ h.memB t) (h.bandUnderArc_notMem ht')
  · exact absurd hs.symm (h.ne _ _)
  · exact absurd hs.symm (bandOverArc_ne_bandUnderArc h.sigma_ne _ _)
  · exact absurd (hs ▸ h.memB t') (h.bandUnderArc_notMem ht)
  · have h0 : t = t' := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hs
    exact ⟨m - m', by rw [hm, hm', h0, Int.cast_sub]; ring⟩
  · exact absurd (hs ▸ h.memA t') (h.bandUnderArc_notMem ht)
  · exact absurd (hs ▸ h.memA t) (h.bandOverArc_notMem ht')
  · exact absurd hs (h.ne _ _)
  · exact absurd (hs ▸ h.memA t) (h.bandUnderArc_notMem ht')
  · obtain ⟨k, hk⟩ := h.injA t t' hs
    have h0 : t = t' := by
      refine eq_of_sub_eq_int_mul hk ?_
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    exact ⟨m - m', by rw [hm, hm', h0, Int.cast_sub]; ring⟩

/-- The merged curve has nonzero velocity if the two curves have. -/
theorem deriv_ne_zero (h : IsBandMerge S A B PA PB σ G) (hA : ∀ t, deriv A t ≠ 0)
    (hB : ∀ t, deriv B t ≠ 0) (s : ℝ) : deriv G s ≠ 0 := by
  rcases h.exists_cases s with ⟨t, -, -, -, e⟩ | ⟨t, -, -, -, e⟩ | ⟨t, -, -, -, e⟩ |
    ⟨t, -, -, -, e⟩ <;> rw [e]
  · exact deriv_ne_zero_of_apply_zero (contDiff_bandOverArc σ) (fun _ => rfl) t
  · exact hB t
  · exact deriv_ne_zero_of_apply_zero (contDiff_bandUnderArc σ) (fun _ => rfl) t
  · exact hA t

/-- The merged curve misses every part of `S` that the two curves miss. -/
theorem notMem_of_subset (h : IsBandMerge S A B PA PB σ G)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : T ⊆ S) (hA : ∀ t, A t ∉ T)
    (hB : ∀ t, B t ∉ T) (s : ℝ) : G s ∉ T := by
  rcases h.exists_cases s with ⟨t, ht, -, e, -⟩ | ⟨t, -, -, e, -⟩ | ⟨t, ht, -, e, -⟩ |
    ⟨t, -, -, e, -⟩ <;> rw [e]
  · exact fun hmem => h.bandOverArc_notMem ht (hT hmem)
  · exact hB t
  · exact fun hmem => h.bandUnderArc_notMem ht (hT hmem)
  · exact hA t

end IsBandMerge

namespace IsBandMerge

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {A B G : ℝ → EuclideanSpace ℝ (Fin 3)}
  {PA PB σ : ℝ}

/-- A point of the two lines in the cube is a point of `A` or of `B`. -/
theorem eq_or_eq_of_abs_eq_one (h : IsBandMerge S A B PA PB σ G)
    {p : EuclideanSpace ℝ (Fin 3)} (hz : p 2 = 0) (hy : |p 1| = 1) (hx : |p 0| ≤ 7) :
    p = A (p 0) ∨ p = B (p 0) := by
  have hx' := abs_le.1 hx
  rcases (abs_eq (zero_le_one' ℝ)).1 hy with h1 | h1
  · left
    rw [h.lineA (p 0) ⟨hx'.1, hx'.2⟩]
    ext k
    fin_cases k
    · rfl
    · exact h1
    · exact hz
  · right
    rw [h.lineB (p 0) ⟨hx'.1, hx'.2⟩]
    ext k
    fin_cases k
    · rfl
    · exact h1
    · exact hz

/-- **The points of the merged curve**: the points of the two curves off the segments
`|x| < 3 / 2` of the two lines, and the points of the two arcs. -/
theorem mem_range_iff (h : IsBandMerge S A B PA PB σ G) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ range G ↔
      ((p ∈ range A ∨ p ∈ range B) ∧ ¬ (p 2 = 0 ∧ |p 1| = 1 ∧ |p 0| < 3 / 2)) ∨
      (∃ t ∈ Icc (-(3 / 2) : ℝ) (3 / 2), p = bandOverArc σ t) ∨
      ∃ t ∈ Icc (-(3 / 2) : ℝ) (3 / 2), p = bandUnderArc σ t := by
  obtain ⟨hr0, hr2, hr32⟩ := sqrt_two_bounds
  have hPA := h.lt_periodA
  have hPB := h.lt_periodB
  constructor
  · rintro ⟨s, rfl⟩
    have hcases := h.exists_cases s
    generalize Real.sqrt 2 = r at hr0 hr2 hr32 hcases
    obtain ⟨-, hge, hle, hlt⟩ := sq_bounds_of_sqrt_two hr0 hr2
    rcases hcases with ⟨t, ht, -, e, -⟩ | ⟨t, ⟨ht1, ht2⟩, -, e, -⟩ | ⟨t, ht, -, e, -⟩ |
      ⟨t, ⟨ht1, ht2⟩, -, e, -⟩ <;> rw [e]
    · obtain ⟨h1, h2⟩ := hlt t ht
      exact Or.inr (Or.inl ⟨t, ⟨by linarith, by linarith⟩, rfl⟩)
    · rcases le_or_gt t (3 / 2) with h3 | h3
      · refine Or.inr (Or.inl ⟨t, ⟨by linarith, h3⟩, ?_⟩)
        rw [bandOverArc_of_nonneg σ (by linarith) (hge t ht1),
          h.lineB t ⟨by linarith, by linarith⟩]
      rcases lt_or_ge t (PB - 3 / 2) with h4 | h4
      · refine Or.inl ⟨Or.inr ⟨t, rfl⟩, fun hseg => ?_⟩
        obtain ⟨hz, hy, hx⟩ := hseg
        have hx' := abs_lt.1 hx
        rcases h.eq_or_eq_of_abs_eq_one hz hy (by linarith) with h5 | h5
        · exact h.ne _ _ h5.symm
        · obtain ⟨k, hk⟩ := h.injB _ _ h5
          have h6 : t = B t 0 := by
            refine eq_of_sub_eq_int_mul hk ?_
            rw [abs_lt]
            constructor <;> linarith
          linarith
      · refine Or.inr (Or.inr ⟨t - PB, ⟨by linarith, by linarith⟩, ?_⟩)
        rw [bandUnderArc_of_nonpos σ (by linarith) (hle _ (by linarith)),
          ← h.lineB (t - PB) ⟨by linarith, by linarith⟩]
        exact (h.periodicB.sub_eq t).symm
    · obtain ⟨h1, h2⟩ := hlt t ht
      exact Or.inr (Or.inr ⟨t, ⟨by linarith, by linarith⟩, rfl⟩)
    · rcases le_or_gt t (3 / 2) with h3 | h3
      · refine Or.inr (Or.inr ⟨t, ⟨by linarith, h3⟩, ?_⟩)
        rw [bandUnderArc_of_nonneg σ (by linarith) (hge t ht1),
          h.lineA t ⟨by linarith, by linarith⟩]
      rcases lt_or_ge t (PA - 3 / 2) with h4 | h4
      · refine Or.inl ⟨Or.inl ⟨t, rfl⟩, fun hseg => ?_⟩
        obtain ⟨hz, hy, hx⟩ := hseg
        have hx' := abs_lt.1 hx
        rcases h.eq_or_eq_of_abs_eq_one hz hy (by linarith) with h5 | h5
        · obtain ⟨k, hk⟩ := h.injA _ _ h5
          have h6 : t = A t 0 := by
            refine eq_of_sub_eq_int_mul hk ?_
            rw [abs_lt]
            constructor <;> linarith
          linarith
        · exact h.ne _ _ h5
      · refine Or.inr (Or.inl ⟨t - PA, ⟨by linarith, by linarith⟩, ?_⟩)
        rw [bandOverArc_of_nonpos σ (by linarith) (hle _ (by linarith)),
          ← h.lineA (t - PA) ⟨by linarith, by linarith⟩]
        exact (h.periodicA.sub_eq t).symm
  · rintro (⟨hAB, hseg⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · rcases hAB with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ioc (by linarith : 0 < PA) s (-(3 / 2))
        rw [zsmul_eq_mul] at hm
        rw [← (h.periodicA.int_mul m).sub_eq s] at hseg ⊢
        generalize s - m * PA = y at hm hseg
        obtain ⟨hy1, hy2⟩ := hm
        rcases lt_or_ge y (3 / 2) with h3 | h3
        · exfalso
          rw [h.lineA y ⟨by linarith, by linarith⟩] at hseg
          refine hseg ⟨rfl, ?_, ?_⟩
          · exact abs_one
          · exact abs_lt.2 ⟨hy1, h3⟩
        · refine ⟨PB + y, ?_⟩
          rw [h.eq_loopA (PB + y) ⟨by linarith, by linarith⟩, add_sub_cancel_left]
      · obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ioc (by linarith : 0 < PB) s (-(3 / 2))
        rw [zsmul_eq_mul] at hm
        rw [← (h.periodicB.int_mul m).sub_eq s] at hseg ⊢
        generalize s - m * PB = y at hm hseg
        obtain ⟨hy1, hy2⟩ := hm
        rcases lt_or_ge y (3 / 2) with h3 | h3
        · exfalso
          rw [h.lineB y ⟨by linarith, by linarith⟩] at hseg
          refine hseg ⟨rfl, ?_, ?_⟩
          · change |(-1 : ℝ)| = 1
            rw [abs_neg, abs_one]
          · exact abs_lt.2 ⟨hy1, h3⟩
        · exact ⟨y, h.eq_loopB y ⟨h3, by linarith⟩⟩
    · exact ⟨t, h.eq_over t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · refine ⟨PB + t, ?_⟩
      rw [h.eq_under (PB + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel_left]

end IsBandMerge

namespace IsBandMerge

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {A B G G' : ℝ → EuclideanSpace ℝ (Fin 3)}
  {PA PB σ σ' : ℝ}

/-- Two merged curves of the same two curves, for two twists, agree except on the parts
`t² < 2` of the arcs. -/
theorem eq_or_mem_arcs (h : IsBandMerge S A B PA PB σ G) (h' : IsBandMerge S A B PA PB σ' G')
    (s : ℝ) : G s = G' s ∨ (∃ t, t * t < 2 ∧ G s = bandOverArc σ t) ∨
      ∃ t, t * t < 2 ∧ G s = bandUnderArc σ t := by
  rcases h.exists_cases s with ⟨t, ht, -, e, -⟩ | ⟨t, ht, ⟨m, rfl⟩, e, -⟩ | ⟨t, ht, -, e, -⟩ |
    ⟨t, ht, ⟨m, rfl⟩, e, -⟩
  · exact Or.inr (Or.inl ⟨t, ht, e⟩)
  · left
    rw [e, h'.apply_add_int_mul, h'.eqOn_loopB t ht]
  · exact Or.inr (Or.inr ⟨t, ht, e⟩)
  · left
    rw [e, h'.apply_add_int_mul,
      h'.eqOn_loopA (PB + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel_left]

end IsBandMerge

variable {n : ℕ}

/-- A component of a link that runs along a line for the parameters `a + c t`, `t ∈ [-7, 7]`,
does so in less than one period. -/
private theorem fourteen_mul_lt_two_pi {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n}
    {a c y : ℝ} (hc : 0 < c) (h : ∀ t ∈ Icc (-7 : ℝ) 7, L i (a + c * t) = !₂[t, y, 0]) :
    14 * c < 2 * Real.pi := by
  by_contra hcon
  rw [not_lt] at hcon
  have hq : 2 * Real.pi / c ≤ 14 := by
    rw [div_le_iff₀ hc]
    linarith
  have hq0 : 0 < 2 * Real.pi / c := div_pos (by linarith [Real.pi_pos]) hc
  have h1 := h (-7) ⟨le_refl _, by norm_num⟩
  have h2 := h (-7 + 2 * Real.pi / c) ⟨by linarith, by linarith⟩
  have h3 : a + c * (-7 + 2 * Real.pi / c) = a + c * (-7) + 2 * Real.pi := by
    field_simp
    ring
  rw [h3, L.periodic i, h1] at h2
  have h4 : (-7 : ℝ) = -7 + 2 * Real.pi / c :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h2
  linarith

/-- The velocity of a component of a link reparametrized with the speed `c`. -/
theorem Link.deriv_comp_affine (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (a c t : ℝ) : deriv (fun t : ℝ => L i (a + c * t)) t = c • deriv (L i) (a + c * t) := by
  have h1 : HasDerivAt (L i) (deriv (L i) (a + c * t)) (a + c * t) :=
    ((L.contDiff i).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => a + c * t) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add a
  exact (h1.scomp t h2).deriv

/-- The velocity of a component of a link is periodic. -/
theorem Link.deriv_add_int_mul (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (u : ℝ) (m : ℤ) : deriv (L i) (u + m * (2 * Real.pi)) = deriv (L i) u := by
  have hL : L i = fun y => L i (y + m * (2 * Real.pi)) :=
    funext fun y => ((L.periodic i).int_mul m y).symm
  conv_rhs => rw [hL]
  rw [deriv_comp_add_const]

/-- **The merged curve of a link in band position.**  If the components `i ≠ j` of the link `L`
run along the lines `y = 1` and `y = -1` of the band position with the speeds `1 / c` and
`1 / d`, then for every `σ ≠ 0` with `|σ| ≤ 1` their reparametrizations with unit speed along the
lines have a merged curve through the half-twisted band with twist `σ`. -/
theorem IsBandPosition.exists_isBandMerge {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin n} (hpos : IsBandPosition L F i j)
    (hij : i ≠ j) {a c b d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hA : ∀ t ∈ Icc (-7 : ℝ) 7, L i (a + c * t) = !₂[t, 1, 0])
    (hB : ∀ t ∈ Icc (-7 : ℝ) 7, L j (b + d * t) = !₂[t, -1, 0]) {σ : ℝ} (hσ0 : σ ≠ 0)
    (hσ1 : |σ| ≤ 1) :
    ∃ G : ℝ → EuclideanSpace ℝ (Fin 3), IsBandMerge L.carrier (fun t => L i (a + c * t))
      (fun t => L j (b + d * t)) (2 * Real.pi / c) (2 * Real.pi / d) σ G := by
  have hπ := Real.pi_pos
  have hc14 : 14 * c < 2 * Real.pi := fourteen_mul_lt_two_pi hc hA
  have hd14 : 14 * d < 2 * Real.pi := fourteen_mul_lt_two_pi hd hB
  obtain ⟨PA, hPAdef⟩ : ∃ PA : ℝ, PA = 2 * Real.pi / c := ⟨_, rfl⟩
  obtain ⟨PB, hPBdef⟩ : ∃ PB : ℝ, PB = 2 * Real.pi / d := ⟨_, rfl⟩
  rw [← hPAdef, ← hPBdef]
  have hPA : 14 < PA := by
    rw [hPAdef, lt_div_iff₀ hc]
    linarith
  have hPB : 14 < PB := by
    rw [hPBdef, lt_div_iff₀ hd]
    linarith
  have hcPA : c * PA = 2 * Real.pi := by
    rw [hPAdef]
    field_simp
  have hdPB : d * PB = 2 * Real.pi := by
    rw [hPBdef]
    field_simp
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → EuclideanSpace ℝ (Fin 3), A = fun t => L i (a + c * t) :=
    ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ → EuclideanSpace ℝ (Fin 3), B = fun t => L j (b + d * t) :=
    ⟨_, rfl⟩
  rw [← hAdef, ← hBdef]
  have hAt : ∀ t, A t = L i (a + c * t) := fun t => by rw [hAdef]
  have hBt : ∀ t, B t = L j (b + d * t) := fun t => by rw [hBdef]
  have hAs : ContDiff ℝ ∞ A := by
    rw [hAdef]
    exact (L.contDiff i).comp (by fun_prop)
  have hBs : ContDiff ℝ ∞ B := by
    rw [hBdef]
    exact (L.contDiff j).comp (by fun_prop)
  have hAper : Function.Periodic A PA := by
    intro t
    rw [hAt, hAt, show a + c * (t + PA) = a + c * t + 2 * Real.pi by rw [mul_add, hcPA, add_assoc],
      L.periodic i]
  have hBper : Function.Periodic B PB := by
    intro t
    rw [hBt, hBt, show b + d * (t + PB) = b + d * t + 2 * Real.pi by rw [mul_add, hdPB, add_assoc],
      L.periodic j]
  have hAinj : ∀ s t, A s = A t → ∃ m : ℤ, s - t = m * PA := by
    intro s t h
    rw [hAt, hAt] at h
    obtain ⟨-, m, hm⟩ := L.injective h
    refine ⟨m, mul_left_cancel₀ hc.ne' ?_⟩
    rw [← hcPA] at hm
    linarith
  have hBinj : ∀ s t, B s = B t → ∃ m : ℤ, s - t = m * PB := by
    intro s t h
    rw [hBt, hBt] at h
    obtain ⟨-, m, hm⟩ := L.injective h
    refine ⟨m, mul_left_cancel₀ hd.ne' ?_⟩
    rw [← hdPB] at hm
    linarith
  have hAB : ∀ s t, A s ≠ B t := by
    intro s t h
    rw [hAt, hBt] at h
    exact hij (L.injective h).1
  have hAL : ∀ t, A t ∈ L.carrier := fun t => by
    rw [hAt]
    exact mem_iUnion.2 ⟨i, _, rfl⟩
  have hBL : ∀ t, B t ∈ L.carrier := fun t => by
    rw [hBt]
    exact mem_iUnion.2 ⟨j, _, rfl⟩
  have hAline : ∀ t ∈ Icc (-7 : ℝ) 7, A t = !₂[t, 1, 0] := fun t ht => by
    rw [hAt]
    exact hA t ht
  have hBline : ∀ t ∈ Icc (-7 : ℝ) 7, B t = !₂[t, -1, 0] := fun t ht => by
    rw [hBt]
    exact hB t ht
  have habs : ∀ p ∈ L.carrier, (∀ k, |p k| ≤ 7) → |p 1| = 1 := by
    intro p hpL hp7
    have hmem : p ∈ L.carrier ∩ {p | ∀ k, |p k| ≤ 7} := ⟨hpL, hp7⟩
    rw [hpos.carrier] at hmem
    exact hmem.2.1
  have hwoA : ∀ t ∈ Icc (-3 : ℝ) (-(3 / 2)), bandOverArc σ t = A t := fun t ht => by
    rw [bandOverArc_of_nonpos σ (by linarith [ht.2]) (by nlinarith [ht.1, ht.2]),
      hAline t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hwoB : ∀ t ∈ Icc (3 / 2 : ℝ) 3, bandOverArc σ t = B t := fun t ht => by
    rw [bandOverArc_of_nonneg σ (by linarith [ht.1]) (by nlinarith [ht.1, ht.2]),
      hBline t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hwuB : ∀ t ∈ Icc (-3 : ℝ) (-(3 / 2)), bandUnderArc σ t = B t := fun t ht => by
    rw [bandUnderArc_of_nonpos σ (by linarith [ht.2]) (by nlinarith [ht.1, ht.2]),
      hBline t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hwuA : ∀ t ∈ Icc (3 / 2 : ℝ) 3, bandUnderArc σ t = A t := fun t ht => by
    rw [bandUnderArc_of_nonneg σ (by linarith [ht.1]) (by nlinarith [ht.1, ht.2]),
      hAline t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  obtain ⟨G, hGs, hGper, hw1, hw2, hw3, hw4⟩ := exists_contDiff_periodic_merged hAs hBs
    (contDiff_bandOverArc σ) (contDiff_bandUnderArc σ) (by linarith : 6 < PA)
    (by linarith : 6 < PB) hAper hBper hwoA hwoB hwuB hwuA
  exact ⟨G, hPA, hPB, hAs, hBs, hGs, hAper, hBper, hGper, hAline, hBline, hAinj, hBinj, hAB,
    hAL, hBL, habs, hσ0, hσ1, hw1, hw2, hw3, hw4⟩

/-- The link `K` is the link `L` with the components `i` and `j` merged through the
half-twisted band with twist `σ`.  The components of `K` after the first are the components
`e k` of `L`, which are those other than `i` and `j`.  The first component of `K`, in the
parameter `v t`, is the merged curve of `t ↦ L i (a + c t)` and `t ↦ L j (b + d t)`, the
reparametrizations of the two components with unit speed along the lines `y = 1` and `y = -1`:
it runs along the arc `Knot.bandOverArc σ`, once around the component `j`, along the arc
`Knot.bandUnderArc σ`, and once around the component `i`. -/
structure IsBandLink (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)) (i j : Fin (n + 2))
    (e : Fin n → Fin (n + 2)) (a c b d v σ : ℝ)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) : Prop where
  /-- The speed of the component `i` along its line is positive. -/
  pos_left : 0 < c
  /-- The speed of the component `j` along its line is positive. -/
  pos_right : 0 < d
  /-- The speed of the merged component is positive. -/
  pos : 0 < v
  /-- The merged component needs the time of the two components. -/
  mul_add : v * (2 * Real.pi / c + 2 * Real.pi / d) = 2 * Real.pi
  /-- The other components are listed without repetition. -/
  injective : Function.Injective e
  /-- The other components are those different from `i` and `j`. -/
  mem_range : ∀ k, k ≠ i ∧ k ≠ j ↔ k ∈ range e
  /-- The components of `K` after the first are the other components of `L`. -/
  succ : ∀ k s, K k.succ s = L (e k) s
  /-- The first component of `K` is the merged curve. -/
  merge : IsBandMerge L.carrier (fun t => L i (a + c * t)) (fun t => L j (b + d * t))
    (2 * Real.pi / c) (2 * Real.pi / d) σ fun t => K 0 (v * t)

/-- **The links of the half-twisted bands.**  Let the link `L` be in band position for the
components `i ≠ j`.  Then for every `σ ≠ 0` with `|σ| ≤ 1` there is a link with one component
less in which the two components are merged through the half-twisted band with twist `σ`, with
the same parameters for all `σ`. -/
theorem IsBandPosition.exists_isBandLink {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin (n + 2)} (hpos : IsBandPosition L F i j)
    (hij : i ≠ j) :
    ∃ (e : Fin n → Fin (n + 2)) (a c b d v : ℝ), ∀ σ : ℝ, σ ≠ 0 → |σ| ≤ 1 →
      ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), IsBandLink L i j e a c b d v σ K := by
  obtain ⟨a, c, hc, hA⟩ := hpos.upper
  obtain ⟨b, d, hd, hB⟩ := hpos.lower
  have hπ := Real.pi_pos
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = 2 * Real.pi / c + 2 * Real.pi / d := ⟨_, rfl⟩
  have hP : 0 < P := by
    rw [hPdef]
    positivity
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = 2 * Real.pi / P := ⟨_, rfl⟩
  have hv : 0 < v := by
    rw [hvdef]
    positivity
  have hvP : v * P = 2 * Real.pi := by
    rw [hvdef]
    field_simp
  -- the other components
  have hcard : ({i, j}ᶜ : Finset (Fin (n + 2))).card = n := by
    rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]
    rfl
  obtain ⟨e, hedef⟩ : ∃ e : Fin n → Fin (n + 2),
    e = ({i, j}ᶜ : Finset (Fin (n + 2))).orderEmbOfFin hcard := ⟨_, rfl⟩
  have he : Function.Injective e := by
    rw [hedef]
    exact (Finset.orderEmbOfFin _ hcard).injective
  have hrange : ∀ k, k ≠ i ∧ k ≠ j ↔ k ∈ range e := by
    intro k
    rw [hedef, Finset.range_orderEmbOfFin, Finset.coe_compl, Finset.coe_pair, mem_compl_iff,
      mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨e, a, c, b, d, v, fun σ hσ0 hσ1 => ?_⟩
  -- the merged curve
  obtain ⟨G, hG⟩ := hpos.exists_isBandMerge hij hc hd hA hB hσ0 hσ1
  have hGper : Function.Periodic G P := by
    rw [hPdef]
    exact hG.periodic
  have hGd : ∀ t, deriv G t ≠ 0 := hG.deriv_ne_zero
    (fun t => by
      rw [L.deriv_comp_affine]
      exact smul_ne_zero hc.ne' (L.deriv_ne_zero i _))
    (fun t => by
      rw [L.deriv_comp_affine]
      exact smul_ne_zero hd.ne' (L.deriv_ne_zero j _))
  have hGinj : ∀ s t, G s = G t → ∃ m : ℤ, s - t = m * P := fun s t h => by
    rw [hPdef]
    exact hG.exists_int_of_eq h
  have hGe : ∀ s k t, G s ≠ L (e k) t := by
    intro s k t h
    have hek := (hrange (e k)).2 ⟨k, rfl⟩
    refine hG.notMem_of_subset (T := range (L (e k))) ?_ ?_ ?_ s ⟨t, h.symm⟩
    · rintro - ⟨u, rfl⟩
      exact mem_iUnion.2 ⟨e k, u, rfl⟩
    · rintro u ⟨w, hw⟩
      exact hek.1 (L.injective hw).1
    · rintro u ⟨w, hw⟩
      exact hek.2 (L.injective hw).1
  -- the components of the new link
  obtain ⟨γ, hγ0, hγsucc⟩ : ∃ γ : Fin (n + 1) → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ θ, γ 0 θ = G (θ / v)) ∧ ∀ k, γ k.succ = L (e k) :=
    ⟨Fin.cases (fun θ => G (θ / v)) fun k => L (e k), fun _ => rfl, fun _ => rfl⟩
  have hγ0' : γ 0 = fun θ => G (θ / v) := funext hγ0
  have hγs : ∀ k, ContDiff ℝ ∞ (γ k) := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [hγ0']
      exact hG.contDiff.comp (contDiff_id.div_const v)
    · rw [hγsucc]
      exact L.contDiff (e k)
  have hγper : ∀ k, Function.Periodic (γ k) (2 * Real.pi) := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · intro θ
      rw [hγ0, hγ0, add_div, show 2 * Real.pi / v = P by rw [← hvP]; field_simp, hGper]
    · rw [hγsucc]
      exact L.periodic (e k)
  have hγd : ∀ k t, deriv (γ k) t ≠ 0 := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · intro θ
      have h1 : HasDerivAt G (deriv G (θ / v)) (θ / v) :=
        (hG.contDiff.differentiable (by norm_num)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun θ : ℝ => θ / v) (1 / v) θ := by
        simpa using (hasDerivAt_id θ).div_const v
      have h3 : HasDerivAt (γ 0) ((1 / v) • deriv G (θ / v)) θ := by
        rw [hγ0']
        exact h1.scomp θ h2
      rw [h3.deriv]
      exact smul_ne_zero (one_div_ne_zero hv.ne') (hGd _)
    · rw [hγsucc]
      exact L.deriv_ne_zero (e k)
  have hγinj : ∀ k l s t, γ k s = γ l t → k = l ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
    intro k l
    refine Fin.cases ?_ (fun k => ?_) k <;> refine Fin.cases ?_ (fun l => ?_) l
    · intro s t h
      rw [hγ0, hγ0] at h
      obtain ⟨m, hm⟩ := hGinj _ _ h
      refine ⟨rfl, m, ?_⟩
      have h3 : s - t = v * (s / v - t / v) := by
        field_simp
      rw [h3, hm, ← hvP]
      ring
    · intro s t h
      rw [hγ0, hγsucc] at h
      exact absurd h (hGe _ l t)
    · intro s t h
      rw [hγ0, hγsucc] at h
      exact absurd h.symm (hGe _ k s)
    · intro s t h
      rw [hγsucc, hγsucc] at h
      obtain ⟨h1, h2⟩ := L.injective h
      exact ⟨congrArg Fin.succ (he h1), h2⟩
  refine ⟨Link.ofContDiff γ hγs hγper hγd hγinj, hc, hd, hv, ?_, he, hrange, fun k s => ?_, ?_⟩
  · rw [← hPdef]
    exact hvP
  · change γ k.succ s = L (e k) s
    rw [hγsucc]
  · have hfun : (fun t => Link.ofContDiff γ hγs hγper hγd hγinj 0 (v * t)) = G := by
      funext t
      change γ 0 (v * t) = G t
      rw [hγ0, mul_div_cancel_left₀ _ hv.ne']
    rw [hfun]
    exact hG

/-- The chart of the band position carries the strand `(t, 0, σ hill t)` of the crossing to the
first arc. -/
theorem bandChart_overStrand (σ t : ℝ) : bandChart !₂[t, 0, σ * hill t] = bandOverArc σ t := by
  ext k
  fin_cases k
  · change t + 0 = t
    rw [add_zero]
  · change (0 - t) / smoothAbs (t + 0) = -t / smoothAbs t
    rw [add_zero, zero_sub]
  · rfl

/-- The chart of the band position carries the strand `(0, t, -σ hill t)` of the crossing to
the second arc. -/
theorem bandChart_underStrand (σ t : ℝ) :
    bandChart !₂[0, t, -(σ * hill t)] = bandUnderArc σ t := by
  ext k
  fin_cases k
  · change 0 + t = t
    rw [zero_add]
  · change (t - 0) / smoothAbs (0 + t) = t / smoothAbs t
    rw [zero_add, sub_zero]
  · rfl

/-- The points `|t| ≤ 3` of the first arc lie in the image of the standard ball. -/
theorem bandOverArc_mem_image_standardBall {σ t : ℝ} (hσ : |σ| ≤ 1) (ht : |t| ≤ 3) :
    bandOverArc σ t ∈ bandChart '' standardBall := by
  refine ⟨!₂[t, 0, σ * hill t], fun k => ?_, bandChart_overStrand σ t⟩
  fin_cases k
  · exact ht
  · change |(0 : ℝ)| ≤ 3
    rw [abs_zero]
    norm_num
  · change |σ * hill t| ≤ 3
    rw [abs_mul, abs_of_nonneg (hill_nonneg t)]
    nlinarith [hill_le_one t, hill_nonneg t, abs_nonneg σ]

/-- The points `|t| ≤ 3` of the second arc lie in the image of the standard ball. -/
theorem bandUnderArc_mem_image_standardBall {σ t : ℝ} (hσ : |σ| ≤ 1) (ht : |t| ≤ 3) :
    bandUnderArc σ t ∈ bandChart '' standardBall := by
  refine ⟨!₂[0, t, -(σ * hill t)], fun k => ?_, bandChart_underStrand σ t⟩
  fin_cases k
  · change |(0 : ℝ)| ≤ 3
    rw [abs_zero]
    norm_num
  · exact ht
  · change |-(σ * hill t)| ≤ 3
    rw [abs_neg, abs_mul, abs_of_nonneg (hill_nonneg t)]
    nlinarith [hill_le_one t, hill_nonneg t, abs_nonneg σ]

/-- The segments `|x| < 3 / 2` of the lines `|y| = 1`, `z = 0` lie in the image of the standard
ball. -/
theorem mem_image_standardBall_of_abs_lt {p : EuclideanSpace ℝ (Fin 3)} (hz : p 2 = 0)
    (hy : |p 1| = 1) (hx : |p 0| < 3 / 2) : p ∈ bandChart '' standardBall := by
  refine ⟨bandChartInv p, fun k => ?_, bandChart_bandChartInv p⟩
  have hk := smoothAbs_le (p 0)
  have hk0 := smoothAbs_pos (p 0)
  have hx' := abs_lt.1 hx
  have hm : |p 1 * smoothAbs (p 0)| ≤ 5 / 2 := by
    rw [abs_mul, hy, one_mul, abs_of_pos hk0]
    linarith
  have hm' := abs_le.1 hm
  fin_cases k
  · change |(p 0 - p 1 * smoothAbs (p 0)) / 2| ≤ 3
    rw [abs_le]
    constructor <;> linarith
  · change |(p 0 + p 1 * smoothAbs (p 0)) / 2| ≤ 3
    rw [abs_le]
    constructor <;> linarith
  · change |p 2| ≤ 3
    rw [hz, abs_zero]
    norm_num

namespace IsBandLink

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)} {i j : Fin (n + 2)}
  {e : Fin n → Fin (n + 2)} {a c b d v σ σ' : ℝ}
  {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}

/-- **The points of the link of a half-twisted band**: the points of `L` off the two segments
`|x| < 3 / 2` of the lines, and the points of the two arcs. -/
theorem mem_carrier_iff (h : IsBandLink L i j e a c b d v σ K) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ K.carrier ↔ (p ∈ L.carrier ∧ ¬ (p 2 = 0 ∧ |p 1| = 1 ∧ |p 0| < 3 / 2)) ∨
      (∃ t ∈ Icc (-(3 / 2) : ℝ) (3 / 2), p = bandOverArc σ t) ∨
      ∃ t ∈ Icc (-(3 / 2) : ℝ) (3 / 2), p = bandUnderArc σ t := by
  have hG := h.merge
  have hv := h.pos
  have hcar : p ∈ K.carrier ↔ p ∈ range (fun t => K 0 (v * t)) ∨ ∃ k s, L (e k) s = p := by
    constructor
    · intro hp
      obtain ⟨k, s, rfl⟩ : ∃ k s, K k s = p := by
        simpa [Link.carrier] using hp
      induction k using Fin.cases with
      | zero =>
        refine Or.inl ⟨s / v, ?_⟩
        change K 0 (v * (s / v)) = K 0 s
        rw [mul_div_cancel₀ _ hv.ne']
      | succ k => exact Or.inr ⟨k, s, (h.succ k s).symm⟩
    · rintro (⟨t, rfl⟩ | ⟨k, s, rfl⟩)
      · exact mem_iUnion.2 ⟨0, v * t, rfl⟩
      · exact mem_iUnion.2 ⟨k.succ, s, h.succ k s⟩
  rw [hcar, hG.mem_range_iff]
  constructor
  · rintro ((⟨hAB, hseg⟩ | harcs) | ⟨k, s, rfl⟩)
    · refine Or.inl ⟨?_, hseg⟩
      rcases hAB with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact mem_iUnion.2 ⟨i, a + c * s, rfl⟩
      · exact mem_iUnion.2 ⟨j, b + d * s, rfl⟩
    · exact Or.inr harcs
    · refine Or.inl ⟨mem_iUnion.2 ⟨e k, s, rfl⟩, fun hseg => ?_⟩
      obtain ⟨hz, hy, hx⟩ := hseg
      have hek := (h.mem_range (e k)).2 ⟨k, rfl⟩
      rcases hG.eq_or_eq_of_abs_eq_one hz hy (by linarith) with h5 | h5
      · exact hek.1 (L.injective h5).1
      · exact hek.2 (L.injective h5).1
  · rintro (⟨hL, hseg⟩ | harcs)
    · obtain ⟨k, s, rfl⟩ : ∃ k s, L k s = p := by
        simpa [Link.carrier] using hL
      by_cases hki : k = i
      · subst hki
        refine Or.inl (Or.inl ⟨Or.inl ⟨(s - a) / c, ?_⟩, hseg⟩)
        change L k (a + c * ((s - a) / c)) = L k s
        rw [mul_div_cancel₀ _ h.pos_left.ne', add_sub_cancel]
      by_cases hkj : k = j
      · subst hkj
        refine Or.inl (Or.inl ⟨Or.inr ⟨(s - b) / d, ?_⟩, hseg⟩)
        change L k (b + d * ((s - b) / d)) = L k s
        rw [mul_div_cancel₀ _ h.pos_right.ne', add_sub_cancel]
      · obtain ⟨k', rfl⟩ := (h.mem_range k).1 ⟨hki, hkj⟩
        exact Or.inr ⟨k', s, rfl⟩
    · exact Or.inl (Or.inr harcs)

/-- In the image of the standard ball under the chart of the band position, the link of a
half-twisted band is the image of the two strands `(t, 0, σ hill t)` and `(0, t, -σ hill t)`. -/
theorem inter_image_standardBall {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hpos : IsBandPosition L F i j) (h : IsBandLink L i j e a c b d v σ K) :
    K.carrier ∩ bandChart '' standardBall =
      bandChart '' (({p | p 1 = 0 ∧ p 2 = σ * hill (p 0)} ∪
        {p | p 0 = 0 ∧ p 2 = -(σ * hill (p 1))}) ∩ standardBall) := by
  have hG := h.merge
  ext p
  constructor
  · rintro ⟨hpK, q, hq, rfl⟩
    refine ⟨q, ⟨?_, hq⟩, rfl⟩
    have hover : ∀ t, bandChart q = bandOverArc σ t →
        q ∈ {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = σ * hill (p 0)} ∪
          {p | p 0 = 0 ∧ p 2 = -(σ * hill (p 1))} := by
      intro t ht
      rw [← bandChart_overStrand] at ht
      rw [bandChart_injective ht]
      exact Or.inl ⟨rfl, rfl⟩
    have hunder : ∀ t, bandChart q = bandUnderArc σ t →
        q ∈ {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = σ * hill (p 0)} ∪
          {p | p 0 = 0 ∧ p 2 = -(σ * hill (p 1))} := by
      intro t ht
      rw [← bandChart_underStrand] at ht
      rw [bandChart_injective ht]
      exact Or.inr ⟨rfl, rfl⟩
    rcases (h.mem_carrier_iff _).1 hpK with ⟨hL, hseg⟩ | ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · have hmem : bandChart q ∈ L.carrier ∩ bandChart '' standardBall := ⟨hL, q, hq, rfl⟩
      rw [hpos.carrier_inter_image_standardBall] at hmem
      obtain ⟨q', ⟨hq', -⟩, hqq⟩ := hmem
      rw [bandChart_injective hqq] at hq'
      obtain ⟨hz, hy⟩ := mem_smoothingArcs_iff_bandChart.1 hq'
      have hx : 3 / 2 ≤ |bandChart q 0| := by
        by_contra hcon
        exact hseg ⟨hz, hy, not_le.1 hcon⟩
      have hxx : 2 ≤ bandChart q 0 * bandChart q 0 := by
        rw [← abs_mul_abs_self]
        nlinarith
      have hext : ∀ y : ℝ, bandChart q 1 = y → bandChart q = !₂[bandChart q 0, y, 0] := by
        intro y hy'
        ext k
        fin_cases k
        · rfl
        · exact hy'
        · exact hz
      rcases (abs_eq (zero_le_one' ℝ)).1 hy with h1 | h1 <;>
        rcases le_total 0 (bandChart q 0) with h0 | h0
      · exact hunder _ ((hext 1 h1).trans (bandUnderArc_of_nonneg σ h0 hxx).symm)
      · exact hover _ ((hext 1 h1).trans (bandOverArc_of_nonpos σ h0 hxx).symm)
      · exact hover _ ((hext (-1) h1).trans (bandOverArc_of_nonneg σ h0 hxx).symm)
      · exact hunder _ ((hext (-1) h1).trans (bandUnderArc_of_nonpos σ h0 hxx).symm)
    · exact hover t ht
    · exact hunder t ht
  · rintro ⟨q, ⟨hqE, hq⟩, rfl⟩
    refine ⟨?_, q, hq, rfl⟩
    have hq0 := abs_le.1 (hq 0)
    have hq1 := abs_le.1 (hq 1)
    rcases hqE with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · have hq' : q = !₂[q 0, 0, σ * hill (q 0)] := by
        ext k
        fin_cases k
        · rfl
        · exact h1
        · exact h2
      rw [hq', bandChart_overStrand, ← hG.eq_over (q 0) ⟨hq0.1, hq0.2⟩]
      exact mem_iUnion.2 ⟨0, _, rfl⟩
    · have hq' : q = !₂[0, q 1, -(σ * hill (q 1))] := by
        ext k
        fin_cases k
        · exact h0
        · rfl
        · exact h2
      have hu := hG.eq_under (2 * Real.pi / d + q 1) ⟨by linarith, by linarith⟩
      rw [add_sub_cancel_left] at hu
      rw [hq', bandChart_underStrand, ← hu]
      exact mem_iUnion.2 ⟨0, _, rfl⟩

/-- Outside the image of the standard ball under the chart of the band position, the link of a
half-twisted band is the link `L`. -/
theorem diff_image_standardBall (h : IsBandLink L i j e a c b d v σ K) :
    K.carrier \ bandChart '' standardBall = L.carrier \ bandChart '' standardBall := by
  ext p
  constructor
  · rintro ⟨hpK, hpB⟩
    refine ⟨?_, hpB⟩
    rcases (h.mem_carrier_iff p).1 hpK with ⟨hL, -⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact hL
    · refine absurd (bandOverArc_mem_image_standardBall h.merge.sigma_le ?_) hpB
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · refine absurd (bandUnderArc_mem_image_standardBall h.merge.sigma_le ?_) hpB
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
  · rintro ⟨hpL, hpB⟩
    exact ⟨(h.mem_carrier_iff p).2 (Or.inl ⟨hpL, fun hseg =>
      hpB (mem_image_standardBall_of_abs_lt hseg.1 hseg.2.1 hseg.2.2)⟩), hpB⟩

/-- At every common point the link of a half-twisted band has the direction of `L`. -/
theorem exists_deriv_eq_smul (h : IsBandLink L i j e a c b d v σ K) {k : Fin (n + 1)}
    {l : Fin (n + 2)} {s u : ℝ} (hsu : K k s = L l u) :
    ∃ r : ℝ, 0 < r ∧ deriv (K k) s = r • deriv (L l) u := by
  induction k using Fin.cases with
  | zero =>
    have hG := h.merge
    have hv := h.pos
    have hderiv : deriv (K 0) s = (1 / v) • deriv (fun t => K 0 (v * t)) (s / v) := by
      have h1 : HasDerivAt (fun t => K 0 (v * t)) (deriv (fun t => K 0 (v * t)) (s / v))
          (s / v) := (hG.contDiff.differentiable (by norm_num)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun θ : ℝ => θ / v) (1 / v) s := by
        simpa using (hasDerivAt_id s).div_const v
      have h3 := h1.scomp s h2
      have hK0 : ((fun t => K 0 (v * t)) ∘ fun θ : ℝ => θ / v) = K 0 := funext fun θ => by
        rw [Function.comp_apply, mul_div_cancel₀ _ hv.ne']
      rw [hK0] at h3
      exact h3.deriv
    have hval : K 0 s = K 0 (v * (s / v)) := by
      rw [mul_div_cancel₀ _ hv.ne']
    have hLmem : L l u ∈ L.carrier := mem_iUnion.2 ⟨l, u, rfl⟩
    rw [hderiv]
    rw [hval] at hsu
    rcases hG.exists_cases (s / v) with ⟨t, ht, -, e1, -⟩ | ⟨t, -, -, e1, e2⟩ |
      ⟨t, ht, -, e1, -⟩ | ⟨t, -, -, e1, e2⟩
    · rw [e1] at hsu
      exact absurd (hsu ▸ hLmem) (hG.bandOverArc_notMem ht)
    · rw [e1] at hsu
      obtain ⟨rfl, m, hm⟩ := L.injective hsu
      refine ⟨d / v, div_pos h.pos_right hv, ?_⟩
      rw [e2, L.deriv_comp_affine, show b + d * t = u + m * (2 * Real.pi) by linarith,
        L.deriv_add_int_mul, smul_smul, one_div_mul_eq_div]
    · rw [e1] at hsu
      exact absurd (hsu ▸ hLmem) (hG.bandUnderArc_notMem ht)
    · rw [e1] at hsu
      obtain ⟨rfl, m, hm⟩ := L.injective hsu
      refine ⟨c / v, div_pos h.pos_left hv, ?_⟩
      rw [e2, L.deriv_comp_affine, show a + c * t = u + m * (2 * Real.pi) by linarith,
        L.deriv_add_int_mul, smul_smul, one_div_mul_eq_div]
  | succ k =>
    have hK : K k.succ = L (e k) := funext (h.succ k)
    rw [hK] at hsu ⊢
    obtain ⟨rfl, m, hm⟩ := L.injective hsu
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul, show s = u + m * (2 * Real.pi) by linarith, L.deriv_add_int_mul]

/-- The links of two half-twisted bands have the same parametrization outside the image of the
standard ball under the chart of the band position. -/
theorem eq_of_notMem (h : IsBandLink L i j e a c b d v σ K)
    (h' : IsBandLink L i j e a c b d v σ' K') {k : Fin (n + 1)} {s : ℝ}
    (hs : K k s ∉ bandChart '' standardBall) : K' k s = K k s := by
  induction k using Fin.cases with
  | zero =>
    have hG := h.merge
    have hv := h.pos
    have hs' : s = v * (s / v) := (mul_div_cancel₀ _ hv.ne').symm
    have h3 : ∀ t : ℝ, t * t < 2 → |t| ≤ 3 := by
      intro t ht
      rw [abs_le]
      constructor <;> nlinarith
    rw [hs'] at hs ⊢
    rcases hG.eq_or_mem_arcs h'.merge (s / v) with h1 | ⟨t, ht, h1⟩ | ⟨t, ht, h1⟩
    · exact h1.symm
    · exact absurd (h1 ▸ bandOverArc_mem_image_standardBall hG.sigma_le (h3 t ht)) hs
    · exact absurd (h1 ▸ bandUnderArc_mem_image_standardBall hG.sigma_le (h3 t ht)) hs
  | succ k => rw [h.succ, h'.succ]

end IsBandLink

end Knot
