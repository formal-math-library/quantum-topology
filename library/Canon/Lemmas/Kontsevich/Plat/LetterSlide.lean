/-
The holonomy of the two slides of a letter of a braid word in hierarchical position.
-/
import Canon.Lemmas.Kontsevich.Plat.Slide
import Canon.Lemmas.Kontsevich.Plat.LetterTurn

/-!
# The slides of a letter in hierarchical position

In the lowest third of the heights of a letter `(p, b)` of a braid word the strand at the place
`p` slides along the real axis from `x p` to `x (p + 1) - 2 δ p`, and in the highest third the
strand that has turned to the left slides back from `x (p + 1) - 2 δ p` to `x p`
(`Kontsevich.Plat.letterMove`); all other strands stand at their places.  For the hierarchical
parameters `x j = ε ^ (N - 1 - j)`, `δ p = ε ^ (N - p)` the places before `p` form a cluster at
the origin, much smaller than `x p`, and the places after `p + 1` are much further away than
`x (p + 1)`.  So the holonomy of a slide is asymptotically equal, as `ε → 0`, to the holonomy of
the three-point connection: the associator of the sum `C_p` of the scaled chords from the
cluster and of the scaled chord of the pair, between the exponentials of `log ε` times `C_p` and
of `log (2 ε ^ 2)` times the chord of the pair.

## Main statements

* `Kontsevich.Plat.asympEq_slabHol_hier_slide_up`,
  `Kontsevich.Plat.asympEq_slabHol_hier_slide_down`: the holonomy of a slab in which the strand
  at the place `p` slides between `x p` and `x (p + 1) - 2 δ p`, the others standing at their
  places.
* `Kontsevich.Plat.asympEq_slabHol_letter_slide_up`,
  `Kontsevich.Plat.asympEq_slabHol_letter_slide_down`: the holonomies of the lowest and of the
  highest third of a letter.
-/

open MeasureTheory Set Filter Topology KZAssociator StrandChord StrandChord.ChordAlgebra
  StrandChord.CompletedChordAlgebra Braid

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance

section Hier

variable {N : ℕ}

/-- A hierarchical base point is at most `ε` times any later one. -/
theorem hierBase_le_mul_hierBase_of_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k j : Fin N}
    (h : k < j) : hierBase N ε k ≤ ε * hierBase N ε j := by
  have hkj : k.val < j.val := h
  rw [hierBase_eq_pow_mul ε h.le]
  refine mul_le_mul_of_nonneg_right ?_ (hierBase_pos hε _).le
  calc ε ^ (j.val - k.val) ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 (by omega)
    _ = ε := pow_one ε

variable (p : Fin (N - 1))

/-- The base point of the lower place of a letter is `ε` times that of its upper place. -/
private theorem hierBase_lowerPlace (ε : ℝ) :
    hierBase N ε (lowerPlace p) = ε * hierBase N ε (upperPlace p) :=
  hierBase_eq_mul_succ ε p

/-- The radius of a letter is `ε ^ 2` times the base point of its upper place. -/
private theorem hierRadius_upperPlace (ε : ℝ) :
    hierRadius N ε p = ε ^ 2 * hierBase N ε (upperPlace p) :=
  hierRadius_eq_mul_succ ε p

/-- The cluster of the places before `p` lies within `x p` less the margin `(1 - ε) x p`. -/
private theorem eventually_cluster_le {j : Fin N} (hj : j < lowerPlace p) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, hierBase N ε j + (1 - ε) * hierBase N ε (lowerPlace p) ≤
      hierBase N ε (lowerPlace p) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have h1 := hierBase_le_mul_hierBase_of_lt hε.1 (by linarith [hε.2]) hj
  linarith

/-- The cluster of the places before `p` is negligible against the margin `(1 - ε) x p`. -/
private theorem cluster_mem_negligible {j : Fin N} (hj : j < lowerPlace p) :
    (fun ε : ℝ => (((hierBase N ε j - 0) / ((1 - ε) * hierBase N ε (lowerPlace p)) : ℝ) : ℂ)) ∈
      negligible := by
  refine mem_negligible_of_le (α := 1) (C := 2) one_pos ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hx : 0 < hierBase N ε (lowerPlace p) := hierBase_pos hε0 _
  have hj0 : 0 < hierBase N ε j := hierBase_pos hε0 _
  have hden : 0 < (1 - ε) * hierBase N ε (lowerPlace p) := mul_pos (by linarith [hε.2]) hx
  have h1 := hierBase_le_mul_hierBase_of_lt hε0 (by linarith [hε.2]) hj
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hden.le), Real.rpow_one,
    div_le_iff₀ hden]
  nlinarith [mul_pos hε0 hx, hε.2]

/-- The places after `p + 1` lie beyond the end of the slide plus the margin
`(1 / ε - 1) x (p + 1)`. -/
private theorem eventually_outer_le {k : Fin N} (hk : upperPlace p < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, hierBase N ε (upperPlace p) - 2 * hierRadius N ε p +
      hierBase N ε (upperPlace p) * (1 / ε - 1) ≤ hierBase N ε k := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have hε0 : 0 < ε := hε.1
  have h1 := hierBase_le_mul_hierBase_of_lt hε0 (by linarith [hε.2]) hk
  have h2 : hierBase N ε (upperPlace p) / ε ≤ hierBase N ε k := by
    rw [div_le_iff₀ hε0]
    linarith
  have h3 : 0 < hierRadius N ε p := hierRadius_pos hε0 p
  have e : hierBase N ε (upperPlace p) * (1 / ε - 1) =
      hierBase N ε (upperPlace p) / ε - hierBase N ε (upperPlace p) := by ring
  rw [e]
  linarith

/-- The length of the slide is negligible against the margin `(1 / ε - 1) x (p + 1)`. -/
private theorem length_mem_negligible :
    (fun ε : ℝ => (((hierBase N ε (upperPlace p) - 2 * hierRadius N ε p -
      hierBase N ε (lowerPlace p)) / (hierBase N ε (upperPlace p) * (1 / ε - 1)) : ℝ) : ℂ)) ∈
      negligible := by
  refine mem_negligible_of_le (α := 1) (C := 2) one_pos ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hX : 0 < hierBase N ε (upperPlace p) := hierBase_pos hε0 _
  have hinv : 2 < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    linarith [hε.2]
  have hden : 0 < hierBase N ε (upperPlace p) * (1 / ε - 1) := mul_pos hX (by linarith)
  have hE : 0 < ε ^ 2 := pow_pos hε0 2
  have hsq : ε ^ 2 < 1 / 4 := by nlinarith [hε.2]
  have hnum : 0 ≤ hierBase N ε (upperPlace p) - 2 * hierRadius N ε p -
      hierBase N ε (lowerPlace p) := by
    rw [hierRadius_upperPlace, hierBase_lowerPlace]
    nlinarith [hε.2]
  have e : ε * (hierBase N ε (upperPlace p) * (1 / ε - 1)) =
      hierBase N ε (upperPlace p) - ε * hierBase N ε (upperPlace p) := by
    field_simp
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnum hden.le), Real.rpow_one,
    div_le_iff₀ hden, mul_assoc, e, hierRadius_upperPlace, hierBase_lowerPlace]
  nlinarith [mul_pos hE hX, mul_pos hε0 hX, hε.2]

/-- The margins are positive, the start of the slide is beyond the margin of the cluster, and
its end is short of the place `p + 1`. -/
private theorem eventually_margins :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (1 - ε) * hierBase N ε (lowerPlace p) ∧
      0 < hierBase N ε (upperPlace p) * (1 / ε - 1) ∧
      0 + (1 - ε) * hierBase N ε (lowerPlace p) ≤ hierBase N ε (lowerPlace p) ∧
      hierBase N ε (upperPlace p) - 2 * hierRadius N ε p < hierBase N ε (upperPlace p) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hX : 0 < hierBase N ε (upperPlace p) := hierBase_pos hε0 _
  have hx : 0 < hierBase N ε (lowerPlace p) := hierBase_pos hε0 _
  have hinv : 2 < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    linarith [hε.2]
  refine ⟨mul_pos (by linarith [hε.2]) hx, mul_pos hX (by linarith), ?_, ?_⟩
  · nlinarith
  · linarith [hierRadius_pos hε0 p]

/-- The start of the slide, relative to the place `p + 1`, is `ε`. -/
private theorem eventually_start :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (ε : ℂ) =
      (((hierBase N ε (lowerPlace p) - 0) / (hierBase N ε (upperPlace p) - 0) : ℝ) : ℂ) := by
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  have hX : hierBase N ε (upperPlace p) ≠ 0 := (hierBase_pos hε0 _).ne'
  rw [hierBase_lowerPlace, sub_zero, sub_zero, mul_div_assoc, div_self hX, mul_one]

/-- The end of the slide is at the distance `2 ε ^ 2`, relative to the place `p + 1`, from that
place. -/
private theorem eventually_end :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * (ε : ℂ) ^ 2 =
      (((hierBase N ε (upperPlace p) - (hierBase N ε (upperPlace p) - 2 * hierRadius N ε p)) /
        (hierBase N ε (upperPlace p) - 0) : ℝ) : ℂ) := by
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  have hX : hierBase N ε (upperPlace p) ≠ 0 := (hierBase_pos hε0 _).ne'
  have e : (hierBase N ε (upperPlace p) - (hierBase N ε (upperPlace p) - 2 * hierRadius N ε p)) /
      (hierBase N ε (upperPlace p) - 0) = 2 * ε ^ 2 := by
    rw [hierRadius_upperPlace]
    field_simp
    ring
  rw [e]
  push_cast
  ring

end Hier

/-- The scale `ε` is a negligible function of `ε`. -/
private theorem ofReal_mem_negligible : (fun ε : ℝ => (ε : ℂ)) ∈ negligible := by
  refine mem_negligible_of_le (α := 1) (C := 1) one_pos ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  rw [Complex.norm_real, Real.norm_of_nonneg hε0.le, Real.rpow_one, one_mul]

/-- The logarithm of the scale is a tempered function. -/
private theorem log_ofReal_mem_tempered : (fun ε : ℝ => Complex.log (ε : ℂ)) ∈ tempered := by
  refine mem_tempered_congr log_mem_tempered ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  exact (Complex.ofReal_log hε0.le).symm

/-- The function `2 ε ^ 2` is negligible. -/
private theorem two_mul_sq_mem_negligible : (fun ε : ℝ => 2 * (ε : ℂ) ^ 2) ∈ negligible := by
  refine mem_negligible_of_le (α := 2) (C := 2) two_pos ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  have e : 2 * (ε : ℂ) ^ 2 = ((2 * ε ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.rpow_two]

/-- The logarithm of `2 ε ^ 2` is a tempered function. -/
private theorem log_two_mul_sq_mem_tempered :
    (fun ε : ℝ => Complex.log (2 * (ε : ℂ) ^ 2)) ∈ tempered := by
  refine mem_tempered_congr (log_const_mul_pow_mem_tempered (r := 2) two_pos 2) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  have e : 2 * (ε : ℂ) ^ 2 = ((2 * ε ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  exact (Complex.ofReal_log (by positivity)).symm

section Slides

variable {N : ℕ} (up : Fin N → Bool) (lo hi : Fin N → ℝ → ℝ) (pos : Fin N → ℝ → ℝ → ℂ)
  (ρ : Equiv.Perm (Fin N)) (p : Fin (N - 1))

/-- In a slab in which the strand at the place `p` of the placement `ρ` follows the real path
`z` and the other strands stand at their hierarchical places, the picture has a slide. -/
private theorem isSlideOn_of_pos {a b ε : ℝ} {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z)
    (hpos : ∀ t ∈ Ioo b a, pos (ρ (lowerPlace p)) ε t = (z t : ℂ) ∧
      ∀ k, k ≠ lowerPlace p → pos (ρ k) ε t = (hierBase N ε k : ℂ)) :
    (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).IsSlideOn (ρ (lowerPlace p)) (Ioo b a) z
      (deriv z) fun g => hierBase N ε (ρ.symm g) :=
  { isOpen := isOpen_Ioo
    pos_slide := fun t ht => (hpos t ht).1
    pos_still := fun (g : Fin N) hg t ht => by
      have hk : ρ.symm g ≠ lowerPlace p := fun h => hg (by rw [← h, Equiv.apply_symm_apply])
      have h1 := (hpos t ht).2 (ρ.symm g) hk
      rw [Equiv.apply_symm_apply] at h1
      exact h1
    hasDerivAt := fun t => (hz.differentiable (by simp)).differentiableAt.hasDerivAt
    continuous := hz.continuous_deriv (by simp) }

/-- The places of the cluster of a slide: the strands at the places before `p`. -/
private def cluster : Finset (Fin N) := (Finset.univ.filter (· < lowerPlace p)).image ρ

/-- The sum of the scaled chords from the cluster is the sum `C_p` of the placement. -/
private theorem sum_cluster :
    ∑ g ∈ cluster ρ p, chordPart ℂ kzScalar g (ρ (lowerPlace p)) =
      edgeChordSum ρ (lowerPlace p) := by
  unfold cluster edgeChordSum
  rw [Finset.sum_image fun i _ j _ h => ρ.injective h]

/-- A strand of the cluster is at a place before `p`. -/
private theorem exists_of_mem_cluster {g : Fin N} (hg : g ∈ cluster ρ p) :
    ∃ j, j < lowerPlace p ∧ ρ j = g := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hg
  exact ⟨j, mem_filter_lt.1 hj, rfl⟩

/-- A strand that is neither of the two strands of the pair nor in the cluster is at a place
after `p + 1`. -/
private theorem lt_symm_of_notMem_cluster {g : Fin N} (he : g ≠ ρ (lowerPlace p))
    (hf : g ≠ ρ (upperPlace p)) (hg : g ∉ cluster ρ p) : upperPlace p < ρ.symm g := by
  have h1 : ρ.symm g ≠ lowerPlace p := fun h => he (by rw [← h, Equiv.apply_symm_apply])
  have h2 : ρ.symm g ≠ upperPlace p := fun h => hf (by rw [← h, Equiv.apply_symm_apply])
  have h3 : ¬ ρ.symm g < lowerPlace p := fun h => hg (Finset.mem_image.2
    ⟨ρ.symm g, mem_filter_lt.2 h, Equiv.apply_symm_apply ρ g⟩)
  have h1' : (ρ.symm g).val ≠ p.val := fun h => h1 (Fin.ext h)
  have h2' : (ρ.symm g).val ≠ p.val + 1 := fun h => h2 (Fin.ext h)
  have h3' : ¬ (ρ.symm g).val < p.val := h3
  show p.val + 1 < (ρ.symm g).val
  omega

/-- **A slide up in hierarchical position.**  Let the strand at the place `p` of the placement
`ρ` slide monotonically from `x p`, at the height `b`, to `x (p + 1) - 2 δ p`, at the height
`a`, while the other strands stand at their hierarchical places.  Then the holonomy of the slab,
for the chords scaled by `1 / (2 π i)`, is asymptotically equal to
`exp (log (2 ε ^ 2) B) Φ(C_p, B) exp (-log ε C_p)`, where `B` is the scaled chord of the strands
at the places `p` and `p + 1` and `C_p` is the sum of the scaled chords from the strands at the
places before `p` to the strand at `p`. -/
theorem asympEq_slabHol_hier_slide_up {a b : ℝ} (hab : b ≤ a) {z : ℝ → ℝ → ℝ}
    (hz : ∀ᶠ ε in 𝓝[>] 0, ContDiff ℝ ∞ (z ε) ∧ Monotone (z ε) ∧
      z ε b = hierBase N ε (lowerPlace p) ∧
      z ε a = hierBase N ε (upperPlace p) - 2 * hierRadius N ε p)
    (hpos : ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Ioo b a, pos (ρ (lowerPlace p)) ε t = (z ε t : ℂ) ∧
      ∀ k, k ≠ lowerPlace p → pos (ρ k) ε t = (hierBase N ε k : ℂ)) :
    AsympEq (degreePart ℂ (Fin N))
      (slabHol (fun q => kzScalar • chordLetter N q)
        (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q) (fun _ => a) fun _ => b)
      fun ε => expS (edgePairChord ρ p) (Complex.log (2 * (ε : ℂ) ^ 2)) *
        kzPhi (edgeChordSum ρ (lowerPlace p)) (edgePairChord ρ p) *
        expS (edgeChordSum ρ (lowerPlace p)) (-Complex.log (ε : ℂ)) := by
  have key := asympEq_slabHol_chordLetter_of_isSlideOn_up ⟨N, up, lo, hi, pos⟩ kzScalar
    (e := ρ (lowerPlace p)) (f := ρ (upperPlace p)) (In := cluster ρ p)
    (a := fun _ => a) (b := fun _ => b) (I := fun _ => Ioo b a) (z := z)
    (z' := fun ε => deriv (z ε)) (y := fun ε g => hierBase N ε (ρ.symm g)) (x₀ := fun _ => 0)
    (d₀ := fun ε => (1 - ε) * hierBase N ε (lowerPlace p))
    (d₁ := fun ε => hierBase N ε (upperPlace p) * (1 / ε - 1))
    (u := fun ε => (ε : ℂ)) (v := fun ε => 2 * (ε : ℂ) ^ 2)
    (ρ.injective.ne (lowerPlace_ne_upperPlace p))
    (fun h => by
      obtain ⟨j, hj, hjg⟩ := exists_of_mem_cluster ρ p h
      exact hj.ne (ρ.injective hjg))
    (fun h => by
      obtain ⟨j, hj, hjg⟩ := exists_of_mem_cluster ρ p h
      exact (hj.trans (lowerPlace_lt_upperPlace p)).ne (ρ.injective hjg))
    (by
      filter_upwards [hz, hpos] with ε hzε hε
      exact isSlideOn_of_pos up lo hi pos ρ p hzε.1 hε)
    (Eventually.of_forall fun _ => ⟨hab, subset_rfl⟩)
    (hz.mono fun ε hzε t _ => hzε.2.1.deriv_nonneg)
    (by
      filter_upwards [hz, eventually_margins p] with ε hzε hm
      rw [hzε.2.2.1, hzε.2.2.2, Equiv.symm_apply_apply]
      exact hm)
    (fun g hg => by
      obtain ⟨j, hj, rfl⟩ := exists_of_mem_cluster ρ p hg
      filter_upwards [hz, eventually_cluster_le p hj] with ε hzε hc
      rw [hzε.2.2.1, Equiv.symm_apply_apply]
      exact hc)
    (fun g hg => by
      obtain ⟨j, hj, rfl⟩ := exists_of_mem_cluster ρ p hg
      simp only [Equiv.symm_apply_apply]
      exact cluster_mem_negligible p hj)
    (fun g he hf hg => by
      filter_upwards [hz, eventually_outer_le p (lt_symm_of_notMem_cluster ρ p he hf hg)]
        with ε hzε hc
      rw [hzε.2.2.2]
      exact hc)
    (mem_negligible_congr (length_mem_negligible p) (hz.mono fun ε hzε => by
      simp only [hzε.2.2.1, hzε.2.2.2]))
    (by
      filter_upwards [hz, eventually_start p] with ε hzε hs
      rw [hzε.2.2.1, Equiv.symm_apply_apply]
      exact hs)
    (by
      filter_upwards [hz, eventually_end p] with ε hzε he
      rw [hzε.2.2.2, Equiv.symm_apply_apply]
      exact he)
    ofReal_mem_negligible log_ofReal_mem_tempered two_mul_sq_mem_negligible
    log_two_mul_sq_mem_tempered
  rw [sum_cluster] at key
  exact key

/-- **A slide back in hierarchical position.**  Let the strand at the place `p` of the placement
`ρ` slide monotonically from `x (p + 1) - 2 δ p`, at the height `b`, to `x p`, at the height
`a`, while the other strands stand at their hierarchical places.  Then the holonomy of the slab,
for the chords scaled by `1 / (2 π i)`, is asymptotically equal to
`exp (log ε C_p) Φ(B, C_p) exp (-log (2 ε ^ 2) B)`, where `B` is the scaled chord of the strands
at the places `p` and `p + 1` and `C_p` is the sum of the scaled chords from the strands at the
places before `p` to the strand at `p`. -/
theorem asympEq_slabHol_hier_slide_down {a b : ℝ} (hab : b ≤ a) {z : ℝ → ℝ → ℝ}
    (hz : ∀ᶠ ε in 𝓝[>] 0, ContDiff ℝ ∞ (z ε) ∧ Antitone (z ε) ∧
      z ε a = hierBase N ε (lowerPlace p) ∧
      z ε b = hierBase N ε (upperPlace p) - 2 * hierRadius N ε p)
    (hpos : ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Ioo b a, pos (ρ (lowerPlace p)) ε t = (z ε t : ℂ) ∧
      ∀ k, k ≠ lowerPlace p → pos (ρ k) ε t = (hierBase N ε k : ℂ)) :
    AsympEq (degreePart ℂ (Fin N))
      (slabHol (fun q => kzScalar • chordLetter N q)
        (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q) (fun _ => a) fun _ => b)
      fun ε => expS (edgeChordSum ρ (lowerPlace p)) (Complex.log (ε : ℂ)) *
        kzPhi (edgePairChord ρ p) (edgeChordSum ρ (lowerPlace p)) *
        expS (edgePairChord ρ p) (-Complex.log (2 * (ε : ℂ) ^ 2)) := by
  have key := asympEq_slabHol_chordLetter_of_isSlideOn_down ⟨N, up, lo, hi, pos⟩ kzScalar
    (e := ρ (lowerPlace p)) (f := ρ (upperPlace p)) (In := cluster ρ p)
    (a := fun _ => a) (b := fun _ => b) (I := fun _ => Ioo b a) (z := z)
    (z' := fun ε => deriv (z ε)) (y := fun ε g => hierBase N ε (ρ.symm g)) (x₀ := fun _ => 0)
    (d₀ := fun ε => (1 - ε) * hierBase N ε (lowerPlace p))
    (d₁ := fun ε => hierBase N ε (upperPlace p) * (1 / ε - 1))
    (u := fun ε => (ε : ℂ)) (v := fun ε => 2 * (ε : ℂ) ^ 2)
    (ρ.injective.ne (lowerPlace_ne_upperPlace p))
    (fun h => by
      obtain ⟨j, hj, hjg⟩ := exists_of_mem_cluster ρ p h
      exact hj.ne (ρ.injective hjg))
    (fun h => by
      obtain ⟨j, hj, hjg⟩ := exists_of_mem_cluster ρ p h
      exact (hj.trans (lowerPlace_lt_upperPlace p)).ne (ρ.injective hjg))
    (by
      filter_upwards [hz, hpos] with ε hzε hε
      exact isSlideOn_of_pos up lo hi pos ρ p hzε.1 hε)
    (Eventually.of_forall fun _ => ⟨hab, subset_rfl⟩)
    (hz.mono fun ε hzε t _ => hzε.2.1.deriv_nonpos)
    (by
      filter_upwards [hz, eventually_margins p] with ε hzε hm
      rw [hzε.2.2.1, hzε.2.2.2, Equiv.symm_apply_apply]
      exact hm)
    (fun g hg => by
      obtain ⟨j, hj, rfl⟩ := exists_of_mem_cluster ρ p hg
      filter_upwards [hz, eventually_cluster_le p hj] with ε hzε hc
      rw [hzε.2.2.1, Equiv.symm_apply_apply]
      exact hc)
    (fun g hg => by
      obtain ⟨j, hj, rfl⟩ := exists_of_mem_cluster ρ p hg
      simp only [Equiv.symm_apply_apply]
      exact cluster_mem_negligible p hj)
    (fun g he hf hg => by
      filter_upwards [hz, eventually_outer_le p (lt_symm_of_notMem_cluster ρ p he hf hg)]
        with ε hzε hc
      rw [hzε.2.2.2]
      exact hc)
    (mem_negligible_congr (length_mem_negligible p) (hz.mono fun ε hzε => by
      simp only [hzε.2.2.1, hzε.2.2.2]))
    (by
      filter_upwards [hz, eventually_start p] with ε hzε hs
      rw [hzε.2.2.1, Equiv.symm_apply_apply]
      exact hs)
    (by
      filter_upwards [hz, eventually_end p] with ε hzε he
      rw [hzε.2.2.2, Equiv.symm_apply_apply]
      exact he)
    ofReal_mem_negligible log_ofReal_mem_tempered two_mul_sq_mem_negligible
    log_two_mul_sq_mem_tempered
  rw [sum_cluster] at key
  exact key

/-- The local depth in the window `[t₀, t₁]` decreases with the height. -/
private theorem depth_le_depth {t₀ t₁ : ℝ} (ht : t₀ < t₁) {t t' : ℝ} (h : t ≤ t') :
    (t₁ - t') / (t₁ - t₀) ≤ (t₁ - t) / (t₁ - t₀) :=
  div_le_div_of_nonneg_right (by linarith) (sub_pos.2 ht).le

/-- **The lowest third of a letter.**  Let the strands of a family of pictures be at the places
of the hierarchical configuration, the strand `σ k` at the place `k`, and follow, at the heights
of the lowest third of the window `[t₀, t₁]`, the move of the letter `a = (p, b)`: the strand at
the place `p` slides up to the strand at the place `p + 1`.  Then the holonomy of the lowest
third, for the chords scaled by `1 / (2 π i)`, is asymptotically equal to
`exp (log (2 ε ^ 2) B) Φ(C_p, B) exp (-log ε C_p)`, where `B` is the scaled chord of the two
strands of the letter and `C_p` is the sum of the scaled chords from the strands at the places
before `p` to the strand at `p`. -/
theorem asympEq_slabHol_letter_slide_up (σ : Equiv.Perm (Fin N)) (a : Fin (N - 1) × Bool)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hpos : ∀ᶠ ε in 𝓝[>] 0, ∀ k : Fin N, ∀ t ∈ Ioo t₀ (t₀ + (t₁ - t₀) / 3),
      pos (σ k) ε t = letterMove (hierBase N ε) (hierRadius N ε) a
        (BraidGroup.adjSwap N a.1 k) ((t₁ - t) / (t₁ - t₀))) :
    AsympEq (degreePart ℂ (Fin N))
      (slabHol (fun q => kzScalar • chordLetter N q)
        (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q)
        (fun _ => t₀ + (t₁ - t₀) / 3) fun _ => t₀)
      fun ε => expS (edgePairChord σ a.1) (Complex.log (2 * (ε : ℂ) ^ 2)) *
        kzPhi (edgeChordSum σ (lowerPlace a.1)) (edgePairChord σ a.1) *
        expS (edgeChordSum σ (lowerPlace a.1)) (-Complex.log (ε : ℂ)) := by
  obtain ⟨p, b⟩ := a
  have hw : 0 < t₁ - t₀ := sub_pos.2 ht
  refine asympEq_slabHol_hier_slide_up up lo hi pos σ p (a := t₀ + (t₁ - t₀) / 3) (b := t₀)
    (by linarith)
    (z := fun ε t => hierBase N ε (upperPlace p) - 2 * hierRadius N ε p -
      Real.smoothTransition (3 * ((t₁ - t) / (t₁ - t₀)) - 2) *
        slideLength (hierBase N ε) (hierRadius N ε) p) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    have hL : 0 < slideLength (hierBase N ε) (hierRadius N ε) p :=
      (isAdmissible_hier hε.1 hε.2).slide_pos p
    have hbase : hierBase N ε (upperPlace p) = hierBase N ε (lowerPlace p) +
        slideLength (hierBase N ε) (hierRadius N ε) p + 2 * hierRadius N ε p :=
      base_succ_eq_add_slideLength (hierBase N ε) (hierRadius N ε) p
    refine ⟨?_, fun t t' h => ?_, ?_, ?_⟩
    · exact contDiff_const.sub ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul ((contDiff_const.sub contDiff_id).div_const _)).sub
          contDiff_const)).mul contDiff_const)
    · have h1 : Real.smoothTransition (3 * ((t₁ - t') / (t₁ - t₀)) - 2) ≤
          Real.smoothTransition (3 * ((t₁ - t) / (t₁ - t₀)) - 2) :=
        Real.smoothTransition.monotone (by linarith [depth_le_depth ht h])
      have h2 := mul_le_mul_of_nonneg_right h1 hL.le
      show _ - _ - _ ≤ _ - _ - _
      linarith
    · show _ - _ - Real.smoothTransition (3 * ((t₁ - t₀) / (t₁ - t₀)) - 2) * _ = _
      rw [div_self hw.ne', Real.smoothTransition.one_of_one_le (by norm_num), hbase]
      ring
    · have e : (t₁ - (t₀ + (t₁ - t₀) / 3)) / (t₁ - t₀) = 2 / 3 := by
        field_simp
        ring
      show _ - _ - Real.smoothTransition (3 * ((t₁ - (t₀ + (t₁ - t₀) / 3)) / (t₁ - t₀)) - 2) *
        _ = _
      rw [e, Real.smoothTransition.zero_of_nonpos (by norm_num)]
      ring
  · filter_upwards [hpos] with ε hε t ht'
    have hs : 2 / 3 ≤ (t₁ - t) / (t₁ - t₀) := by
      rw [le_div_iff₀ hw]
      linarith [ht'.2]
    refine ⟨?_, fun k hk => ?_⟩
    · have hk : BraidGroup.adjSwap N p (lowerPlace p) = upperPlace p := by
        rw [adjSwap_eq_swap, Equiv.swap_apply_left]
      rw [hε (lowerPlace p) t ht', hk,
        letterMove_right_of_two_thirds_le _ _ (p, b) (k := upperPlace p) rfl hs]
      push_cast
      ring
    · by_cases hku : k = upperPlace p
      · have hk' : BraidGroup.adjSwap N p (upperPlace p) = lowerPlace p := by
          rw [adjSwap_eq_swap, Equiv.swap_apply_right]
        have hbase : hierBase N ε (upperPlace p) = hierBase N ε (lowerPlace p) +
            slideLength (hierBase N ε) (hierRadius N ε) p + 2 * hierRadius N ε p :=
          base_succ_eq_add_slideLength (hierBase N ε) (hierRadius N ε) p
        rw [hku, hε (upperPlace p) t ht', hk',
          letterMove_left_of_third_le _ _ (p, b) (k := lowerPlace p) rfl (by linarith),
          exp_turnAngle_of_one_le _ (by linarith), hbase]
        push_cast
        ring
      · have hk' : BraidGroup.adjSwap N p k = k := by
          rw [adjSwap_eq_swap, Equiv.swap_apply_of_ne_of_ne hk hku]
        rw [hε k t ht', hk', letterMove_other _ _ (p, b) (fun h => hk (Fin.ext h))
          (fun h => hku (Fin.ext h))]

/-- **The highest third of a letter.**  Let the strands of a family of pictures be at the places
of the hierarchical configuration, the strand `σ k` at the place `k`, and follow, at the heights
of the highest third of the window `[t₀, t₁]`, the move of the letter `a = (p, b)`: the strand
that has come to the left slides back to the place `p`.  Then the holonomy of the highest third,
for the chords scaled by `1 / (2 π i)`, is asymptotically equal to
`exp (log ε C_p') Φ(B, C_p') exp (-log (2 ε ^ 2) B)`, where `B` is the scaled chord of the two
strands of the letter and `C_p'` is the sum of the scaled chords from the strands at the places
before `p` to the strand that is at `p` above the letter. -/
theorem asympEq_slabHol_letter_slide_down (σ : Equiv.Perm (Fin N)) (a : Fin (N - 1) × Bool)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hpos : ∀ᶠ ε in 𝓝[>] 0, ∀ k : Fin N, ∀ t ∈ Ioo (t₁ - (t₁ - t₀) / 3) t₁,
      pos (σ k) ε t = letterMove (hierBase N ε) (hierRadius N ε) a
        (BraidGroup.adjSwap N a.1 k) ((t₁ - t) / (t₁ - t₀))) :
    AsympEq (degreePart ℂ (Fin N))
      (slabHol (fun q => kzScalar • chordLetter N q)
        (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q)
        (fun _ => t₁) fun _ => t₁ - (t₁ - t₀) / 3)
      fun ε => expS (edgeChordSum (σ * BraidGroup.adjSwap N a.1) (lowerPlace a.1))
          (Complex.log (ε : ℂ)) *
        kzPhi (edgePairChord σ a.1)
          (edgeChordSum (σ * BraidGroup.adjSwap N a.1) (lowerPlace a.1)) *
        expS (edgePairChord σ a.1) (-Complex.log (2 * (ε : ℂ) ^ 2)) := by
  obtain ⟨p, b⟩ := a
  have hw : 0 < t₁ - t₀ := sub_pos.2 ht
  have key := asympEq_slabHol_hier_slide_down up lo hi pos (σ * BraidGroup.adjSwap N p) p
    (a := t₁) (b := t₁ - (t₁ - t₀) / 3) (by linarith)
    (z := fun ε t => hierBase N ε (lowerPlace p) +
      Real.smoothTransition (3 * ((t₁ - t) / (t₁ - t₀))) *
        slideLength (hierBase N ε) (hierRadius N ε) p) ?_ ?_
  · rw [edgePairChord_mul_adjSwap] at key
    exact key
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    have hL : 0 < slideLength (hierBase N ε) (hierRadius N ε) p :=
      (isAdmissible_hier hε.1 hε.2).slide_pos p
    have hbase : hierBase N ε (upperPlace p) = hierBase N ε (lowerPlace p) +
        slideLength (hierBase N ε) (hierRadius N ε) p + 2 * hierRadius N ε p :=
      base_succ_eq_add_slideLength (hierBase N ε) (hierRadius N ε) p
    refine ⟨?_, fun t t' h => ?_, ?_, ?_⟩
    · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
        (contDiff_const.mul ((contDiff_const.sub contDiff_id).div_const _))).mul contDiff_const)
    · have h1 : Real.smoothTransition (3 * ((t₁ - t') / (t₁ - t₀))) ≤
          Real.smoothTransition (3 * ((t₁ - t) / (t₁ - t₀))) :=
        Real.smoothTransition.monotone (by linarith [depth_le_depth ht h])
      have h2 := mul_le_mul_of_nonneg_right h1 hL.le
      show _ + _ ≤ _ + _
      linarith
    · show _ + Real.smoothTransition (3 * ((t₁ - t₁) / (t₁ - t₀))) * _ = _
      rw [sub_self, zero_div, mul_zero, Real.smoothTransition.zero, zero_mul, add_zero]
    · have e : (t₁ - (t₁ - (t₁ - t₀) / 3)) / (t₁ - t₀) = 1 / 3 := by
        field_simp
        ring
      show _ + Real.smoothTransition (3 * ((t₁ - (t₁ - (t₁ - t₀) / 3)) / (t₁ - t₀))) * _ = _
      rw [e, Real.smoothTransition.one_of_one_le (by norm_num), hbase]
      ring
  · filter_upwards [hpos] with ε hε t ht'
    have hs0 : 0 ≤ (t₁ - t) / (t₁ - t₀) := div_nonneg (by linarith [ht'.2]) hw.le
    have hs : (t₁ - t) / (t₁ - t₀) ≤ 1 / 3 := by
      rw [div_le_iff₀ hw]
      linarith [ht'.1]
    have hkl : BraidGroup.adjSwap N p (lowerPlace p) = upperPlace p := by
      rw [adjSwap_eq_swap, Equiv.swap_apply_left]
    have hku : BraidGroup.adjSwap N p (upperPlace p) = lowerPlace p := by
      rw [adjSwap_eq_swap, Equiv.swap_apply_right]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [Equiv.Perm.mul_apply, hkl, hε (upperPlace p) t ht', hku,
        letterMove_left_of_le_third _ _ (p, b) (k := lowerPlace p) rfl hs]
      push_cast
      ring
    · by_cases hk' : k = upperPlace p
      · rw [hk', Equiv.Perm.mul_apply, hku, hε (lowerPlace p) t ht', hkl,
          letterMove_right_of_le_two_thirds _ _ (p, b) (k := upperPlace p) rfl (by linarith),
          exp_turnAngle_of_nonpos _ (by linarith)]
        simp
      · have hkk : BraidGroup.adjSwap N p k = k := by
          rw [adjSwap_eq_swap, Equiv.swap_apply_of_ne_of_ne hk hk']
        rw [Equiv.Perm.mul_apply, hkk, hε k t ht', hkk,
          letterMove_other _ _ (p, b) (fun h => hk (Fin.ext h)) (fun h => hk' (Fin.ext h))]

end Slides

end Plat

end Kontsevich

end
