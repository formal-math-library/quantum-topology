/-
A diffeomorphism of the model space which makes room between a node and its band.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze.Planar
import Canon.Lemmas.FurtherTheory.ClasperFission.QuarterTurn
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Room

/-!
# Room for a clasp in a node

A thin slab between a node and the band at slot `0` is stretched until a clasp finds room in it.

## Main definitions

* `FurtherNotions.NullClaspers.LoopCut.lineStretch`: the diffeomorphism of the line.
* `FurtherNotions.NullClaspers.LoopCut.stretch`, `shrink`: the diffeomorphism of the model space and its
  inverse.

## Main results

* `FurtherNotions.NullClaspers.LoopCut.shrink_mem`: the points to which the inverse moves the room lie
  in the node, off its bands.
* `FurtherNotions.NullClaspers.LoopCut.shrink_mem_nodeDomain`: the inverse moves the node into itself.
-/

open Set Function Filter Clasper Clasper.TreeSurgery FurtherTheory.ClasperFission
open SmoothReparam
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullClaspers.LoopCut

/-- The line with the interval from `311/200` to `63/40` stretched by the length `6`. -/
def lineFun (x : ℝ) : ℝ := x + 6 * step (311 / 200) (63 / 40) x

/-- Before the interval nothing is moved. -/
theorem lineFun_of_le {x : ℝ} (h : x ≤ 311 / 200) : lineFun x = x := by
  rw [lineFun, step_of_le (by norm_num) h, mul_zero, add_zero]

/-- Beyond the interval all points move by `6`. -/
theorem lineFun_of_ge {x : ℝ} (h : 63 / 40 ≤ x) : lineFun x = x + 6 := by
  rw [lineFun, step_of_ge (by norm_num) h, mul_one]

/-- The stretching of the line is smooth. -/
theorem contDiff_lineFun : ContDiff ℝ ∞ lineFun :=
  contDiff_id.add (contDiff_const.mul (contDiff_step _ _))

/-- The stretching of the line has positive derivative. -/
theorem deriv_lineFun_pos (x : ℝ) : 0 < deriv lineFun x := by
  have h := (hasDerivAt_id x).add ((hasDerivAt_step (311 / 200) (63 / 40) x).const_mul 6)
  have h0 := deriv_step_nonneg (show (311 / 200 : ℝ) < 63 / 40 by norm_num) x
  rw [show deriv lineFun x = _ from h.deriv]
  linarith

/-- The stretching of the line as a diffeomorphism. -/
def lineStretch : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  diffeomorph lineFun contDiff_lineFun deriv_lineFun_pos
    (tendsto_atTop_of_eq_affine one_pos fun t ht => (lineFun_of_ge ht).trans (by rw [one_mul]))
    (tendsto_atBot_of_eq_affine (β := 0) one_pos fun t ht => (lineFun_of_le ht).trans (by ring))

/-- The stretching of the line is increasing. -/
theorem strictMono_lineFun : StrictMono lineFun := strictMono_of_deriv_pos deriv_lineFun_pos

/-- The inverse of the stretching of the line is an inverse. -/
theorem lineFun_symm (y : ℝ) : lineFun (lineStretch.symm y) = y := lineStretch.apply_symm_apply y

/-- The inverse of the stretching of the line is an inverse on the other side. -/
theorem symm_lineFun (x : ℝ) : lineStretch.symm (lineFun x) = x := lineStretch.symm_apply_apply x

/-- The inverse is below `x` exactly where the stretching of `x` is above. -/
theorem symm_le_iff {x y : ℝ} : lineStretch.symm y ≤ x ↔ y ≤ lineFun x := by
  rw [← strictMono_lineFun.le_iff_le, lineFun_symm]

/-- The inverse is above `x` exactly where the stretching of `x` is below. -/
theorem lt_symm_iff {x y : ℝ} : x < lineStretch.symm y ↔ lineFun x < y := by
  rw [← strictMono_lineFun.lt_iff_lt, lineFun_symm]

/-- The model space with the slab before the band at slot `0` stretched. -/
def stretch : ℝ × ℂ → ℝ × ℂ := updRe fun p => lineFun p.2.re

/-- The inverse of the stretching of the model space. -/
def shrink : ℝ × ℂ → ℝ × ℂ := updRe fun p => lineStretch.symm p.2.re

/-- Shrinking undoes the stretching. -/
theorem shrink_stretch (p : ℝ × ℂ) : shrink (stretch p) = p :=
  prod_complex_ext rfl (by simp [shrink, stretch, symm_lineFun]) (by simp [shrink, stretch])

/-- Stretching undoes the shrinking. -/
theorem stretch_shrink (p : ℝ × ℂ) : stretch (shrink p) = p :=
  prod_complex_ext rfl (by simp [shrink, stretch, lineFun_symm]) (by simp [shrink, stretch])

/-- Shrinking is injective. -/
theorem shrink_injective : Injective shrink := LeftInverse.injective stretch_shrink

/-- Stretching is injective. -/
theorem stretch_injective : Injective stretch := LeftInverse.injective shrink_stretch

/-- Stretching is smooth with positive Jacobian. -/
theorem smoothPosAt_stretch (p : ℝ × ℂ) : SmoothPosAt stretch p := by
  refine smoothPosAt_updRe_of_hasDerivAt (deriv_lineFun_pos p.2.re)
    (contDiff_lineFun.comp (contDiff_complex_re.comp contDiff_snd)).contDiffAt ?_
  simpa using (contDiff_lineFun.differentiable (by simp)).differentiableAt.hasDerivAt

/-- Shrinking is smooth with positive Jacobian. -/
theorem smoothPosAt_shrink (p : ℝ × ℂ) : SmoothPosAt shrink p := by
  conv_rhs => rw [← stretch_shrink p]
  exact (smoothPosAt_stretch _).of_comp (smoothPosAt_id _) (.of_forall shrink_stretch)

/-- Before the slab nothing is moved. -/
theorem shrink_eq_self {p : ℝ × ℂ} (h : p.2.re ≤ 311 / 200) : shrink p = p := by
  refine prod_complex_ext rfl ?_ (updRe_snd_im _ p)
  rw [shrink, updRe_snd_re]
  conv_lhs => rw [← lineFun_of_le h]
  exact symm_lineFun _

/-- The points beyond the slab come into it. -/
theorem shrink_re_mem {p : ℝ × ℂ} (h : 31 / 20 < p.2.re) (h' : p.2.re ≤ 379 / 50) :
    (shrink p).2.re ∈ Ioc (31 / 20) (79 / 50) := by
  rw [shrink, updRe_snd_re]
  refine ⟨lt_symm_iff.2 ?_, symm_le_iff.2 ?_⟩
  · rwa [lineFun_of_le (by norm_num)]
  · rw [lineFun_of_ge (by norm_num)]
    linarith

/-- No point with positive abscissa moves away from the axis. -/
theorem shrink_re_le {p : ℝ × ℂ} : (shrink p).2.re ≤ p.2.re := by
  rw [shrink, updRe_snd_re, symm_le_iff, lineFun]
  linarith [step_nonneg (311 / 200) (63 / 40) p.2.re]

/-- The boxes around the bands, in terms of the abscissae at the slots. -/
theorem notMem_slotRot_stdOverlap {p : ℝ × ℂ} (h0 : p.2.re ≤ 17 / 10)
    (h : -p.2.re / 2 + √3 / 2 * |p.2.im| ≤ 17 / 10) : p ∉ ⋃ k, slotRot k '' stdOverlap := by
  simp only [mem_iUnion, mem_slotRot_image, not_exists]
  rintro k ⟨-, hk, -⟩
  have e : slotRotInv 0 p = p := by simp [slotRotInv, slotDir]
  rcases eq_or_ne k 0 with rfl | hne
  · rw [e] at hk
    linarith
  · have h1 := re_slotRotInv_le hne p
    rw [e] at h1
    linarith

/-- The points to which the room moves lie in the node, off its bands. -/
theorem shrink_mem {p : ℝ × ℂ} (h1 : |p.1| < 1) (h2 : p.2.re ≤ 379 / 50)
    (h3 : p.2.re ≤ 31 / 20 → (p.2.re - 1) ^ 2 + p.2.im ^ 2 ≤ (21 / 10) ^ 2)
    (h4 : 31 / 20 < p.2.re → p.2.im ^ 2 < 9 - (79 / 50) ^ 2) :
    shrink p ∈ nodeDomain \ ⋃ k, slotRot k '' stdOverlap := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs0 := Real.sqrt_nonneg 3
  have him := abs_nonneg p.2.im
  have him2 := sq_abs p.2.im
  rcases le_or_gt p.2.re (31 / 20) with h | h
  · rw [shrink_eq_self (h.trans (by norm_num))]
    have h5 := h3 h
    refine ⟨.inl ⟨h1, lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_⟩,
      notMem_slotRot_stdOverlap (by linarith) ?_⟩
    · rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    · have h6 : -(p.2.re - 1) / 2 + √3 / 2 * |p.2.im| ≤ 21 / 10 := by
        refine le_of_sq_le_sq ?_ (by norm_num)
        nlinarith [sq_nonneg (√3 * (p.2.re - 1) / 2 + |p.2.im| / 2)]
      linarith
  · obtain ⟨h5, h6⟩ := shrink_re_mem h h2
    have h7 := h4 h
    have e : (shrink p).2.im = p.2.im := updRe_snd_im _ p
    refine ⟨.inl ⟨h1, lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_⟩,
      notMem_slotRot_stdOverlap (by linarith) ?_⟩
    · rw [Complex.sq_norm, Complex.normSq_apply, e]
      nlinarith
    · rw [e]
      have h8 : √3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h9 : |p.2.im| ≤ 13 / 5 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
      nlinarith

/-- Bounds for the domain of a disk-leaf. -/
theorem bounds_of_mem_diskLeafDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    |p.1| < 1 ∧ p.2.re < 7 / 2 ∧ (p.2.im ^ 2 < (11 / 5) ^ 2 ∨ p.2.re ^ 2 + p.2.im ^ 2 < 9) := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, -, h3, h4⟩
  · have h5 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
    rw [Complex.sq_norm, Complex.normSq_apply] at h5
    exact ⟨h1, by linarith [Complex.re_le_norm p.2], .inr (by linarith)⟩
  · exact ⟨h1, h3, .inl (sq_lt_sq' (by linarith [abs_lt.1 h4]) (abs_lt.1 h4).2)⟩

/-- Near slot `0` the domain of a node is that of a disk-leaf. -/
theorem mem_diskLeafDomain_of_mem_nodeDomain {p : ℝ × ℂ} (hp : p ∈ nodeDomain)
    (h : 3 / 2 < p.2.re) : p ∈ diskLeafDomain := by
  have e : slotRotInv 0 p = p := by simp [slotRotInv, slotDir]
  have h1 := mem_disc_or_strip_of_lt_re (k := 0) hp (by rwa [e])
  rw [e] at h1
  refine h1.imp (fun h1 => ⟨?_, h1⟩) id
  rcases hp with hp | hp
  · exact hp.1
  · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact hq.1

/-- The node moves into itself, off the band at slot `0`. -/
theorem shrink_mem_nodeDomain {p : ℝ × ℂ} (hp : p ∈ nodeDomain) :
    shrink p ∈ nodeDomain \ stdOverlap := by
  rcases le_or_gt p.2.re (311 / 200) with h | h
  · rw [shrink_eq_self h]
    exact ⟨hp, fun h' => by linarith [h'.2.1]⟩
  · obtain ⟨h1, h2, h3⟩ := bounds_of_mem_diskLeafDomain
      (mem_diskLeafDomain_of_mem_nodeDomain hp (by linarith))
    have e : (shrink p).2.im = p.2.im := updRe_snd_im _ p
    obtain ⟨h4, h5⟩ := shrink_re_mem (by linarith) (by linarith : p.2.re ≤ 379 / 50)
    refine ⟨.inl ⟨h1, lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_⟩, fun h' => by linarith [h'.2.1]⟩
    rw [Complex.sq_norm, Complex.normSq_apply, e]
    rcases h3 with h3 | h3 <;> nlinarith [shrink_re_le (p := p)]

end FurtherNotions.NullClaspers.LoopCut

end
