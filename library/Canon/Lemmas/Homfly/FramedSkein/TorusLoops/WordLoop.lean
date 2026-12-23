/-
Closed braids on the first axis of the torus as loops of configurations.
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Crossing.Ball
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Element

/-!
# The loop of a closed braid

The closed braid of a word, decorating the first axis of the torus, is the loop of configurations
whose strands are at the angles `arctan (- r)` of the second circle, `r` the radius in space, at
the heights of the closed braid.

## Main results

* `Homfly.TorusLoop.isLoop_word`, `Homfly.TorusLoop.element_word`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set
open scoped Manifold ContDiff

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The angle on the second circle of a strand of a closed braid. -/
def wordY (k : Fin n) (θ : ℝ) : ℝ := Real.arctan (-(strandPos w k θ).1)

/-- The height of a strand of a closed braid. -/
def wordH (k : Fin n) (θ : ℝ) : ℝ := (strandPos w k θ).2

/-- After a turn the angle of a strand is that of the next slot. -/
theorem wordY_add_two_pi (k : Fin n) (θ : ℝ) :
    wordY w k (θ + 2 * Real.pi) = wordY w (strandPerm w k) θ := by
  rw [wordY, wordY, strandPos_add_two_pi]

/-- The angles lie within a quarter turn. -/
theorem abs_arctan_lt (x : ℝ) : |Real.arctan x| < Real.pi / 2 :=
  abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan x], Real.arctan_lt_pi_div_two x⟩

/-- The strands of a closed braid form a loop of configurations on the torus. -/
theorem isLoop_word : IsLoop (strandPerm w) (wordY w) (wordH w) where
  contDiff_y k := Real.contDiff_arctan.comp (contDiff_strandPos w k).fst.neg
  contDiff_h k := (contDiff_strandPos w k).snd
  inj θ k l he hz := by
    refine strandPos_injective w θ (Prod.ext (neg_injective (Real.arctan_injective ?_)) hz)
    refine eq_of_exp_eq he ?_
    have h1 := abs_lt.1 (abs_arctan_lt (-(strandPos w k θ).1))
    have h2 := abs_lt.1 (abs_arctan_lt (-(strandPos w l θ).1))
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos]
  shift_y k θ := by rw [wordY_add_two_pi]
  shift_h k θ := by rw [wordH, wordH, strandPos_add_two_pi]

/-- The angle of the point `t` of the band of a strand, mixed between the band of the decoration
and the band of the loop. -/
def wordBand (ε u : ℝ) (k : Fin n) (θ t : ℝ) : ℝ :=
  (1 - u) * Real.arctan (-(strandPos w k θ).1 + 8⁻¹ * t) + u * (wordY w k θ + ε * t)

variable {w} {ε u : ℝ}

/-- The mixed bands grow along the second circle. -/
theorem deriv_wordBand_pos (hε : 0 < ε) (hu : u ∈ Icc (0 : ℝ) 1) (k : Fin n) (θ t : ℝ) :
    0 < deriv (wordBand w ε u k θ) t := by
  have h := (((((hasDerivAt_id' t).const_mul (8⁻¹ : ℝ)).const_add
    (-(strandPos w k θ).1)).arctan).const_mul (1 - u)).add
      ((((hasDerivAt_id' t).const_mul ε).const_add (wordY w k θ)).const_mul u)
  rw [show deriv (wordBand w ε u k θ) t = _ from h.deriv]
  rcases hu.1.eq_or_lt with rfl | hu'
  · simp only [sub_zero, zero_mul, add_zero, one_mul, mul_one]
    positivity
  · have h1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
    positivity

/-- The mixed bands of two strands at one height are apart. -/
theorem wordBand_sep (hε : IsWidth (wordY w) (wordH w) ε) (hu : u ∈ Icc (0 : ℝ) 1) {θ : ℝ}
    {k l : Fin n} {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (hz : wordH w k θ = wordH w l θ)
    (he : Circle.exp (wordBand w ε u k θ t) = Circle.exp (wordBand w ε u l θ t')) :
    k = l ∧ t = t' := by
  have hb : ∀ k t, |t| ≤ 1 → |wordBand w ε u k θ t| < Real.pi / 2 + 1 := by
    intro k t ht
    refine convex_Ioo (-(Real.pi / 2 + 1)) (Real.pi / 2 + 1) (abs_lt.1 ?_) (abs_lt.1 ?_)
      (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u) |> abs_lt.2
    · exact (abs_arctan_lt _).trans_le (by linarith)
    · refine (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (abs_arctan_lt _) ?_)
      rw [abs_mul, abs_of_pos hε.1]
      exact mul_le_one₀ hε.2.1.le (abs_nonneg _) ht
  have hreal : wordBand w ε u k θ t = wordBand w ε u l θ t' := eq_of_exp_eq he (by
    have := abs_lt.1 (hb k t ht)
    have := abs_lt.1 (hb l t' ht')
    rw [abs_lt]
    constructor <;> linarith [Real.pi_gt_three])
  have key : ∀ k l t t', |t| ≤ 1 → |t'| ≤ 1 → wordH w k θ = wordH w l θ →
      -(strandPos w k θ).1 + 1 ≤ -(strandPos w l θ).1 →
        wordBand w ε u k θ t < wordBand w ε u l θ t' := by
    intro k l t t' ht ht' hz hv
    rw [abs_le] at ht ht'
    have h1 : Real.arctan (-(strandPos w k θ).1 + 8⁻¹ * t) <
        Real.arctan (-(strandPos w l θ).1 + 8⁻¹ * t') :=
      Real.arctan_strictMono (by linarith)
    have h2 : wordY w k θ + ε * t < wordY w l θ + ε * t' := by
      have hy : wordY w k θ < wordY w l θ := Real.arctan_strictMono (by linarith)
      have hgap : 2 * ε < wordY w l θ - wordY w k θ := by
        by_contra hle
        have e := hε.2.2 θ k l (wordY w l θ - wordY w k θ) hz
          (by rw [abs_of_pos (by linarith)]; linarith) (by rw [add_sub_cancel])
        subst e
        linarith
      nlinarith [hε.1]
    simp only [wordBand]
    rcases hu.1.eq_or_lt with rfl | hu'
    · linarith
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hu.2))
        (mul_lt_mul_of_pos_left h2 hu')
  by_cases hkl : k = l
  · subst hkl
    have hmono : StrictMono (wordBand w ε u k θ) :=
      strictMono_of_deriv_pos (deriv_wordBand_pos hε.1 hu k θ)
    exact ⟨rfl, hmono.injective hreal⟩
  exfalso
  rcases le_total (-(strandPos w k θ).1) (-(strandPos w l θ).1) with hle | hle
  · refine (key k l t t' ht ht' hz ?_).ne hreal
    by_contra hlt
    exact hkl (ClosedBraidBand.eq_of_strandPos_snd_eq w hz (by rw [abs_lt]; constructor <;>
        linarith))
  · refine (key l k t' t ht' ht hz.symm ?_).ne hreal.symm
    by_contra hlt
    exact hkl (ClosedBraidBand.eq_of_strandPos_snd_eq w hz (by rw [abs_lt]; constructor <;>
        linarith))

variable (w) {R : Type*} [CommRing R] {a z δ : R}

/-- **The decoration of the first axis by a closed braid** is the element of its loop. -/
theorem element_word :
    TorusAlgebra.decorate a z δ 1 (FramedAnnulus.closure a z δ w) =
      element a z δ (isLoop_word w) := by
  obtain ⟨ε, hε⟩ := exists_width (isLoop_word w)
  have hf := existsUnique_sameCycle_cycleMin (strandPerm w)
  have hY : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => (-(strandPos w k p.1).1) := fun k =>
    ((contDiff_strandPos w k).comp contDiff_fst).fst.neg
  rw [FramedAnnulus.closure, TorusAlgebra.decorate, FramedSkein.map_mk]
  refine mk_eq_element _ (Eq.trans ?_ (mk_eq_loopClass _ hε hf))
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u c => fibred (strandPerm w) (wordBand w ε u) (wordH w) (cycleMin (strandPerm w) c),
      Equiv.refl _, fun _ => 1, fun c => ?_, fun u hu => ?_, fun _ => abs_one, ?_, fun c s t => ?_⟩)
  · have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        angle (strandPerm w) (cycleMin (strandPerm w) c) p.2.1 :=
      contDiff_const.mul (contDiff_fst.comp contDiff_snd)
    have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        -(strandPos w (cycleMin (strandPerm w) c)
          (angle (strandPerm w) (cycleMin (strandPerm w) c) p.2.1)).1 :=
      ((contDiff_strandPos w _).comp hA).fst.neg
    have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    exact ((contMDiff_circleExp.comp hA.contMDiff).prodMk
      (contMDiff_circleExp.comp (((contDiff_const.sub contDiff_fst).mul
        (Real.contDiff_arctan.comp (hr.add (contDiff_const.mul ht)))).add
          (contDiff_fst.mul ((Real.contDiff_arctan.comp hr).add
            (contDiff_const.mul ht)))).contMDiff)).prodMk
      ((contDiff_strandPos w _).comp hA).snd.contMDiff
  · refine isBandFamily_fibred (fun k => ?_) (isLoop_word w).contDiff_h
      (fun k θ t _ => deriv_wordBand_pos hε.1 hu k θ t) (fun k θ t => ?_) (isLoop_word w).shift_h
      (fun θ k l t t' ht ht' hz he => wordBand_sep hε hu ht ht' hz he) hf
    · exact (contDiff_const.mul (Real.contDiff_arctan.comp
        ((hY k).add (contDiff_const.mul contDiff_snd)))).add
        (contDiff_const.mul ((Real.contDiff_arctan.comp (hY k)).add
          (contDiff_const.mul contDiff_snd)))
    · simp only [wordBand, strandPos_add_two_pi, wordY_add_two_pi]
  · funext c p
    simp [fibred, wordBand, TorusPlacement.slopeEmbedding, TorusPlacement.thickMatrix,
      TorusPlacement.axisAnnulus, FramedAnnulus.braidBands, ClosedBraidBand.band, angle,
      ClosedBraidBand.angle, wordH]
  · simp [fibred, wordBand, band]

end Homfly.TorusLoop
