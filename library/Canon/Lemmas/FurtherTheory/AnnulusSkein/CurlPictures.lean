/-
Framed circles in the annulus that show any number of curls in one tubular chart.
-/
import Canon.Lemmas.Homfly.Annulus.TurnedLoop

/-!
# Curls on the core of the annulus

The core circle of the annulus may carry any number of turns of its parallel. One tubular chart
shows a chosen number of them as curls and leaves the others outside.

## Main results

* `FurtherTheory.CurlPictures.exists_pictures`: the chart, the circles and their classes.
-/

noncomputable section

namespace FurtherTheory.CurlPictures

open Homfly Homfly.AnnulusLoop Set Skein Braid Braid.ClosedBraid

variable {F : Set ℂ} (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)

/-- The class of the core circle over `F` whose parallel makes `m` turns. -/
def coreTurns (m : ℤ) : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) :=
  turnedClass hF (π := (1 : Equiv.Perm (Fin 1))) (r := fun _ _ => 1) (z := fun _ _ => 0)
    ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ _ => one_pos,
      fun _ a b _ _ => Subsingleton.elim a b, fun _ _ => rfl, fun _ _ => rfl⟩
    (isTurning_stdTurning 1 fun _ => m)

/-- One chart in which, for all `m` and `j`, a core circle with `m + j` turns of its parallel shows
`j` curls; outside the chart it does not depend on `j`. -/
theorem exists_pictures :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T : ℤ → ℤ → ClosedLink F),
      IsChartIn (thickening F) φ ∧
      (∀ m j, ShowsPicture φ (twistedStrand j) (T m j).1) ∧
      (∀ m j, AgreeOff φ (T m j).1 (T m 0).1) ∧
      ∀ m j, Quot.mk _ (T m j) = coreTurns hF (m + j) := by
  have h : IsConfLoop (1 : Equiv.Perm (Fin 1)) (fun _ _ => 1) (fun _ _ => 0) :=
    ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ _ => one_pos,
      fun _ a b _ _ => Subsingleton.elim a b, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨η, hη, hη', hroom⟩ := exists_chart_margin h (0 : Fin 1)
  have hone : ∀ θ, 1 < (squashPos (fun _ _ => 1) (fun _ _ => 0) (0 : Fin 1) θ).1 :=
    fun θ => one_lt_squash (h.pos 0 θ)
  have hρ : ∀ p ∈ standardBall,
      0 < (squashPos (fun _ _ => 1) (fun _ _ => 0) (0 : Fin 1) (Real.pi + p 0)).1 -
        η * Real.arctan (p 1) := fun p _ => by
    nlinarith [hone (Real.pi + p 0), Real.arctan_lt_pi_div_two (p 1), Real.pi_le_four,
      Real.pi_gt_three]
  let α : ℤ → ℤ → Fin 1 → ℝ → ℝ := fun m j a θ =>
    stdTurning 1 (fun _ => m) a θ + j * bumpTurning 1 0 a θ
  have hα : ∀ m j, IsTurning (1 : Equiv.Perm (Fin 1)) (fun _ => m + j) (α m j) := fun m j =>
    ⟨fun a => ((isTurning_stdTurning _ _).contDiff a).add
      (contDiff_const.mul ((isTurning_bumpTurning _ _).contDiff a)), fun a θ => by
      simp only [α, (isTurning_stdTurning _ _).shift, (isTurning_bumpTurning _ _).shift,
        Subsingleton.elim a 0, Pi.single_eq_same]
      push_cast
      ring⟩
  have hf := existsUnique_sameCycle_cycleMin (1 : Equiv.Perm (Fin 1))
  have hstd : ∀ (m : ℤ) (a : Fin 1), ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      stdTurning 1 (fun _ => m) a θ = m * tailTurn θ := fun m a θ hθ =>
    turningExtend_of_mem_Icc (fun b => by rw [tailTurn_values.1 (by linarith [Real.pi_gt_three]),
      mul_zero]) (fun b => by rw [tailTurn_values.2 le_rfl]) a hθ
  have hbump : ∀ a : Fin 1, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      bumpTurning 1 0 a θ = bumpTurn θ := fun a θ hθ => by
    rw [bumpTurning, turningExtend_of_mem_Icc
      (fun b => by rw [bumpTurn_values.1 (by linarith [Real.pi_gt_three]), mul_zero])
      (fun b => by rw [bumpTurn_values.2 (by linarith [Real.pi_gt_three])]) a hθ,
      Subsingleton.elim a 0, Pi.single_eq_same, Int.cast_one, one_mul]
  refine ⟨tubularChart (squashPos (fun _ _ => 1) (fun _ _ => 0) (0 : Fin 1)) η,
    fun m j => ⟨_, isSurfaceTangle_turnedCurves hF h (hα m j) hf⟩,
    isChartIn_tubularChart hF (contDiff_squashPos h 0) hone hη hη'
      fun θ hθ => ⟨(hroom θ hθ).1, (hroom θ hθ).2.1⟩, fun m j => ?_, fun m j => ?_, fun m j => ?_⟩
  · refine showsPicture_tubularChart h (hα m j) hη (fun θ hθ => (hroom θ hθ).2.2) hρ j
      (fun s hs => ?_) hf
    have hs' := mem_Ioo_of_abs_le hs
    simp only [α, hstd _ _ _ (Ioo_subset_Icc_self hs'.1), hbump _ _ (Ioo_subset_Icc_self hs'.1),
      tailTurn_values.1 hs'.2.2, bumpTurn, add_sub_cancel_left]
    ring
  · have hout : ∀ a : Fin 1, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        cyl (squashPos (fun _ _ => 1) (fun _ _ => 0) a θ) θ ∉
          tubularChart (squashPos (fun _ _ => 1) (fun _ _ => 0) (0 : Fin 1)) η '' standardBall →
        ∃ k : ℤ, bumpTurning 1 0 a θ = k * (2 * Real.pi) := fun a θ hθ hout => by
      rw [hbump a θ hθ]
      obtain rfl : a = 0 := Subsingleton.elim _ _
      rcases le_total θ (Real.pi - 1) with h1 | h1
      · exact ⟨0, by rw [bumpTurn_values.1 h1]; simp⟩
      rcases le_total (Real.pi + 1) θ with h2 | h2
      · exact ⟨1, by rw [bumpTurn_values.2 h2]; simp⟩
      refine absurd ⟨!₂[θ - Real.pi, 0, 0], fun i => ?_, ?_⟩ hout
      · fin_cases i <;> simp
        rw [abs_le]
        constructor <;> linarith
      · rw [tubularChart_line, add_sub_cancel]
    unfold AgreeOff
    rw [points_turnedCurves h (hα m j) hf, points_turnedCurves h (hα m 0) hf]
    refine subset_antisymm (turnedPoints_diff_subset h (hα m j) fun a θ hθ hq => ?_)
      (turnedPoints_diff_subset h (hα m 0) fun a θ hθ hq => ?_) <;>
      obtain ⟨k, hk⟩ := hout a θ hθ hq
    · exact ⟨-(j * k), by simp only [α, hk]; push_cast; ring⟩
    · exact ⟨j * k, by simp only [α, hk]; push_cast; ring⟩
  · exact turnedClass_eq_of_confHomotopic (ConfHomotopic.refl h) h h (hα m j)
      (isTurning_stdTurning _ _)

end FurtherTheory.CurlPictures

end
