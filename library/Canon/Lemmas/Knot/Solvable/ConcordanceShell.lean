/-
The shell between two far spheres, cut open along the cylinders of a concordance.
-/
import Canon.Lemmas.Knot.ConcordanceComplement.Space
import Canon.Lemmas.SingularHomology.TubeCoreComplement

/-!
# The shell between two far spheres

Two spheres around the origin far out on either side of the tubes of a concordance meet the tubes
in their conical ends only. The shell between them, without the cylinders, is one piece of the
cobordism between the zero surgeries.

## Main definitions and results

* `Knot.logNorm`, `Knot.CylinderTubes.shell`: the height and the shell.
* `Knot.CylinderTubes.IsHeights`, `Knot.CylinderTubes.exists_isHeights`: heights far enough out.
* `Knot.CylinderTubes.logNorm_embedding_of_nonpos`, `_of_one_le`: heights along the ends.
-/

open Set Metric Topology

namespace Knot

/-- The logarithm of the distance from the origin. -/
noncomputable def logNorm (v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))) : ℝ :=
  Real.log ‖(v : EuclideanSpace ℝ (Fin 4))‖

/-- The height is continuous. -/
theorem continuous_logNorm : Continuous logNorm :=
  continuous_subtype_val.norm.log fun v => norm_ne_zero_iff.2 v.2

namespace CylinderTubes

variable {m : ℕ} {p q : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)} {C : ConcordanceCylinders p q}
  (T : CylinderTubes C)

/-- The shell between the heights `a` and `b` without the cylinders. -/
def shell (a b : ℝ) : Set ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
  {v | v ∈ TubeCores.compl T.embedding ∧ a ≤ logNorm v ∧ logNorm v ≤ b}

/-- The middles of the tubes of radius one lie strictly between the heights `a` and `b`. -/
def IsHeights (a b : ℝ) : Prop :=
  a < 0 ∧ 1 < b ∧ ∀ i z u (w : ℂ), u ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
    a < logNorm (T.embedding i (z, u, w)) ∧ logNorm (T.embedding i (z, u, w)) < b

/-- There are heights far enough out. -/
theorem exists_isHeights : ∃ a b, T.IsHeights a b := by
  have h : ∀ i, ∃ B, ∀ x ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1,
      |logNorm (T.embedding i x)| ≤ B := fun i =>
    ((isCompact_univ.prod (isCompact_Icc.prod (isCompact_closedBall 0 1))).bddAbove_image
      (continuous_logNorm.comp (T.isOpenEmbedding_embedding i).continuous).abs.continuousOn).imp
      fun B hB x hx => hB ⟨x, hx, rfl⟩
  choose B hB using h
  let S : ℝ := ∑ i, |B i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨-S - 1, S + 2, by linarith, by linarith, fun i z u w hu hw => ?_⟩
  have h1 := (hB i (z, u, w) ⟨trivial, hu, mem_closedBall_zero_iff.2 hw⟩).trans
    ((le_abs_self (B i)).trans (Finset.single_le_sum (fun j _ => abs_nonneg (B j))
      (Finset.mem_univ i)))
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  constructor <;> linarith

/-- The height along the lower end. -/
theorem logNorm_embedding_of_nonpos (i : Fin m) (z : Circle) {u : ℝ} (w : ℂ) (hu : u ≤ 0) :
    logNorm (T.embedding i (z, u, w)) = u + logNorm (T.embedding i (z, 0, w)) := by
  have hw := mem_ball_zero_iff.1 (Homeomorph.unitBall w).2
  simp only [logNorm, embedding]
  rw [T.apply_of_nonpos i z u _ hw hu, norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le,
    Real.log_mul (Real.exp_pos u).ne' (norm_ne_zero_iff.2 (T.ne_zero i _ hw)), Real.log_exp]

/-- The height along the upper end. -/
theorem logNorm_embedding_of_one_le (i : Fin m) (z : Circle) {u : ℝ} (w : ℂ) (hu : 1 ≤ u) :
    logNorm (T.embedding i (z, u, w)) = u - 1 + logNorm (T.embedding i (z, 1, w)) := by
  have hw := mem_ball_zero_iff.1 (Homeomorph.unitBall w).2
  simp only [logNorm, embedding]
  rw [T.apply_of_one_le i z u _ hw hu, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 (T.ne_zero i _ hw)), Real.log_exp]

end CylinderTubes

end Knot
