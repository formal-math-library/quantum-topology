import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.NormalCoordinates
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CoreChart

/-!
# Normal coordinates of the core

Near the core of the fibre over three close points there are two holomorphic normal coordinates.
With the point of the smaller slice they determine the point.

## Main definitions and results

* `SeidelSmith.normalPair`, `SeidelSmith.normalMatrix`: the coordinates, and the matrix from them.
* `SeidelSmith.normalMatrix_normalPair`: on the fibre they are inverse to each other.
-/

open Function Matrix FurtherProofs.SeidelSmith SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {i : Fin n} {B C : Matrix (Fin 2) (Fin 2) ℂ}

/-- Two normal coordinates near the core. -/
def normalPair (i : Fin n) (B C : Matrix (Fin 2) (Fin 2) ℂ)
    (w : Slice n × Matrix (Fin 2) (Fin 2) ℂ) : ℂ × ℂ :=
  let P := coreProjection i w.1
  ((P * w.2 * (1 - P) * C).trace / (P * w.2).trace,
    ((1 - P) * w.2 * P * B).trace / (P * B * (1 - P) * C).trace)

/-- The matrix with given normal coordinates. -/
def normalMatrix (i : Fin n) (B C : Matrix (Fin 2) (Fin 2) ℂ) (η : ℝ) (w : Slice n × (ℂ × ℂ)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let P := coreProjection i w.1
  let a := w.2.1 * w.2.2
  a • (1 - P) + (a ^ 2 - (η : ℂ) ^ 2) • P +
    (w.2.1 * (a ^ 2 - (η : ℂ) ^ 2) / (P * B * (1 - P) * C).trace) • (P * B * (1 - P)) +
      w.2.2 • ((1 - P) * C * P)

/-- The trace is smooth. -/
theorem contDiff_trace : ContDiff ℂ ω fun m : Matrix (Fin 2) (Fin 2) ℂ => m.trace :=
  (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ)).contDiff

/-- The normal coordinates are smooth. -/
theorem contDiffAt_normalPair {w : Slice n × Matrix (Fin 2) (Fin 2) ℂ}
    (h1 : (coreProjection i w.1 * w.2).trace ≠ 0)
    (h2 : (coreProjection i w.1 * B * (1 - coreProjection i w.1) * C).trace ≠ 0) :
    ContDiffAt ℂ ω (normalPair i B C) w := by
  have hP : ContDiffAt ℂ ω (fun w : Slice n × Matrix (Fin 2) (Fin 2) ℂ => coreProjection i w.1) w :=
    ((contDiff_coreProjection i).comp contDiff_fst).contDiffAt
  have hR := (contDiffAt_const (c := (1 : Matrix (Fin 2) (Fin 2) ℂ))).sub hP
  have hm : ContDiffAt ℂ ω (fun w : Slice n × Matrix (Fin 2) (Fin 2) ℂ => w.2) w := contDiffAt_snd
  have ht : ∀ {f : Slice n × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ},
      ContDiffAt ℂ ω f w → ContDiffAt ℂ ω (fun w => (f w).trace) w := fun hf =>
    contDiff_trace.contDiffAt.comp w hf
  exact ((ht (((hP.mul hm).mul hR).mul contDiffAt_const)).div (ht (hP.mul hm)) h1).prodMk
    ((ht (((hR.mul hm).mul hP).mul contDiffAt_const)).div
      (ht (((hP.mul contDiffAt_const).mul hR).mul contDiffAt_const)) h2)

/-- The matrix depends smoothly on the coordinates. -/
theorem contDiffAt_normalMatrix {w : Slice n × (ℂ × ℂ)} (η : ℝ)
    (h : (coreProjection i w.1 * B * (1 - coreProjection i w.1) * C).trace ≠ 0) :
    ContDiffAt ℂ ω (normalMatrix i B C η) w := by
  have hP : ContDiffAt ℂ ω (fun w : Slice n × (ℂ × ℂ) => coreProjection i w.1) w :=
    ((contDiff_coreProjection i).comp contDiff_fst).contDiffAt
  have hR := (contDiffAt_const (c := (1 : Matrix (Fin 2) (Fin 2) ℂ))).sub hP
  have hx : ContDiffAt ℂ ω (fun w : Slice n × (ℂ × ℂ) => w.2.1) w := by fun_prop
  have hy : ContDiffAt ℂ ω (fun w : Slice n × (ℂ × ℂ) => w.2.2) w := by fun_prop
  have he := ((hx.mul hy).pow 2).sub (contDiffAt_const (c := (η : ℂ) ^ 2))
  have hB := (hP.mul (contDiffAt_const (c := B))).mul hR
  exact ((((hx.mul hy).smul hR).add (he.smul hP)).add
    (((hx.mul he).div (contDiff_trace.contDiffAt.comp w (hB.mul contDiffAt_const)) h).smul hB)).add
      (hy.smul ((hR.mul contDiffAt_const).mul hP))

/-- The value of the second diagonal block, real on the sphere bundles. -/
def blockValue (i : Fin n) (w : Slice n × Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ((1 - coreProjection i w.1) * w.2).trace

/-- The value depends holomorphically on the coordinates. -/
theorem contDiff_blockValue (i : Fin n) : ContDiff ℂ ω (blockValue i) :=
  contDiff_trace.comp ((contDiff_const.sub ((contDiff_coreProjection i).comp contDiff_fst)).mul
    contDiff_snd)

/-- The normal coordinates determine the matrix, and their product is the value. -/
theorem normalMatrix_normalPair {η : ℝ} (hi : Injective (withPoint i 0))
    {w : Slice n × Matrix (Fin 2) (Fin 2) ℂ} (hw : w.1 ∈ fibre n (withPoint i 0))
    (hw' : coreChart i w ∈ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)))
    (h1 : (coreProjection i w.1 * w.2).trace ≠ 0)
    (h2 : (coreProjection i w.1 * B * (1 - coreProjection i w.1) * C).trace ≠ 0) :
    blockValue i w = (normalPair i B C w).1 * (normalPair i B C w).2 ∧
      normalMatrix i B C η (w.1, normalPair i B C w) = w.2 := by
  obtain ⟨h3, h4⟩ := coreProjection_spec hi hw
  obtain ⟨h5, h6⟩ := (coreChart_mem_fibre_iff hi hw w.2).1 hw'
  obtain ⟨h7, h8⟩ := eq_normal_coordinates h3 h4 h6 h2 h1 rfl rfl
  have h9 : (coreProjection i w.1 * w.2).trace =
      ((normalPair i B C w).1 * (normalPair i B C w).2) ^ 2 - (η : ℂ) ^ 2 := by
    rw [h5, h7]
    rfl
  refine ⟨h7, Eq.trans ?_ h8.symm⟩
  unfold normalMatrix
  simp only
  rw [← h9]
  rfl

end SeidelSmith
