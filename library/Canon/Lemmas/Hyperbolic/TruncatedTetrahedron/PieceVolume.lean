/-
The volume of a piece of a truncated tetrahedron.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.PiecePicture
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Column
import Canon.Lemmas.Hyperbolic.TetrahedronVolume

/-!
# The volume of a piece

A piece is the region above the highest of four hemispheres over a triangle, so its volume is
`Hyperbolic.oneIdealVertexVolume` of its angles, and the volume of a truncated tetrahedron is
`UpperHalfSpace.TruncatedTetrahedron.pieceSum` at any ideal point.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.volume_eq_pieceSum`.
-/

noncomputable section

open Real Matrix MeasureTheory Set ComplexConjugate

namespace UpperHalfSpace.TruncatedTetrahedron

variable {α : Fin 6 → ℝ} {ν : Fin 4 → ℝ} {n : Fin 4 → Fin 4 → ℝ}

/-- The hyperbolic measure of a piece. -/
theorem hyperbolicMeasure_piece (h : IsHyperidealAngles α)
    (hn : ∀ i j, minkowskiPairing (n i) (n j) = -gramMatrix α i j) (hν : IsIdealPoint α ν)
    (hfut : 0 < (∑ j, ν j • n j) 0) (k : Fin 4) :
    hyperbolicMeasure (piece α ν n k) =
      ENNReal.ofReal (Hyperbolic.oneIdealVertexVolume (pieceAngle α ν k) (pieceBottom α ν k)) := by
  obtain ⟨u, A, r, hpic, -, -, hvol⟩ := exists_picture h hn hν hfut k
  rw [hvol, ← hpic.lintegral_column]
  set K : Set ℂ := {z | ∀ i, (z * conj (u i)).re ≤ cos (pieceBottom α ν k i)} with hKdef
  set N : Set ℂ := Metric.sphere 0 1 with hNdef
  have hN : (MeasureTheory.volume : Measure ℂ) N = 0 := Measure.addHaar_sphere _ _ _
  have hKm : MeasurableSet K := by
    simp only [hKdef, ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (Complex.measurable_re.comp (measurable_id.mul_const _)) measurable_const
  have hK'm : MeasurableSet (K \ N) := hKm.diff Metric.isClosed_sphere.measurableSet
  have hset : {P : Hyperbolic.UpperHalfSpace |
      (∀ i, (P.z * conj (u i)).re ≤ cos (pieceBottom α ν k i)) ∧
        1 ≤ Complex.normSq P.z + P.t ^ 2 ∧
        ∀ i, r i ^ 2 ≤ Complex.normSq (P.z - A i) + P.t ^ 2} =
      {P | P.z ∈ K ∧ Hyperbolic.columnHeight A r P.z ≤ P.t} := by
    ext P
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h1, h2⟩
      refine Hyperbolic.columnHeight_le ((Real.sqrt_le_left P.t_pos.le).2 (by linarith))
        fun i => (Real.sqrt_le_left P.t_pos.le).2 (by linarith [h2 i])
    · intro hle
      have h1 := (Real.sqrt_le_left P.t_pos.le).1 ((le_max_left _ _).trans hle)
      refine ⟨by linarith, fun i => ?_⟩
      have h2 := (Real.sqrt_le_left P.t_pos.le).1
        ((Hyperbolic.sqrt_le_columnHeight A r i P.z).trans hle)
      linarith
  have hdiff : MeasureTheory.volume {P : Hyperbolic.UpperHalfSpace |
        P.z ∈ K ∧ Hyperbolic.columnHeight A r P.z ≤ P.t} =
      MeasureTheory.volume {P : Hyperbolic.UpperHalfSpace |
        P.z ∈ K \ N ∧ Hyperbolic.columnHeight A r P.z ≤ P.t} := by
    refine le_antisymm ?_ (measure_mono fun P hP => ⟨hP.1.1, hP.2⟩)
    refine (measure_mono (t := {P : Hyperbolic.UpperHalfSpace |
      P.z ∈ K \ N ∧ Hyperbolic.columnHeight A r P.z ≤ P.t} ∪
      {P : Hyperbolic.UpperHalfSpace | P.z ∈ N}) fun P hP => ?_).trans
      ((measure_union_le _ _).trans_eq
        (by rw [Hyperbolic.UpperHalfSpace.volume_setOf_z_mem_eq_zero hN, add_zero]))
    by_cases hz : P.z ∈ N
    · exact .inr hz
    · exact .inl ⟨⟨hP.1, hz⟩, hP.2⟩
  rw [hset, hdiff, Hyperbolic.UpperHalfSpace.volume_setOf_mem_and_le hK'm
    (Hyperbolic.measurable_columnHeight A r) fun z hz => ?_]
  · exact setLIntegral_congr (sdiff_null_ae_eq_self hN)
  · refine hpic.columnHeight_pos hz.1 fun hne => hz.2 ?_
    rw [hNdef, mem_sphere_zero_iff_norm, Complex.norm_def, hne, Real.sqrt_one]

variable (T : TruncatedTetrahedron)

/-- The ideal point of a truncated tetrahedron lies on the future side. -/
theorem sum_smul_unitNormal_zero_pos {ν : Fin 4 → ℝ} (hν : IsIdealPoint T.angles ν) :
    0 < (∑ j, ν j • T.unitNormal j) 0 := by
  set p := ∑ j, ν j • T.unitNormal j with hp
  have hn := T.minkowskiPairing_unitNormal
  have hd := T.isHyperidealAngles_angles.det_gramMatrix_neg.ne
  have hpp : minkowskiPairing p p = 0 := minkowskiPairing_sum_smul_self hn hν
  have hpos : 0 < minkowskiPairing p T.axis := by
    rw [axis, minkowskiPairing_sum_right]
    refine Finset.sum_pos (fun t _ => ?_) Finset.univ_nonempty
    rw [minkowskiPairing_smul_right, T.dualVertex_eq_gramDual,
      minkowskiPairing_sum_smul_gramDual hd hn, ← T.dualVertex_eq_gramDual]
    exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2
      (T.minkowskiPairing_dualVertex_self_neg t)))) (hν.1 t)
  rcases lt_trichotomy (p 0) 0 with h0 | h0 | h0
  · have h1 := minkowskiPairing_pos (x := -p)
      (by simp only [minkowskiPairing, Pi.neg_apply] at hpp ⊢; linarith) (by simpa using h0)
      T.axis_self_pos T.axis_zero_pos
    simp only [minkowskiPairing, Pi.neg_apply] at h1 hpos
    linarith
  · simp only [minkowskiPairing, h0] at hpp
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    have h2 : p 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    have h3 : p 3 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    simp [minkowskiPairing, h0, h1, h2, h3] at hpos
  · exact h0

/-- **The volume of a truncated tetrahedron from its angles and any ideal point.** -/
theorem volume_eq_pieceSum {ν : Fin 4 → ℝ} (hν : IsIdealPoint T.angles ν) :
    T.volume = pieceSum T.angles ν := by
  have hpiece := hyperbolicMeasure_piece T.isHyperidealAngles_angles T.minkowskiPairing_unitNormal
    hν (T.sum_smul_unitNormal_zero_pos hν)
  rw [T.volume_eq_sum_piece hν fun k => by rw [hpiece]; exact ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨u, A, r, hpic, -⟩ := exists_picture T.isHyperidealAngles_angles
    T.minkowskiPairing_unitNormal hν (T.sum_smul_unitNormal_zero_pos hν) k
  rw [hpiece, ENNReal.toReal_ofReal hpic.oneIdealVertexVolume_nonneg]

/-- **A truncated tetrahedron has finite measure.** -/
theorem hyperbolicMeasure_toSet_lt_top : hyperbolicMeasure T.toSet < ⊤ := by
  obtain ⟨ν, hν⟩ := exists_isIdealPoint T.isHyperidealAngles_angles
  refine lt_top_iff_ne_top.2 (T.hyperbolicMeasure_toSet_ne_top hν fun k => ?_)
  rw [hyperbolicMeasure_piece T.isHyperidealAngles_angles T.minkowskiPairing_unitNormal hν
    (T.sum_smul_unitNormal_zero_pos hν)]
  exact ENNReal.ofReal_ne_top

end UpperHalfSpace.TruncatedTetrahedron
