/-
Metrics which are carried to other orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gram

/-!
# Metrics which are carried to other orbifolds

A metric on a piece of an orbifold with frames, which is the given one off a closed part of the
piece, extends to the whole orbifold.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.exists_stretch`: the metric which is
  carried.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- **Metrics are carried along identifications**, if they are the given one off a closed set. -/
theorem MetricFrame.IsIdentification.exists_stretch (h : T'.IsIdentification T j) (G' : T'.Stretch)
    {C : Set X} (hC : IsClosed C) (hCj : C ⊆ j.target)
    (hG' : ∀ x ∈ j.source, j x ∉ C → G'.toFun x = 1) :
    ∃ G : T.Stretch, (∀ x ∈ j.source, G.toFun (j x) = G'.toFun x) ∧ ∀ x ∉ C, G.toFun x = 1 := by
  classical
  let P (y : X) : Matrix (Fin n) (Fin n) ℝ := if y ∈ j.target then G'.toFun (j.symm y) else 1
  have hP {y : X} (hy : y ∈ j.target) : P y = G'.toFun (j.symm y) := if_pos hy
  have hP1 {y : X} (hy : y ∉ C) : P y = 1 := by
    by_cases h1 : y ∈ j.target
    · rw [hP h1, hG' _ (j.map_target h1) (by rwa [j.right_inv h1])]
    · exact if_neg h1
  refine ⟨⟨P, fun y => ?_, contMDiffOn_matrix fun x => ?_⟩, fun x hx => ?_, fun x => hP1⟩
  · by_cases h1 : y ∈ j.target
    · exact hP h1 ▸ G'.det_pos _
    · rw [show P y = 1 from if_neg h1, Matrix.det_one]
      exact one_pos
  · by_cases hx : x ∈ C
    · have hx' := j.map_target (hCj hx)
      obtain ⟨e, he⟩ := h _ hx'
      have hes := he.toIsLift.symm
      rw [j.right_inv (hCj hx)] at hes
      have hk := T.cover.mem_source_index (lift x)
      set k := T.cover.index (lift x)
      have hl := T'.cover.mem_source_index (lift (j.symm x))
      set l := T'.cover.index (lift (j.symm x))
      refine ⟨fun y => (T'.cover.derivMatrix T.cover e (e.symm y))ᵀ *
        G'.toFun (proj (e.symm y)) * T'.cover.derivMatrix T.cover e (e.symm y), fun a b => ?_, ?_⟩
      · have hO := ((e.isOpen_inter_preimage_symm (T'.cover.isOpen_source l)).inter
          (T.cover.isOpen_source k)).mem_nhds ⟨⟨hes.lift_mem_source, by
            rw [mem_preimage, hes.apply_lift]; exact hl⟩, hk⟩
        have h1 (p q : Fin n) := (InstantonKnot.MetricFrame.contMDiffOn_pushMatrix
          he.contMDiffOn he.contMDiffOn_symm k l p q).contMDiffAt hO
        have h2 (p q : Fin n) := ((G'.contMDiffOn l p q).contMDiffAt
          ((T'.cover.isOpen_source l).mem_nhds hl)).comp_of_eq
            (hes.contMDiffAt hes.lift_mem_source) hes.apply_lift
        refine (contMDiffAt_finsetSum (t := Finset.univ) fun q _ =>
          (contMDiffAt_finsetSum (t := Finset.univ) fun p _ => (h1 p a).mul (h2 p q)).mul
            (h1 q b)).congr_of_eventuallyEq ?_
        filter_upwards [hO] with y ⟨⟨hy, _⟩, hyk⟩
        have h3 := InstantonKnot.MetricFrame.pushMatrix_eq (T' := T'.cover) l hyk fun i => by
          have h4 := InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e
            (e.symm y) i
          rwa [e.right_inv hy] at h4
        have h4 (A : Matrix (Fin n) (Fin n) ℝ) :
            (T'.cover.turn l (e.symm y))ᵀ * (T'.cover.turn l (e.symm y) * A) = A := by
          rw [← Matrix.mul_assoc, T'.cover.transpose_mul_turn, one_mul]
        have h5 : T.cover.turn k y * ((T'.cover.derivMatrix T.cover e (e.symm y))ᵀ *
            G'.toFun (proj (e.symm y)) * T'.cover.derivMatrix T.cover e (e.symm y)) *
              (T.cover.turn k y)ᵀ = (T'.cover.pushMatrix T.cover e k l y)ᵀ *
                (T'.cover.turn l (e.symm y) * G'.toFun (proj (e.symm y)) *
                  (T'.cover.turn l (e.symm y))ᵀ) * T'.cover.pushMatrix T.cover e k l y := by
          rw [h3]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, h4]
        exact (congrFun (congrFun h5 a) b).trans (by simp [Matrix.mul_apply])
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds hes.lift_mem_source)] with y hy hye
        have h1 : e.symm y ∈ insert (lift (j.symm x)) regular :=
          hy.imp (fun h => by rw [h, hes.apply_lift]) (hes.mem_regular_iff hye).2
        have h2 : T'.cover.derivMatrix T.cover e (e.symm y) = 1 :=
          T.cover.eq_of_sum_smul_frame_eq (x := e (e.symm y)) fun i =>
            (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e _ i).symm.trans
              ((he.mfderiv_frame i (e.map_target hye) h1).trans (by simp [Matrix.one_apply]))
        have h3 : proj (e.symm y) = j.symm (proj y) := hes.proj_apply hye
        simp [h2, h3, hP (hes.proj_mem_source hye)]
    · refine ⟨fun _ => 1, fun a b => ?_, ?_⟩
      · simp only [mul_one, InstantonKnot.MetricFrame.turn_mul_transpose]
        exact contMDiffAt_const
      · have h2 : ∀ᶠ y : Cover I X in 𝓝 (lift x), (proj y : X) ∉ C :=
          (hC.isOpen_compl.preimage continuous_proj).mem_nhds (by rwa [mem_preimage, proj_lift])
        exact (h2.mono fun y hy => hP1 hy).filter_mono nhdsWithin_le_nhds
  · exact (hP (j.map_source hx)).trans (congrArg G'.toFun (j.left_inv hx))

end FurtherProofs.Orbifold
