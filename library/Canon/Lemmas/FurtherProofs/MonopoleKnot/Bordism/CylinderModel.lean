/-
Cylinders with spin-c structures which are exactly given ones on the ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Cylinders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Later
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Model
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Basic
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Models of cylinders

A bordism whose components are cylinders carries a spin-c structure which is that of given data on
the whole cylinders.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.IsCylinder.exists_model`: cylinders over the data.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism.IsCylinder

open InstantonKnot

variable {m : ℕ} {Y : Fin m → FramedSlice} {X : Bordism Y Y}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (Y i).Slice) X.Space}

/-- **Cylinders have models** which are the cylinders over the data. -/
theorem exists_model (h : X.IsCylinder c) (N : ∀ i, (Y i).FloerData) :
    ∃ M : X.Model N N, M.ends.IsCylinder c := by
  obtain ⟨r, hr⟩ := h.exists_shift
  have hX := (X.later zero_le_one).isEndSystem
  have h1 (i : Fin m) : (N i).toSliceDatum.metric.cylinder.IsIdentification X.frame (c i) :=
    ⟨(h.isIdentification i).1, (h.isIdentification i).2, (h.isIdentification i).3⟩
  have hp := MetricBundle.isIdentification_gather h1 h.iUnion_target h.disjoint
    fun i => (N i).toSliceDatum.spinc.plus
  have hm := MetricBundle.isIdentification_gather h1 h.iUnion_target h.disjoint
    fun i => (N i).toSliceDatum.spinc.minus
  have hT (i : Fin m) (s : ℝ) := (sliceSpinors (Y i).isLocalFrameOn (N i).contMDiff_field
    (N i).field_ne_zero).toMetricBundle.isIdentification_translate s
  have hi' (i : Fin m) (p : ℝ × (Y i).Slice) (hp : p.1 < 0) :
      ((X.later zero_le_one).incoming i).map p = c i (p.1 - (r + 1), p.2) := by
    refine ((hr i (p.1 + -1 * 1, p.2)).1 (add_lt_of_lt_of_nonpos hp (by norm_num))).trans ?_
    exact congrArg (fun t => c i (t, p.2)) (by ring)
  have ho' (i : Fin m) (p : ℝ × (Y i).Slice) (hp : 0 < p.1) :
      ((X.later zero_le_one).outgoing i).map p = c i (p.1 + (r + 1), p.2) := by
    refine ((hr i (p.1 + 1 * 1, p.2)).2 (by linarith)).trans ?_
    exact congrArg (fun t => c i (t, p.2)) (by ring)
  have hi (i : Fin m) : ((X.later zero_le_one).incoming i).map ≈
      ((translate (Y i).Slice (-(r + 1))).trans (c i)).restrOpen {p | 0 < -1 * p.1}
        (isOpen_lt continuous_const (continuous_const.mul continuous_fst)) := by
    refine ⟨ext fun p => ?_, fun p hp => ?_⟩
    · refine (((X.later zero_le_one).incoming i).mem_source_map p).trans ?_
      exact ⟨fun h1 => ⟨⟨trivial, h.source_eq i ▸ mem_univ _⟩, h1⟩, fun h1 => h1.2⟩
    · exact hi' i p (neg_pos.1 (hp.2.trans_eq (neg_one_mul p.1)))
  have ho (i : Fin m) : ((X.later zero_le_one).outgoing i).map ≈
      ((translate (Y i).Slice (r + 1)).trans (c i)).restrOpen {p | 0 < 1 * p.1}
        (isOpen_lt continuous_const (continuous_const.mul continuous_fst)) := by
    refine ⟨ext fun p => ?_, fun p hp => ?_⟩
    · refine (((X.later zero_le_one).outgoing i).mem_source_map p).trans ?_
      exact ⟨fun h1 => ⟨⟨trivial, h.source_eq i ▸ mem_univ _⟩, h1⟩, fun h1 => h1.2⟩
    · exact ho' i p (hp.2.trans_eq (one_mul p.1))
  refine ⟨⟨⟨.gather h1 h.iUnion_target, MetricFrame.isIdentification_refl_iff.2 rfl,
    .gather h1 h.iUnion_target h.disjoint fun i => (N i).toSliceDatum.spinc⟩,
    { sign_mul_self := by rintro (i | i) <;> norm_num
      map
        | .inl i => ((X.later zero_le_one).incoming i).map
        | .inr i => ((X.later zero_le_one).outgoing i).map
      mem_source_map
        | .inl i => ((X.later zero_le_one).incoming i).mem_source_map
        | .inr i => ((X.later zero_le_one).outgoing i).mem_source_map
      isIdentification
        | .inl i => ((((hT i _).trans (hp i)).restrOpen _).of_eqOnSource (hi i)).toIsIdentification
        | .inr i => ((((hT i _).trans (hp i)).restrOpen _).of_eqOnSource (ho i)).toIsIdentification
      time := (X.later zero_le_one).time
      isEndSystem :=
        { contMDiff := hX.contMDiff
          isCompact_le := hX.isCompact_le
          apply_map
            | .inl i => hX.apply_map (.inl i)
            | .inr i => hX.apply_map (.inr i)
          iUnion_target := iUnion_sum.trans (iUnion_sum.symm.trans hX.iUnion_target)
          disjoint := by
            rintro (i | i) (j | j) h
            exacts [hX.disjoint h, hX.disjoint h, hX.disjoint h, hX.disjoint h] }
      isIdentification_plus
        | .inl i => (((hT i _).trans (hp i)).restrOpen _).of_eqOnSource (hi i)
        | .inr i => (((hT i _).trans (hp i)).restrOpen _).of_eqOnSource (ho i)
      isIdentification_minus
        | .inl i => (((hT i _).trans (hm i)).restrOpen _).of_eqOnSource (hi i)
        | .inr i => (((hT i _).trans (hm i)).restrOpen _).of_eqOnSource (ho i) },
    fun i p _ => ?_, fun i p _ => ?_⟩, ?_⟩
  · exact congrArg (fun t => (X.incoming i).map (p.1 + t, p.2)) (neg_one_mul 1)
  · exact congrArg (fun t => (X.outgoing i).map (p.1 + t, p.2)) (one_mul 1)
  · exact ⟨h.source_eq, hp, hm, h.disjoint, h.iUnion_target, r + 1, fun i p => ⟨hi' i p, ho' i p⟩⟩

end FurtherProofs.MonopoleKnot.Bordism.IsCylinder
