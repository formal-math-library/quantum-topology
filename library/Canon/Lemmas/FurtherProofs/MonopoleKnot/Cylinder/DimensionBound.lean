/-
Lower bounds for the dimensions of monopoles on cylinders.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.OpenAllowed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Constant
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Height

/-!
# Lower bounds for the dimension

If the determinant line has a flat connection, then the functional of a slice is a function of the
classes of critical points, and so is the flow between them.  So there are only finitely many
dimensions of monopoles on a cylinder.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_le_flow`: the flow between critical
  points.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_le_dimension`: the dimension
  of monopoles.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **The flow between critical points** is bounded below if the determinant line has a flat
connection. -/
theorem SliceDatum.IsRegular.exists_le_flow {D : SliceDatum} (hD : D.IsRegular)
    (hf : HasFlatConnection D.isLocalFrameOn D.field) : ∃ m : ℤ, ∀ {a b : D.CriticalClass} {x y},
      a.IsRepresentedBy x → b.IsRepresentedBy y → m ≤ D.flow x y := by
  have := hD.finite_criticalClass
  obtain ⟨C, hC⟩ := hD.exists_abs_functional_le hf
  obtain ⟨h, hh⟩ := D.exists_isHeight
  obtain ⟨B, hB⟩ := (finite_range fun a => |h a|).bddAbove
  refine ⟨⌊-(2 * C + 2 * B) / (2 * Real.pi ^ 2)⌋, fun {a b x y} hx hy => ?_⟩
  have h1 := hh hx hy
  have h2 := abs_le.1 (hC x hx.isMonopole.toIsStationary)
  have h3 := abs_le.1 (hC y hy.isMonopole.toIsStationary)
  have h4 := abs_le.1 (hB (mem_range_self a))
  have h5 := abs_le.1 (hB (mem_range_self b))
  refine Int.cast_le (R := ℝ).1 ((Int.floor_le _).trans ?_)
  rw [div_le_iff₀ (by positivity)]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {D : SliceDatum}
  {W : S.Cobordism (fun _ : Unit => D) fun _ : Unit => D}
  {j : Unit → OpenPartialHomeomorph (ℝ × D.Slice) M}

/-- **The dimension of monopoles** on a cylinder is bounded below if the determinant line has a flat
connection. -/
theorem SpincBundle.Cobordism.IsCylinder.exists_le_dimension (h : W.IsCylinder j) (hD : D.IsRegular)
    (hf : HasFlatConnection D.isLocalFrameOn D.field) : ∃ m : ℤ,
      ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
        {P : S.Family Λ}, P.IsCylindrical W → ∀ {x d},
          ∀ z ∈ (P.problem fun _ _ => ()).solutions (W.ofDimension (P.problem fun _ _ => ()) x d),
            m + finrank ℝ Λ ≤ d := by
  obtain ⟨m, hm⟩ := hD.exists_le_flow hf
  refine ⟨m, fun {Λ _ _ _ P} hP x d z hz => ?_⟩
  have hC := S.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const
  obtain ⟨w, hw, hzw, y, hy, hwy⟩ := Ends.exists_isAsymptotic_of_mem_withLimits W
    (Sum.rec (fun _ => hD) fun _ => hD) hP.hasEnds hz.1 hz.2.1
  obtain ⟨L, hL, -, hi⟩ := h.hasDimension hP hC (l := z.1) (v := w) (x := fun i => y (.inl i))
    (y := fun i => y (.inr i)) (fun i => hD.isNondegenerate (hy (.inl i)).isMonopole)
    (fun i => hD.isNondegenerate (hy (.inr i)).isMonopole)
    ⟨hwy.1, Sum.rec (fun i => hwy.2 (.inl i)) fun i => hwy.2 (.inr i)⟩
  obtain ⟨L', hL', -, hi'⟩ :=
    (P.isGaugeInvariant_problem hC).hasDimension hz.1.isField hw hzw hz.2.2
  rw [hL.eq hL', hi', finrank_zero_of_subsingleton (M := Unit), Fintype.sum_unique] at hi
  have h2 := hm (hy (.inl ())) (hy (.inr ()))
  rw [hi]
  simpa using h2

end FurtherProofs.MonopoleKnot
