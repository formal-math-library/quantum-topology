/-
Bifolds with cylindrical ends are countable unions of compact sets.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Ends

/-!
# The space of a bifold with ends

A bifold of dimension four with finitely many cylindrical ends over closed bifolds is a countable
union of compact sets, so open covers have countable subcovers.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.sigmaCompactSpace`
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ}

/-- **A bifold with finitely many ends** is a countable union of compact sets. -/
theorem BifoldEnds.sigmaCompactSpace [Finite κ] (D : BifoldEnds g P N ε ρ) :
    SigmaCompactSpace W := by
  have h1 (e : κ) : IsSigmaCompact (D.collar e '' {p | ρ e < ε e * p.1}) := by
    have := (D.isPiece e).isOpen.locallyCompactSpace
    have h2 : Continuous fun q : {t | ρ e < ε e * t} × (N e).Space => D.collar e (q.1, q.2) :=
      (D.isPiece e).map.continuousOn.comp_continuous
        (f := fun q : {t | ρ e < ε e * t} × (N e).Space => ((q.1 : ℝ), q.2)) (by fun_prop)
          fun q => ⟨q.1.2, mem_univ _⟩
    refine (congrArg IsSigmaCompact (Subset.antisymm ?_ ?_)).mpr (isSigmaCompact_range h2)
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(⟨p.1, hp⟩, p.2), rfl⟩
    · rintro _ ⟨q, rfl⟩
      exact ⟨(q.1, q.2), q.1.2, rfl⟩
  have h2 := isSigmaCompact_iUnion (fun b : Bool => cond b
    (⋃ e, D.collar e '' {p | ρ e + 0 < ε e * p.1})ᶜ (⋃ e, D.collar e '' {p | ρ e < ε e * p.1}))
      (Bool.rec (isSigmaCompact_iUnion _ h1) (D.isCompact le_rfl).isSigmaCompact)
  rw [← union_eq_iUnion] at h2
  simp only [add_zero, compl_union_self] at h2
  exact isSigmaCompact_univ_iff.1 h2

end FurtherProofs.Orbifold.Official
