import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Finger.Proofs.GuardLoops
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.TamedContinuation

/-!
# Admitted stages

A stage that a flavour admits for a `Spinᶜ` structure has guards, and guards of loops give the
antichain of domains that the flavour asks for on the generators of the structure (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Lemmas 4.13
and 4.14).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.admitsFlavour_spinSet`: the generators of the structure
  admit the flavour. -/

open scoped Manifold ContDiff

open Set Function Canon HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- A set off the two families of a diagram is off the curves. -/
theorem subset_offCurves_of_disjoint {D : PointedDiagram} {Q : Set D.Surface}
    (h : Disjoint Q (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)) :
    Q ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
  fun _ hq => disjoint_left.1 h hq

/-- **An admitted stage admits the flavour** on the generators of the structure. -/
theorem admitsFlavour_spinSet [ConnectedSpace M.carrier] (hA : A.IsAdmissibleFor o f s) :
    AdmitsFlavour A.diagram (A.spinSet s) f := by
  obtain ⟨Q, -, hQ⟩ := exists_isGuard A.isSystemPair_self (o := o) (f := f) (s := s) hA
  have hQc := subset_offCurves_of_disjoint hQ.1
  by_cases hf : (-1 : ℤ) ∈ f.levels
  · exact .inl ((hQ.hasStrongLoopGuard hA.1 hf).hasStrongDomainAntichain
      (union_subset hQc (range_subset_iff.2 A.diagram.w_notMem)))
  · exact .inr ⟨(hQ.hasLoopGuard hA.1).hasDomainAntichain hQc,
      bddBelow_levels_of_neg_one_notMem hf⟩

end FurtherProofs.DInvariant.FloerTheory

end
