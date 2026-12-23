/-
Lemmas only: the middle pair of a thin slide has zero differential modulo two.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.NiceModel
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCrossings
import Canon.Lemmas.FloerAnalysis.HS.SlideConfigExists
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Extend.HatRankMoves
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Extend.NiceRank

/-!
# The middle pair of a thin slide

The circles before a slide with the family of the nice model realise the model, and the thin
family is isotopic to that family off the basepoints.  So the circles before the slide and the
thin family have as many generators as the hat homology modulo two has dimensions, the
differential vanishes at generic paths and every generator is a cycle, in particular the top
through which the triangles of the slide go (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Lemma 9.4).

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Proofs.MiddleCycle`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.Slide.holdsForGenericPath_hatMatrix_thin_eq_zero`: the matrix.
* `FloerTheory.BorderedUniqueness.Slide.holdsForGenericPath_hatDifferential_thin_eq_zero`: cycles.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FarFloer.Based
open FloerAnalysis.Isotopy (isSmoothCircleIsotopy_mono)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam exists_niceModel natCard_generator_thin_le)
open scoped Manifold ContDiff
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Slide

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Slide

variable {D : BasedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K} {ν η : ℝ}

/-- **The middle pair of a thin slide** has zero differential modulo two at generic paths. -/
theorem holdsForGenericPath_hatMatrix_thin_eq_zero (P : IsThinParam B ν η)
    (hwK : range D.w ⊆ K) (hcore : IsDiagramFamily D B.coreCurve)
    (hc : IsDiagramFamily D (thinFamily B ν η))
    (hx : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
    (hadm : (withCircles hcore hc hx).IsAdmissible) (A : AnalyticData (withCircles hcore hc hx)) :
    A.HoldsForGenericPath fun J => hatMatrix (withCircles hcore hc hx) J = 0 := by
  classical
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨c, hc', hdisj, hiso, hxc, hmodel⟩ := exists_niceModel P
  have hnice : IsDiagramFamily D c := hc.move (finite_range D.w).isClosed Subset.rfl
    (isSmoothCircleIsotopy_mono hiso hwK) (fun l => (hc' l).1) hdisj
  obtain ⟨idx, T, hlow, hup, hquarter⟩ := hmodel (range D.w) hwK fun p hp =>
    let ⟨m, hm, _⟩ := hcore.component p hp
    ⟨_, mem_range_self m, hm⟩
  let R : NiceRealisation (withCircles hcore hnice hxc)
      {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} := ⟨idx, T, hlow, hup, hquarter⟩
  have hsame : Extend.HasSameHatRank (withCircles hcore hnice hxc) (withCircles hcore hc hx) :=
    Extend.hasSameHatRank_of_isotopic (D := withCircles hcore hnice hxc) R.isAdmissible
      (a := B.coreCurve) (c := thinFamily B ν η)
      ⟨hcore.isSmoothEmbedding, hcore.disjoint, hcore.w_notMem, hcore.component⟩
      ⟨hc.isSmoothEmbedding, hc.disjoint, hc.w_notMem, hc.component⟩ hx hadm
      (HS.isSmoothCircleIsotopy_of_range_eq hcore.isSmoothEmbedding
        (fun i => disjoint_left.2 fun p hp ⟨m, hm⟩ =>
          hcore.w_notMem m (hm ▸ mem_iUnion.2 ⟨i, hp⟩)) hcore.disjoint rfl)
      (MOV.isSmoothCircleIsotopy_symm (isSmoothCircleIsotopy_mono hiso hwK))
  have hd : Fintype.card {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} + 2 = D.d := by
    have := Fintype.card_congr idx
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at this
    omega
  exact Extend.holdsForGenericPath_hatMatrix_eq_zero_of_nice R
    ((natCard_generator_thin_le P).trans (Nat.pow_le_pow_right two_pos hd.ge)) hsame A

/-- Every generator of the middle pair of a thin slide is a cycle at generic paths. -/
theorem holdsForGenericPath_hatDifferential_thin_eq_zero (P : IsThinParam B ν η)
    (hwK : range D.w ⊆ K) (hcore : IsDiagramFamily D B.coreCurve)
    (hc : IsDiagramFamily D (thinFamily B ν η))
    (hx : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
    (hadm : (withCircles hcore hc hx).IsAdmissible) (A : AnalyticData (withCircles hcore hc hx)) :
    A.HoldsForGenericPath fun J =>
      ∀ θ, (withCircles hcore hc hx).hatDifferential J (Finsupp.single θ 1) = 0 :=
  NearlySymmetricData.HoldsForGenericPath.mono
    (holdsForGenericPath_hatMatrix_thin_eq_zero P hwK hcore hc hx hadm A)
    fun _ hJ θ => Finsupp.ext fun y => congrFun (congrFun hJ θ) y

end FloerTheory.BorderedUniqueness.Slide

end FurtherProofs.ImmersedCurves
