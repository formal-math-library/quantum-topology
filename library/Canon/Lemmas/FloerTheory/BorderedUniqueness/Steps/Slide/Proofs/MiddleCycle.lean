/-
Lemmas only: the middle pair of a thin slide has zero differential modulo two.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.SlidPair

/-!
# The middle pair of a thin slide

With one basepoint the circles before a slide and a thin family have, for some system of
orientations, zero signed differential at generic paths, so they have zero differential modulo two
there and every generator is a cycle, in particular the top through which the triangles of the
slide go (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Lemma 9.4).

## Main results

* `FloerTheory.BorderedUniqueness.Slide.holdsForGenericPath_hatMatrix_thin_eq_zero`: the matrix.
* `FloerTheory.BorderedUniqueness.Slide.holdsForGenericPath_hatDifferential_thin_eq_zero`: cycles.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Slide

variable {D : BasedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K} {ν η : ℝ}

/-- **The middle pair of a thin slide** has zero differential modulo two at generic paths. -/
theorem holdsForGenericPath_hatMatrix_thin_eq_zero (P : IsThinParam B ν η) (hk : D.k = 1)
    (hwK : range D.w ⊆ K) (hcore : IsDiagramFamily D B.coreCurve)
    (hc : IsDiagramFamily D (thinFamily B ν η))
    (hx : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
    (hadm : (withCircles hcore hc hx).IsAdmissible) (A : AnalyticData (withCircles hcore hc hx)) :
    A.HoldsForGenericPath fun J => hatMatrix (withCircles hcore hc hx) J = 0 := by
  obtain ⟨W, -, hzero⟩ := exists_systems_hatSigned_eq_zero_thin P hwK hcore hc hx
    (fun c hc' hxc hadm' hmove => (Extend.hasSameHatGroups_of_isotopic
      (D := withCircles hcore hc hx) hk hadm (a := B.coreCurve) (c := c)
      ⟨hcore.isSmoothEmbedding, hcore.disjoint, hcore.w_notMem, hcore.component⟩
      ⟨hc'.isSmoothEmbedding, hc'.disjoint, hc'.w_notMem, hc'.component⟩ hxc hadm'
      (HS.isSmoothCircleIsotopy_of_range_eq hcore.isSmoothEmbedding
        (fun i => disjoint_left.2 fun p hp ⟨m, hm⟩ =>
          hcore.w_notMem m (hm ▸ mem_iUnion.2 ⟨i, hp⟩)) hcore.disjoint rfl) hmove).1) A
  exact Lower.holdsForGenericPath_hatMatrix_eq_zero_of_systems hadm hzero

/-- Every generator of the middle pair of a thin slide is a cycle at generic paths. -/
theorem holdsForGenericPath_hatDifferential_thin_eq_zero (P : IsThinParam B ν η) (hk : D.k = 1)
    (hwK : range D.w ⊆ K) (hcore : IsDiagramFamily D B.coreCurve)
    (hc : IsDiagramFamily D (thinFamily B ν η))
    (hx : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
    (hadm : (withCircles hcore hc hx).IsAdmissible) (A : AnalyticData (withCircles hcore hc hx)) :
    A.HoldsForGenericPath fun J =>
      ∀ θ, (withCircles hcore hc hx).hatDifferential J (Finsupp.single θ 1) = 0 :=
  NearlySymmetricData.HoldsForGenericPath.mono
    (holdsForGenericPath_hatMatrix_thin_eq_zero P hk hwK hcore hc hx hadm A)
    fun _ hJ θ => Finsupp.ext fun y => congrFun (congrFun hJ θ) y

end FloerTheory.BorderedUniqueness.Slide

end
