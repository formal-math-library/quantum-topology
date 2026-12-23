/-
The cotangent complex of an equivalence is zero.
-/
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleInvariance
import Canon.Lemmas.DerivedGeometry.EtaleLift.UnramifiedCotangent
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroModules
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# The cotangent complex of an equivalence

The pairs of any two cotangent complexes of one map are equivalent, and for an equivalence of
animated algebras the module is zero (Lurie, *Higher algebra*, Remark 7.3.3.4).

## Main results

* `DerivedGeometry.IsCotangentComplex.exists_edge_pair`: uniqueness.
* `DerivedGeometry.IsCotangentComplex.isZero_of_isInvertibleEdge`,
  `DerivedGeometry.exists_isCotangentComplex_of_isInvertibleEdge`: equivalences.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {f : (animatedAlgebraMaps k) _⦋0⦌}

/-- The pairs of two cotangent complexes of one map are equivalent. -/
theorem IsCotangentComplex.exists_edge_pair {d d' : (derivationsOf f) _⦋0⦌}
    (hd : IsCotangentComplex f d) (hd' : IsCotangentComplex f d') :
    ∃ e : SSet.Edge (derivationsOf.pair d) (derivationsOf.pair d'), Nonempty e.InvStruct := by
  obtain ⟨e, ⟨I⟩⟩ := IsStronglyInitial.exists_invStruct hd hd'
  exact ⟨e.map ((InfinityCat.fibre (derivations.toMap k) f).ι ≫ derivations.toPair k),
    ⟨I.map ((InfinityCat.fibre (derivations.toMap k) f).ι ≫ derivations.toPair k)⟩⟩

/-- An equivalence of animated algebras has a zero module as cotangent complex. -/
theorem exists_isCotangentComplex_of_isInvertibleEdge
    (hf : (animatedAlgebras k).IsInvertibleEdge (SSet.yonedaEquiv (SSet.homOfVertex f))) :
    ∃ d : (derivationsOf f) _⦋0⦌, IsCotangentComplex f d ∧
      animatedModules.IsZero (derivationsOf.pair d) := by
  let e : SSet.Edge _ _ := SSet.Edge.mk' (SSet.yonedaEquiv (SSet.homOfVertex f))
  have : SSet.Quasicategory (animatedAlgebras k) := Cotangent.quasicategory_animatedAlgebras k
  exact Cotangent.exists_isCotangentComplex_isZero
    (isCoCartesianEdge_of_isInvertibleEdge (innerFibration_of_quasicategory_nerve _) e hf)
    (RingHom.Etale.formallyUnramified _ (animatedAlgebras.isEtale_of_isInvertibleEdge e
      (isInvertibleEdge_of_invStruct hf.some)).2)

/-- Every cotangent complex of an equivalence of animated algebras is zero. -/
theorem IsCotangentComplex.isZero_of_isInvertibleEdge {d : (derivationsOf f) _⦋0⦌}
    (hd : IsCotangentComplex f d)
    (hf : (animatedAlgebras k).IsInvertibleEdge (SSet.yonedaEquiv (SSet.homOfVertex f))) :
    animatedModules.IsZero (derivationsOf.pair d) := by
  obtain ⟨d', hd', h⟩ := exists_isCotangentComplex_of_isInvertibleEdge hf
  obtain ⟨e, ⟨I⟩⟩ := hd'.exists_edge_pair hd
  rw [animatedModules.isZero_iff_takesToPoint] at h ⊢
  exact takesToPoint_of_invertible (e.map (animatedModules.ι k)) (I.map (animatedModules.ι k)) h

end DerivedGeometry
