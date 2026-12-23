import Canon.Lemmas.Links3.Proofs.Knot.SurgeryDual
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Symm

/-!
# The inverse of a surgery pair

A surgery pair in the three-sphere is an official surgery dual.  The inverse surgery pair, with the
two knots exchanged, is the official inverse surgery.

## Main result

* `Published3.Links.SurgeryDual.ofPair_symm`
-/

open Canon (SphereThree)
open Canon.GordonLuecke (SurgeryPair)
open scoped Manifold ContDiff

namespace Published3.Links.SurgeryDual

section Ext

variable {M N : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {n : ℤ}
  {k : Knot.Link (𝓡 3) M 1} {k' : Knot.Link (𝓡 3) N 1} {T : Knot.Tube k} {T' : Knot.Tube k'}

/-- Surgery duals with the same map of the complements are equal. -/
theorem ext_apply {D D' : SurgeryDual oM oN n T T'}
    (h : ∀ x, D.toDiffeomorph x = D'.toDiffeomorph x) : D = D' := by
  obtain ⟨Φ, _, _, _⟩ := D
  obtain ⟨Φ', _, _, _⟩ := D'
  obtain rfl : Φ = Φ' := Diffeomorph.ext h
  rfl

end Ext

/-- The inverse diffeomorphism is the inverse map of the surgery pair. -/
theorem ofPair_symm_apply (S : SurgeryPair) (x : S.dual_seifert.fst.link.complement) :
    ((ofPair S).toDiffeomorph.symm x : SphereThree) = S.invMap x := by
  have h := ofPair_apply S ((ofPair S).toDiffeomorph.symm x)
  rw [Diffeomorph.apply_symm_apply] at h
  rw [h, S.invMap_map]
  rw [S.coreCircle_tube]
  exact (mem_complement_link S.seifert.fst).1 ((ofPair S).toDiffeomorph.symm x).2

/-- The inverse surgery pair is the **inverse surgery**. -/
theorem ofPair_symm (S : SurgeryPair) : ofPair S.symm = (ofPair S).symm :=
  ext_apply fun x => Subtype.ext ((ofPair_apply S.symm x).trans (ofPair_symm_apply S x).symm)

end Published3.Links.SurgeryDual
