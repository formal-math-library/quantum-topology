/-
The parities of the linearised equations on the cylinder over a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitParities

/-!
# The degrees of the generators as parities

The generators of the instanton complex have degrees modulo two.  The parity of the index of the
linearised equation on the cylinder is the sum of the degrees of the two limits.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.hasParity_cylinder`: **the linearised equations** at
  connections with given limits.
* `FurtherProofs.InstantonKnot.FloerSlice.hasParity_limitLines`: all operators with these limits.
-/

open InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot.FloerSlice

variable (N : FloerSlice)

/-- **The linearised equations on the cylinder** have the sum of the degrees of the limits as
parity. -/
theorem hasParity_cylinder : N.datum.cylinder.HasParity (N.datum.family Unit)
    fun x => N.degree (x (.inl 0)) + N.degree (x (.inr 0)) := by
  let _ := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  obtain ⟨δ, hδ⟩ := N.datum.exists_isIndexDegree finrank_euclideanSpace_fin N.isRegular
  have h1 := Official.isDegree_of_isIndexDegree N.data.toWebData (fun i => (N.data.isPositive i).1)
    N.marked.isTransverseCurve N.reference N.isRegular N.exists_term.choose_spec.2 hδ
  have h2 (s t : N.datum.CriticalClass) : N.degree s + N.degree t =
      ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) (δ s - δ t) := by
    rw [← CharTwo.sub_eq_add]
    refine (OrientationData.IsParity.sub_eq N.marked.isTransverseCurve N.isParity h1 _ _).trans ?_
    exact congrArg _ (congrArg₂ (fun s t => δ s - δ t) (N.classEquiv.symm_apply_apply s)
      (N.classEquiv.symm_apply_apply t))
  refine N.datum.cylinder.hasParity_of_index (fun k => ?_) (N.datum.isAdapted_family Unit)
    (fun _ _ => Matrix.PosDef.one) fun x A R C hA hb hC h => ?_
  · rcases k with k | k <;> exact N.isRegular
  · have h3 : ((N.datum.perturbation.sliceDeriv hA hb hC 0).toLinearMap.index : ZMod 8) =
        δ (x (.inl 0)) - δ (x (.inr 0)) := by
      refine hδ hA hb hC (R := R) fun k => ?_
      rcases k with k | k <;> obtain rfl := Subsingleton.elim 0 k
      · exact h (.inl 0)
      · exact h (.inr 0)
    exact (map_intCast _ _).symm.trans ((congrArg _ h3).trans (h2 _ _).symm)

/-- **The operators with two given limits** have the sum of the degrees of the limits as parity. -/
theorem hasParity_limitLines (B C : {b // N.datum.term.IsCritical b}) :
    HasParity (N.datum.limitLines 1 B C) (N.degree ⟦B⟧ + N.degree ⟦C⟧) :=
  SliceDatum.hasParity_limitLines N.isRegular N.hasParity_cylinder B C

end FurtherProofs.InstantonKnot.FloerSlice
