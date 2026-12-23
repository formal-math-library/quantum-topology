import Canon.LMO.ZInvariant
import Canon.Manifold3.RationalHomologySphere
import Canon.Lemmas.LMO.UnknotPresentation
import Canon.Lemmas.Manifold3.ProjectiveSpace

/-!
# A value of the LMO invariant of the lens space `L(4, 1)`

The orbit space of the unit quaternions under `{1, i, -1, -i}`, with the orientation opposite to
that of the 3-sphere, is a rational homology sphere whose first homology has four elements and
which has a value of the LMO invariant that begins with the empty graph.
-/

open scoped Manifold Quaternion

noncomputable section

namespace LMO

open Jacobi Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- `L(4, 1)` with the orientation opposite to that of the 3-sphere. -/
def lensFourNeg : BordismB.ClosedOrientedManifold 3 where
  carrier := SphereQuotient Quaternion.quarterSubgroup
  orientation := -SphereQuotient.orientation Quaternion.quarterSubgroup

/-- It is a rational homology sphere and its first homology has four elements. -/
theorem isRationalHomologySphere_lensFourNeg :
    IsRationalHomologySphere (𝓡 3) lensFourNeg.carrier ∧
      firstHomologyOrder lensFourNeg.carrier = 4 := by
  obtain ⟨e⟩ := SphereQuotient.nonempty_fundamentalGroup_mulEquiv Quaternion.quarterSubgroup
    (SphereQuotient.mk Quaternion.quarterSubgroup 1)
  have := SphereQuotient.boundarylessManifold Quaternion.quarterSubgroup
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3)
    (SphereQuotient Quaternion.quarterSubgroup)
  have hc : IsCyclic Quaternion.quarterSubgroup := by
    unfold Quaternion.quarterSubgroup
    infer_instance
  let _ : CommGroup Quaternion.quarterSubgroup := IsCyclic.commGroup
  have : ConnectedSpace (SphereQuotient Quaternion.quarterSubgroup) := inferInstance
  let f := (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    (SphereQuotient.mk Quaternion.quarterSubgroup 1)).toEquiv.symm.trans
      (Additive.toMul.trans (e.abelianizationCongr.toEquiv.trans
        (Abelianization.equivOfComm (H := Quaternion.quarterSubgroup)).symm.toEquiv))
  refine ⟨⟨by simp, inferInstance, inferInstance, inferInstance, ‹ConnectedSpace _›,
    Finite.of_equiv _ f.symm⟩, ?_⟩
  exact (Nat.card_congr f).trans Quaternion.card_quarterSubgroup

/-- It has a value, and the value begins with the empty graph. -/
theorem exists_isValue_lensFourNeg :
    ∃ w : Space.Completed ℂ, IsValue lensFourNeg w ∧
      PowerSeries.coeff 0 (w : PowerSeries (Space ℂ Empty)) = 1 := by
  refine ⟨omegaSeries lensFourNeg (omega.unknot 4) (isMorse_omega_unknot 4)
    isSurgery_unknot_four_lens_neg, ⟨1, _, _, _, rfl⟩, ?_⟩
  simp [omegaSeries]

/-- Every value begins with the empty graph. -/
theorem coeff_zero_of_isValue {M : BordismB.ClosedOrientedManifold 3} {w : Space.Completed ℂ}
    (h : IsValue M w) : PowerSeries.coeff 0 (w : PowerSeries (Space ℂ Empty)) = 1 := by
  obtain ⟨k, L, hL, hM, rfl⟩ := h
  simp [omegaSeries]

/-- The empty graph is not zero among the trivalent graphs modulo AS and IHX. -/
theorem one_ne_zero_space : (1 : Space ℂ Empty) ≠ 0 := by
  intro h
  let aug : Space ℂ Empty →ₗ[ℂ] ℂ :=
    Space.lift (fun n _ => if n = 0 then 1 else 0) (fun _ _ _ => rfl)
      (fun n _ v _ _ _ => by
        have hn : n ≠ 0 := fun e => (e ▸ v).elim0
        simp [hn])
      (fun n _ v _ _ _ => by
        have hn : n ≠ 0 := fun e => (e ▸ v).elim0
        simp [hn])
  have e : aug 1 = 1 := by
    rw [Space.one_def, Diagram.cls_fin]
    simp [aug, Space.lift_of]
  rw [h, map_zero] at e
  exact zero_ne_one e

end LMO

end
