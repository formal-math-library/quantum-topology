import Canon.Lemmas.CobordismProgram.Realization.Cylinder
import Canon.Topology.Homotopy.MappingCone

/-!
# The realized mapping cylinder is the mapping cylinder of the realized map

The proofs form the mapping cylinder of a map of simplicial sets. Its realization is the official
mapping cylinder of the realized map, and its retraction onto the target becomes the official
projection.

## Main results

* `Published2.Links.Realization.cylinderHomeomorph`: the homeomorphism.
* `Published2.Links.Realization.proj_cylinderHomeomorph`: it carries the retraction to the
  projection.
-/

noncomputable section

open CategoryTheory Limits Simplicial MonoidalCategory SSet
open CobordismProgram.Realization

namespace Published2.Links.Realization

variable {A X : SSet.{0}} (j : A ⟶ X)

/-- The realized mapping cylinder, mapped to the mapping cylinder of the realized map. -/
def toMappingCylinder : toTop.obj (cylinder j) ⟶
    TopCat.of (toTop.map j).hom.AttachingMappingCylinder :=
  (cylinder.isPushout_toTop j).desc
    (TopCat.ofHom (AdjunctionSpace.inr.comp (prodInterval A : C(|A ⊗ Δ[1]|, |A| × unitInterval))))
    (TopCat.ofHom AdjunctionSpace.inl) (by
      ext p
      refine Eq.trans (congrArg AdjunctionSpace.inr ?_) (Quot.sound (.glue p))
      exact (Homeomorph.eq_symm_apply _).1 (prodInterval_symm_one p).symm)

/-- On the cylinder over the source the map is the homeomorphism `|A ⊗ Δ[1]| ≅ |A| × I`. -/
theorem toMappingCylinder_body (q : |A ⊗ Δ[1]|) :
    toMappingCylinder j (toTop.map (cylinder.body j) q) =
      AdjunctionSpace.inr (prodInterval A q) :=
  ConcreteCategory.congr_hom ((cylinder.isPushout_toTop j).inl_desc _ _ _) q

/-- On the target the map is the inclusion. -/
theorem toMappingCylinder_top (x : |X|) :
    toMappingCylinder j (toTop.map (cylinder.top j) x) = AdjunctionSpace.inl x :=
  ConcreteCategory.congr_hom ((cylinder.isPushout_toTop j).inr_desc _ _ _) x

/-- **The realization of the mapping cylinder of a map of simplicial sets is the mapping cylinder of
the realized map.** -/
def cylinderHomeomorph : |cylinder j| ≃ₜ (toTop.map j).hom.AttachingMappingCylinder where
  toFun := toMappingCylinder j
  invFun := AdjunctionSpace.desc (toTop.map (cylinder.top j)).hom
    ((toTop.map (cylinder.body j)).hom.comp ((prodInterval A).symm : C(|A| × unitInterval, _)))
    fun a => by
      refine (congrArg (toTop.map (cylinder.body j)) (prodInterval_symm_one a)).trans ?_
      exact ConcreteCategory.congr_hom (cylinder.isPushout_toTop j).w a
  left_inv p := by
    obtain ⟨q, rfl⟩ | ⟨x, rfl⟩ := cylinder.exists_eq j p
    · rw [toMappingCylinder_body]
      exact congrArg (toTop.map (cylinder.body j)) ((prodInterval A).symm_apply_apply q)
    · rw [toMappingCylinder_top]
      rfl
  right_inv p := by
    induction p using Quot.ind with | mk p => ?_
    rcases p with x | q
    · exact toMappingCylinder_top j x
    · refine (toMappingCylinder_body j _).trans ?_
      exact congrArg AdjunctionSpace.inr ((prodInterval A).apply_symm_apply q)
  continuous_toFun := (toMappingCylinder j).hom.continuous
  continuous_invFun := ContinuousMap.continuous _

/-- The homeomorphism carries the realized retraction of the proofs to the official projection of
the mapping cylinder. -/
theorem proj_cylinderHomeomorph (p : |cylinder j|) :
    ContinuousMap.AttachingMappingCylinder.proj (toTop.map j).hom (cylinderHomeomorph j p) =
      toTop.map (cylinder.retr j) p := by
  obtain ⟨q, rfl⟩ | ⟨x, rfl⟩ := cylinder.exists_eq j p
  · have h : toTop.map (cylinder.body j) ≫ toTop.map (cylinder.retr j) =
        toTop.map (CartesianMonoidalCategory.fst A Δ[1]) ≫ toTop.map j := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg toTop.map (pushout.inl_desc _ _ _)
    exact (congrArg _ (toMappingCylinder_body j q)).trans (ConcreteCategory.congr_hom h q).symm
  · have h : toTop.map (cylinder.top j) ≫ toTop.map (cylinder.retr j) = 𝟙 _ := by
      rw [← Functor.map_comp, ← toTop.map_id]
      exact congrArg toTop.map (pushout.inr_desc _ _ _)
    exact (congrArg _ (toMappingCylinder_top j x)).trans (ConcreteCategory.congr_hom h x).symm

end Published2.Links.Realization
