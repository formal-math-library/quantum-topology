/-
The punctured plane and the line bundles of the equivariant cohomology of the projective line.
-/
import Canon.Lemmas.BorelConstruction.BundleAtlas
import Canon.Topology.VectorBundle.TautologicalQuotient

/-!
# The punctured plane and the two line bundles

`U(2)` acts on the plane and on the punctured plane.  The determinant gives a line bundle on every
space with an action and the quotient of the plane by the tautological line one on `ℂP^1`; both
have countable covers by linear trivializations, so Euler classes.

## Main definitions

* `KhovanovB.puncturedPlane`, `KhovanovB.lineOf`.
* `KhovanovB.detCover`, `KhovanovB.quotientCover`, `KhovanovB.detEuler`,
  `KhovanovB.quotientEuler`.

## Main results

* `KhovanovB.isEulerClass_unitaryDetRep_iff`.
-/

open AlgebraicTopology MulAction Topology Bundle BorelChart
open scoped LinearAlgebra.Projectivization

namespace KhovanovB

/-- The unitary group acts continuously on vectors. -/
instance continuousSMul_unitaryVec {n : ℕ} :
    ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (Fin n → ℂ) :=
  ⟨GVectorBundle.continuous_unitaryRep n⟩

/-- The vectors of the plane other than zero. -/
def puncturedPlane : SubMulAction (Matrix.unitaryGroup (Fin 2) ℂ) (Fin 2 → ℂ) where
  carrier := {v | v ≠ 0}
  smul_mem' g _ hv := (smul_ne_zero_iff_ne g).2 hv

/-- The action on the punctured plane. -/
instance (priority := high) mulAction_puncturedPlane :
    MulAction (Matrix.unitaryGroup (Fin 2) ℂ) puncturedPlane :=
  inferInstance

/-- Translation in the punctured plane. -/
instance (priority := high) smul_puncturedPlane :
    SMul (Matrix.unitaryGroup (Fin 2) ℂ) puncturedPlane :=
  mulAction_puncturedPlane.toSMul

/-- The unitary group acts continuously on the punctured plane. -/
instance continuousSMul_puncturedPlane :
    ContinuousSMul (Matrix.unitaryGroup (Fin 2) ℂ) puncturedPlane :=
  ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- The line of a vector other than zero. -/
noncomputable def lineOf : C(puncturedPlane, ℙ ℂ (Fin 2 → ℂ)) :=
  ⟨fun v => Projectivization.mk ℂ v.1 v.2,
    GVectorBundle.isOpenQuotientMap_projectivization_mk.continuous⟩

/-- Taking the line is equivariant. -/
theorem lineOf_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : puncturedPlane) :
    lineOf (g • v) = g • lineOf v :=
  (Projectivization.smul_mk g v.2).symm

variable (X : Type) [TopologicalSpace X] [MulAction (Matrix.unitaryGroup (Fin 2) ℂ) X]
  [ContinuousSMul (Matrix.unitaryGroup (Fin 2) ℂ) X]

/-- The bundle of the determinant. -/
noncomputable abbrev detBundle : GVectorBundle (Matrix.unitaryGroup (Fin 2) ℂ) X :=
  GVectorBundle.ofRepresentation X (GVectorBundle.unitaryDetRep 2)
    (GVectorBundle.continuous_unitaryDetRep 2)

/-- The trivialization of the bundle of the determinant. -/
noncomputable def detCover : LineCover (detBundle X) where
  triv _ := Trivialization.ofEquivProd (GVectorBundle.totalSpaceProd X (Fin 1 → ℂ)) fun _ => rfl
  cover := Set.iUnion_const _
  linear _ _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The charts of the quotient bundle. -/
noncomputable def quotientCover : LineCover (GVectorBundle.tautologicalQuotient 1) where
  triv n := GVectorBundle.quotientChart (Fin.ofNat 2 n)
  cover := Set.eq_univ_of_forall fun x => by
    obtain ⟨i, hi⟩ := GVectorBundle.exists_mem_affineSet x
    exact Set.mem_iUnion.2 ⟨i.val, by rw [Fin.ofNat_val_eq_self]; exact hi⟩
  linear n y _ := LinearMap.isLinear (Submodule.liftQ _
    (GVectorBundle.affineCoord (Fin.ofNat 2 n) y)
    (GVectorBundle.submodule_le_ker_affineCoord _ y))

/-- The Euler class of the bundle of the determinant. -/
noncomputable def detEuler :
    singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) X) ℤ 2 :=
  (detCover X).borelAtlas.euler ℤ

/-- The Euler class of the quotient bundle. -/
noncomputable def quotientEuler :
    singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2 :=
  quotientCover.borelAtlas.euler ℤ

/-- The first Chern class of the determinant is its Euler class. -/
theorem isEulerClass_unitaryDetRep_iff
    (c : singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) X) ℤ 2) :
    (detBundle X).IsEulerClass 1 c ↔ c = detEuler X :=
  (detCover X).isEulerClass_iff c

end KhovanovB
