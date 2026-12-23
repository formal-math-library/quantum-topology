import Canon.ClassicalLanglands.TorsorConnection

/-!
# Parallel transport of points along a connection

A connection on a torsor `P` carries a point of `P` over the second of two infinitesimally close
points of the base to a point over the first. The transport commutes with change of the test
scheme and with the action of the group, and is the identity on the diagonal.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.Connection.transport`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry.SchemeTorsor.Connection

open Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag firstDiag_firstFst
  firstDiag_firstSnd)

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {X T T' : Over B} [IsSeparated X.hom]
  {P : SchemeTorsor G X} (C : P.Connection) (c : T ⟶ firstOver X) (p : T ⟶ P.tot)
  (hp : p ≫ P.proj = c ≫ firstSnd X)

/-- The transport of a point over `c ≫ firstSnd X` to a point over `c ≫ firstFst X`. -/
def transport : T ⟶ P.tot :=
  (P.isPullback_pullbackFst (firstSnd X)).lift p c hp ≫ C.iso.hom.hom ≫
    P.pullbackFst (firstFst X)

/-- The transported point lies over the first point. -/
theorem transport_proj : C.transport c p hp ≫ P.proj = c ≫ firstFst X := by
  simp only [transport, Category.assoc, pullbackFst_proj, Hom.hom_proj_assoc]
  rw [← Category.assoc, IsPullback.lift_snd]

/-- Transport commutes with change of the test scheme. -/
theorem comp_transport (f : T' ⟶ T) :
    f ≫ C.transport c p hp =
      C.transport (f ≫ c) (f ≫ p) (by rw [Category.assoc, hp, Category.assoc]) := by
  simp only [transport, ← Category.assoc f]
  congr 1
  apply (P.isPullback_pullbackFst (firstSnd X)).hom_ext <;> simp

/-- On the diagonal nothing moves. -/
theorem transport_diag {a : T ⟶ X} (hc : c = a ≫ firstDiag X) : C.transport c p hp = p := by
  have hpa : p ≫ P.proj = a := by rw [hp, hc, Category.assoc, firstDiag_firstSnd, Category.comp_id]
  have hlift : (P.isPullback_pullbackFst (firstSnd X)).lift p c hp =
      p ≫ P.sectionLift (firstDiag X) (firstSnd X) (firstDiag_firstSnd X) := by
    apply (P.isPullback_pullbackFst (firstSnd X)).hom_ext
    · simp
    · rw [IsPullback.lift_snd, Category.assoc, sectionLift_proj, ← Category.assoc, hpa, hc]
  rw [transport, hlift, Category.assoc, ← Category.assoc _ C.iso.hom.hom, C.iso_diag,
    sectionLift_fst, Category.comp_id]

/-- Transport commutes with the action. -/
theorem transport_act (g : T ⟶ G) :
    C.transport c (lift p g ≫ P.act)
        (by rw [Category.assoc, P.act_proj, lift_fst_assoc, hp]) =
      lift (C.transport c p hp) g ≫ P.act := by
  have hlift : (P.isPullback_pullbackFst (firstSnd X)).lift (lift p g ≫ P.act) c
      (by rw [Category.assoc, P.act_proj, lift_fst_assoc, hp]) =
      lift ((P.isPullback_pullbackFst (firstSnd X)).lift p c hp) g ≫
        (P.pullback (firstSnd X)).act := by
    apply (P.isPullback_pullbackFst (firstSnd X)).hom_ext
    · simp [act_pullbackFst, comp_lift_assoc]
    · simp [(P.pullback (firstSnd X)).act_proj]
  rw [transport, transport, hlift, Category.assoc, ← Category.assoc _ C.iso.hom.hom,
    C.iso.hom.act_hom]
  simp [act_pullbackFst, comp_lift_assoc]

end AlgebraicGeometry.SchemeTorsor.Connection
