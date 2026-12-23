import Canon.Lemmas.SharedLemmasB.Proofs.PivotalLoops
import Canon.Lemmas.SharedLemmasB.Proofs.Spherical

/-!
# Spherical categories over left and over right duals

Some proofs use the spherical categories `Canon.IsSpherical`, with traces over right duals. The
official notion `CategoryTheory.PivotalCategory.IsSpherical` has traces over left duals. Every
pivotal category with right duals has left duals too, and there the pivotal structures of the two
kinds correspond, the two traces are exchanged, and the notions of a spherical category agree.

## Main results

* `Published3.Links.Spherical.nonempty_leftRigid`: a pivotal category with right duals has left
  duals.
* `Published3.Links.Spherical.pivotalEquiv`: the pivotal structures of the two kinds.
* `Published3.Links.Spherical.leftTrace_eq`, `Published3.Links.Spherical.rightTrace_eq`: the traces.
* `Published3.Links.Spherical.isSpherical_iff`: the spherical categories.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.Spherical

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A monoidal category with right duals and a pivotal structure on them has left duals: the right
dual of an object is a left dual of it. So the left duals that are assumed below always exist. -/
theorem nonempty_leftRigid (P : Canon.PivotalCategory C) : Nonempty (LeftRigidCategory C) :=
  ⟨{ leftDual := fun X => { leftDual := Xᘁ, exact := exactPairingCongrRight (P.pivotalIso X) } }⟩

variable [LeftRigidCategory C]

variable (C) in
/-- In a monoidal category with left and right duals, the pivotal structures on the right duals
correspond to the official pivotal structures on the left duals: the isomorphisms `X ≅ Xᘁᘁ` are
carried to isomorphisms `X ≅ ᘁᘁX` by the identification of `ᘁX` with `Xᘁ` that they give. -/
noncomputable def pivotalEquiv : Canon.PivotalCategory C ≃ PivotalCategory C :=
  ({ toFun := fun P => ⟨P.pivotalIso, P.pivotalIso_naturality, P.pivotalIso_tensor⟩
     invFun := fun φ => ⟨φ.iso, φ.naturality, φ.tensor⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl } : Canon.PivotalCategory C ≃ PivotalStructure C).trans
    PivotalStructure.equivPivotalCategory

/-- The official left trace of an endomorphism is its right trace in the sense of the proofs, for
corresponding pivotal structures: the strand that closes the loop passes on the left. -/
theorem leftTrace_eq (P : Canon.PivotalCategory C) {X : C} (f : X ⟶ X) :
    letI := pivotalEquiv C P
    PivotalCategory.leftTrace f = Canon.rightCatTrace f := by
  let _ := (SharedLemmasB.Spherical.pivotalEquiv C).symm P
  exact SharedLemmasB.PivotalLoops.leftTrace_eq f

/-- The official right trace of an endomorphism is its trace in the sense of the proofs, for
corresponding pivotal structures: the strand that closes the loop passes on the right. -/
theorem rightTrace_eq (P : Canon.PivotalCategory C) {X : C} (f : X ⟶ X) :
    letI := pivotalEquiv C P
    PivotalCategory.rightTrace f = Canon.catTrace f := by
  let _ := (SharedLemmasB.Spherical.pivotalEquiv C).symm P
  exact SharedLemmasB.PivotalLoops.rightTrace_eq f

/-- **Spherical categories.** A pivotal category is spherical in the sense of the proofs exactly
when it is spherical in the official sense for the corresponding pivotal structure. -/
theorem isSpherical_iff (P : Canon.PivotalCategory C) :
    Canon.IsSpherical C ↔
      letI := pivotalEquiv C P
      PivotalCategory.IsSpherical C := by
  let _ := pivotalEquiv C P
  refine ⟨fun h => ⟨fun f => ?_⟩, fun h => ⟨fun f => ?_⟩⟩
  · exact (leftTrace_eq P f).trans ((h.trace_eq f).symm.trans (rightTrace_eq P f).symm)
  · exact (rightTrace_eq P f).symm.trans
      ((h.leftTrace_eq_rightTrace f).symm.trans (leftTrace_eq P f))

end Published3.Links.Spherical
