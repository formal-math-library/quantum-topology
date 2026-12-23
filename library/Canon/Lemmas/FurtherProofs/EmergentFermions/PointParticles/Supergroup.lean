import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSymmetry
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.SuperTannakian
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.ConnectedCentre

/-!
# Point particles as representations of a supergroup

When the endomorphisms of the unit of a braided monoidal 2-category form a fusion category, they are
the representations of a finite supergroup.  This holds for the centre of a connected fusion
2-category.

## Main results

* `FurtherProofs.EmergentFermions.exists_hasPointParticles_of_isFusion`
* `FurtherProofs.EmergentFermions.exists_hasPointParticles_of_connected`
-/

universe w w' v v' u u'

open CategoryTheory Bicategory HigherFusion Limits

namespace FurtherProofs.EmergentFermions

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {Z : Type u} [Bicategory.{w, v} Z]
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] {MZ : MonoidalBicategory Z}
  (Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors)

include Br in
/-- A braided monoidal 2-category whose unit has a fusion category of endomorphisms has point
particles given by a finite supergroup. -/
theorem exists_hasPointParticles_of_isFusion
    (h : TensorCat.IsFusion k (EndMonoidal MZ.tensorUnit.unit)) :
    ∃ S : FiniteSupergroup.{w}, HasPointParticles k MZ S := by
  obtain ⟨θ⟩ := nonempty_unitorsIso MZ
  let _ := UnitBraiding.endSwapSymmetric MZ.tensorUnit Br.braiding θ
  obtain ⟨G, _, _, u, hu, hu₂, e, he, hl, hβ⟩ := isSupergroupRep_of_symmetric k
    (E := EndMonoidal MZ.tensorUnit.unit) fun X Y => SymmetricCategory.symmetry X Y
  exact ⟨⟨G, u, hu, (pow_two u).symm.trans hu₂⟩, θ, e, he, hl, hβ⟩

variable {M : Type u'} [Bicategory.{w', v'} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] {C : MonoidalBicategory M}

/-- The centre of a connected fusion 2-category has point particles given by a finite supergroup. -/
theorem exists_hasPointParticles_of_connected (hC : IsFusionTwoCategory k C)
    (hconn : ∀ d : M, ¬ IsZero (𝟙 d) → ∃ f : C.tensorUnit.unit ⟶ d, ¬ IsZero f)
    (h : IsLinearDrinfeldCentre Br k C) :
    ∃ S : FiniteSupergroup.{w}, HasPointParticles k MZ S :=
  let ⟨_, _, _, hK, hl⟩ := h
  exists_hasPointParticles_of_isFusion Br (isFusion_endUnit_of_connected hC hconn hK hl)

end FurtherProofs.EmergentFermions
