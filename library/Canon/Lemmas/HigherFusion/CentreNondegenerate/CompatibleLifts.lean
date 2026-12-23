/-
Compatible 1-morphisms from 1-morphisms between images.
-/
import Canon.Lemmas.HigherFusion.CentreNondegenerate.TrivialisationBelow
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizedHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Lift

/-!
# Compatible 1-morphisms from the boundary

Let `K` be a Drinfeld centre. The double half-braidings of the images of objects of the sylleptic
centre with all images of `K` are trivialised. A 1-morphism between such objects is compatible if
its image has cells inverse to the squares of the half-braidings. If the images of `K` are dense,
then every 1-morphism between images of objects of the sylleptic centre is the image of a compatible
one.

## Main results

* `HigherFusion.CentreNondegenerate.isCompatible_of_iso`: recognition of compatible 1-morphisms.
* `HigherFusion.CentreNondegenerate.exists_isCompatible`: compatible lifts.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FarTopology.Fusion FurtherProofs.EmergentFermions
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)

noncomputable section

namespace HigherFusion.CentreNondegenerate

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  (K : CentralHomomorphism Br C)

/-- The image of an object of the sylleptic centre centralizes. -/
theorem centralizesBy_trivialisationBelow (a : SyllepticCentre Br) :
    CentralizesBy K ((toHalfBraided K).obj a.obj) (trivialisationBelow K a) :=
  ⟨trivialisationBelow_natural K a, exists_trivialisationBelow_tensor K a⟩

variable {K} {a b : SyllepticCentre Br}

/-- A 1-morphism is compatible if its image is isomorphic, in the centre, to one whose cells are
inverse to the squares at it. -/
theorem isCompatible_of_iso [∀ b b', (K.lift b b').Faithful] {f : a.obj ⟶ b.obj}
    {g : (toHalfBraided K).obj a.obj ⟶ (toHalfBraided K).obj b.obj}
    (e : g ≅ (toHalfBraided K).map f)
    (hg : ∀ c : Z, SquareComm (pasteNat (TwoHalfBraiding.Hom.cell g (K.obj c))
        ((K.halfBraiding c).squares (TwoHalfBraiding.Hom.hom g))) (idNat _)
        (trivialisationBelow K a c).hom (trivialisationBelow K b c).hom) :
    SyllepticCentre.IsCompatible a b f := by
  refine (isCompatible_iff_below K f).2 fun c => ?_
  let e' : TwoHalfBraiding.Hom.hom g ≅ K.map f :=
    ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id, congrArg Subtype.val e.inv_hom_id⟩
  let i := C.tensorHomIso e' (Iso.refl (𝟙 (K.obj c)))
  have h : SquareComm (pasteNat (K.cell f (K.obj c)) ((K.halfBraiding c).squares (K.map f)))
      (idNat _) (trivialisationBelow K a c).hom (trivialisationBelow K b c).hom :=
    SquareComm.of_legsComm_iso i i (LegsComm.pasteNat (e.hom.2 (K.obj c))
      ((K.halfBraiding c).braid.naturality_naturality e'.hom)) (LegsComm.idNat _) (hg c)
  unfold SquareComm at h
  rw [idNat, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq, Category.assoc] at h
  exact h.symm

/-- **1-morphisms between images of objects of the sylleptic centre are images of compatible
1-morphisms** if the images of the Drinfeld centre are dense. -/
theorem exists_isCompatible {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
    [∀ a b : M, Linear k (a ⟶ b)] (hC : C.IsLinear k) (hK : K.IsDrinfeldCentre)
    (hcov : ∀ z : M, ∃ c : ObjectCover K.obj z, ∑ i, c.part i = 𝟙 (𝟙 z))
    (hmor : ∀ {a b : Z} (x : K.obj a ⟶ K.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (K.map f)))
    (s : K.obj a.obj ⟶ K.obj b.obj) :
    ∃ f : a.obj ⟶ b.obj, SyllepticCentre.IsCompatible a b f ∧ Nonempty (s ≅ K.map f) := by
  have := hK.isEquivalence_lift
  obtain ⟨g, rfl, hg⟩ := (centralizesBy_trivialisationBelow K a).exists_hom hC hcov hmor
    (centralizesBy_trivialisationBelow K b) s
  let e := (K.lift a.obj b.obj).objObjPreimageIso g
  exact ⟨_, isCompatible_of_iso e.symm hg,
    ⟨⟨e.inv.1, e.hom.1, congrArg Subtype.val e.inv_hom_id, congrArg Subtype.val e.hom_inv_id⟩⟩⟩

end HigherFusion.CentreNondegenerate

end
