/-
1-morphisms that commute with the marks commute with the endomorphisms of the unit.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingSimple
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkOf
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Central

/-!
# 1-morphisms that commute with the marks

A half-braiding gives an object a mark, the inverse of its square at an endomorphism `s` of the
unit. So a 1-morphism that commutes with the marks commutes with `s`. If the unit has no other
nontrivial simple endomorphism, then it commutes with all endomorphisms of the unit.

* `FurtherProofs.EmergentFermions.IsMarkOf.commutesWith`: with `s`.
* `FurtherProofs.EmergentFermions.commutesWith_marked`: with all of them.
-/

universe w₀ w w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {U : CentreUnit MD}

/-- **1-morphisms that commute with the marks commute with `s`.** -/
theorem IsMarkOf.commutesWith {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit} {x y : D}
    {h : BraidFamily MD.toTensorAssociator x} {h' : BraidFamily MD.toTensorAssociator y}
    {n : FamilySquares MD.toTensorAssociator h} {n' : FamilySquares MD.toTensorAssociator h'}
    {κ : CellAt U.braiding.app U.braiding.app s x} {κ' : CellAt U.braiding.app U.braiding.app s y}
    (hκ : IsMarkOf n κ) (hκ' : IsMarkOf n' κ') {f : x ⟶ y}
    (hf : CellsCommute U.braiding.squares U.braiding.squares f κ κ') :
    CommutesWith (fun p => p = s) n n' f := by
  obtain ⟨e, he⟩ := hκ
  obtain ⟨e', he'⟩ := hκ'
  let u := U.braiding.squares f
  let B := (MD.tensorInterchange f s).symm
  have hU : SquareComm (pasteNat (MD.tensorInterchange s f) κ') (pasteNat κ B) u.hom u.hom :=
    SquareComm.inv u.symm u.symm (SquareComm.transpose _ _ _ _ κ κ' hf)
  let P := whiskerLeftIso (MD.tensorHom f (𝟙 _)) e' ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
    whiskerRightIso e.symm (MD.tensorHom f (𝟙 _))
  have hP : SquareComm (pasteNat B (pasteNat (n' s) κ')) (pasteNat (pasteNat (n s) κ) B) P.hom
      P.hom :=
    (he'.whiskerLeft B).comp <| (SquareComm.rightUnitor_hom B).comp <|
      (SquareComm.leftUnitor_inv B).comp <| (SquareComm.inv e e he).whiskerRight B
  obtain ⟨E, hE⟩ := U.braiding.isEquivalence y
  have hy : Bicategory.IsEquivalence (U.braiding.braid.app y) :=
    hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩
  obtain ⟨r, ⟨i⟩, ⟨j⟩⟩ := hy
  let δ := α_ (MD.tensorHom f (𝟙 _)) (h' _) (U.braiding.app y) ≪≫ P ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ u.symm ≪≫ (α_ _ _ _).symm
  let γ := (whiskerRightIsoEquiv i j _ _).symm δ
  have hγ : γ.hom ▷ U.braiding.app y = δ.hom :=
    congrArg Iso.hom ((whiskerRightIsoEquiv i j _ _).apply_symm_apply δ)
  refine ⟨γ, fun p hp => ?_⟩
  subst hp
  refine SquareComm.of_whiskerRight κ' i.symm ?_
  rw [hγ]
  exact (SquareComm.associator_hom _ _ _).comp <| hP.comp <| (SquareComm.associator_hom _ _ _).comp
    <| ((SquareComm.inv u u hU).whiskerLeft (n p)).comp <| SquareComm.associator_inv _ _ _

variable {k : Type w₀} [Field k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD}
  {m : ∀ z, (marked μ).Mark (K.obj z)} (hm : (marked μ).Lifts K m)

/-- Let `s` be the only nontrivial simple endomorphism of the unit. Then the 1-morphisms between
images of a central homomorphism to the marked objects **commute with all endomorphisms of the
unit.** -/
theorem commutesWith_marked (hD : IsFusionTwoCategory k MD)
    (hs₁ : ∀ t : (unitBraided U).obj ⟶ (unitBraided U).obj, Simple t →
      Nonempty (t ≅ 𝟙 _) ∨ Nonempty (t ≅ s))
    (hm' : ∀ z, IsMarkOf (K.halfBraiding z).squares (m z).1) {a b : Z}
    (u : hm.central.obj a ⟶ hm.central.obj b) : CommutesWith ⊤ (hm.central.halfBraiding a).squares
      (hm.central.halfBraiding b).squares u := by
  obtain ⟨γ, hγ⟩ : CommutesWith ⊤ (K.halfBraiding a).squares (K.halfBraiding b).squares
      (Restriction.Hom.hom u) := .of_simple hD fun p hp => by
    obtain ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ := hs₁ p hp
    · exact CommutesWith.id_unit.of_iso e.symm
    · exact ((hm' a).commutesWith (hm' b) u.mem).of_iso e.symm
  exact ⟨Restriction.iso γ, fun p _ => Restriction.Cell.ext (hγ (Restriction.Hom.hom p) trivial)⟩

end FurtherProofs.EmergentFermions

end
