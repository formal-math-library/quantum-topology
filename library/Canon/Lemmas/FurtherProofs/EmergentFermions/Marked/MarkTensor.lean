/-
The mark of a tensor product of half-braided objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PastedCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkOf

/-!
# The mark of a tensor product

The half-braiding of a tensor product at the unit is pasted from those of the factors, and the unit
passes the tensor product as it passes the factors. So the marks of the factors paste to a mark of
the tensor product.

## Main result

* `FurtherProofs.EmergentFermions.IsMarkOf.tensor`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D]

section Conjugate

variable {a b c d : D} {u : a ⟶ a} {v : b ⟶ b} {w : c ⟶ c} {t : d ⟶ d}

/-- Two squares between endomorphisms are conjugate by one 2-isomorphism at both ends. -/
private def Conjugate {x y : a ⟶ b} (N : u ≫ x ≅ x ≫ v) (M : u ≫ y ≅ y ≫ v) : Prop :=
  ∃ e : x ≅ y, SquareComm N M e.hom e.hom

namespace Conjugate

private theorem trans {x y z : a ⟶ b} {N : u ≫ x ≅ x ≫ v} {M : u ≫ y ≅ y ≫ v} {L : u ≫ z ≅ z ≫ v}
    (h : Conjugate N M) (h' : Conjugate M L) : Conjugate N L := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e ≪≫ f, he.comp hf⟩

private theorem symm {x y : a ⟶ b} {N : u ≫ x ≅ x ≫ v} {M : u ≫ y ≅ y ≫ v}
    (h : Conjugate N M) : Conjugate M N := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, SquareComm.inv e e he⟩

/-- Squares are conjugate after pasting on the left. -/
private theorem left {z : a ⟶ b} (P : u ≫ z ≅ z ≫ v) {x y : b ⟶ c} {N : v ≫ x ≅ x ≫ w}
    {M : v ≫ y ≅ y ≫ w} (h : Conjugate N M) : Conjugate (pasteNat P N) (pasteNat P M) := by
  obtain ⟨e, he⟩ := h
  exact ⟨whiskerLeftIso z e, he.whiskerLeft P⟩

/-- Squares are conjugate after pasting on the right. -/
private theorem right {z : b ⟶ c} (P : v ≫ z ≅ z ≫ w) {x y : a ⟶ b} {N : u ≫ x ≅ x ≫ v}
    {M : u ≫ y ≅ y ≫ v} (h : Conjugate N M) : Conjugate (pasteNat N P) (pasteNat M P) := by
  obtain ⟨e, he⟩ := h
  exact ⟨whiskerRightIso e z, he.whiskerRight P⟩

private theorem assoc {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ d} (N : u ≫ x ≅ x ≫ v) (M : v ≫ y ≅ y ≫ w)
    (L : w ≫ z ≅ z ≫ t) : Conjugate (pasteNat (pasteNat N M) L) (pasteNat N (pasteNat M L)) :=
  ⟨α_ x y z, SquareComm.associator_hom N M L⟩

private theorem id_left {x : a ⟶ b} (N : u ≫ x ≅ x ≫ v) : Conjugate (pasteNat (idNat u) N) N :=
  ⟨λ_ x, SquareComm.leftUnitor_hom N⟩

private theorem id_right {x : a ⟶ b} (N : u ≫ x ≅ x ≫ v) : Conjugate (pasteNat N (idNat v)) N :=
  ⟨ρ_ x, SquareComm.rightUnitor_hom N⟩

/-- Squares are conjugate if they are so after pasting with a square along an equivalence. -/
private theorem of_right {z : b ⟶ c} (hz : Bicategory.IsEquivalence z) (P : v ≫ z ≅ z ≫ w)
    {x y : a ⟶ b} {N : u ≫ x ≅ x ≫ v} {M : u ≫ y ≅ y ≫ v}
    (h : Conjugate (pasteNat N P) (pasteNat M P)) : Conjugate N M := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hz
  obtain ⟨e, he⟩ := h
  refine ⟨(whiskerRightIsoEquiv η ε _ _).symm e, SquareComm.of_whiskerRight P η.symm ?_⟩
  have h1 : ((whiskerRightIsoEquiv η ε _ _).symm e).hom ▷ z = e.hom :=
    congrArg Iso.hom ((whiskerRightIsoEquiv η ε _ _).apply_symm_apply _)
  rw [h1]
  exact he

end Conjugate

end Conjugate

variable {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit} {x y : D}
  {h : BraidFamily MD.toTensorAssociator x}
  {h' : BraidFamily MD.toTensorAssociator y} {n : FamilySquares MD.toTensorAssociator h}
  {n' : FamilySquares MD.toTensorAssociator h'} {κ : CellAt U.braiding.app U.braiding.app s x}
  {κ' : CellAt U.braiding.app U.braiding.app s y}

/-- **The mark of a tensor product** is pasted from the marks of the factors. -/
theorem IsMarkOf.tensor (hκ : IsMarkOf n κ) (hκ' : IsMarkOf n' κ')
    {ε : CellAt U.braiding.app U.braiding.app s (MD.tensorObj x y)}
    (hε : CellsPaste U.braiding.monoidality U.braiding.monoidality κ κ' ε) :
    IsMarkOf (tensorFamilySquares n n') ε := by
  obtain ⟨e, he⟩ := hκ
  obtain ⟨e', he'⟩ := hκ'
  let ε' := whiskerRightIso (MD.tensorHomIso (Iso.refl s) (MD.tensorIdIso x y)) _ ≪≫ ε ≪≫
    whiskerLeftIso _ (MD.tensorHomIso (MD.tensorIdIso x y).symm (Iso.refl s))
  have h₁ : Conjugate (pasteNat (MD.tensorNat (n s) (idNat (𝟙 y))) (MD.tensorNat κ (idNat (𝟙 y))))
      (idNat _) :=
    ⟨tensorator MD.tensor _ _ _ _ ≪≫ MD.tensorHomIso e (λ_ _) ≪≫ MD.tensorIdIso _ _,
      (MD.tensorator_squareComm _ _ _ _).comp ((MD.tensorHomIso_squareComm he
        (SquareComm.leftUnitor_hom _)).comp MD.tensorIdIso_squareComm)⟩
  have h₂ : Conjugate (pasteNat (MD.tensorNat (idNat (𝟙 x)) (n' s))
      (MD.tensorNat (idNat (𝟙 x)) κ')) (idNat _) :=
    ⟨tensorator MD.tensor _ _ _ _ ≪≫ MD.tensorHomIso (λ_ _) e' ≪≫ MD.tensorIdIso _ _,
      (MD.tensorator_squareComm _ _ _ _).comp ((MD.tensorHomIso_squareComm
        (SquareComm.leftUnitor_hom _) he').comp MD.tensorIdIso_squareComm)⟩
  have h₃ : Conjugate (pasteNat (MD.assocInvNat (𝟙 x) s (𝟙 y)) (MD.assocNat (𝟙 x) s (𝟙 y)))
      (idNat _) := ⟨MD.assocCounitIso _ _ _, MD.assocCounitIso_squareComm _ _ _⟩
  have h₄ : Conjugate (pasteNat (pasteNat (MD.assocNat (𝟙 x) (𝟙 y) s)
      (pasteNat (MD.tensorNat (idNat (𝟙 x)) (n' s)) (pasteNat (MD.assocInvNat (𝟙 x) s (𝟙 y))
        (pasteNat (MD.tensorNat (n s) (idNat (𝟙 y))) (MD.assocNat s (𝟙 x) (𝟙 y)))))) ε')
          (idNat _) := by
    refine .of_right (isEquivalence_app MD.associator ((x, y), MD.tensorUnit.unit))
      (MD.assocNat (𝟙 x) (𝟙 y) s) ((Conjugate.assoc _ _ _).trans ((Conjugate.assoc _ _ _).trans
        ((Conjugate.left _ ?_).trans ((Conjugate.id_right _).trans (Conjugate.id_left _).symm))))
    refine (Conjugate.assoc _ _ _).trans ((Conjugate.left _ ?_).trans h₂)
    refine (Conjugate.assoc _ _ _).trans ((Conjugate.left _ ?_).trans
      ((Conjugate.assoc _ _ _).symm.trans ((h₃.right _).trans (Conjugate.id_left _))))
    exact (Conjugate.assoc _ _ _).trans ((Conjugate.left _ ⟨U.braiding.monoidality x y, hε⟩).trans
      ((Conjugate.assoc _ _ _).symm.trans ((h₁.right _).trans (Conjugate.id_left _))))
  obtain ⟨f, hf⟩ := h₄
  let i := MD.tensorHomIso (MD.tensorIdIso x y) (Iso.refl s)
  let j := MD.tensorHomIso (Iso.refl s) (MD.tensorIdIso x y)
  have h₅ {p q : D} {r r' : p ⟶ p} {t t' : q ⟶ q} {z : p ⟶ q} (i : r ≅ r') (j : t ≅ t')
      (N : r ≫ z ≅ z ≫ t) : LegsComm N (whiskerRightIso i.symm z ≪≫ N ≪≫ whiskerLeftIso z j)
        i.hom j.hom := by
    simp [LegsComm]
  have h₆ : LegsComm ε' ε j.hom i.hom := LegsComm.inv j.symm i.symm (h₅ j.symm i.symm ε)
  exact ⟨f, SquareComm.of_legsComm_iso i i ((h₅ i j _).pasteNat h₆) (LegsComm.idNat _) hf⟩

end FurtherProofs.EmergentFermions
end
