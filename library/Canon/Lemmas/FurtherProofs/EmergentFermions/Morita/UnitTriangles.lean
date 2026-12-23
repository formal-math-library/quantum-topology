/-
Triangle identities of pasted units and squares from isomorphisms of inverses.
-/
import Canon.Lemmas.Bicategory.MateSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.InverseCells

/-!
# Triangle identities of units

Let `η : 𝟙 ≅ x ≫ y` and `ε : 𝟙 ≅ y ≫ x` be the unit and the inverse of the counit of an adjoint
equivalence. The triangle identity passes to the opposite equivalence, to composites and to images
under pseudofunctors. With it, an isomorphism between inverses of two composites gives a square with
inverted ends.

* `FurtherProofs.EmergentFermions.leftZigzag_inv`,
  `FurtherProofs.EmergentFermions.leftZigzag_pasteUnit`,
  `FurtherProofs.EmergentFermions.leftZigzag_mapUnitIso`: the triangle identities.
* `FurtherProofs.EmergentFermions.isInverseSquare_mateSquare`: the square with inverted ends.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {R : Type u₂} [Bicategory.{w₂, v₂} R] {a b c : Q}
  {x : a ⟶ b} {y : b ⟶ a} {η : 𝟙 a ≅ x ≫ y} {ε : 𝟙 b ≅ y ≫ x}

/-- The triangle identity of the opposite adjoint equivalence. -/
theorem leftZigzag_inv (h : rightZigzag η.hom ε.inv = (ρ_ y).hom ≫ (λ_ y).inv) :
    leftZigzag ε.hom η.inv = (λ_ y).hom ≫ (ρ_ y).inv :=
  (rightZigzagIso_inv η ε.symm).symm.trans
    (congrArg Iso.inv (Iso.ext h : rightZigzagIso η ε.symm = ρ_ y ≪≫ (λ_ y).symm))

/-- The triangle identity of a composite. -/
theorem leftZigzag_pasteUnit {z : b ⟶ c} {w : c ⟶ b} {ζ : 𝟙 b ≅ z ≫ w} {δ : 𝟙 c ≅ w ≫ z}
    (h : leftZigzag η.hom ε.inv = (λ_ x).hom ≫ (ρ_ x).inv)
    (h' : leftZigzag ζ.hom δ.inv = (λ_ z).hom ≫ (ρ_ z).inv) :
    leftZigzag (pasteUnit η ζ).hom (pasteUnit δ ε).inv =
      (λ_ (x ≫ z)).hom ≫ (ρ_ (x ≫ z)).inv := by
  let p : Bicategory.Adjunction x y :=
    ⟨η.hom, ε.inv, h, right_triangle_of_left_triangle η ε.symm h⟩
  let q : Bicategory.Adjunction z w :=
    ⟨ζ.hom, δ.inv, h', right_triangle_of_left_triangle ζ δ.symm h'⟩
  have e₁ : (pasteUnit η ζ).hom = (p.comp q).unit := by
    simp only [pasteUnit, Bicategory.Adjunction.comp, Adjunction.compUnit, Iso.trans_hom,
      Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, p, q]
    bicategory
  have e₂ : (pasteUnit δ ε).inv = (p.comp q).counit := by
    simp only [pasteUnit, Bicategory.Adjunction.comp, Adjunction.compCounit, Iso.trans_inv,
      Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, p, q]
    bicategory
  rw [e₁, e₂]
  exact (p.comp q).left_triangle

/-- The triangle identity of an image. -/
theorem leftZigzag_mapUnitIso (T : Q ⥤ᵖ R) (h : leftZigzag η.hom ε.inv = (λ_ x).hom ≫ (ρ_ x).inv) :
    leftZigzag (T.mapUnitIso η).hom (T.mapUnitIso ε).inv =
      (λ_ (T.map x)).hom ≫ (ρ_ (T.map x)).inv :=
  (congrArg (leftZigzag _) (Category.assoc _ _ _)).trans (T.mapAdjunction
    ⟨η.hom, ε.inv, h, right_triangle_of_left_triangle η ε.symm h⟩).left_triangle

/-- Let an isomorphism between the inverses of two composites `x ≫ p` and `q ≫ z` correspond to a
square. Its mate inverts the ends `p` and `q` of the square. -/
theorem isInverseSquare_mateSquare {d e : Q} {p : b ⟶ d} {p' : d ⟶ b} {q : a ⟶ e} {q' : e ⟶ a}
    {z : e ⟶ d} {z' : d ⟶ e} {ηp : 𝟙 b ≅ p ≫ p'} {ηq : 𝟙 a ≅ q ≫ q'} {ζ : z ≫ z' ≅ 𝟙 e}
    {s : x ≫ p ≅ q ≫ z} {ω : p' ≫ y ≅ z' ≫ q'}
    (hx : leftZigzag η.hom ε.inv = (λ_ x).hom ≫ (ρ_ x).inv)
    (h : InverseCells (pasteUnit η ηp) (pasteUnit ηq ζ.symm) s.hom ω.hom) :
    IsInverseSquare ηq ηp s (mateSquare ε ζ ω.symm) := by
  have he : x ◁ ε.hom = (ρ_ x).hom ≫ (λ_ x).inv ≫ η.hom ▷ x ≫ (α_ _ _ _).hom := by
    have h₁ : (λ_ x).inv ≫ leftZigzag η.hom ε.inv ≫ x ◁ ε.hom = (ρ_ x).inv ≫ x ◁ ε.hom := by
      rw [hx]; simp
    rw [← Iso.inv_comp_eq, ← h₁]
    simp [leftZigzag, bicategoricalComp]
  unfold InverseCells at h
  simp only [pasteUnit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  unfold IsInverseSquare SquareComm
  simp only [pasteNat, idNat, mateSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_inv]
  calc
    _ = 𝟙 _ ⊗≫ ((x ◁ ηp.hom ≫ (α_ _ _ _).inv ≫ s.hom ▷ p' ≫ (α_ _ _ _).hom) ▷ 𝟙 b ≫
          (q ≫ z ≫ p') ◁ ε.hom) ⊗≫ q ◁ z ◁ ω.hom ▷ x ⊗≫ q ◁ ζ.hom ▷ (q' ≫ x) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ x ◁ ε.hom ⊗≫ (x ◁ ηp.hom ≫ (α_ _ _ _).inv ≫ s.hom ▷ p') ▷ (y ≫ x) ⊗≫
          q ◁ z ◁ ω.hom ▷ x ⊗≫ q ◁ ζ.hom ▷ (q' ≫ x) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((η.hom ≫ x ◁ ((λ_ y).inv ≫ ηp.hom ▷ y ≫ (α_ p p' y).hom) ≫
          (α_ x p (p' ≫ y)).inv) ≫ s.hom ▷ (p' ≫ y) ≫ (q ≫ z) ◁ ω.hom) ▷ x ⊗≫
            q ◁ ζ.hom ▷ (q' ≫ x) ⊗≫ 𝟙 _ := by
      rw [he]; bicategory
    _ = 𝟙 _ ⊗≫ ηq.hom ▷ x ⊗≫ q ◁ (ζ.inv ≫ ζ.hom) ▷ (q' ≫ x) ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end FurtherProofs.EmergentFermions
