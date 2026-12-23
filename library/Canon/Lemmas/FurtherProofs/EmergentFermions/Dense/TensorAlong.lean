/-
Squares along a pseudofunctor, tensored along a comparison of tensor products.
-/
import Canon.Lemmas.Bicategory.OverImage
import Canon.Lemmas.Bicategory.OverTriangle

/-!
# Tensored squares along a comparison

Let `G` be a pseudofunctor with a comparison `χ` of tensor products, not necessarily part of a
monoidal homomorphism. Two squares along `G` have a tensor product, and if squares lie over others
then so do their tensor products.

## Main definitions and results

* `FurtherProofs.EmergentFermions.squareImage`: the image of a square under a transformation of
  composites.
* `FurtherProofs.EmergentFermions.tensorAlong`: tensored squares.
* `FurtherProofs.EmergentFermions.overCell_tensorAlong`: tensored squares lie over tensored
  squares.
* `FurtherProofs.EmergentFermions.assocSquareAlong`: the square of an associativity cell at three
  1-morphisms to images.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

section Image

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {E : Type u₂} [Bicategory.{w₂, v₂} E]
  {D' : Type u₃} [Bicategory.{w₃, v₃} D'] {E' : Type u₄} [Bicategory.{w₄, v₄} E'] {F : D ⥤ᵖ E}
  {F' : D' ⥤ᵖ E'} {G : E ⥤ᵖ E'} {H : D ⥤ᵖ D'} (η : F.comp G ⟶ H.comp F')

/-- The image of a square along `F` under a transformation of composites. -/
abbrev squareImage {z w : E} {X Y : D} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {u : z ⟶ w}
    {p : X ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p) :
    G.map u ≫ G.map e' ≫ η.app Y ≅ (G.map e ≫ η.app X) ≫ F'.map (H.map p) :=
  pasteNat (G.mapSquare n) (η.naturality p)

/-- The images of a cell lying over another lie over one another. -/
theorem overCell_squareImage {z w : E} {X Y : D} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {u u' : z ⟶ w}
    {p p' : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p} {n' : u' ≫ e' ≅ e ≫ F.map p'} {t : u ⟶ u'}
    {s : p ⟶ p'} (h : F.OverCell n n' t s) :
    F'.OverCell (squareImage η n) (squareImage η n') (G.map₂ t) (H.map₂ s) :=
  (G.mapSquare_legsComm h).pasteNat (η.naturality_naturality s)

variable {p q p' q' : E} {P Q P' Q' : D}
  {e : p ⟶ F.obj P} {f : q ⟶ F.obj Q} {e' : p' ⟶ F.obj P'} {f' : q' ⟶ F.obj Q'}
  {x : p ⟶ q} {X : P ⟶ Q} {nx : x ≫ f ≅ e ≫ F.map X}
  {x' : p' ⟶ q'} {X' : P' ⟶ Q'} {nx' : x' ≫ f' ≅ e' ≫ F.map X'}
  {u : p ⟶ p'} {U : P ⟶ P'} {nu : u ≫ e' ≅ e ≫ F.map U}
  {v : q ⟶ q'} {V : Q ⟶ Q'} {nv : v ≫ f' ≅ f ≫ F.map V}

/-- The images of a square lying over another lie over one another. -/
theorem overCell_squareImage_mapSquare {n : u ≫ x' ≅ x ≫ v} {N : U ≫ X' ≅ X ≫ V}
    (h : F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom) :
    F'.OverCell (F'.compOver (squareImage η nu) (squareImage η nx'))
      (F'.compOver (squareImage η nx) (squareImage η nv)) (G.mapSquare n).hom (H.mapSquare N).hom :=
  (Pseudofunctor.OverCell.inv (Pseudofunctor.overCell_image_comp η nu nx')).comp
    ((overCell_squareImage η h).comp (Pseudofunctor.overCell_image_comp η nx nv))

end Image

section Tensor

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {SM : TensorAssociator M} {SD : TensorAssociator D} {G : M ⥤ᵖ D}
  (χ : (G.prod G).comp SD.tensor ⟶ SM.tensor.comp G)

/-- Two squares along `G`, tensored along a comparison of tensor products. -/
abbrev tensorAlong {p p' q q' : D} {a a' b b' : M} {u : p ⟶ p'} {v : q ⟶ q'} {e : p ⟶ G.obj a}
    {e' : p' ⟶ G.obj a'} {i : q ⟶ G.obj b} {i' : q' ⟶ G.obj b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (n : u ≫ e' ≅ e ≫ G.map f) (m : v ≫ i' ≅ i ≫ G.map g) :
    SD.tensorHom u v ≫ SD.tensorHom e' i' ≫ χApp χ a' b' ≅
      (SD.tensorHom e i ≫ χApp χ a b) ≫ G.map (SM.tensorHom f g) :=
  pasteNat (SD.tensorNat n m) (χNat χ f g)

variable {p q p' q' r s r' s' : D} {P Q P' Q' R T R' T' : M}
  {e : p ⟶ G.obj P} {f : q ⟶ G.obj Q} {e' : p' ⟶ G.obj P'} {f' : q' ⟶ G.obj Q'}
  {i : r ⟶ G.obj R} {j : s ⟶ G.obj T} {i' : r' ⟶ G.obj R'} {j' : s' ⟶ G.obj T'}
  {x : p ⟶ q} {X : P ⟶ Q} {nx : x ≫ f ≅ e ≫ G.map X}
  {x' : p' ⟶ q'} {X' : P' ⟶ Q'} {nx' : x' ≫ f' ≅ e' ≫ G.map X'}
  {u : p ⟶ p'} {V₀ : P ⟶ P'} {nu : u ≫ e' ≅ e ≫ G.map V₀}
  {v : q ⟶ q'} {V₁ : Q ⟶ Q'} {nv : v ≫ f' ≅ f ≫ G.map V₁}
  {y : r ⟶ s} {Y : R ⟶ T} {ny : y ≫ j ≅ i ≫ G.map Y}
  {y' : r' ⟶ s'} {Y' : R' ⟶ T'} {ny' : y' ≫ j' ≅ i' ≫ G.map Y'}
  {c : r ⟶ r'} {W₀ : R ⟶ R'} {nc : c ≫ i' ≅ i ≫ G.map W₀}
  {d : s ⟶ s'} {W₁ : T ⟶ T'} {nd : d ≫ j' ≅ j ≫ G.map W₁}

/-- A tensor of squares lies over a tensor of squares. -/
theorem overCell_tensorAlong {n : u ≫ x' ≅ x ≫ v} {N : V₀ ≫ X' ≅ X ≫ V₁}
    {m : c ≫ y' ≅ y ≫ d} {N' : W₀ ≫ Y' ≅ Y ≫ W₁}
    (h : G.OverCell (G.compOver nu nx') (G.compOver nx nv) n.hom N.hom)
    (h' : G.OverCell (G.compOver nc ny') (G.compOver ny nd) m.hom N'.hom) :
    G.OverCell (G.compOver (tensorAlong χ nu nc) (tensorAlong χ nx' ny'))
      (G.compOver (tensorAlong χ nx ny) (tensorAlong χ nv nd))
      (SD.tensorNat n m).hom (SM.tensorNat N N').hom := by
  let n₁ : (u ×ₘ c) ≫ (e' ×ₘ i') ≅ (e ×ₘ i) ≫ (G.prod G).map (V₀ ×ₘ W₀) := Iso.prod nu nc
  let n₂ : (x' ×ₘ y') ≫ (f' ×ₘ j') ≅ (e' ×ₘ i') ≫ (G.prod G).map (X' ×ₘ Y') := Iso.prod nx' ny'
  let n₃ : (x ×ₘ y) ≫ (f ×ₘ j) ≅ (e ×ₘ i) ≫ (G.prod G).map (X ×ₘ Y) := Iso.prod nx ny
  let n₄ : (v ×ₘ d) ≫ (f' ×ₘ j') ≅ (f ×ₘ j) ≫ (G.prod G).map (V₁ ×ₘ W₁) := Iso.prod nv nd
  let n₅ : (u ×ₘ c) ≫ (x' ×ₘ y') ≅ (x ×ₘ y) ≫ (v ×ₘ d) := Iso.prod n m
  let n₆ : (V₀ ×ₘ W₀) ≫ (X' ×ₘ Y') ≅ (X ×ₘ Y) ≫ (V₁ ×ₘ W₁) := Iso.prod N N'
  exact overCell_squareImage_mapSquare χ (P := (P, R)) (P' := (P', R')) (Q := (Q, T))
    (Q' := (Q', T')) (n := n₅) (N := n₆) (nu := n₁) (nx' := n₂) (nx := n₃) (nv := n₄)
    (Prod.ext h h')

end Tensor

section Split

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {SM : TensorAssociator M} {SD : TensorAssociator D} {G : M ⥤ᵖ D}
  (χ : (G.prod G).comp SD.tensor ⟶ SM.tensor.comp G)

/-- Three 1-morphisms to images, tensored from the left in one step or in two. -/
abbrev splitLeftAlong {p q r : D} {a b c : M} (x : p ⟶ G.obj a) (y : q ⟶ G.obj b)
    (z : r ⟶ G.obj c) :
    SD.tensorHom (SD.tensorHom x y) z ≫ SD.tensorHom (χApp χ a b) (𝟙 (G.obj c)) ≫
        χApp χ (SM.tensorObj a b) c ≅
      SD.tensorHom (SD.tensorHom x y ≫ χApp χ a b) z ≫ χApp χ (SM.tensorObj a b) c :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator SD.tensor _ _ _ _ ≪≫ SD.tensorHomIso (Iso.refl _) (ρ_ z)) _

/-- Three 1-morphisms to images, tensored from the right in one step or in two. -/
abbrev splitRightAlong {p q r : D} {a b c : M} (x : p ⟶ G.obj a) (y : q ⟶ G.obj b)
    (z : r ⟶ G.obj c) :
    SD.tensorHom x (SD.tensorHom y z) ≫ SD.tensorHom (𝟙 (G.obj a)) (χApp χ b c) ≫
        χApp χ a (SM.tensorObj b c) ≅
      SD.tensorHom x (SD.tensorHom y z ≫ χApp χ b c) ≫ χApp χ a (SM.tensorObj b c) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator SD.tensor _ _ _ _ ≪≫ SD.tensorHomIso (ρ_ x) (Iso.refl _)) _

variable {p q r p' q' r' : D} {a b c a' b' c' : M} {x : p ⟶ G.obj a} {y : q ⟶ G.obj b}
  {z : r ⟶ G.obj c} {x' : p' ⟶ G.obj a'} {y' : q' ⟶ G.obj b'} {z' : r' ⟶ G.obj c'}
  {u : p ⟶ p'} {v : q ⟶ q'} {w : r ⟶ r'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
  (n : u ≫ x' ≅ x ≫ G.map f) (m : v ≫ y' ≅ y ≫ G.map g) (l : w ≫ z' ≅ z ≫ G.map h)

theorem splitLeftAlong_squareComm :
    SquareComm (pasteNat (SD.tensorNat (SD.tensorNat n m) l)
        (pasteNat (SD.tensorNat (χNat χ f g) (idNat (G.map h))) (χNat χ (SM.tensorHom f g) h)))
      (tensorAlong χ (tensorAlong χ n m) l) (splitLeftAlong χ x y z).hom
      (splitLeftAlong χ x' y' z').hom :=
  (SquareComm.associator_inv _ _ _).comp (SquareComm.whiskerRight
    ((SD.tensorator_squareComm _ _ _ _).comp
      (SD.tensorHomIso_squareComm (SquareComm.refl _) (SquareComm.rightUnitor_hom _))) _)

theorem splitRightAlong_squareComm :
    SquareComm (pasteNat (SD.tensorNat n (SD.tensorNat m l))
        (pasteNat (SD.tensorNat (idNat (G.map f)) (χNat χ g h)) (χNat χ f (SM.tensorHom g h))))
      (tensorAlong χ n (tensorAlong χ m l)) (splitRightAlong χ x y z).hom
      (splitRightAlong χ x' y' z').hom :=
  (SquareComm.associator_inv _ _ _).comp (SquareComm.whiskerRight
    ((SD.tensorator_squareComm _ _ _ _).comp
      (SD.tensorHomIso_squareComm (SquareComm.rightUnitor_hom _) (SquareComm.refl _))) _)

/-- The square at three 1-morphisms to images, from an associativity cell. -/
abbrev assocSquareAlong (x : p ⟶ G.obj a) (y : q ⟶ G.obj b) (z : r ⟶ G.obj c)
    (ω : AssocCell χ a b c) :
    SD.assocApp p q r ≫ SD.tensorHom x (SD.tensorHom y z ≫ χApp χ b c) ≫
        χApp χ a (SM.tensorObj b c) ≅
      (SD.tensorHom (SD.tensorHom x y ≫ χApp χ a b) z ≫ χApp χ (SM.tensorObj a b) c) ≫
        G.map (SM.assocApp a b c) :=
  conjSquare (pasteNat (SD.assocNat x y z).symm (ω.symm ≪≫ (α_ _ _ _).symm))
    (splitLeftAlong χ x y z) (splitRightAlong χ x y z)

end Split

end FurtherProofs.EmergentFermions

end
