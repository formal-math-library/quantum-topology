/-
Monoidal homomorphism data with the tensor comparison replaced by an isomorphic one.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.Lemmas.Bicategory.BraidSquares
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.Bicategory.UnitSquares

/-!
# Replacing the tensor comparison of a homomorphism

The components of the tensor comparison `χ` of a symmetric monoidal homomorphism may be replaced by
isomorphic 1-cells. The cells `ω`, `γ`, `δ` and `u` are then conjugated by these isomorphisms, and
all axioms are kept.

* `Pseudofunctor.StrongTrans.replaceApp`: a transformation with isomorphic components.
* `MonoidalHomomorphismData.replaceTensor`, `BraidedMonoidalHomomorphismData.replaceTensor`: the
  data with replaced comparisons, with proofs that (HTA1), (HTA2), (BHA1) and (BHA2) are kept.
* `SymmetricMonoidalHomomorphism.replaceTensor`: the homomorphism with replaced comparisons.
* `SymmetricMonoidalHomomorphism.exchangeIso`: the braidings join `χ` at `(A, B)` to `χ` at
  `(B, A)`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory

namespace Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F G : B ⥤ᵖ C}

/-- The transformation with the components of `η` replaced by isomorphic 1-cells. -/
def replaceApp (η : F ⟶ G) (p : ∀ a, F.obj a ⟶ G.obj a) (e : ∀ a, η.app a ≅ p a) : F ⟶ G where
  app := p
  naturality f := conjSquare (η.naturality f) (e _) (e _)
  naturality_naturality {a b f g} t :=
    LegsComm.congr_ends (e a) (e b) (conjSquare_squareComm _ _ _) (conjSquare_squareComm _ _ _)
      (η.naturality_naturality t)
  naturality_id a := by
    have h := η.naturality_id a
    simp only [conjSquare, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [← whisker_exchange, reassoc_of% h, whisker_exchange_assoc]
    simp
  naturality_comp f g := by
    have h := η.naturality_comp f g
    simp only [conjSquare, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [← whisker_exchange, reassoc_of% h, whisker_exchange_assoc]
    simp

/-- The isomorphism of a transformation with the one with replaced components. -/
def replaceAppIso (η : F ⟶ G) (p : ∀ a, F.obj a ⟶ G.obj a) (e : ∀ a, η.app a ≅ p a) :
    η ≅ replaceApp η p e :=
  isoMk e fun _ => conjSquare_squareComm _ _ _

end Pseudofunctor.StrongTrans

namespace Bicategory

/-- An equivalence with its 1-cell replaced by an isomorphic one. -/
def Equivalence.replaceHom {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B}
    (e : Bicategory.Equivalence a b) {f : a ⟶ b} (φ : e.hom ≅ f) : Bicategory.Equivalence a b :=
  Equivalence.mkOfAdjointifyCounit (f := f) (g := e.inv) (e.unit ≪≫ whiskerRightIso φ _)
    (whiskerLeftIso _ φ.symm ≪≫ e.counit)

/-- An associativity cell between replaced ends, read as a square. -/
theorem core_replacedSquare {D : Type u₁} [Bicategory.{w₁, v₁} D] {P P' Q Q₂ R R₂ G G' : D}
    {x : P ⟶ Q} {y : Q ⟶ G} {x₂ : P ⟶ Q₂} {y₂ : Q₂ ⟶ G} {q : G ⟶ G'} {a : P ⟶ P'} {z : P' ⟶ R}
    {t : R ⟶ G'} {z₂ : P' ⟶ R₂} {t₂ : R₂ ⟶ G'} (ω : x ≫ y ≫ q ≅ a ≫ z ≫ t)
    (l : x ≫ y ≅ x₂ ≫ y₂) (r : z ≫ t ≅ z₂ ≫ t₂) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso l.symm _ ≪≫ α_ _ _ _ ≪≫ ω ≪≫
      whiskerLeftIso _ r).symm ≪≫ (α_ _ _ _).symm =
        conjSquare (ω.symm ≪≫ (α_ _ _ _).symm) l r := by
  ext
  simp [conjSquare]

/-- Squares conjugated by compatible isomorphisms of their ends. -/
theorem SquareComm.conjSquare {D : Type u₁} [Bicategory.{w₁, v₁} D] {a a' b b' : D} {u : a ⟶ a'}
    {v : b ⟶ b'} {x y x₂ y₂ : a ⟶ b} {x' y' x₂' y₂' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v}
    {m : u ≫ y' ≅ y ≫ v} {s : x ⟶ y} {s' : x' ⟶ y'} {e : x ≅ x₂} {e' : x' ≅ x₂'} {d : y ≅ y₂}
    {d' : y' ≅ y₂'} {t : x₂ ⟶ y₂} {t' : x₂' ⟶ y₂'} (h₁ : s ≫ d.hom = e.hom ≫ t)
    (h₂ : s' ≫ d'.hom = e'.hom ≫ t') (h : SquareComm n m s s') :
    SquareComm (Bicategory.conjSquare n e e') (Bicategory.conjSquare m d d') t t' := by
  have h' := (SquareComm.inv _ _ (conjSquare_squareComm n e e')).comp
    (h.comp (conjSquare_squareComm m d d'))
  rwa [h₁, h₂, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at h'

/-- The right unitor commutes with a 2-cell beside an identity. -/
theorem core_unit_end {D : Type u₁} [Bicategory.{w₁, v₁} D] {a b : D} {x y : a ⟶ b} (s : x ⟶ y) :
    (s ▷ 𝟙 b ≫ y ◁ 𝟙 (𝟙 b)) ≫ (ρ_ y).hom = (ρ_ x).hom ≫ s := by
  simp

/-- The left unitor commutes with a 2-cell beside an identity. -/
theorem core_unit_comparison {D : Type u₁} [Bicategory.{w₁, v₁} D] {a b : D} {t : a ⟶ a}
    {s : t ⟶ t} (hs : s = 𝟙 t) (u : t ⟶ 𝟙 a) {x y : a ⟶ b} (k : x ⟶ y) :
    (s ▷ x ≫ t ◁ k) ≫ u ▷ y ≫ (λ_ y).hom = (u ▷ x ≫ (λ_ x).hom) ≫ k := by
  subst hs
  rw [id_whiskerRight, Category.id_comp, whisker_exchange_assoc]
  simp

/-- 2-cells between the first of two 1-cells commute with one between the second. -/
theorem core_end_congr {D : Type u₁} [Bicategory.{w₁, v₁} D] {a b c : D} {x x₂ x' x₂' : a ⟶ b}
    {s : x ⟶ x'} {s₂ : x₂ ⟶ x₂'} {p : x ⟶ x₂} {p' : x' ⟶ x₂'} (h : s ≫ p' = p ≫ s₂) {κ κ' : b ⟶ c}
    (k : κ ⟶ κ') : (s ▷ κ ≫ x' ◁ k) ≫ p' ▷ κ' = p ▷ κ ≫ s₂ ▷ κ ≫ x₂' ◁ k := by
  rw [Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]

/-- A unit cell with a replaced comparison, read as a square. -/
theorem core_replaced_unit {D : Type u₁} [Bicategory.{w₁, v₁} D] {P Q G : D} {p : P ⟶ G}
    {R : D} {t : P ⟶ Q} {s : t ⟶ t} (hs : s = 𝟙 t) {x x₂ : Q ⟶ R} {f : R ⟶ G}
    (γ : p ≅ t ≫ x ≫ f) (k : x ≅ x₂) :
    SquareComm (ρ_ p ≪≫ γ ≪≫ (α_ t x f).symm)
      (ρ_ p ≪≫ (γ ≪≫ whiskerLeftIso t (whiskerRightIso k f)) ≪≫ (α_ t x₂ f).symm)
      (s ▷ x ≫ t ◁ k.hom) (Iso.refl (𝟙 G)).hom := by
  subst hs
  simp [SquareComm]

/-- Unit squares of isomorphic 1-cells. -/
theorem core_unitSquare_congr {D : Type u₁} [Bicategory.{w₁, v₁} D] {a b : D} {x y : a ⟶ b}
    (k : x ⟶ y) : SquareComm (unitSquare x) (unitSquare y) k k := by
  simp [SquareComm, unitSquare]

/-- Merging the first two of three 1-cells commutes with 2-cells between them. -/
theorem core_split_end {D : Type u₁} [Bicategory.{w₁, v₁} D] {P Q R G : D} {X X' : P ⟶ Q}
    {Y Y' : Q ⟶ R} {W W' : P ⟶ R} {κ κ' : R ⟶ G} (s : X ⟶ X') (t : Y ⟶ Y') (j : X ≫ Y ⟶ W)
    (j' : X' ≫ Y' ⟶ W') (w : W ⟶ W') (k : κ ⟶ κ') (h : s ▷ Y ≫ X' ◁ t ≫ j' = j ≫ w) :
    (s ▷ (Y ≫ κ) ≫ X' ◁ (t ▷ κ ≫ Y' ◁ k)) ≫ (α_ _ _ _).inv ≫ j' ▷ κ' =
      ((α_ _ _ _).inv ≫ j ▷ κ) ≫ w ▷ κ ≫ W' ◁ k := by
  calc
    _ = (α_ _ _ _).inv ≫ (s ▷ Y ≫ X' ◁ t) ▷ κ ≫ ((X' ≫ Y') ◁ k ≫ j' ▷ κ') := by bicategory
    _ = (α_ _ _ _).inv ≫ (s ▷ Y ≫ X' ◁ t ≫ j') ▷ κ ≫ W' ◁ k := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

section

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S}
  {U' : TensorUnit S'} (H : MonoidalHomomorphismData U U')
  (c : ∀ A B : M, S'.tensorObj (H.obj A) (H.obj B) ⟶ H.obj (S.tensorObj A B))
  (e : ∀ A B : M, H.χApp A B ≅ c A B)

/-- The tensor comparison with replaced components. -/
def replacedχ : Bicategory.Equivalence
    ((H.toPseudofunctor.prod H.toPseudofunctor).comp S'.tensor)
    (S.tensor.comp H.toPseudofunctor) :=
  H.χ.replaceHom (H.χ.hom.replaceAppIso (fun X => c X.1 X.2) fun X => e X.1 X.2)

/-- The left end of the associativity square with replaced comparisons. -/
def replacedLeft (A B C : M) : H.χLeft A B C ≅
    S'.tensorHom (c A B) (𝟙 (H.obj C)) ≫ c (S.tensorObj A B) C :=
  whiskerRightIso (S'.tensorHomIso (e A B) (Iso.refl _)) _ ≪≫ whiskerLeftIso _ (e _ C)

/-- The right end of the associativity square with replaced comparisons. -/
def replacedRight (A B C : M) : H.χRight A B C ≅
    S'.tensorHom (𝟙 (H.obj A)) (c B C) ≫ c A (S.tensorObj B C) :=
  whiskerRightIso (S'.tensorHomIso (Iso.refl _) (e B C)) _ ≪≫ whiskerLeftIso _ (e A _)

/-- The left end is natural. -/
theorem replacedLeft_squareComm {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    SquareComm
      (pasteNat (S'.tensorNat (tensorComparisonNat H.χ.hom f g) (idNat (H.map h)))
        (tensorComparisonNat H.χ.hom (S.tensorHom f g) h))
      (pasteNat (S'.tensorNat (tensorComparisonNat (H.replacedχ c e).hom f g) (idNat (H.map h)))
        (tensorComparisonNat (H.replacedχ c e).hom (S.tensorHom f g) h))
      (H.replacedLeft c e A B C).hom (H.replacedLeft c e A' B' C').hom :=
  (SquareComm.whiskerRight (S'.tensorNat_squareComm (conjSquare_squareComm _ (e A B) (e A' B'))
    (SquareComm.refl _)) _).comp
    (SquareComm.whiskerLeft _ (conjSquare_squareComm _ (e _ C) (e _ C')))

/-- The right end is natural. -/
theorem replacedRight_squareComm {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    SquareComm
      (pasteNat (S'.tensorNat (idNat (H.map f)) (tensorComparisonNat H.χ.hom g h))
        (tensorComparisonNat H.χ.hom f (S.tensorHom g h)))
      (pasteNat (S'.tensorNat (idNat (H.map f)) (tensorComparisonNat (H.replacedχ c e).hom g h))
        (tensorComparisonNat (H.replacedχ c e).hom f (S.tensorHom g h)))
      (H.replacedRight c e A B C).hom (H.replacedRight c e A' B' C').hom :=
  (SquareComm.whiskerRight (S'.tensorNat_squareComm (SquareComm.refl _)
    (conjSquare_squareComm _ (e B C) (e B' C'))) _).comp
    (SquareComm.whiskerLeft _ (conjSquare_squareComm _ (e A _) (e A' _)))

/-- Homomorphism data with the components of `χ` replaced by isomorphic 1-cells. -/
def replaceTensor : MonoidalHomomorphismData U U' where
  toPseudofunctor := H.toPseudofunctor
  χ := H.replacedχ c e
  ι := H.ι
  ω A B C := (α_ _ _ _).symm ≪≫ whiskerRightIso (H.replacedLeft c e A B C).symm _ ≪≫
    α_ _ _ _ ≪≫ H.ω A B C ≪≫ whiskerLeftIso _ (H.replacedRight c e A B C)
  ω_naturality f g h :=
    (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight (SquareComm.inv _ _ (H.replacedLeft_squareComm c e f g h)) _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    SquareComm.comp (H.ω_naturality f g h)
      (SquareComm.whiskerLeft _ (H.replacedRight_squareComm c e f g h))
  γ A := H.γ A ≪≫ whiskerLeftIso _ (whiskerRightIso (e U.unit A) _)
  γ_naturality {A A'} f :=
    SquareComm.comp (H.γ_naturality f) (SquareComm.whiskerLeft _
      (SquareComm.whiskerRight (conjSquare_squareComm _ (e U.unit A) (e U.unit A')) _))
  δ A := whiskerLeftIso _ (whiskerRightIso (e A U.unit).symm _) ≪≫ H.δ A
  δ_naturality {A A'} f :=
    SquareComm.comp (SquareComm.whiskerLeft _ (SquareComm.whiskerRight (SquareComm.inv _ _
      (conjSquare_squareComm _ (e A U.unit) (e A' U.unit))) _)) (H.δ_naturality f)

/-- The associativity square with replaced comparisons. -/
theorem replaced_ωSquare (A B C : M) :
    SquareComm (H.ωSquare A B C) ((H.replaceTensor c e).ωSquare A B C)
      (H.replacedLeft c e A B C).hom (H.replacedRight c e A B C).hom :=
  (congrArg (SquareComm _ · _ _) (core_replacedSquare (H.ω A B C) (H.replacedLeft c e A B C)
    (H.replacedRight c e A B C)).symm).mp (conjSquare_squareComm _ _ _)

/-- Ends `(X ⊗ Y) ≫ χ` with isomorphic 1-cells and replaced comparisons. -/
def replacedEnd {P Q : M'} {A B : M} {X X' : P ⟶ H.obj A} {Y Y' : Q ⟶ H.obj B} (x : X ≅ X')
    (y : Y ≅ Y') : H.tensorEnd X Y ≅ (H.replaceTensor c e).tensorEnd X' Y' :=
  whiskerRightIso (S'.tensorHomIso x y) _ ≪≫ whiskerLeftIso _ (e A B)

/-- Tensored squares with replaced comparisons. -/
theorem replacedSquare {P P' Q Q' : M'} {A A' B B' : M} {p : P ⟶ P'} {q : Q ⟶ Q'}
    {X X₂ : P ⟶ H.obj A} {X' X₂' : P' ⟶ H.obj A'} {Y Y₂ : Q ⟶ H.obj B} {Y' Y₂' : Q' ⟶ H.obj B'}
    {f : A ⟶ A'} {g : B ⟶ B'} {σ : p ≫ X' ≅ X ≫ H.map f} {σ₂ : p ≫ X₂' ≅ X₂ ≫ H.map f}
    {τ : q ≫ Y' ≅ Y ≫ H.map g} {τ₂ : q ≫ Y₂' ≅ Y₂ ≫ H.map g} {x : X ≅ X₂} {x' : X' ≅ X₂'}
    {y : Y ≅ Y₂} {y' : Y' ≅ Y₂'} (hσ : SquareComm σ σ₂ x.hom x'.hom)
    (hτ : SquareComm τ τ₂ y.hom y'.hom) :
    SquareComm (H.tensorSquare σ τ) ((H.replaceTensor c e).tensorSquare σ₂ τ₂)
      (H.replacedEnd c e x y).hom (H.replacedEnd c e x' y').hom :=
  (SquareComm.whiskerRight (S'.tensorNat_squareComm hσ hτ) _).comp
    (SquareComm.whiskerLeft _ (conjSquare_squareComm _ (e A B) (e A' B')))

/-- The split of a nested end at the left with replaced comparisons. -/
theorem replaced_splitLeft {P Q R : M'} {A B C : M} {X X' : P ⟶ H.obj A} {Y Y' : Q ⟶ H.obj B}
    {Z Z' : R ⟶ H.obj C} (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z') :
    (whiskerRightIso (S'.tensorHomIso (S'.tensorHomIso x y) z) _ ≪≫
        whiskerLeftIso _ (H.replacedLeft c e A B C)).hom ≫
        ((H.replaceTensor c e).splitLeft X' Y' Z').hom =
      (H.splitLeft X Y Z).hom ≫ (H.replacedEnd c e (H.replacedEnd c e x y) z).hom :=
  core_split_end _ _ _ _ _ _ (core_merge_congr S'.tensor (x := (S'.tensorHom X Y ×ₘ Z))
    (x' := (S'.tensorHom X' Y' ×ₘ Z')) (f := (H.χApp A B ×ₘ 𝟙 (H.obj C)))
    (f' := (c A B ×ₘ 𝟙 (H.obj C))) (z := (H.tensorEnd X Y ×ₘ Z))
    (z' := ((H.replaceTensor c e).tensorEnd X' Y' ×ₘ Z'))
    (Iso.prod (S'.tensorHomIso x y) z).hom (Iso.prod (e A B) (Iso.refl _)).hom
    (Iso.prod (Iso.refl _) (ρ_ Z)).hom (Iso.prod (Iso.refl _) (ρ_ Z')).hom
    (Iso.prod (H.replacedEnd c e x y) z).hom (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm) (core_unit_end z.hom)))

/-- The split of a nested end at the right with replaced comparisons. -/
theorem replaced_splitRight {P Q R : M'} {A B C : M} {X X' : P ⟶ H.obj A} {Y Y' : Q ⟶ H.obj B}
    {Z Z' : R ⟶ H.obj C} (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z') :
    (whiskerRightIso (S'.tensorHomIso x (S'.tensorHomIso y z)) _ ≪≫
        whiskerLeftIso _ (H.replacedRight c e A B C)).hom ≫
        ((H.replaceTensor c e).splitRight X' Y' Z').hom =
      (H.splitRight X Y Z).hom ≫ (H.replacedEnd c e x (H.replacedEnd c e y z)).hom :=
  core_split_end _ _ _ _ _ _ (core_merge_congr S'.tensor (x := (X ×ₘ S'.tensorHom Y Z))
    (x' := (X' ×ₘ S'.tensorHom Y' Z')) (f := (𝟙 (H.obj A) ×ₘ H.χApp B C))
    (f' := (𝟙 (H.obj A) ×ₘ c B C)) (z := (X ×ₘ H.tensorEnd Y Z))
    (z' := (X' ×ₘ (H.replaceTensor c e).tensorEnd Y' Z'))
    (Iso.prod x (S'.tensorHomIso y z)).hom (Iso.prod (Iso.refl _) (e B C)).hom
    (Iso.prod (ρ_ X) (Iso.refl _)).hom (Iso.prod (ρ_ X') (Iso.refl _)).hom
    (Iso.prod x (H.replacedEnd c e y z)).hom (Prod.ext (core_unit_end x.hom)
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The transported associativity square with replaced comparisons. -/
theorem replaced_ωSquareAt {P Q R : M'} {A B C : M} {X X' : P ⟶ H.obj A} {Y Y' : Q ⟶ H.obj B}
    {Z Z' : R ⟶ H.obj C} (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z') :
    SquareComm (H.ωSquareAt X Y Z) ((H.replaceTensor c e).ωSquareAt X' Y' Z')
      (H.replacedEnd c e (H.replacedEnd c e x y) z).hom
      (H.replacedEnd c e x (H.replacedEnd c e y z)).hom := by
  have hn : SquareComm (S'.assocNat X Y Z).symm (S'.assocNat X' Y' Z').symm
      (S'.tensorHomIso (S'.tensorHomIso x y) z).hom
      (S'.tensorHomIso x (S'.tensorHomIso y z)).hom :=
    SquareComm.of_legsComm (S'.assocNat_legsComm x.hom y.hom z.hom)
  exact SquareComm.conjSquare (replaced_splitLeft H c e x y z) (replaced_splitRight H c e x y z)
    ((hn.whiskerRight _).comp ((H.replaced_ωSquare c e A B C).whiskerLeft _))

/-- The end of two identities is the replaced comparison. -/
theorem replaced_unitEnd (A B : M) :
    (H.replacedEnd c e (Iso.refl (𝟙 (H.obj A))) (Iso.refl (𝟙 (H.obj B)))).hom ≫
        ((H.replaceTensor c e).unitEnd A B).hom = (H.unitEnd A B).hom ≫ (e A B).hom :=
  core_unit_comparison (S'.tensor.map₂_id _) _ _

/-- Isomorphisms of ends are compatible with the replaced comparisons. -/
theorem replacedEnd_congr {P Q : M'} {A B : M} {X X₂ X' X₂' : P ⟶ H.obj A}
    {Y Y₂ Y' Y₂' : Q ⟶ H.obj B} {x : X ≅ X'} {x₂ : X₂ ≅ X₂'} {p : X ≅ X₂} {p' : X' ≅ X₂'}
    {y : Y ≅ Y'} {y₂ : Y₂ ≅ Y₂'} {q : Y ≅ Y₂} {q' : Y' ≅ Y₂'} (hx : x.hom ≫ p'.hom = p.hom ≫ x₂.hom)
    (hy : y.hom ≫ q'.hom = q.hom ≫ y₂.hom) :
    (H.replacedEnd c e x y).hom ≫ ((H.replaceTensor c e).tensorEndIso p' q').hom =
      (H.tensorEndIso p q).hom ≫ (H.replacedEnd c e x₂ y₂).hom := by
  refine core_end_congr ?_ _
  refine (S'.tensor.map₂_comp _ _).symm.trans (Eq.trans ?_ (S'.tensor.map₂_comp _ _))
  exact congrArg S'.tensor.map₂ (Prod.ext hx hy)

/-- The first pentagon square with replaced comparisons. -/
theorem replaced_pentagonFirst (A B C D : M) :
    SquareComm (H.pentagonFirst A B C D) ((H.replaceTensor c e).pentagonFirst A B C D)
      (H.replacedEnd c e (H.replacedLeft c e A B C) (Iso.refl (𝟙 (H.obj D)))).hom
      (H.replacedEnd c e (H.replacedRight c e A B C) (Iso.refl (𝟙 (H.obj D)))).hom :=
  H.replacedSquare c e (H.replaced_ωSquare c e A B C) (SquareComm.refl _)

/-- The middle pentagon square with replaced comparisons. -/
theorem replaced_pentagonMiddle (A B C D : M) :
    SquareComm (H.pentagonMiddle A B C D) ((H.replaceTensor c e).pentagonMiddle A B C D)
      (H.replacedEnd c e (H.replacedRight c e A B C) (Iso.refl (𝟙 (H.obj D)))).hom
      (H.replacedEnd c e (Iso.refl (𝟙 (H.obj A))) (H.replacedLeft c e B C D)).hom :=
  H.replaced_ωSquareAt c e (Iso.refl _) (e B C) (Iso.refl _)

/-- The last pentagon square with replaced comparisons. -/
theorem replaced_pentagonLast (A B C D : M) :
    SquareComm (H.pentagonLast A B C D) ((H.replaceTensor c e).pentagonLast A B C D)
      (H.replacedEnd c e (Iso.refl (𝟙 (H.obj A))) (H.replacedLeft c e B C D)).hom
      (H.replacedEnd c e (Iso.refl (𝟙 (H.obj A))) (H.replacedRight c e B C D)).hom :=
  H.replacedSquare c e (SquareComm.refl _) (H.replaced_ωSquare c e B C D)

/-- The second pentagon square with replaced comparisons. -/
theorem replaced_pentagonSecond (A B C D : M) :
    SquareComm (H.pentagonSecond A B C D) ((H.replaceTensor c e).pentagonSecond A B C D)
      (H.replacedEnd c e (H.replacedLeft c e A B C) (Iso.refl (𝟙 (H.obj D)))).hom
      (H.replacedEnd c e (e A B) (e C D)).hom :=
  SquareComm.conjSquare ((Category.comp_id _).trans (Category.id_comp _).symm)
    (H.replacedEnd_congr c e ((Category.comp_id _).trans (Category.id_comp _).symm)
      (H.replaced_unitEnd c e C D))
    (H.replaced_ωSquareAt c e (e A B) (Iso.refl _) (Iso.refl _))

/-- The fourth pentagon square with replaced comparisons. -/
theorem replaced_pentagonFourth (A B C D : M) :
    SquareComm (H.pentagonFourth A B C D) ((H.replaceTensor c e).pentagonFourth A B C D)
      (H.replacedEnd c e (e A B) (e C D)).hom
      (H.replacedEnd c e (Iso.refl (𝟙 (H.obj A))) (H.replacedRight c e B C D)).hom :=
  SquareComm.conjSquare
    (H.replacedEnd_congr c e (H.replaced_unitEnd c e A B)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (H.replaced_ωSquareAt c e (Iso.refl _) (Iso.refl _) (e C D))

/-- The right unit square with replaced comparisons. -/
theorem replaced_δSquare (A : M) :
    SquareComm (H.δSquare A) ((H.replaceTensor c e).δSquare A) (Iso.refl (𝟙 (H.obj A))).hom
      (H.replacedEnd c e (Iso.refl (𝟙 (H.obj A))) (Iso.refl H.ι.hom)).hom :=
  SquareComm.mateSquare _ _ (core_replaced_unit (S'.tensor.map₂_id _) (H.δ A).symm (e A U.unit))

/-- The left unit square with replaced comparisons. -/
theorem replaced_γSquare (A : M) :
    SquareComm (H.γSquare A) ((H.replaceTensor c e).γSquare A)
      (H.replacedEnd c e (Iso.refl H.ι.hom) (Iso.refl (𝟙 (H.obj A)))).hom
      (Iso.refl (𝟙 (H.obj A))).hom :=
  core_replaced_unit (S'.tensor.map₂_id _) (H.γ A) (e U.unit A)

/-- The first unit square with replaced comparisons. -/
theorem replaced_unitFirst (A B : M) :
    SquareComm (H.unitFirst A B) ((H.replaceTensor c e).unitFirst A B) (e A B).hom
      (H.replacedEnd c e (H.replacedEnd c e (Iso.refl (𝟙 (H.obj A))) (Iso.refl H.ι.hom))
        (Iso.refl (𝟙 (H.obj B)))).hom :=
  SquareComm.conjSquare (H.replaced_unitEnd c e A B)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (H.replacedSquare c e (H.replaced_δSquare c e A) (SquareComm.refl _))

/-- The middle unit square with replaced comparisons. -/
theorem replaced_unitMiddle (A B : M) :
    SquareComm (H.unitMiddle A B) ((H.replaceTensor c e).unitMiddle A B)
      (H.replacedEnd c e (H.replacedEnd c e (Iso.refl (𝟙 (H.obj A))) (Iso.refl H.ι.hom))
        (Iso.refl (𝟙 (H.obj B)))).hom
      (H.replacedEnd c e (Iso.refl (𝟙 (H.obj A)))
        (H.replacedEnd c e (Iso.refl H.ι.hom) (Iso.refl (𝟙 (H.obj B))))).hom :=
  H.replaced_ωSquareAt c e (Iso.refl _) (Iso.refl _) (Iso.refl _)

/-- The last unit square with replaced comparisons. -/
theorem replaced_unitLast (A B : M) :
    SquareComm (H.unitLast A B) ((H.replaceTensor c e).unitLast A B)
      (H.replacedEnd c e (Iso.refl (𝟙 (H.obj A)))
        (H.replacedEnd c e (Iso.refl H.ι.hom) (Iso.refl (𝟙 (H.obj B))))).hom (e A B).hom :=
  SquareComm.conjSquare ((Category.comp_id _).trans (Category.id_comp _).symm)
    (H.replaced_unitEnd c e A B)
    (H.replacedSquare c e (SquareComm.refl _) (H.replaced_γSquare c e B))

end

section

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  (H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit)
  (c : ∀ A B : M, MB'.tensorObj (H.obj A) (H.obj B) ⟶ H.obj (MB.tensorObj A B))
  (e : ∀ A B : M, H.χApp A B ≅ c A B)

/-- Replacing the tensor comparison keeps (HTA1). -/
theorem replaceTensor_hta1 (h : H.HTA1 MB MB') : (H.replaceTensor c e).HTA1 MB MB' := by
  rw [hta1_iff]
  intro A B C D
  exact LegsComm.congr_ends _ _
    ((H.replaced_pentagonFirst c e A B C D).sqVPaste
      ((H.replaced_pentagonMiddle c e A B C D).sqVPaste (H.replaced_pentagonLast c e A B C D)))
    ((H.replaced_pentagonSecond c e A B C D).sqVPaste (H.replaced_pentagonFourth c e A B C D))
    ((hta1_iff H).1 h A B C D)

/-- Replacing the tensor comparison keeps (HTA2). -/
theorem replaceTensor_hta2 (h : H.HTA2 MB MB') : (H.replaceTensor c e).HTA2 MB MB' := by
  rw [hta2_iff]
  intro A B
  refine LegsComm.congr_ends (e A B) (e A B)
    ((H.replaced_unitFirst c e A B).sqVPaste
      ((H.replaced_unitMiddle c e A B).sqVPaste (H.replaced_unitLast c e A B))) ?_
    ((hta2_iff H).1 h A B)
  exact core_unitSquare_congr _

end

end MonoidalHomomorphismData

/-- The condition of (SHA1) at replaced comparisons, over plain cells. -/
theorem core_replaced_syllepsis {D : Type u₁} [Bicategory.{w₁, v₁} D] {s t p q : D} {b₁ : s ⟶ t}
    {b₂ : t ⟶ s} {κ₁ x₁ : s ⟶ p} {κ₂ x₂ : t ⟶ q} {c₁ : p ⟶ q} {c₂ : q ⟶ p} (ε : b₁ ≫ b₂ ⟶ 𝟙 s)
    (E : c₁ ≫ c₂ ⟶ 𝟙 p) (u₁ : b₁ ≫ κ₂ ≅ κ₁ ≫ c₁) (u₂ : b₂ ≫ κ₁ ≅ κ₂ ≫ c₂) (e₁ : κ₁ ≅ x₁)
    (e₂ : κ₂ ≅ x₂) (h : ε ▷ κ₁ ≫ (λ_ _).hom = (α_ _ _ _).hom ≫ b₁ ◁ u₂.hom ≫ (α_ _ _ _).inv ≫
      u₁.hom ▷ c₂ ≫ (α_ _ _ _).hom ≫ κ₁ ◁ E ≫ (ρ_ _).hom) :
    ε ▷ x₁ ≫ (λ_ _).hom = (α_ _ _ _).hom ≫ b₁ ◁ (conjSquare u₂ e₂ e₁).hom ≫ (α_ _ _ _).inv ≫
      (conjSquare u₁ e₁ e₂).hom ▷ c₂ ≫ (α_ _ _ _).hom ≫ x₁ ◁ E ≫ (ρ_ _).hom := by
  simp only [conjSquare, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  symm
  calc
    _ = (b₁ ≫ b₂) ◁ e₁.inv ≫ (α_ _ _ _).hom ≫ b₁ ◁ u₂.hom ≫
          b₁ ◁ (e₂.hom ≫ e₂.inv) ▷ c₂ ≫ (α_ _ _ _).inv ≫ u₁.hom ▷ c₂ ≫ (α_ _ _ _).hom ≫
          (e₁.hom ▷ (c₁ ≫ c₂) ≫ x₁ ◁ E) ≫ (ρ_ _).hom := by bicategory
    _ = (b₁ ≫ b₂) ◁ e₁.inv ≫ ((α_ _ _ _).hom ≫ b₁ ◁ u₂.hom ≫ (α_ _ _ _).inv ≫ u₁.hom ▷ c₂ ≫
          (α_ _ _ _).hom ≫ κ₁ ◁ E ≫ (ρ_ _).hom) ≫ e₁.hom := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by
      rw [← h, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc,
        Iso.inv_hom_id, Category.comp_id]

namespace BraidedMonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {π : Pentagonator S}
  {π' : Pentagonator S'} {hπ : π.Associahedron} {hπ' : π'.Associahedron} {U : TensorUnit S}
  {U' : TensorUnit S'} {ν : TwoUnitors U} {ν' : TwoUnitors U'}
  {Br : BraidedMonoidalBicategory S π hπ U ν} {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}
  (H : BraidedMonoidalHomomorphismData Br Br')
  (c : ∀ A B : M, S'.tensorObj (H.obj A) (H.obj B) ⟶ H.obj (S.tensorObj A B))
  (e : ∀ A B : M, H.χApp A B ≅ c A B)

/-- Braided homomorphism data with the components of `χ` replaced by isomorphic 1-cells. -/
def replaceTensor : BraidedMonoidalHomomorphismData Br Br' where
  toMonoidalHomomorphismData := H.toMonoidalHomomorphismData.replaceTensor c e
  u A B := conjSquare (H.u A B) (e A B) (e B A)
  u_naturality {A B A' B'} f g :=
    (SquareComm.whiskerLeft _ (SquareComm.inv _ _
      (conjSquare_squareComm _ (e B A) (e B' A')))).comp
      (SquareComm.comp (H.u_naturality f g)
        (SquareComm.whiskerRight (conjSquare_squareComm _ (e A B) (e A' B')) _))

/-- The left braiding square with replaced comparisons. -/
theorem replaced_braidLeft (A B C : M) :
    SquareComm (H.braidLeft A B C) ((H.replaceTensor c e).braidLeft A B C)
      (H.toMonoidalHomomorphismData.replacedLeft c e A B C).hom
      (H.toMonoidalHomomorphismData.replacedLeft c e B A C).hom :=
  H.toMonoidalHomomorphismData.replacedSquare c e (conjSquare_squareComm _ (e A B) (e B A))
    (SquareComm.refl _)

/-- The right braiding square with replaced comparisons. -/
theorem replaced_braidRight (A B C : M) :
    SquareComm (H.braidRight A B C) ((H.replaceTensor c e).braidRight A B C)
      (H.toMonoidalHomomorphismData.replacedRight c e A B C).hom
      (H.toMonoidalHomomorphismData.replacedRight c e A C B).hom :=
  H.toMonoidalHomomorphismData.replacedSquare c e (SquareComm.refl _)
    (conjSquare_squareComm _ (e B C) (e C B))

/-- The braiding square at `(A, B ⊗ C)` with replaced comparisons. -/
theorem replaced_braidOuter (A B C : M) :
    SquareComm (H.braidOuter A B C) ((H.replaceTensor c e).braidOuter A B C)
      (H.toMonoidalHomomorphismData.replacedRight c e A B C).hom
      (H.toMonoidalHomomorphismData.replacedLeft c e B C A).hom :=
  (SquareComm.whiskerRight (SquareComm.of_legsComm (Br'.braiding.hom.naturality_naturality
    (f := (𝟙 (H.obj A) ×ₘ H.χApp B C)) (g := (𝟙 (H.obj A) ×ₘ c B C))
    (Iso.prod (Iso.refl _) (e B C)).hom)) _).comp
    (SquareComm.whiskerLeft _ (conjSquare_squareComm _ (e A _) (e _ A)))

/-- The braiding square at `(A ⊗ B, C)` with replaced comparisons. -/
theorem replaced_braidOuterLeft (A B C : M) :
    SquareComm (H.braidOuterLeft A B C) ((H.replaceTensor c e).braidOuterLeft A B C)
      (H.toMonoidalHomomorphismData.replacedLeft c e A B C).hom
      (H.toMonoidalHomomorphismData.replacedRight c e C A B).hom :=
  (SquareComm.whiskerRight (SquareComm.of_legsComm (Br'.braiding.hom.naturality_naturality
    (f := (H.χApp A B ×ₘ 𝟙 (H.obj C))) (g := (c A B ×ₘ 𝟙 (H.obj C)))
    (Iso.prod (e A B) (Iso.refl _)).hom)) _).comp
    (SquareComm.whiskerLeft _ (conjSquare_squareComm _ (e _ C) (e C _)))

/-- The mate `ω*` with replaced comparisons. -/
theorem replaced_ωStarSquare (A B C : M) :
    SquareComm (H.ωStarSquare A B C) ((H.replaceTensor c e).ωStarSquare A B C)
      (H.toMonoidalHomomorphismData.replacedRight c e A B C).hom
      (H.toMonoidalHomomorphismData.replacedLeft c e A B C).hom := by
  rw [ωStarSquare_eq, ωStarSquare_eq]
  exact SquareComm.mateSquare _ _ (H.toMonoidalHomomorphismData.replaced_ωSquare c e A B C)

/-- Replacing the tensor comparison keeps (BHA1). -/
theorem replaceTensor_bha1 (h : H.BHA1) : (H.replaceTensor c e).BHA1 := by
  rw [bha1_iff]
  intro A B C
  exact LegsComm.congr_ends _ _
    ((H.toMonoidalHomomorphismData.replaced_ωSquare c e A B C).sqVPaste
      ((H.replaced_braidOuter c e A B C).sqVPaste
        (H.toMonoidalHomomorphismData.replaced_ωSquare c e B C A)))
    ((H.replaced_braidLeft c e A B C).sqVPaste
      ((H.toMonoidalHomomorphismData.replaced_ωSquare c e B A C).sqVPaste
        (H.replaced_braidRight c e B A C)))
    (H.bha1_iff.1 h A B C)

/-- Replacing the tensor comparison keeps (BHA2). -/
theorem replaceTensor_bha2 (h : H.BHA2) : (H.replaceTensor c e).BHA2 := by
  rw [bha2_iff]
  intro A B C
  exact LegsComm.congr_ends _ _
    ((H.replaced_ωStarSquare c e A B C).sqVPaste
      ((H.replaced_braidOuterLeft c e A B C).sqVPaste (H.replaced_ωStarSquare c e C A B)))
    ((H.replaced_braidRight c e A B C).sqVPaste
      ((H.replaced_ωStarSquare c e A C B).sqVPaste (H.replaced_braidLeft c e A C B)))
    (H.bha2_iff.1 h A B C)

end BraidedMonoidalHomomorphismData

/-- Replacing the tensor comparison keeps (SHA1). -/
theorem replaceTensor_sha1 {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂}
    [Bicategory.{w₂, v₂} M'] {S : TensorAssociator M} {S' : TensorAssociator M'}
    {π : Pentagonator S} {π' : Pentagonator S'} {hπ : π.Associahedron} {hπ' : π'.Associahedron}
    {U : TensorUnit S} {U' : TensorUnit S'} {ν : TwoUnitors U} {ν' : TwoUnitors U'}
    {Sy : SyllepticMonoidalBicategory S π hπ U ν}
    {Sy' : SyllepticMonoidalBicategory S' π' hπ' U' ν'}
    (H : BraidedMonoidalHomomorphismData Sy.toBraidedMonoidalBicategory
      Sy'.toBraidedMonoidalBicategory)
    (c : ∀ A B : M, S'.tensorObj (H.obj A) (H.obj B) ⟶ H.obj (S.tensorObj A B))
    (e : ∀ A B : M, H.χApp A B ≅ c A B) (h : TensorComparison.SyllepsisCompatible H.χ.hom H.u) :
    TensorComparison.SyllepsisCompatible (H.replaceTensor c e).χ.hom (H.replaceTensor c e).u :=
  fun A B => core_replaced_syllepsis (Sy'.syllepsis.fullTwistIso (H.obj A) (H.obj B)).hom
    ((H.mapComp _ _).inv ≫ H.map₂ (Sy.syllepsis.fullTwistIso A B).hom ≫ (H.mapId _).hom)
    (H.u A B) (H.u B A) (e A B) (e B A) (h A B)

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- A symmetric monoidal homomorphism with the components of `χ` replaced by isomorphic
1-cells. -/
def SymmetricMonoidalHomomorphism.replaceTensor (H : SymmetricMonoidalHomomorphism M M')
    (c : ∀ A B : M.carrier, M'.monoidal.tensorObj (H.obj A) (H.obj B) ⟶
      H.obj (M.monoidal.tensorObj A B))
    (e : ∀ A B : M.carrier, H.χ.hom.app (A, B) ≅ c A B) : SymmetricMonoidalHomomorphism M M' :=
  { __ := H.toBraidedMonoidalHomomorphismData.replaceTensor c e
    sha1 := replaceTensor_sha1 (Sy := M.sylleptic) (Sy' := M'.sylleptic)
      H.toBraidedMonoidalHomomorphismData c e H.sha1
    hta1 := MonoidalHomomorphismData.replaceTensor_hta1
      H.toBraidedMonoidalHomomorphismData.toMonoidalHomomorphismData c e H.hta1
    hta2 := MonoidalHomomorphismData.replaceTensor_hta2
      H.toBraidedMonoidalHomomorphismData.toMonoidalHomomorphismData c e H.hta2
    bha1 := H.toBraidedMonoidalHomomorphismData.replaceTensor_bha1 c e H.bha1
    bha2 := H.toBraidedMonoidalHomomorphismData.replaceTensor_bha2 c e H.bha2 }

/-- The tensor comparison at `(A, B)`, read at `(B, A)` between the two braidings. -/
def SymmetricMonoidalHomomorphism.exchangeIso (H : SymmetricMonoidalHomomorphism M M')
    (A B : M.carrier) : H.χ.hom.app (A, B) ≅
      M'.symmetric.braiding.bApp (H.obj A) (H.obj B) ≫ H.χ.hom.app (B, A) ≫
        H.map (M.symmetric.braiding.bApp B A) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ ((H.mapId _).symm ≪≫
    H.map₂Iso (M.symmetric.syllepsis.fullTwistIso A B).symm ≪≫ H.mapComp _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (H.u A B).symm _ ≪≫ α_ _ _ _

end Bicategory

end CategoryTheory
