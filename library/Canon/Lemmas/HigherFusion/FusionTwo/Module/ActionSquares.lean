import Canon.HigherFusion.FusionTwo.ModuleTwoCategory
import Canon.Lemmas.Bicategory.OmegaStarNaturality
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Squares of an action on identities

For an action `C × N ⥤ᵖ N` the cells `(1 ▷ x) ≫ (1 ▷ y) ≅ 1 ▷ (x ≫ y)` merge the squares of the
action on an identity square, the squares of the associativity at two identities and the squares
of the unit.

## Main results

* `HigherFusion.ActionData.mergeRight_squareComm`: merging against pasted squares.
* `HigherFusion.ActionData.assocIdNat_comp`: merging against the associativity at identities.
* `HigherFusion.ActionData.unitNat_comp`: merging against the unit.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

section Prelim

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- The naturality square of a composite of strong transformations is the pasting of those of
the factors. -/
theorem naturality_comp_eq_pasteNat {F G H : B ⥤ᵖ D} (η : F ⟶ G) (θ : G ⟶ H) {a b : B}
    (f : a ⟶ b) : (η ≫ θ).naturality f = pasteNat (η.naturality f) (θ.naturality f) := by
  ext
  rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
  simp [pasteNat]
  rfl

/-- The naturality square of an identity transformation is an identity square. -/
theorem naturality_id_eq_idNat' (F : B ⥤ᵖ D) {a b : B} (f : a ⟶ b) :
    (𝟙 F : F ⟶ F).naturality f = idNat (F.map f) := by
  ext
  simp [idNat]
  rfl

/-- The unit constraint of a pseudofunctor is compatible with the composite of two identities. -/
theorem mapId_inv_whisker_mapComp (T : B ⥤ᵖ D) (a : B) :
    ((T.mapId a).inv ▷ 𝟙 (T.obj a) ≫ T.map (𝟙 a) ◁ (T.mapId a).inv) ≫
        (T.mapComp (𝟙 a) (𝟙 a)).inv ≫ T.map₂ (λ_ (𝟙 a)).hom =
      (λ_ (𝟙 (T.obj a))).hom ≫ (T.mapId a).inv := by
  rw [T.map₂_left_unitor, Iso.inv_hom_id_assoc, ← whisker_exchange]
  simp

/-- The identity square of an identity 1-morphism is the identity. -/
theorem idNat_id_eq_refl (a : B) : idNat (𝟙 a) = Iso.refl (𝟙 a ≫ 𝟙 a) := by
  ext
  simp [idNat]

end Prelim

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {N : Type u₃} [Bicategory.{w₃, v₃} N]

namespace ActionData

variable (A : ActionData MC N)

/-- The merging cell `(1 ▷ x) ≫ (1 ▷ y) ≅ 1 ▷ (x ≫ y)`. -/
def mergeRight (c : C) {m m' m'' : N} (x : m ⟶ m') (y : m' ⟶ m'') :
    A.actHom (𝟙 c) x ≫ A.actHom (𝟙 c) y ≅ A.actHom (𝟙 c) (x ≫ y) :=
  A.actComp (𝟙 c) (𝟙 c) x y ≪≫ A.actHomIso (λ_ (𝟙 c)) (Iso.refl _)

/-- Merging commutes with the squares of the action on an identity square and a pasted
square. -/
theorem mergeRight_squareComm {a a' : C} (f : a ⟶ a') {m₁ m₂ m₃ n₁ n₂ n₃ : N} {u : m₁ ⟶ n₁}
    {v : m₂ ⟶ n₂} {w : m₃ ⟶ n₃} {x₁ : m₁ ⟶ m₂} {x₁' : n₁ ⟶ n₂} {x₂ : m₂ ⟶ m₃} {x₂' : n₂ ⟶ n₃}
    (n : u ≫ x₁' ≅ x₁ ≫ v) (n' : v ≫ x₂' ≅ x₂ ≫ w) :
    SquareComm (pasteNat (A.actNat (idNat f) n) (A.actNat (idNat f) n'))
      (A.actNat (idNat f) (pasteNat n n')) (A.mergeRight a x₁ x₂).hom
      (A.mergeRight a' x₁' x₂').hom := by
  let Q : (f ×ₘ u : (a, m₁) ⟶ (a', n₁)) ≫ (𝟙 a' ×ₘ x₁') ≅ (𝟙 a ×ₘ x₁) ≫ (f ×ₘ v) :=
    Iso.prod (idNat f) n
  let Q' : (f ×ₘ v : (a, m₂) ⟶ (a', n₂)) ≫ (𝟙 a' ×ₘ x₂') ≅ (𝟙 a ×ₘ x₂) ≫ (f ×ₘ w) :=
    Iso.prod (idNat f) n'
  let Q'' : (f ×ₘ u : (a, m₁) ⟶ (a', n₁)) ≫ (𝟙 a' ×ₘ (x₁' ≫ x₂')) ≅
      (𝟙 a ×ₘ (x₁ ≫ x₂)) ≫ (f ×ₘ w) :=
    Iso.prod (idNat f) (pasteNat n n')
  have h₁ := SquareComm.mapComp_hom A.act Q Q'
  have h₂ : SquareComm (pasteNat Q Q') Q''
      ((λ_ (𝟙 a)).hom ×ₘ 𝟙 (x₁ ≫ x₂)) ((λ_ (𝟙 a')).hom ×ₘ 𝟙 (x₁' ≫ x₂')) :=
    Prod.ext (SquareComm.leftUnitor_hom (idNat f)) (SquareComm.refl (pasteNat n n'))
  exact (SquareComm.inv _ _ h₁).comp (SquareComm.map A.act h₂)

/-- Invertible 2-cells commuting with two squares commute with their images under the action,
next to a fixed square. -/
theorem actNat_squareComm {a a' b b' : C} {p : a ⟶ a'} {p' : b ⟶ b'} {f : a ⟶ b} {f' : a' ⟶ b'}
    (ρ : p ≫ f' ≅ f ≫ p') {x y x' y' : N} {q : x ⟶ x'} {q' : y ⟶ y'} {g g₂ : x ⟶ y}
    {g' g₂' : x' ⟶ y'} {n : q ≫ g' ≅ g ≫ q'} {n₂ : q ≫ g₂' ≅ g₂ ≫ q'} (e : g ≅ g₂)
    (e' : g' ≅ g₂') (h : SquareComm n n₂ e.hom e'.hom) :
    SquareComm (A.actNat ρ n) (A.actNat ρ n₂) (A.actHomIso (Iso.refl f) e).hom
      (A.actHomIso (Iso.refl f') e').hom := by
  let Q : (p ×ₘ q : (a, x) ⟶ (a', x')) ≫ (f' ×ₘ g') ≅ (f ×ₘ g) ≫ (p' ×ₘ q') := Iso.prod ρ n
  let Q₂ : (p ×ₘ q : (a, x) ⟶ (a', x')) ≫ (f' ×ₘ g₂') ≅ (f ×ₘ g₂) ≫ (p' ×ₘ q') :=
    Iso.prod ρ n₂
  have hQ : SquareComm Q Q₂ (𝟙 f ×ₘ e.hom) (𝟙 f' ×ₘ e'.hom) :=
    Prod.ext (SquareComm.refl ρ) h
  exact SquareComm.map A.act hQ

/-- The square `(1 ▷ x) ≫ α ≅ α ≫ (1 ▷ (1 ▷ x))` of the associativity at two identities. -/
def assocIdNat (a b : C) {m m' : N} (x : m ⟶ m') :
    A.actHom (𝟙 (MC.tensorObj a b)) x ≫ A.assocApp a b m' ≅
      A.assocApp a b m ≫ A.actHom (𝟙 a) (A.actHom (𝟙 b) x) :=
  whiskerRightIso (A.actHomIso (MC.tensorIdIso a b).symm (Iso.refl x)) _ ≪≫
    A.assocNat (𝟙 a) (𝟙 b) x

/-- Merging under two identities. -/
def mergeRight₂ (a b : C) {m m' m'' : N} (x : m ⟶ m') (y : m' ⟶ m'') :
    A.actHom (𝟙 a) (A.actHom (𝟙 b) x) ≫ A.actHom (𝟙 a) (A.actHom (𝟙 b) y) ≅
      A.actHom (𝟙 a) (A.actHom (𝟙 b) (x ≫ y)) :=
  A.mergeRight a _ _ ≪≫ A.actHomIso (Iso.refl (𝟙 a)) (A.mergeRight b x y)

/-- The composite of the leg cells on the source side of the associativity square. -/
private theorem assocIdNat_comp_leg (a b : C) {m m' m'' : N} (x : m ⟶ m') (y : m' ⟶ m'') :
    (((A.actHomIso (MC.tensorIdIso a b).symm (Iso.refl x)).hom ▷
          A.actHom (𝟙 (MC.tensorObj a b)) y ≫
        A.actHom (MC.tensorHom (𝟙 a) (𝟙 b)) x ◁
          (A.actHomIso (MC.tensorIdIso a b).symm (Iso.refl y)).hom) ≫
      (((MC.tensor.prod (Pseudofunctor.id N)).comp A.act).mapComp
        (((𝟙 a ×ₘ 𝟙 b) ×ₘ x) : ((a, b), m) ⟶ ((a, b), m'))
        (((𝟙 a ×ₘ 𝟙 b) ×ₘ y) : ((a, b), m') ⟶ ((a, b), m''))).inv) ≫
      A.act.map₂ (MC.tensor.map₂ ((λ_ (𝟙 a)).hom ×ₘ (λ_ (𝟙 b)).hom) ×ₘ 𝟙 (x ≫ y)) =
    (A.mergeRight (MC.tensorObj a b) x y).hom ≫
      (A.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (x ≫ y))).hom := by
  let σ : ((MC.tensorObj a b, m) : C × N) ⟶ (MC.tensorObj a b, m') := 𝟙 _ ×ₘ x
  let τ : ((MC.tensorObj a b, m') : C × N) ⟶ (MC.tensorObj a b, m'') := 𝟙 _ ×ₘ y
  let σ' : ((MC.tensorObj a b, m) : C × N) ⟶ (MC.tensorObj a b, m') :=
    MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ x
  let τ' : ((MC.tensorObj a b, m') : C × N) ⟶ (MC.tensorObj a b, m'') :=
    MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ y
  let i : σ ⟶ σ' := (MC.tensor.mapId (a, b)).inv ×ₘ 𝟙 x
  let j : τ ⟶ τ' := (MC.tensor.mapId (a, b)).inv ×ₘ 𝟙 y
  have nat : (A.act.map₂ i ▷ A.act.map τ ≫ A.act.map σ' ◁ A.act.map₂ j) ≫
      (A.act.mapComp σ' τ').inv = (A.act.mapComp σ τ).inv ≫ A.act.map₂ (i ▷ τ ≫ σ' ◁ j) := by
    rw [A.act.map₂_comp, A.act.map₂_whisker_right, A.act.map₂_whisker_left]
    simp
  let P : σ' ≫ τ' ⟶ (MC.tensorHom (𝟙 a ≫ 𝟙 a) (𝟙 b ≫ 𝟙 b) ×ₘ (x ≫ y)) :=
    (MC.tensor.mapComp (𝟙 a ×ₘ 𝟙 b) (𝟙 a ×ₘ 𝟙 b)).inv ×ₘ 𝟙 (x ≫ y)
  let Q : (MC.tensorHom (𝟙 a ≫ 𝟙 a) (𝟙 b ≫ 𝟙 b) ×ₘ (x ≫ y)) ⟶
      (MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ (x ≫ y)) :=
    MC.tensor.map₂ ((λ_ (𝟙 a)).hom ×ₘ (λ_ (𝟙 b)).hom) ×ₘ 𝟙 (x ≫ y)
  let l : σ ≫ τ ⟶ (𝟙 (MC.tensorObj a b) ×ₘ (x ≫ y)) :=
    (λ_ (𝟙 (MC.tensorObj a b))).hom ×ₘ 𝟙 (x ≫ y)
  let r : ((𝟙 (MC.tensorObj a b) ×ₘ (x ≫ y)) : ((MC.tensorObj a b, m) : C × N) ⟶ _) ⟶
      (MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ (x ≫ y)) :=
    (MC.tensor.mapId (a, b)).inv ×ₘ 𝟙 (x ≫ y)
  have q : (i ▷ τ ≫ σ' ◁ j) ≫ P ≫ Q = l ≫ r := by
    refine Prod.ext ?_ ?_
    · exact mapId_inv_whisker_mapComp MC.tensor (a, b)
    · change (𝟙 x ▷ y ≫ x ◁ 𝟙 y) ≫ 𝟙 (x ≫ y) ≫ 𝟙 (x ≫ y) = 𝟙 (x ≫ y) ≫ 𝟙 (x ≫ y)
      simp
  change ((A.act.map₂ i ▷ A.act.map τ ≫ A.act.map σ' ◁ A.act.map₂ j) ≫
      (A.act.mapComp σ' τ').inv ≫ A.act.map₂ P) ≫ A.act.map₂ Q =
    ((A.act.mapComp σ τ).inv ≫ A.act.map₂ l) ≫ A.act.map₂ r
  rw [← Category.assoc (A.act.map₂ i ▷ A.act.map τ ≫ A.act.map σ' ◁ A.act.map₂ j), nat]
  simp only [Category.assoc, ← PrelaxFunctor.map₂_comp]
  exact congrArg (fun t => (A.act.mapComp σ τ).inv ≫ A.act.map₂ t)
    ((Category.assoc _ _ _).symm.trans q)

/-- The composite of the leg cells on the target side of the associativity square. -/
private theorem assocIdNat_comp_leg' (a b : C) {m m' m'' : N} (x : m ⟶ m') (y : m' ⟶ m'') :
    ((𝟙 (A.actHom (𝟙 a) (A.actHom (𝟙 b) x)) ▷ A.actHom (𝟙 a) (A.actHom (𝟙 b) y) ≫
        A.actHom (𝟙 a) (A.actHom (𝟙 b) x) ◁ 𝟙 (A.actHom (𝟙 a) (A.actHom (𝟙 b) y))) ≫
      (((Prod.reassoc C C N).toPseudofunctor.comp
          (((Pseudofunctor.id C).prod A.act).comp A.act)).mapComp
        (((𝟙 a ×ₘ 𝟙 b) ×ₘ x) : ((a, b), m) ⟶ ((a, b), m'))
        (((𝟙 a ×ₘ 𝟙 b) ×ₘ y) : ((a, b), m') ⟶ ((a, b), m''))).inv) ≫
      A.act.map₂ ((λ_ (𝟙 a)).hom ×ₘ A.act.map₂ ((λ_ (𝟙 b)).hom ×ₘ 𝟙 (x ≫ y))) =
    (A.mergeRight₂ a b x y).hom := by
  let σ : ((a, A.actObj b m) : C × N) ⟶ (a, A.actObj b m') := 𝟙 a ×ₘ A.actHom (𝟙 b) x
  let τ : ((a, A.actObj b m') : C × N) ⟶ (a, A.actObj b m'') := 𝟙 a ×ₘ A.actHom (𝟙 b) y
  let P : σ ≫ τ ⟶ (((𝟙 a ≫ 𝟙 a) ×ₘ A.actHom (𝟙 b ≫ 𝟙 b) (x ≫ y)) :
      ((a, A.actObj b m) : C × N) ⟶ (a, A.actObj b m'')) :=
    𝟙 (𝟙 a ≫ 𝟙 a) ×ₘ (A.actComp (𝟙 b) (𝟙 b) x y).hom
  let Q : (((𝟙 a ≫ 𝟙 a) ×ₘ A.actHom (𝟙 b ≫ 𝟙 b) (x ≫ y)) :
      ((a, A.actObj b m) : C × N) ⟶ (a, A.actObj b m'')) ⟶
      (𝟙 a ×ₘ A.actHom (𝟙 b) (x ≫ y)) :=
    (λ_ (𝟙 a)).hom ×ₘ A.act.map₂ ((λ_ (𝟙 b)).hom ×ₘ 𝟙 (x ≫ y))
  let l : σ ≫ τ ⟶ ((𝟙 a ×ₘ (A.actHom (𝟙 b) x ≫ A.actHom (𝟙 b) y)) :
      ((a, A.actObj b m) : C × N) ⟶ (a, A.actObj b m'')) :=
    (λ_ (𝟙 a)).hom ×ₘ 𝟙 (A.actHom (𝟙 b) x ≫ A.actHom (𝟙 b) y)
  let r : ((𝟙 a ×ₘ (A.actHom (𝟙 b) x ≫ A.actHom (𝟙 b) y)) :
      ((a, A.actObj b m) : C × N) ⟶ (a, A.actObj b m'')) ⟶
      (𝟙 a ×ₘ A.actHom (𝟙 b) (x ≫ y)) :=
    𝟙 (𝟙 a) ×ₘ (A.mergeRight b x y).hom
  have q : P ≫ Q = l ≫ r := by
    refine Prod.ext ?_ ?_
    · change 𝟙 (𝟙 a ≫ 𝟙 a) ≫ (λ_ (𝟙 a)).hom = (λ_ (𝟙 a)).hom ≫ 𝟙 (𝟙 a)
      simp
    · change (A.actComp (𝟙 b) (𝟙 b) x y).hom ≫ A.act.map₂ ((λ_ (𝟙 b)).hom ×ₘ 𝟙 (x ≫ y)) =
        𝟙 (A.actHom (𝟙 b) x ≫ A.actHom (𝟙 b) y) ≫ (A.mergeRight b x y).hom
      simp [mergeRight, actHomIso]
  rw [id_whiskerRight, whiskerLeft_id, Category.comp_id]
  have e : (((Prod.reassoc C C N).toPseudofunctor.comp
          (((Pseudofunctor.id C).prod A.act).comp A.act)).mapComp
        (((𝟙 a ×ₘ 𝟙 b) ×ₘ x) : ((a, b), m) ⟶ ((a, b), m'))
        (((𝟙 a ×ₘ 𝟙 b) ×ₘ y) : ((a, b), m') ⟶ ((a, b), m''))).inv =
      ((A.act.mapComp σ τ).inv ≫ A.act.map₂ P) ≫
        (((Pseudofunctor.id C).prod A.act).comp A.act).map₂
          (𝟙 ((Prod.reassoc C C N).map
            ((((𝟙 a ×ₘ 𝟙 b) ×ₘ x) : ((a, b), m) ⟶ ((a, b), m')) ≫
              (((𝟙 a ×ₘ 𝟙 b) ×ₘ y) : ((a, b), m') ⟶ ((a, b), m''))))) := rfl
  rw [e, PrelaxFunctor.map₂_id]
  change (𝟙 _ ≫ ((A.act.mapComp σ τ).inv ≫ A.act.map₂ P) ≫ 𝟙 _) ≫ A.act.map₂ Q =
    ((A.act.mapComp σ τ).inv ≫ A.act.map₂ l) ≫ A.act.map₂ r
  simp only [Category.id_comp, Category.comp_id, Category.assoc, ← PrelaxFunctor.map₂_comp, q]

/-- The squares `assocIdNat` paste to the square of the composite. -/
theorem assocIdNat_comp (a b : C) {m m' m'' : N} (x : m ⟶ m') (y : m' ⟶ m'') :
    (A.mergeRight (MC.tensorObj a b) x y).hom ▷ A.assocApp a b m'' ≫
        (A.assocIdNat a b (x ≫ y)).hom =
      (sqVPaste (A.assocIdNat a b x) (A.assocIdNat a b y)).hom ≫
        A.assocApp a b m ◁ (A.mergeRight₂ a b x y).hom := by
  let L := (MC.tensor.prod (Pseudofunctor.id N)).comp A.act
  let R := (Prod.reassoc C C N).toPseudofunctor.comp
    (((Pseudofunctor.id C).prod A.act).comp A.act)
  have hs : ∀ {p q : N} (z : p ⟶ q), LegsComm (A.assocIdNat a b z) (A.assocNat (𝟙 a) (𝟙 b) z)
      (A.actHomIso (MC.tensorIdIso a b).symm (Iso.refl z)).hom (𝟙 _) := fun z => by
    simp [LegsComm, assocIdNat]
  let X : ((a, b), m) ⟶ ((a, b), m') := (𝟙 a ×ₘ 𝟙 b) ×ₘ x
  let Y : ((a, b), m') ⟶ ((a, b), m'') := (𝟙 a ×ₘ 𝟙 b) ×ₘ y
  let Z : ((a, b), m) ⟶ ((a, b), m'') := (𝟙 a ×ₘ 𝟙 b) ×ₘ (x ≫ y)
  let η : X ≫ Y ⟶ Z := ((λ_ (𝟙 a)).hom ×ₘ (λ_ (𝟙 b)).hom) ×ₘ 𝟙 (x ≫ y)
  have h₂ : LegsComm (sqVPaste (A.assocNat (𝟙 a) (𝟙 b) x) (A.assocNat (𝟙 a) (𝟙 b) y))
      (A.assoc.hom.naturality (X ≫ Y)) (L.mapComp X Y).inv (R.mapComp X Y).inv :=
    A.assoc.hom.naturality_sqVPaste X Y
  have h₃ : LegsComm (A.assoc.hom.naturality (X ≫ Y)) (A.assocNat (𝟙 a) (𝟙 b) (x ≫ y))
      (L.map₂ η) (R.map₂ η) := A.assoc.hom.naturality_naturality η
  have h := (((hs x).sqVPaste (hs y)).comp h₂).comp h₃
  unfold LegsComm at h
  have h' : ((A.mergeRight (MC.tensorObj a b) x y).hom ≫
        (A.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (x ≫ y))).hom) ▷ A.assocApp a b m'' ≫
        (A.assocNat (𝟙 a) (𝟙 b) (x ≫ y)).hom =
      (sqVPaste (A.assocIdNat a b x) (A.assocIdNat a b y)).hom ≫
        A.assocApp a b m ◁ (A.mergeRight₂ a b x y).hom :=
    (congrArg (fun t => t ▷ A.assocApp a b m'' ≫ (A.assocNat (𝟙 a) (𝟙 b) (x ≫ y)).hom)
      (A.assocIdNat_comp_leg a b x y).symm).trans (h.trans (congrArg (fun t =>
        (sqVPaste (A.assocIdNat a b x) (A.assocIdNat a b y)).hom ≫ A.assocApp a b m ◁ t)
          (A.assocIdNat_comp_leg' a b x y)))
  rw [← h']
  simp [assocIdNat]

/-- The unit squares paste to the square of the composite. -/
theorem unitNat_comp {m m' m'' : N} (x : m ⟶ m') (y : m' ⟶ m'') :
    (A.mergeRight MC.tensorUnit.unit x y).hom ▷ A.unitApp m'' ≫ (A.unitNat (x ≫ y)).hom =
      (sqVPaste (A.unitNat x) (A.unitNat y)).hom := by
  let L := (Prod.sectR MC.tensorUnit.unit N).toPseudofunctor.comp A.act
  have h : LegsComm (sqVPaste (A.unitNat x) (A.unitNat y)) (A.unitNat (x ≫ y))
      (L.mapComp x y).inv ((Pseudofunctor.id N).mapComp x y).inv :=
    A.unit.hom.naturality_sqVPaste x y
  have e : (L.mapComp x y).inv = (A.mergeRight MC.tensorUnit.unit x y).hom := by
    simp [L, mergeRight, actComp, actHomIso, unitors_equal]
    rfl
  unfold LegsComm at h
  rw [e] at h
  simpa using h

/-- The square of the unit at an identity 1-morphism. -/
theorem unitNat_id (m : N) :
    (A.unitNat (𝟙 m)).hom = (A.actIdIso MC.tensorUnit.unit m).hom ▷ A.unitApp m ≫
      (λ_ (A.unitApp m)).hom ≫ (ρ_ (A.unitApp m)).inv := by
  let L := (Prod.sectR MC.tensorUnit.unit N).toPseudofunctor.comp A.act
  have e : (L.mapId m).hom = (A.actIdIso MC.tensorUnit.unit m).hom := by
    refine Eq.trans ?_ (Category.id_comp _)
    change A.act.map₂ (𝟙 ((Prod.sectR MC.tensorUnit.unit N).map (𝟙 m))) ≫ _ = _
    rw [PrelaxFunctor.map₂_id]
    rfl
  have h : (A.unitNat (𝟙 m)).hom ≫ A.unitApp m ◁ ((Pseudofunctor.id N).mapId m).hom =
      (L.mapId m).hom ▷ A.unitApp m ≫ (λ_ (A.unitApp m)).hom ≫ (ρ_ (A.unitApp m)).inv :=
    A.unit.hom.naturality_id m
  rw [e] at h
  refine Eq.trans ?_ h
  exact ((congrArg (fun t => (A.unitNat (𝟙 m)).hom ≫ t)
    (whiskerLeft_id (A.unitApp m) (𝟙 m))).trans (Category.comp_id _)).symm

/-- The cell merging two identities on the target side of the associativity. -/
def mergeId₂ (a b : C) (m : N) : A.actHom (𝟙 a) (A.actHom (𝟙 b) (𝟙 m)) ≅
    𝟙 (A.actObj a (A.actObj b m)) :=
  A.actHomIso (Iso.refl (𝟙 a)) (A.actIdIso b m) ≪≫ A.actIdIso a (A.actObj b m)

/-- The square of the associativity at three identities. -/
theorem assocIdNat_id (a b : C) (m : N) :
    (A.assocIdNat a b (𝟙 m)).hom = (A.actIdIso (MC.tensorObj a b) m).hom ▷ A.assocApp a b m ≫
      (λ_ (A.assocApp a b m)).hom ≫ (ρ_ (A.assocApp a b m)).inv ≫
      A.assocApp a b m ◁ (A.mergeId₂ a b m).inv := by
  let L := (MC.tensor.prod (Pseudofunctor.id N)).comp A.act
  let R := (Prod.reassoc C C N).toPseudofunctor.comp
    (((Pseudofunctor.id C).prod A.act).comp A.act)
  have eL : (L.mapId ((a, b), m)).hom =
      (A.actHomIso (MC.tensorIdIso a b) (Iso.refl (𝟙 m))).hom ≫
        (A.actIdIso (MC.tensorObj a b) m).hom := rfl
  have eR : (R.mapId ((a, b), m)).hom =
      (((Pseudofunctor.id C).prod A.act).comp A.act).map₂ (𝟙 (𝟙 (a, (b, m)))) ≫
        (A.mergeId₂ a b m).hom := rfl
  have h : (A.assocNat (𝟙 a) (𝟙 b) (𝟙 m)).hom ≫ A.assocApp a b m ◁ (R.mapId ((a, b), m)).hom =
      (L.mapId ((a, b), m)).hom ▷ A.assocApp a b m ≫ (λ_ (A.assocApp a b m)).hom ≫
        (ρ_ (A.assocApp a b m)).inv := A.assoc.hom.naturality_id ((a, b), m)
  rw [eL, eR, PrelaxFunctor.map₂_id] at h
  have h' : (A.assocNat (𝟙 a) (𝟙 b) (𝟙 m)).hom ≫ A.assocApp a b m ◁ (A.mergeId₂ a b m).hom =
      ((A.actHomIso (MC.tensorIdIso a b) (Iso.refl (𝟙 m))).hom ≫
        (A.actIdIso (MC.tensorObj a b) m).hom) ▷ A.assocApp a b m ≫
          (λ_ (A.assocApp a b m)).hom ≫ (ρ_ (A.assocApp a b m)).inv :=
    (congrArg (fun t => (A.assocNat (𝟙 a) (𝟙 b) (𝟙 m)).hom ≫ A.assocApp a b m ◁ t)
      (Category.id_comp _).symm).trans h
  rw [← cancel_mono (A.assocApp a b m ◁ (A.mergeId₂ a b m).hom)]
  simp only [assocIdNat, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, h',
    ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id,
    ← comp_whiskerRight_assoc]
  congr 2
  exact Iso.inv_hom_id_assoc (A.actHomIso (MC.tensorIdIso a b) (Iso.refl (𝟙 m))) _

end ActionData

end HigherFusion
