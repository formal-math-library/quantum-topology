import Canon.Lemmas.LanglandsSatake.Fibre.PairingLinear

/-!
# The derivation from the pairings of classes

Classes `C` of the spaces act by composition on the classes of modules on them. Moving classes
along a map with classes commutes with this action as soon as `C` pulls back to the class of the
source, and the product of classes carries the actions of `C ⊠ 1` and `1 ⊠ D` to those on the two
factors, so their sum acts on products by the Leibniz rule.

## Main results

* `LanglandsSatake.PullbackSystem.actClasses_cup`
* `LanglandsSatake.ExternalSystem.pointBox_cup_left`, `pointBox_cup_right`, `pointBox_cup_add`
* `LanglandsSatake.ExternalSystem.gradedPre_extClasses_left`, `gradedPre_extClasses_right`: a class
  pulled along a projection is its product with the functions of the other factor.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {pt : V} {O : M pt}

omit [∀ P, EnoughInjectives (M P)] in
/-- **Moving classes commutes with cup products** by classes that correspond under inverse
image. -/
theorem PullbackSystem.actClasses_cup {P W : V} {μ : P ⟶ W} {p : W ⟶ pt} {q : P ⟶ pt}
    (h : μ ≫ p = q) {C : ∀ n, Ext.{w} ((Φ.pull p).obj O) ((Φ.pull p).obj O) n}
    {C' : ∀ n, Ext.{w} ((Φ.pull q).obj O) ((Φ.pull q).obj O) n}
    (hC : gradedPre ((Φ.compMap μ p q h).app O) (gradedMap (Φ.pull μ) C) =
      gradedPost C' ((Φ.compMap μ p q h).app O))
    {Z : M W} {K : M P} (c : ∀ n, Ext.{w} ((Φ.pull μ).obj Z) K n)
    (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) Z n) :
    Φ.actClasses O μ p q h c (gradedComp C x) = gradedComp C' (Φ.actClasses O μ p q h c x) := by
  change gradedComp (gradedPre _ (gradedMap (Φ.pull μ) (gradedComp C x))) c =
    gradedComp C' (gradedComp (gradedPre _ (gradedMap (Φ.pull μ) x)) c)
  rw [gradedMap_gradedComp, ← gradedPre_gradedComp, hC, gradedPost_gradedComp, gradedComp_assoc]

namespace ExternalSystem

variable (E : ExternalSystem Φ) {P Q : V} {p : P ⟶ pt} {q : Q ⟶ pt}
  {r : (E.tensor.obj P).obj Q ⟶ pt}
  (ι : (Φ.pull r).obj O ⟶ ((E.ext P Q).obj ((Φ.pull p).obj O)).obj ((Φ.pull q).obj O))
  {C : ∀ n, Ext.{w} ((Φ.pull p).obj O) ((Φ.pull p).obj O) n}
  {D : ∀ n, Ext.{w} ((Φ.pull q).obj O) ((Φ.pull q).obj O) n}
  {C₁ D₁ : ∀ n, Ext.{w} ((Φ.pull r).obj O) ((Φ.pull r).obj O) n}
  {A : M P} {B : M Q} (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) A n)
  (y : ∀ n, Ext.{w} ((Φ.pull q).obj O) B n)

/-- A class of the first factor acts on products through it. -/
theorem pointBox_cup_left
    (hC : gradedPre ι (E.extClasses C (gradedOf (𝟙 ((Φ.pull q).obj O)))) = gradedPost C₁ ι) :
    gradedComp C₁ (E.pointBox ι x y) = E.pointBox ι (gradedComp C x) y := by
  change gradedComp C₁ (gradedPre ι (E.extClasses x y)) =
    gradedPre ι (E.extClasses (gradedComp C x) y)
  have hy : gradedComp (gradedOf (𝟙 ((Φ.pull q).obj O))) y = y :=
    (gradedOf_gradedComp _ _).trans (gradedPre_id y)
  conv_rhs => rw [← hy, E.extClasses_gradedComp _ (isEven_gradedOf _), ← gradedPre_gradedComp, hC]
  rw [gradedPost_gradedComp]

/-- An even class of the second factor acts on products through it. -/
theorem pointBox_cup_right (hD : IsEven D)
    (hD₁ : gradedPre ι (E.extClasses (gradedOf (𝟙 ((Φ.pull p).obj O))) D) = gradedPost D₁ ι) :
    gradedComp D₁ (E.pointBox ι x y) = E.pointBox ι x (gradedComp D y) := by
  change gradedComp D₁ (gradedPre ι (E.extClasses x y)) =
    gradedPre ι (E.extClasses x (gradedComp D y))
  have hx : gradedComp (gradedOf (𝟙 ((Φ.pull p).obj O))) x = x :=
    (gradedOf_gradedComp _ _).trans (gradedPre_id x)
  conv_rhs => rw [← hx, E.extClasses_gradedComp _ hD, ← gradedPre_gradedComp, hD₁]
  rw [gradedPost_gradedComp]

/-- **The sum of the classes of the factors acts on products by the Leibniz rule.** -/
theorem pointBox_cup_add (hD : IsEven D)
    (hC : gradedPre ι (E.extClasses C (gradedOf (𝟙 ((Φ.pull q).obj O)))) = gradedPost C₁ ι)
    (hD₁ : gradedPre ι (E.extClasses (gradedOf (𝟙 ((Φ.pull p).obj O))) D) = gradedPost D₁ ι) :
    gradedComp (C₁ + D₁) (E.pointBox ι x y) =
      E.pointBox ι (gradedComp C x) y + E.pointBox ι x (gradedComp D y) := by
  rw [add_gradedComp, E.pointBox_cup_left ι x y hC, E.pointBox_cup_right ι x y hD hD₁]

omit x y ι [∀ (P : V), EnoughInjectives (M P)] in
/-- A class times a unit is its image under the product with that unit. -/
theorem extClasses_gradedOf_id_right {A' A : M P} {B : M Q} (C : ∀ n, Ext.{w} A' A n) :
    E.extClasses C (gradedOf (𝟙 B)) = gradedMap ((E.ext P Q).flip.obj B) C := by
  rw [extClasses, gradedMap_gradedOf, CategoryTheory.Functor.map_id, gradedComp_gradedOf]
  exact gradedPost_id _

omit x y ι [∀ (P : V), EnoughInjectives (M P)] in
/-- A unit times a class is its image under the product with that unit. -/
theorem extClasses_gradedOf_id_left {A : M P} {B' B : M Q} (D : ∀ n, Ext.{w} B' B n) :
    E.extClasses (gradedOf (𝟙 A)) D = gradedMap ((E.ext P Q).obj A) D := by
  rw [extClasses, gradedMap_gradedOf, CategoryTheory.Functor.map_id, gradedOf_gradedComp]
  exact gradedPre_id _

omit x y ι [∀ (P : V), EnoughInjectives (M P)] in
/-- An equation for the image of a class under the product with a unit is one for the class times
that unit. -/
theorem gradedPre_extClasses_id_right {R : M ((E.tensor.obj P).obj Q)} {A : M P} {B : M Q}
    {ι : R ⟶ ((E.ext P Q).obj A).obj B} {C : ∀ n, Ext.{w} A A n} {C₁ : ∀ n, Ext.{w} R R n}
    (h : gradedPre ι (gradedMap ((E.ext P Q).flip.obj B) C) = gradedPost C₁ ι) :
    gradedPre ι (E.extClasses C (gradedOf (𝟙 B))) = gradedPost C₁ ι := by
  rwa [E.extClasses_gradedOf_id_right]

omit x y ι [∀ (P : V), EnoughInjectives (M P)] in
/-- An equation for the image of a class under the product with a unit is one for that unit times
the class. -/
theorem gradedPre_extClasses_id_left {R : M ((E.tensor.obj P).obj Q)} {A : M P} {B : M Q}
    {ι : R ⟶ ((E.ext P Q).obj A).obj B} {D : ∀ n, Ext.{w} B B n} {C₁ : ∀ n, Ext.{w} R R n}
    (h : gradedPre ι (gradedMap ((E.ext P Q).obj A) D) = gradedPost C₁ ι) :
    gradedPre ι (E.extClasses (gradedOf (𝟙 A)) D) = gradedPost C₁ ι := by
  rwa [E.extClasses_gradedOf_id_left]

omit x y in
/-- A class pulled along the first projection is its product with the unit of the second factor,
when `ι` comes from a natural map of the inverse image to the products with that unit. -/
theorem gradedPre_extClasses_left {f : (E.tensor.obj P).obj Q ⟶ P} (hf : f ≫ p = r)
    (θ : Φ.pull f ⟶ (E.ext P Q).flip.obj ((Φ.pull q).obj O))
    (hι : ι = (Φ.compMap f p r hf).app O ≫ θ.app ((Φ.pull p).obj O))
    (hC₁ : gradedPre ((Φ.compMap f p r hf).app O) (gradedMap (Φ.pull f) C) =
      gradedPost C₁ ((Φ.compMap f p r hf).app O)) :
    gradedPre ι (E.extClasses C (gradedOf (𝟙 ((Φ.pull q).obj O)))) = gradedPost C₁ ι := by
  subst hι
  rw [E.extClasses_gradedOf_id_right, ← gradedPre_gradedPre, ← gradedMap_naturality θ C,
    ← gradedPre_gradedPost, hC₁, gradedPost_gradedPost]

omit x y in
/-- A class pulled along the second projection is its product with the unit of the first
factor. -/
theorem gradedPre_extClasses_right {f : (E.tensor.obj P).obj Q ⟶ Q} (hf : f ≫ q = r)
    (θ : Φ.pull f ⟶ (E.ext P Q).obj ((Φ.pull p).obj O))
    (hι : ι = (Φ.compMap f q r hf).app O ≫ θ.app ((Φ.pull q).obj O))
    (hD₁ : gradedPre ((Φ.compMap f q r hf).app O) (gradedMap (Φ.pull f) D) =
      gradedPost D₁ ((Φ.compMap f q r hf).app O)) :
    gradedPre ι (E.extClasses (gradedOf (𝟙 ((Φ.pull p).obj O))) D) = gradedPost D₁ ι := by
  subst hι
  rw [E.extClasses_gradedOf_id_left, ← gradedPre_gradedPre, ← gradedMap_naturality θ D,
    ← gradedPre_gradedPost, hD₁, gradedPost_gradedPost]

end ExternalSystem

end LanglandsSatake

end
