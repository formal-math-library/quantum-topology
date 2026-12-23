import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesProduct

/-!
# Associativity of the product of graded classes

An associativity map of products of spaces and comparisons `α^* (A ⊠ (B ⊠ C)) ⟶ (A ⊠ B) ⊠ C`,
natural and compatible with inverse images, give an associativity map of the product of the
category of graded classes.

## Main definitions

* `LanglandsSatake.AssociatorSystem`, `LanglandsSatake.AssociatorSystem.assoc`.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)]

/-- An associativity of products of spaces with comparisons of external products along it. -/
structure AssociatorSystem {Φ : PullbackSystem M} (E : ExternalSystem Φ) where
  /-- The associativity of products of spaces. -/
  assocV (P Q R : V) :
    (E.tensor.obj ((E.tensor.obj P).obj Q)).obj R ⟶ (E.tensor.obj P).obj ((E.tensor.obj Q).obj R)
  assocV_naturality {P' P Q' Q R' R : V} (f : P' ⟶ P) (g : Q' ⟶ Q) (h : R' ⟶ R) :
    E.tmap (E.tmap f g) h ≫ assocV P Q R = assocV P' Q' R' ≫ E.tmap f (E.tmap g h)
  /-- The comparison of the two bracketings. -/
  assocM {P Q R : V} (A : M P) (B : M Q) (C : M R) :
    (Φ.pull (assocV P Q R)).obj (((E.ext P _).obj A).obj (((E.ext Q R).obj B).obj C)) ⟶
      ((E.ext _ R).obj (((E.ext P Q).obj A).obj B)).obj C
  assocM_naturality {P Q R : V} {A A' : M P} {B B' : M Q} {C C' : M R} (a : A ⟶ A') (b : B ⟶ B')
    (c : C ⟶ C') :
    (Φ.pull (assocV P Q R)).map (E.emap a (E.emap b c)) ≫ assocM A' B' C' =
      assocM A B C ≫ E.emap (E.emap a b) c
  assocM_theta {P' P Q' Q R' R : V} (f : P' ⟶ P) (g : Q' ⟶ Q) (h : R' ⟶ R) (A : M P) (B : M Q)
    (C : M R) {H : (E.tensor.obj ((E.tensor.obj P').obj Q')).obj R' ⟶
      (E.tensor.obj P).obj ((E.tensor.obj Q).obj R)}
    (e₁ : E.tmap (E.tmap f g) h ≫ assocV P Q R = H)
    (e₂ : assocV P' Q' R' ≫ E.tmap f (E.tmap g h) = H) :
    (Φ.compMap _ _ H e₁).app _ ≫ (Φ.pull _).map (assocM A B C) ≫
        E.theta (E.tmap f g) h _ C ≫ E.emap (E.theta f g A B) (𝟙 _) =
      (Φ.compMap _ _ H e₂).app _ ≫
        (Φ.pull _).map (E.theta f (E.tmap g h) A _ ≫ E.emap (𝟙 _) (E.theta g h B C)) ≫
          assocM _ _ _

namespace AssociatorSystem

variable {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]

/-- The comparison of the two bracketings, in the first variable. -/
def assocMLeft {P Q R : V} (B : M Q) (C : M R) :
    (E.ext P _).flip.obj (((E.ext Q R).obj B).obj C) ⋙ Φ.pull (N.assocV P Q R) ⟶
      (E.ext P Q).flip.obj B ⋙ (E.ext _ R).flip.obj C where
  app A := N.assocM A B C
  naturality A A' a := by
    simpa [ExternalSystem.emap] using N.assocM_naturality a (𝟙 B) (𝟙 C)

/-- The comparison of the two bracketings, in the middle variable. -/
def assocMMiddle {P Q R : V} (A : M P) (C : M R) :
    ((E.ext Q R).flip.obj C ⋙ (E.ext P _).obj A) ⋙ Φ.pull (N.assocV P Q R) ⟶
      (E.ext P Q).obj A ⋙ (E.ext _ R).flip.obj C where
  app B := N.assocM A B C
  naturality B B' b := by
    simpa [ExternalSystem.emap] using N.assocM_naturality (𝟙 A) b (𝟙 C)

/-- The comparison of the two bracketings, in the last variable. -/
def assocMRight {P Q R : V} (A : M P) (B : M Q) :
    (E.ext Q R).obj B ⋙ ((E.ext P _).obj A ⋙ Φ.pull (N.assocV P Q R)) ⟶
      (E.ext _ R).obj (((E.ext P Q).obj A).obj B) where
  app C := N.assocM A B C
  naturality C C' c := by
    simpa [ExternalSystem.emap] using N.assocM_naturality (𝟙 A) (𝟙 B) c

/-- **The comparison carries the product of three families bracketed on the right to the one
bracketed on the left.** -/
theorem assocM_extClasses {P Q R : V} {A A' : M P} {B B' : M Q} {C C' : M R}
    (x : ∀ i, Ext A A' i) (y : ∀ i, Ext B B' i) (z : ∀ i, Ext C C' i) :
    gradedPost (gradedMap (Φ.pull (N.assocV P Q R)) (E.extClasses x (E.extClasses y z)))
        (N.assocM A' B' C') =
      gradedPre (N.assocM A B C) (E.extClasses (E.extClasses x y) z) := by
  have hx := gradedMap_square ((E.ext P _).flip.obj (((E.ext Q R).obj B).obj C))
    (Φ.pull (N.assocV P Q R)) ((E.ext P Q).flip.obj B) ((E.ext _ R).flip.obj C)
    (N.assocMLeft B C) x
  have hy := gradedMap_middle ((E.ext Q R).flip.obj C) ((E.ext P _).obj A')
    (Φ.pull (N.assocV P Q R)) ((E.ext P Q).obj A') ((E.ext _ R).flip.obj C)
    (N.assocMMiddle A' C) y
  have hz := gradedMap_triangle' ((E.ext Q R).obj B') ((E.ext P _).obj A')
    (Φ.pull (N.assocV P Q R)) (N.assocMRight A' B') z
  dsimp only [assocMRight, assocMMiddle, assocMLeft] at hx hy hz
  simp only [ExternalSystem.extClasses, gradedMap_gradedComp, gradedComp_assoc]
  rw [← gradedComp_gradedPost, ← gradedComp_gradedPost, hz, ← gradedPost_gradedComp]
  rw [hy, gradedPre_gradedComp, ← gradedPost_gradedComp, hx, gradedPre_gradedComp]

open PullbackSystem PullbackSystem.Classes

/-- The associativity map of the product of graded classes. -/
def assoc (X Y Z : Φ.Classes) :
    E.prodObj X (E.prodObj Y Z) ⟶ E.prodObj (E.prodObj X Y) Z where
  base := N.assocV X.space Y.space Z.space
  cls := gradedOf (N.assocM X.module Y.module Z.module)
  even := isEven_gradedOf _

theorem assoc_naturality_cls {P' P Q' Q R' R : V} (f : P' ⟶ P) (g : Q' ⟶ Q) (h : R' ⟶ R)
    {A : M P} {A' : M P'} {B : M Q} {B' : M Q'} {C : M R} {C' : M R'}
    (x : ∀ i, Ext ((Φ.pull f).obj A) A' i) (y : ∀ i, Ext ((Φ.pull g).obj B) B' i)
    (z : ∀ i, Ext ((Φ.pull h).obj C) C' i) :
    gradedComp (gradedPre ((Φ.compMap (N.assocV P' Q' R') (E.tmap f (E.tmap g h)) _ rfl).app _)
        (gradedMap (Φ.pull (N.assocV P' Q' R')) (gradedPre (E.theta f (E.tmap g h) A _)
          (E.extClasses x (gradedPre (E.theta g h B C) (E.extClasses y z))))))
      (gradedOf (N.assocM A' B' C')) =
    gradedPre (eqToHom (by rw [N.assocV_naturality]))
      (gradedComp (gradedPre ((Φ.compMap (E.tmap (E.tmap f g) h) (N.assocV P Q R) _ rfl).app _)
          (gradedMap (Φ.pull (E.tmap (E.tmap f g) h)) (gradedOf (N.assocM A B C))))
        (gradedPre (E.theta (E.tmap f g) h _ C)
          (E.extClasses (gradedPre (E.theta f g A B) (E.extClasses x y)) z))) := by
  rw [← gradedPre_id x, E.extClasses_gradedPre, gradedPre_id x, gradedMap_gradedPre,
    gradedMap_gradedPre, gradedComp_gradedOf, gradedPre_gradedPost, gradedPre_gradedPost,
    gradedPre_gradedPost, N.assocM_extClasses, gradedMap_gradedOf, gradedPre_gradedOf,
    gradedOf_gradedComp, ← gradedPre_id z, E.extClasses_gradedPre, gradedPre_id z]
  simp only [gradedPre_gradedPre, Category.assoc]
  congr 1
  rw [Φ.compMap_congr (E.tmap (E.tmap f g) h) (N.assocV P Q R) rfl
    (N.assocV_naturality f g h)]
  simpa [Category.assoc, Functor.map_comp] using
    (N.assocM_theta f g h A B C (N.assocV_naturality f g h) rfl).symm

theorem assoc_naturality {X X' Y Y' Z Z' : Φ.Classes} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    E.prodHom f (E.prodHom g h) ≫ N.assoc X' Y' Z' =
      N.assoc X Y Z ≫ E.prodHom (E.prodHom f g) h :=
  Hom.ext' (N.assocV_naturality _ _ _).symm
    (N.assoc_naturality_cls (Hom.base f) (Hom.base g) (Hom.base h) (Hom.cls f) (Hom.cls g)
      (Hom.cls h))

/-- **The associativity map of the product of graded classes, natural.** -/
def assocNatTrans : bifunctorComp₂₃ E.prod E.prod ⟶ bifunctorComp₁₂ E.prod E.prod where
  app X :=
    { app := fun Y =>
        { app := fun Z => N.assoc X Y Z
          naturality := fun Z Z' h => by
            refine Eq.trans ?_ ((N.assoc_naturality (𝟙 X) (𝟙 Y) h).trans ?_)
            · rfl
            · rw [E.prodHom_id]
              rfl }
      naturality := fun Y Y' g => by
        ext Z
        exact N.assoc_naturality (𝟙 X) g (𝟙 Z) }
  naturality X X' f := by
    ext Y Z
    refine Eq.trans ?_ ((N.assoc_naturality f (𝟙 Y) (𝟙 Z)).trans ?_)
    · rw [E.prodHom_id]
      rfl
    · rfl

end AssociatorSystem

end LanglandsSatake
