import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWindows

/-!
# The pentagon in the category of graded classes

Maps of degree zero compose by the comparisons of inverse images and multiply by the comparisons
of external products. So the pentagon of the associativity maps of graded classes follows from
one equation between maps of modules on the fourfold product.

## Main results

* `LanglandsSatake.PullbackSystem.classHom_gradedOf_comp`,
  `LanglandsSatake.ExternalSystem.prodHom_classHom_gradedOf`
* `LanglandsSatake.AssociatorSystem.pentagon_of`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)]

open PullbackSystem PullbackSystem.Classes

namespace PullbackSystem

variable {Φ : PullbackSystem M} {W P Q : V} [∀ P, EnoughInjectives (M P)]

/-- Maps of degree zero along equal maps of spaces with equal classes are equal. -/
theorem classHom_gradedOf_congr {μ μ' : P ⟶ W} (h : μ = μ') {Z : M W} {K : M P}
    {a : (Φ.pull μ).obj Z ⟶ K} {a' : (Φ.pull μ').obj Z ⟶ K} (ha : a = eqToHom (by rw [h]) ≫ a') :
    (classHom μ (gradedOf a) (isEven_gradedOf a) : (⟨W, Z⟩ : Φ.Classes).Hom ⟨P, K⟩) =
      classHom μ' (gradedOf a') (isEven_gradedOf a') := by
  subst h
  obtain rfl : a = a' := by simpa using ha
  rfl

/-- **Maps of degree zero compose by the comparison of inverse images.** -/
theorem classHom_gradedOf_comp (μ : P ⟶ W) (ν : Q ⟶ P) {Z : M W} {K : M P} {L : M Q}
    (a : (Φ.pull μ).obj Z ⟶ K) (b : (Φ.pull ν).obj K ⟶ L) :
    classHom μ (gradedOf a) (isEven_gradedOf a) ≫ classHom ν (gradedOf b) (isEven_gradedOf b) =
      classHom (ν ≫ μ) (gradedOf ((Φ.compMap ν μ _ rfl).app Z ≫ (Φ.pull ν).map a ≫ b))
        (isEven_gradedOf _) :=
  Hom.ext' rfl <| by
    refine Eq.trans ?_ (gradedPre_id _).symm
    change gradedComp (gradedPre ((Φ.compMap ν μ _ rfl).app Z) (gradedMap (Φ.pull ν) (gradedOf a)))
      (gradedOf b) = _
    rw [gradedMap_gradedOf, gradedPre_gradedOf, gradedOf_gradedComp, gradedPre_gradedOf,
      Category.assoc]
    rfl

end PullbackSystem

namespace ExternalSystem

variable {Φ : PullbackSystem M} (E : ExternalSystem Φ) [∀ P, EnoughInjectives (M P)]

/-- **Maps of degree zero multiply by the comparison of external products.** -/
theorem prodHom_classHom_gradedOf {P W Q U : V} (μ : P ⟶ W) (ν : Q ⟶ U) {Z : M W} {K : M P}
    {Z' : M U} {L : M Q} (a : (Φ.pull μ).obj Z ⟶ K) (b : (Φ.pull ν).obj Z' ⟶ L) :
    E.prodHom (classHom μ (gradedOf a) (isEven_gradedOf a))
        (classHom ν (gradedOf b) (isEven_gradedOf b)) =
      classHom (E.tmap μ ν) (gradedOf (E.theta μ ν Z Z' ≫ E.emap a b)) (isEven_gradedOf _) :=
  Hom.ext' rfl <| by
    refine Eq.trans ?_ (gradedPre_id _).symm
    change gradedPre (E.theta μ ν Z Z') (E.extClasses (gradedOf a) (gradedOf b)) = _
    rw [E.extClasses_gradedOf, gradedPre_gradedOf]
    rfl

end ExternalSystem

namespace AssociatorSystem

variable {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)
  [∀ P, EnoughInjectives (M P)]

/-- **The pentagon of graded classes from the pentagon of spaces and one equation of maps of
modules on the fourfold product.** -/
theorem pentagon_of
    (hV : ∀ P Q R S : V,
      (E.tmap (N.assocV P Q R) (𝟙 S) ≫ N.assocV P _ S) ≫ E.tmap (𝟙 P) (N.assocV Q R S) =
        N.assocV _ R S ≫ N.assocV P Q _)
    (hM : ∀ {P Q R S : V} (A : M P) (B : M Q) (C : M R) (D : M S),
      (Φ.compMap (E.tmap (N.assocV P Q R) (𝟙 S) ≫ N.assocV P _ S)
          (E.tmap (𝟙 P) (N.assocV Q R S)) _ rfl).app _ ≫
        (Φ.pull (E.tmap (N.assocV P Q R) (𝟙 S) ≫ N.assocV P _ S)).map
          (E.theta (𝟙 P) (N.assocV Q R S) A _ ≫
            E.emap ((Φ.idMap P).app A) (N.assocM B C D)) ≫
        (Φ.compMap (E.tmap (N.assocV P Q R) (𝟙 S)) (N.assocV P _ S) _ rfl).app _ ≫
        (Φ.pull (E.tmap (N.assocV P Q R) (𝟙 S))).map (N.assocM A _ D) ≫
          E.theta (N.assocV P Q R) (𝟙 S) _ D ≫ E.emap (N.assocM A B C) ((Φ.idMap S).app D) =
      eqToHom (by rw [hV]) ≫ (Φ.compMap (N.assocV _ R S) (N.assocV P Q _) _ rfl).app _ ≫
        (Φ.pull (N.assocV _ R S)).map (N.assocM A B _) ≫ N.assocM _ C D)
    (X Y Z T : Φ.Classes) :
    E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
        E.prodHom (N.assoc X Y Z) (𝟙 T) =
      N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T := by
  obtain ⟨P, A⟩ := X
  obtain ⟨Q, B⟩ := Y
  obtain ⟨R, C⟩ := Z
  obtain ⟨S, D⟩ := T
  change E.prodHom (classHom (𝟙 P) (gradedOf ((Φ.idMap P).app A)) (isEven_gradedOf _))
      (classHom (N.assocV Q R S) (gradedOf (N.assocM B C D)) (isEven_gradedOf _)) ≫
    classHom (N.assocV P _ S) (gradedOf (N.assocM A (((E.ext Q R).obj B).obj C) D))
        (isEven_gradedOf _) ≫
      E.prodHom (classHom (N.assocV P Q R) (gradedOf (N.assocM A B C)) (isEven_gradedOf _))
        (classHom (𝟙 S) (gradedOf ((Φ.idMap S).app D)) (isEven_gradedOf _)) =
    classHom (N.assocV P Q _) (gradedOf (N.assocM A B (((E.ext R S).obj C).obj D)))
        (isEven_gradedOf _) ≫
      classHom (N.assocV _ R S) (gradedOf (N.assocM (((E.ext P Q).obj A).obj B) C D))
        (isEven_gradedOf _)
  simp only [E.prodHom_classHom_gradedOf, classHom_gradedOf_comp]
  exact classHom_gradedOf_congr (hV P Q R S) (hM A B C D)

end AssociatorSystem

end LanglandsSatake

end
