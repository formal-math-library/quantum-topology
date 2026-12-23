/-
Symmetric monoidal functors pulled back along maps of symmetric monoidal Segal spaces.
-/
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.FurtherNotions.HoTensorStructure
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Pull-back of symmetric monoidal functors

A map `Z : A ⟶ A'` of functors out of Segal's category `Γ` is a symmetric monoidal functor.  So a
symmetric monoidal functor out of `A'` gives one out of `A`.

## Main definitions

* `FurtherNotions.HoTensorStructure.comp Z S`: the symmetric monoidal structure `S` pulled back along
  `Z`.
-/

universe w v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.Bridge

noncomputable section

namespace FurtherNotions.HoTensorStructure

variable {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {C : Type v}
  [Category.{w} C]

/-- A map of functors out of `Γ` and the maps that these functors induce. -/
theorem map_comp_eq (Z : A ⟶ A') (V : hoCat (A'.obj (1 : ℕ)) ⥤ C) {m : SegalGamma}
    (f : m ⟶ (1 : ℕ)) :
    hoCat.map (A.map f) ⋙ hoCat.map (Z.app (1 : ℕ)) ⋙ V =
      hoCat.map (Z.app m) ⋙ hoCat.map (A'.map f) ⋙ V :=
  congrArg (· ⋙ V) (hoCat_map_comp_app Z f)

/-- The same equality, on objects. -/
theorem obj_map_eq (Z : A ⟶ A') (V : hoCat (A'.obj (1 : ℕ)) ⥤ C) {m : SegalGamma}
    (f : m ⟶ (1 : ℕ)) (T : hoCat (A.obj m)) :
    (hoCat.map (Z.app (1 : ℕ)) ⋙ V).obj ((hoCat.map (A.map f)).obj T) =
      V.obj ((hoCat.map (A'.map f)).obj ((hoCat.map (Z.app m)).obj T)) :=
  congrArg V.obj (hoCat_map_app_obj Z f T)

variable [MonoidalCategory C]

/-- The comparison of tensor products carried back. -/
def compTensorIso (Z : A ⟶ A') {V : hoCat (A'.obj (1 : ℕ)) ⥤ C}
    (τ : (hoCat.map (A'.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
        (hoCat.map (A'.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ tensor C ≅
      hoCat.map (A'.map (SegalGamma.ofFun ![1, 1])) ⋙ V) :
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)) ⋙ hoCat.map (Z.app (1 : ℕ)) ⋙ V).prod'
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)) ⋙ hoCat.map (Z.app (1 : ℕ)) ⋙ V) ⋙
          tensor C ≅
      hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) ⋙ hoCat.map (Z.app (1 : ℕ)) ⋙ V :=
  tensorNatIsoOfEq (map_comp_eq Z V _) (map_comp_eq Z V _) (map_comp_eq Z V _)
    (Functor.isoWhiskerLeft (hoCat.map (Z.app (2 : ℕ))) τ)

/-- Along every morphism into `⟨2⟩` it is the comparison at the image. -/
theorem tensorIsoAt_comp (Z : A ⟶ A') {V : hoCat (A'.obj (1 : ℕ)) ⥤ C}
    (τ : (hoCat.map (A'.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
        (hoCat.map (A'.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ tensor C ≅
      hoCat.map (A'.map (SegalGamma.ofFun ![1, 1])) ⋙ V) {m : SegalGamma} (f : m ⟶ (2 : ℕ))
    {a b c : m ⟶ (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
    (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
    (T : hoCat (A.obj m)) :
    (tensorIsoAt A (compTensorIso Z τ) f ha hb hc T).hom =
      (eqToHom (obj_map_eq Z V a T) ⊗ₘ eqToHom (obj_map_eq Z V b T)) ≫
        (tensorIsoAt A' τ f ha hb hc ((hoCat.map (Z.app m)).obj T)).hom ≫
          eqToHom (obj_map_eq Z V c T).symm := by
  simp only [tensorIsoAt, compTensorIso, hoGammaCompIso, Iso.trans_hom, tensorIso_hom,
    eqToIso.hom, Iso.app_hom, Iso.symm_hom, eqToIso.inv, Category.assoc, eqToHom_map,
    Functor.mapIso_hom, eqToHom_trans, tensorHom_comp_tensorHom_assoc, tensorNatIsoOfEq,
    NatIso.ofComponents_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  exact tensor_app_of_eq τ (hoCat_map_app_obj Z f T) _ _ _ _ _ _

/-- Equalities of objects do not change a morphism. -/
theorem tensorHom_eqToHom_comp_heq {a a' b b' c c' : C} (ha : a = a') (hb : b = b') (hc : c' = c)
    (f : a' ⊗ b' ⟶ c') : HEq ((eqToHom ha ⊗ₘ eqToHom hb) ≫ f ≫ eqToHom hc) f := by
  subst ha hb hc
  simp

/-- The comparison carried back is the comparison at the image. -/
theorem compTensorIso_heq (Z : A ⟶ A') {V : hoCat (A'.obj (1 : ℕ)) ⥤ C}
    (τ : (hoCat.map (A'.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
        (hoCat.map (A'.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ tensor C ≅
      hoCat.map (A'.map (SegalGamma.ofFun ![1, 1])) ⋙ V) (X : hoCat (A.obj (2 : ℕ))) :
    HEq ((compTensorIso Z τ).hom.app X) (τ.hom.app ((hoCat.map (Z.app (2 : ℕ))).obj X)) :=
  tensorHom_eqToHom_comp_heq (Functor.congr_obj (map_comp_eq Z V _) X)
    (Functor.congr_obj (map_comp_eq Z V _) X) (Functor.congr_obj (map_comp_eq Z V _) X).symm _

/-- Comparisons that differ by a scalar are carried back to such. -/
theorem smul_compTensorIso {k : Type v} [Field k] (Z : A ⟶ A')
    {V : hoCat (A'.obj (1 : ℕ)) ⥤ ModuleCat.{v} k}
    {τ τ' : (hoCat.map (A'.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
        (hoCat.map (A'.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ tensor (ModuleCat.{v} k) ≅
      hoCat.map (A'.map (SegalGamma.ofFun ![1, 1])) ⋙ V} {c : k}
    (h : ∀ X, c • τ'.hom.app X = τ.hom.app X) (X : hoCat (A.obj (2 : ℕ))) :
    c • (compTensorIso Z τ').hom.app X = (compTensorIso Z τ).hom.app X := by
  simp [compTensorIso, tensorNatIsoOfEq, ← h]

/-- The comparison of units carried back. -/
def compUnitIso (Z : A ⟶ A') {V : hoCat (A'.obj (1 : ℕ)) ⥤ C}
    (ε : (Functor.const (hoCat (A'.obj (0 : ℕ)))).obj (𝟙_ C) ≅
      hoCat.map (A'.map (SegalGamma.unitHom (1 : ℕ))) ⋙ V) :
    (Functor.const (hoCat (A.obj (0 : ℕ)))).obj (𝟙_ C) ≅
      hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ))) ⋙ hoCat.map (Z.app (1 : ℕ)) ⋙ V :=
  (Functor.isoWhiskerLeft (hoCat.map (Z.app (0 : ℕ))) ε :
    (Functor.const (hoCat (A.obj (0 : ℕ)))).obj (𝟙_ C) ≅ _) ≪≫ eqToIso (map_comp_eq Z V _).symm

/-- Its components. -/
theorem compUnitIso_hom_app (Z : A ⟶ A') {V : hoCat (A'.obj (1 : ℕ)) ⥤ C}
    (ε : (Functor.const (hoCat (A'.obj (0 : ℕ)))).obj (𝟙_ C) ≅
      hoCat.map (A'.map (SegalGamma.unitHom (1 : ℕ))) ⋙ V) (p : hoCat (A.obj (0 : ℕ))) :
    (compUnitIso Z ε).hom.app p = ε.hom.app ((hoCat.map (Z.app (0 : ℕ))).obj p) ≫
      eqToHom (obj_map_eq Z V (SegalGamma.unitHom (1 : ℕ)) p).symm := by
  simp [compUnitIso, eqToHom_app]

variable [SymmetricCategory C]

/-- A symmetric monoidal functor after a map of functors out of `Γ` is one. -/
def comp (Z : A ⟶ A') {V : hoCat (A'.obj (1 : ℕ)) ⥤ C} (S : HoTensorStructure A' V) :
    HoTensorStructure A (hoCat.map (Z.app (1 : ℕ)) ⋙ V) where
  tensorIso := compTensorIso Z S.tensorIso
  unitIso := compUnitIso Z S.unitIso
  associativity T := by
    simp only [tensorIsoAt_comp]
    exact assoc_of_eq (obj_map_eq Z V _ T) (obj_map_eq Z V _ T) (obj_map_eq Z V _ T)
      (obj_map_eq Z V _ T) (obj_map_eq Z V _ T) (obj_map_eq Z V _ T) _ _ _ _
      (S.associativity ((hoCat.map (Z.app (3 : ℕ))).obj T))
  braiding T := by
    rw [tensorIsoAt_comp]
    exact braiding_of_eq (obj_map_eq Z V _ T) (obj_map_eq Z V _ T) (obj_map_eq Z V _ T) _ _
      (S.braiding ((hoCat.map (Z.app (2 : ℕ))).obj T))
  unitality X := by
    have key := leftUnitor_expr_of_eq (rfl : (hoCat.map (Z.app (1 : ℕ)) ⋙ V).obj X = _)
      (obj_map_eq Z V (SegalGamma.ofFun (m' := 0) ![0] ≫ SegalGamma.unitHom (1 : ℕ)) X)
      (obj_map_eq Z V (𝟙 _) X) (obj_map_eq Z V (𝟙 _) X) _ _ _ _
      (S.unitality ((hoCat.map (Z.app (1 : ℕ))).obj X))
    rw [tensorIsoAt_comp, compUnitIso_hom_app]
    simp only [hoGammaCompIso, hoGammaIdIso, eqToIso.inv, eqToIso.hom, eqToHom_map, eqToHom_trans,
      Category.assoc] at key ⊢
    exact key.trans (congrArg (fun t => (t ⊗ₘ _) ≫ _) (const_app_of_eq S.unitIso
      (hoCat_map_app_obj Z (SegalGamma.ofFun (m' := 0) ![0]) X).symm _ _))

end FurtherNotions.HoTensorStructure
