import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWindows
import Canon.Lemmas.LanglandsSatake.Window.UniversalClasses

/-!
# Classes into zero modules

At a triple of windows where one factor is zero so is the product, the classes into it are the
single class zero, and so are the maps of graded classes along a given map of spaces.

## Main results

* `LanglandsSatake.PullbackSystem.subsingleton_setOf_base_eq`
* `LanglandsSatake.ExternalSystem.isZero_ext_of_isZero`
* `LanglandsSatake.AssociatorSystem.subsingleton_classes`
-/

noncomputable section

universe w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)]

open PullbackSystem PullbackSystem.Classes

namespace ExternalSystem

variable {Φ : PullbackSystem M} (E : ExternalSystem Φ) {P Q : V} {A : M P} {B : M Q}

theorem isZero_ext_of_isZero (h : IsZero A ∨ IsZero B) : IsZero (((E.ext P Q).obj A).obj B) :=
  h.elim (fun hA => ((E.ext P Q).flip.obj B).map_isZero hA)
    fun hB => ((E.ext P Q).obj A).map_isZero hB

end ExternalSystem

variable [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]

namespace PullbackSystem

omit [∀ P, EnoughInjectives (M P)] in
/-- Families with values in a zero module are equal. -/
theorem subsingleton_classes_of_isZero {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {A B : C} (hB : IsZero B) : Subsingleton (∀ n, Ext A B n) :=
  ⟨fun x y => funext fun n => by
    have h : ∀ z : Ext A B n, z = 0 := fun z => by
      rw [← Ext.comp_mk₀_id z, hB.eq_of_src (𝟙 B) 0, Ext.mk₀_zero, Ext.comp_zero]
    rw [h (x n), h (y n)]⟩

/-- Along one map of spaces there is one map of graded classes into a zero module. -/
theorem subsingleton_setOf_base_eq {Φ : PullbackSystem M} {X Y : Φ.Classes}
    (hY : IsZero Y.module) (μ : Y.space ⟶ X.space) :
    {p : X ⟶ Y | Hom.base p = μ}.Subsingleton := fun p hp q hq =>
  have := subsingleton_classes_of_isZero (A := (Φ.pull (Hom.base p)).obj X.module) hY
  Hom.ext' (Eq.trans hp hq.symm) (Subsingleton.elim _ _)

end PullbackSystem

namespace AssociatorSystem

variable {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b))
  (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))
  (hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T)
  (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y)
  (hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
      {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y')

/-- At a pair with a zero factor there is at most one class. -/
theorem subsingleton_classes {a b c : ℕ} (Z : S a c) {X : S b c} {Y : S a b}
    (h : IsZero ((L b c).obj X) ∨ IsZero ((L a b).obj Y)) :
    ((N.classCategory O L μ K hpent hpre hpost).classes Z X Y).Subsingleton :=
  (subsingleton_setOf_base_eq (E.isZero_ext_of_isZero h) (μ a b c)).anti
    fun _ ⟨_, _, _, e⟩ => e ▸ rfl

/-- Classes exist as soon as the zero family is one. -/
theorem nonempty_classes {a b c : ℕ} {Z : S a c} {X : S b c} {Y : S a b}
    (h : (0 : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n) ∈ K Z X Y) :
    ((N.classCategory O L μ K hpent hpre hpost).classes Z X Y).Nonempty :=
  ⟨_, 0, fun _ _ => rfl, h, rfl⟩

end AssociatorSystem

end LanglandsSatake

end
