import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction

/-!
# Maps before and after a class, as families of classes

A map composed with the family of one class is the family of the composite class.

## Main results

* `LanglandsSatake.gradedPre_gradedSingle`
* `LanglandsSatake.gradedPost_gradedSingle`
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Abelian

namespace LanglandsSatake

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {A B D : C} {q : ℕ}

/-- A map after a class, as families. -/
theorem gradedPost_gradedSingle (e : Ext.{w} A B q) (g : B ⟶ D) :
    gradedPost (gradedSingle e) g = gradedSingle (e.comp (Ext.mk₀ g) (add_zero q)) := by
  funext n
  by_cases h : q = n
  · subst h
    simp [gradedPost, gradedSingle_self]
  · simp [gradedPost, gradedSingle, h]

/-- A map before a class, as families. -/
theorem gradedPre_gradedSingle (g : A ⟶ B) (e : Ext.{w} B D q) :
    gradedPre g (gradedSingle e) = gradedSingle ((Ext.mk₀ g).comp e (zero_add q)) := by
  funext n
  by_cases h : q = n
  · subst h
    simp [gradedPre, gradedSingle_self]
  · simp [gradedPre, gradedSingle, h]

end LanglandsSatake

end
