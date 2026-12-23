/-
Checking equalities of morphisms of a graded category on homogeneous objects.
-/
import Canon.Lemmas.TensorCat.CoboundaryTwist
import Canon.Lemmas.TensorCat.TwistHomogeneous
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Homogeneous objects detect morphisms

In a category graded by a group, a morphism out of the image of an additive functor is determined
by its composites with the images of the morphisms from homogeneous objects, and scaling a part
by a function of its degree is a scalar on those.

* `FurtherTheory.CrossedTwist.map_hom_ext`: the extensionality.
* `FurtherTheory.CrossedTwist.comp_scale`, `tensorHom_comp_scale₂`: the evaluations.
-/

namespace FurtherTheory.CrossedTwist

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w' w v v' u u'

variable {k : Type w'} [CommRing k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (γ : Grading G C)

omit [Linear k C] in
/-- Two morphisms out of the image of an object under an additive functor are equal when they
agree after the images of the morphisms from homogeneous objects. -/
theorem map_hom_ext {E : Type u'} [Category.{v'} E] [Preadditive E] (F : C ⥤ E) [F.Additive]
    {X : C} {W : E} {u v : F.obj X ⟶ W}
    (h : ∀ (a : G) (A : C) (f : A ⟶ X), γ.component a A → F.map f ≫ u = F.map f ≫ v) :
    u = v := by
  classical
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  rw [← Category.id_comp u, ← Category.id_comp v, ← F.map_id,
    ← Grading.sum_bicone_idem hb e, F.map_sum]
  simp only [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h (g i) (Y i) (b.ι i ≫ e.inv) (hY i)
  rw [show e.hom ≫ b.π i ≫ b.ι i ≫ e.inv = (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv from
      (Category.assoc _ _ _).symm, F.map_comp (e.hom ≫ b.π i) (b.ι i ≫ e.inv), Category.assoc,
    Category.assoc, hi]

variable [DecidableEq G]

/-- A morphism from an object of degree `a` sees `scale u` as multiplication by `u a`. -/
theorem comp_scale (u : G → k) {A X : C} {a : G} (hA : γ.component a A) (f : A ⟶ X) :
    f ≫ Twist.scale γ.proj γ.degrees u X = u a • f :=
  Twist.comp_scale γ.proj γ.degrees (Grading.proj_comp_proj γ) (Grading.sum_degrees_proj γ) u
    (by rw [Grading.comp_proj_of_mem γ hA f a, if_pos rfl])

/-- A tensor product of morphisms from objects of degrees `a`, `b` sees `scale₂ w` as
multiplication by `w a b`. -/
theorem tensorHom_comp_scale₂ [MonoidalPreadditive C] [MonoidalLinear k C] (w : G → G → k)
    {A B X Y : C} {a b : G} (hA : γ.component a A) (hB : γ.component b B) (f : A ⟶ X)
    (g : B ⟶ Y) : (f ⊗ₘ g) ≫ Twist.scale₂ γ.proj γ.degrees w X Y = w a b • (f ⊗ₘ g) :=
  Twist.tensorHom_comp_scale₂ γ.proj γ.degrees (Grading.proj_comp_proj γ)
    (Grading.sum_degrees_proj γ) w (by rw [Grading.comp_proj_of_mem γ hA f a, if_pos rfl])
    (by rw [Grading.comp_proj_of_mem γ hB g b, if_pos rfl])

/-- On an object of degree `a`, `scale u` is multiplication by `u a`. -/
theorem scale_of_mem (u : G → k) {A : C} {a : G} (hA : γ.component a A) :
    Twist.scale γ.proj γ.degrees u A = u a • 𝟙 A := by
  rw [← Category.id_comp (Twist.scale γ.proj γ.degrees u A), comp_scale γ u hA]

/-- On objects of degrees `a`, `b`, `scale₂ w` is multiplication by `w a b`. -/
theorem scale₂_of_mem [MonoidalPreadditive C] [MonoidalLinear k C] (w : G → G → k) {A B : C}
    {a b : G} (hA : γ.component a A) (hB : γ.component b B) :
    Twist.scale₂ γ.proj γ.degrees w A B = w a b • 𝟙 (A ⊗ B) := by
  have h := tensorHom_comp_scale₂ γ w hA hB (𝟙 A) (𝟙 B)
  rwa [id_tensorHom_id, Category.id_comp] at h

end FurtherTheory.CrossedTwist
