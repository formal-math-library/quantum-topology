import Canon.Lemmas.HigherCat.Anodyne
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Functorial Kan replacement of simplicial sets

The small object argument for the horn inclusions gives a functor `R` on simplicial sets with a
natural map `X ⟶ R X` that is an anodyne extension into a Kan complex, hence a weak homotopy
equivalence. The product of two anodyne extensions is a weak homotopy equivalence.
-/

universe u

open CategoryTheory Limits HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace HigherCat

/-- There is a functor `R` on simplicial sets with a natural anodyne extension `X ⟶ R X` into
a Kan complex: the functorial factorisation of the maps `X ⟶ *` given by the small object
argument for the horn inclusions. -/
theorem exists_functor_anodyneExtensions_kanComplex :
    ∃ (R : SSet.{u} ⥤ SSet.{u}) (η : 𝟭 SSet.{u} ⟶ R),
      (∀ X, SSet.KanComplex (R.obj X)) ∧ ∀ X, SSet.anodyneExtensions (η.app X) := by
  let data := MorphismProperty.functorialFactorizationData
    SSet.modelCategoryQuillen.J.{u}.rlp.llp SSet.modelCategoryQuillen.J.{u}.rlp
  let F : SSet.{u} ⥤ Arrow SSet.{u} :=
    { obj := fun X => Arrow.mk (terminal.from X)
      map := fun f => Arrow.homMk f (𝟙 _) }
  refine ⟨F ⋙ data.Z, Functor.whiskerLeft F data.i, fun X => ?_, fun X => data.hi (F.obj X)⟩
  have h := data.hp (F.obj X)
  rw [terminal.hom_ext (data.p.app (F.obj X)) (terminal.from _)] at h
  exact (HomotopicalAlgebra.fibration_iff _).2 h

/-- There is a functor `R` on simplicial sets with a natural weak homotopy equivalence
`X ⟶ R X` into a Kan complex. -/
theorem exists_functor_isWeakEquivalence_kanComplex :
    ∃ (R : SSet.{u} ⥤ SSet.{u}) (η : 𝟭 SSet.{u} ⟶ R),
      (∀ X, SSet.KanComplex (R.obj X)) ∧ ∀ X, IsWeakEquivalence (η.app X) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_anodyneExtensions_kanComplex.{u}
  exact ⟨R, η, hR, fun X W _ => HomotopyClass.precomp_bijective_of_anodyneExtensions (hη X) W⟩

/-- An anodyne extension is a weak homotopy equivalence. -/
theorem IsWeakEquivalence.of_anodyneExtensions {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SSet.anodyneExtensions f) : IsWeakEquivalence f :=
  fun W _ => HomotopyClass.precomp_bijective_of_anodyneExtensions hf W

open MonoidalCategory in
/-- The product of two anodyne extensions is a weak homotopy equivalence: each factor stays an
anodyne extension after taking the product with a simplicial set. -/
theorem isWeakEquivalence_tensorHom_of_anodyneExtensions {A A' B B' : SSet.{u}} {i : A ⟶ A'}
    {j : B ⟶ B'} (hi : SSet.anodyneExtensions i) (hj : SSet.anodyneExtensions j) :
    IsWeakEquivalence (i ⊗ₘ j) := by
  rw [tensorHom_def]
  exact (IsWeakEquivalence.of_anodyneExtensions (hi.whiskerRight B)).comp
    (IsWeakEquivalence.of_anodyneExtensions (hj.whiskerLeft A'))

end HigherCat
