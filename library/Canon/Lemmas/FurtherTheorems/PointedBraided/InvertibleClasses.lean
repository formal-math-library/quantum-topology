import Canon.Lemmas.TensorCat.PointedBraided.SelfBraiding
import Canon.TensorCat.InvertibleClasses

/-!
# The classes of simple objects of a pointed braided fusion category

In a pointed fusion category the isomorphism classes of simple objects are the units of the
monoid of isomorphism classes of objects.  The braiding of a simple object with itself is a
non-zero scalar, and a braided linear functor preserves these scalars.

* `isGroupOfSimples_fromSkeleton`: chosen objects of the classes of invertible objects list the
  simple objects.
* `endScalar_braiding_smul`: the braiding of a simple object with itself is a scalar.
* `endScalar_braiding_monoidHom`: a braided linear functor preserves this scalar.
-/

universe w v u v' u'

namespace FurtherTheorems.PointedBraided

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

/-- A family of objects isomorphic, one by one, to the members of a group of simple objects is a
group of simple objects. -/
theorem isGroupOfSimples_of_iso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [HasZeroMorphisms C] {G : Type w} [Group G] {x y : G → C} (hx : IsGroupOfSimples x)
    (e : ∀ g, x g ≅ y g) : IsGroupOfSimples y := by
  refine ⟨fun g => ?_, fun X hX => ?_, fun g h => ?_, hx.isPointed, hx.finite⟩
  · have := hx.simple g
    exact Simple.of_iso (e g).symm
  · obtain ⟨g, ⟨i⟩, hg⟩ := hx.2.1 X hX
    exact ⟨g, ⟨i ≪≫ e g⟩, fun h ⟨j⟩ => hg h ⟨j ≪≫ (e h).symm⟩⟩
  · obtain ⟨m⟩ := hx.tensor_iso g h
    exact ⟨tensorIso (e g).symm (e h).symm ≪≫ m ≪≫ e (g * h)⟩

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- In a pointed fusion category the chosen objects of the classes of invertible objects list the
simple objects. -/
theorem isGroupOfSimples_fromSkeleton (hC : IsPointed C) :
    IsGroupOfSimples fun g : InvertibleClasses C => (fromSkeleton C).obj g := by
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨y, hy⟩ := hC.exists_isGroupOfSimples h1
  let e := MulEquiv.ofBijective _ (hy.toUnitsSkeleton_bijective h1)
  exact isGroupOfSimples_of_iso (hy.comp_mulEquiv e.symm) fun g =>
    (toSkeleton_eq_iff.1 (congrArg Units.val (e.apply_symm_apply g))).some

variable [IsAlgClosed k] [BraidedCategory C]

/-- The braiding of a simple object of a pointed braided fusion category with itself is a
scalar. -/
theorem endScalar_braiding_smul (hC : IsPointed C) (X : C) [Simple X] :
    endScalar k (β_ X X).hom • 𝟙 (X ⊗ X) = (β_ X X).hom :=
  have := (isGroupOfSimples_fromSkeleton k hC).simple_tensor ‹Simple X› ‹Simple X›
  endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k (X ⊗ X)) _

/-- The scalar of the braiding of a simple object of a pointed braided fusion category with itself
is not zero. -/
theorem endScalar_braiding_ne_zero (hC : IsPointed C) (X : C) [Simple X] :
    endScalar k (β_ X X).hom ≠ 0 :=
  have := (isGroupOfSimples_fromSkeleton k hC).simple_tensor ‹Simple X› ‹Simple X›
  endScalar_ne_zero_of_isIso (IsLocallyFinite.bijective_algebraMap_end k (X ⊗ X)) _

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]

/-- A braided linear functor between pointed braided fusion categories preserves the scalar of the
braiding of a simple object with itself. -/
theorem endScalar_braiding_monoidHom (hC : IsPointed C) (hD : IsPointed D) (F : C ⥤ D)
    [F.Braided] [F.Additive] [F.Linear k] (g : InvertibleClasses C) :
    let X := (fromSkeleton C).obj (g : Skeleton C)
    let Y := (fromSkeleton D).obj (Units.map (Skeleton.monoidHom F) g : InvertibleClasses D)
    endScalar k (β_ Y Y).hom = endScalar k (β_ X X).hom := by
  intro X Y
  have := (isGroupOfSimples_fromSkeleton k hC).simple g
  have hY := (isGroupOfSimples_fromSkeleton k hD).simple (Units.map (Skeleton.monoidHom F) g)
  have := (isGroupOfSimples_fromSkeleton k hD).simple_tensor hY hY
  have h := braiding_self_eq_smul_of_iso (fromSkeletonToSkeletonIso (F.obj X)).symm
    (map_braiding_self_eq_smul F (endScalar_braiding_smul k hC X).symm)
  exact (congrArg (endScalar k) h).trans (endScalar_smul_id k (id_nonzero (Y ⊗ Y)) _)

end FurtherTheorems.PointedBraided
