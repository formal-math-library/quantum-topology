/-
Families with one member of pure tensors of the unit object.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Structure

/-!
# The powers of the unit object

The single objects `1 ⊠ 1`, `(1 ⊠ 1) ⊠ 1`, `1 ⊠ (1 ⊠ 1)` and `((1 ⊠ 1) ⊠ 1) ⊠ 1` are dense in the
powers of the unit category, so a cell between 1-cells out of such a power is known at one object.

* `Completed.Single`: the category with one object and one morphism, as an index of families.
* `Completed.onePoint k`: the object `1` as a family with this index.
-/

universe u

open CategoryTheory Bicategory Limits TensorCat
open CategoryTheory.FinSemisimpleLinCat.Deligne (Line)

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace HandleCalculus.CompletedTensor.Completed

/-- The category with one object and one morphism. -/
abbrev Single : Type (u + 1) := ULiftHom.{u} (ULift.{u + 1} (Discrete PUnit.{1}))

theorem single_hom_eq_id {j : Single.{u}} (f : j ⟶ j) : f = 𝟙 j := by
  obtain ⟨⟨⟨⟩⟩⟩ := j
  exact ULift.ext _ _ (ULift.ext _ _ (Subsingleton.elim _ _))

variable {k : Type u} [Field k] {C D : TwoVect.{u, u, u + 1} k}

variable (k) in
/-- The object `1` as a family with one member. -/
noncomputable abbrev onePoint : Single.{u} ⥤ Ob (unitCat k) :=
  (Functor.const Single.{u}).obj (one k)

/-- The object `1` is dense. -/
theorem denseOnePoint : IsLinearDense k (onePoint k) := by
  intro E _ _ _ F G _ _ _ _
  have hd := isLinearDense_one k
  refine ⟨fun α β h => hd.ext fun _ => congrArg (fun t => NatTrans.app t ⟨⟨⟨⟩⟩⟩) h, fun τ => ?_⟩
  refine ⟨hd.lift { app := fun _ => τ.app ⟨⟨⟨⟩⟩⟩, naturality := ?_ }, ?_⟩
  · rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ f
    rw [Subsingleton.elim f (𝟙 _)]
    simp
  · ext ⟨⟨⟨⟩⟩⟩
    exact hd.lift_app _ ⟨⟨⟩⟩

/-- Pure tensors of two dense families with one member are dense. -/
theorem denseSingleTens {P : Single.{u} ⥤ Ob C} {Q : Single.{u} ⥤ Ob D}
    (hP : IsLinearDense k P) (hQ : IsLinearDense k Q) : IsLinearDense k (tens P Q) := by
  intro E _ _ _ F G _ _ _ _
  have hd := isLinearDense_prod hP hQ
  refine ⟨fun α β h => hd.ext ?_, fun τ => ?_⟩
  · rintro ⟨⟨⟨⟨⟩⟩⟩, ⟨⟨⟨⟩⟩⟩⟩
    exact congrArg (fun t => NatTrans.app t ⟨⟨⟨⟩⟩⟩) h
  refine ⟨hd.lift { app := fun ⟨⟨⟨⟨⟩⟩⟩, ⟨⟨⟨⟩⟩⟩⟩ => τ.app ⟨⟨⟨⟩⟩⟩, naturality := ?_ }, ?_⟩
  · rintro ⟨⟨⟨⟨⟩⟩⟩, ⟨⟨⟨⟩⟩⟩⟩ ⟨⟨⟨⟨⟩⟩⟩, ⟨⟨⟨⟩⟩⟩⟩ ⟨f, g⟩
    obtain rfl := single_hom_eq_id f
    obtain rfl := single_hom_eq_id g
    exact τ.naturality (𝟙 _)
  · ext ⟨⟨⟨⟩⟩⟩
    exact hd.lift_app _ (⟨⟨⟨⟩⟩⟩, ⟨⟨⟨⟩⟩⟩)

/-- The object `1 ⊠ 1` as a family. -/
noncomputable abbrev onePoint₂ (k : Type u) [Field k] :
    Single.{u} ⥤ Ob (prodObj (unitCat k) (unitCat k)) :=
  tens (onePoint k) (onePoint k)

/-- The object `1 ⊠ 1` is dense. -/
theorem denseOnePoint₂ : IsLinearDense k (onePoint₂ k) :=
  denseSingleTens denseOnePoint denseOnePoint

/-- The object `(1 ⊠ 1) ⊠ 1` is dense. -/
theorem denseOnePoint₃ : IsLinearDense k (tens (onePoint₂ k) (onePoint k)) :=
  denseSingleTens denseOnePoint₂ denseOnePoint

/-- The object `1 ⊠ (1 ⊠ 1)` is dense. -/
theorem denseOnePoint₃' : IsLinearDense k (tens (onePoint k) (onePoint₂ k)) :=
  denseSingleTens denseOnePoint denseOnePoint₂

/-- The object `((1 ⊠ 1) ⊠ 1) ⊠ 1` is dense. -/
theorem denseOnePoint₄ : IsLinearDense k (tens (tens (onePoint₂ k) (onePoint k)) (onePoint k)) :=
  denseSingleTens denseOnePoint₃ denseOnePoint

variable (k) in
/-- The endomorphisms of `1` are the scalars. -/
theorem smul_id_one_bijective : Function.Bijective fun a : k => a • 𝟙 (one k) := by
  have h : ∀ a : k, a • 𝟙 (one k) = (SplitCompletion.embedding _).map
      ((FinSum.embedding _).map (a : (Line.pt : Line.{u, u + 1} k) ⟶ Line.pt)) := fun a => by
    have e : (a : (Line.pt : Line.{u, u + 1} k) ⟶ Line.pt) =
        a • 𝟙 (Line.pt : Line.{u, u + 1} k) := (mul_one a).symm
    conv_rhs => rw [e, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_smul,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun a b hab => ?_, fun f => ?_⟩
  · exact (FinSum.embedding _).map_injective
      ((SplitCompletion.embedding _).map_injective ((h a).symm.trans (hab.trans (h b))))
  · obtain ⟨g, rfl⟩ := (SplitCompletion.embedding _).map_surjective f
    obtain ⟨a, rfl⟩ := (FinSum.embedding _).map_surjective g
    exact ⟨a, h a⟩

/-- The cells of `pureIso` are identities along their family. -/
instance eqAlong_pureIso {I : Type (u + 1)} [Category.{u} I] {P : I ⥤ Ob C} {Q : I ⥤ Ob D}
    (hP : IsLinearDense k P) (F G : C ⟶ D) [MapsTo F P Q] [MapsTo G P Q] :
    EqAlong P (pureIso hP F G).hom :=
  ⟨cellApp_pureIso hP F G⟩

end HandleCalculus.CompletedTensor.Completed
