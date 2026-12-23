import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.Representable
import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.PowerFunctorExistence
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.SSet.NerveSmall

/-!
# Free functors on an object at one place

Let `a` be an object of a category `J` with small sets of arrows out of `a`, and `X` a cocomplete
quasicategory.  Every object `x` of `X` extends from a further object below `a` to a functor whose
value at an object `b` is the sum of copies of `x` over the arrows `a ⟶ b`.  Hence evaluation of
functors `J ⟶ X` at `a` has a left adjoint (Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `FurtherTheory.exists_leftAdjoint_evalAt`: the left adjoint of evaluation.
-/

universe w u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.SectionKan
open MonoidalCategory CartesianMonoidalCategory
open FurtherTheory.AnimatedEquivalence

noncomputable section

namespace FurtherTheory

variable {J : Type (u + 1)} [SmallCategory J] {a : J} {X : SSet.{u + 1}}

/-- The objects over an object form a small set. -/
theorem small_nerve_below [∀ b, Small.{w} (a ⟶ b)] (s : BelowObject a) (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((nerve (KanExtension.Below.{u + 1, u + 1} (IsFurther a) s)).obj n) := by
  have : Small.{w} (KanExtension.Below.{u + 1, u + 1} (IsFurther a) s) :=
    small_of_injective injective_arrowOf
  have : LocallySmall.{w} (KanExtension.Below.{u + 1, u + 1} (IsFurther a) s) :=
    ⟨fun _ _ => inferInstance⟩
  exact SSet.small_nerve_obj_of_locallySmall _ n

/-- Every object is the value at the further object of a functor with colimit cones at the
objects of `J`. -/
theorem exists_isColimitOver [SSet.Quasicategory X]
    (hX : ∀ s : BelowObject a, InfinityCat.HasColimitsOfShape
      (nerve (KanExtension.Below.{u + 1, u + 1} (IsFurther a) s)) X) (x : X _⦋0⦌) :
    ∃ F : nerve (BelowObject a) ⟶ X, F.app _ (further a) = x ∧
      ∀ s, ¬ IsFurther a s → NerveCone.IsColimitOver (Limits.terminal.from X)
        (nerveMap (KanExtension.cone.{u + 1, u + 1} (IsFurther a)
          (ComposableArrows.mk₀ s)) ≫ F) := by
  let R : (nerve (BelowObject a)).Subcomplex :=
    KanExtension.chainsIn.{u + 1, u + 1} fun b : (BelowObject a)ᵒᵖ => IsFurther a b.unop
  obtain ⟨F, hF, -, hFc⟩ := KanExtension.exists_extension_single.{u + 1, u + 1}
    (Y := IsFurther a) (q := Limits.terminal.from X) R (fun _ h => h)
    (fun _ _ h h' => absurd (h' 0) h) (SSet.const x) (Limits.terminal.from _)
    (Limits.terminal.hom_ext _ _) fun s hs => by
      obtain ⟨h, y, h₀, hy⟩ := hX s (SSet.const x)
      obtain ⟨P, hP, hPy⟩ := AugmentedCechNerve.exists_comp_eq_cocone (K :=
        KanExtension.Below.{u + 1, u + 1} (IsFurther a) s) eq_of_hom hy.choose
      refine ⟨P, Limits.terminal.hom_ext _ _,
        AugmentedCechNerve.isColimitOver_of_isColimitCocone_legs eq_of_hom
          Limits.terminalIsTerminal _ (by rwa [hP, hPy]), fun d z hz => ?_⟩
      -- the given part of the cone is its base, where it is constant
      obtain ⟨w, rfl⟩ := JoinChains.exists_comp_eq
        (Join.inclLeft (KanExtension.Below.{u + 1, u + 1} (IsFurther a) s) (Fin 1))
        (z : ComposableArrows _ d.unop.len) fun i => by
          rcases hi : (z : ComposableArrows (Join (KanExtension.Below.{u + 1, u + 1}
            (IsFurther a) s) (Fin 1)) d.unop.len).obj i with k | l
          · exact ⟨k, rfl⟩
          · have h' := hz i
            change IsFurther a ((KanExtension.cone _ _).obj
              ((z : ComposableArrows _ d.unop.len).obj i)) at h'
            rw [hi] at h'
            obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
            exact absurd h' hs
      have e : nerveMap (Join.inclLeft (KanExtension.Below.{u + 1, u + 1} (IsFurther a) s)
          (Fin 1)) ≫ P = SSet.const x := by
        rw [AugmentedCechNerve.nerveMap_inclLeft_eq eq_of_hom, Category.assoc, hP, h₀]
      exact congrArg (fun φ => φ.app d w) e
  exact ⟨F, (congrArg (fun φ : (R : SSet.{u + 1}) ⟶ X => φ.app (op ⦋0⦌)
    ⟨further a, fun _ => rfl⟩) hF).trans (SSet.const_app_vertex _ _), hFc⟩

variable {X : SSet.QCat.{u + 1}}

/-- A functor that is initial over its value at the further object gives a universal arrow for
evaluation at `a`. -/
theorem exists_isStronglyInitial_evalAt
    {m : ((ihom (nerve (BelowObject a))).obj X.obj) _⦋0⦌}
    (hm : IsInitialOver (SSet.evalAt X.obj (further a)) m) :
    ∃ v : (underObjects (SSet.evalAt X.obj (K := nerve J) (ComposableArrows.mk₀ a))
      ((SSet.evalAt X.obj (further a)).app _ m)) _⦋0⦌, IsStronglyInitial v := by
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory (funQCat (nerveQCat J).obj X).obj := (funQCat _ X).property
  have : SSet.Quasicategory (funQCat (nerveQCat (BelowObject a)).obj X).obj :=
    (funQCat _ X).property
  obtain ⟨-, -, hu⟩ := ((belowAdjunction a).precompFunctors X).isUnitTransformation
  obtain ⟨η, -, hη⟩ := hu m
  have key : ∀ {D M S : SSet.{u + 1}} [SSet.Quasicategory D] [SSet.Quasicategory M]
      [SSet.Quasicategory S] {P : D ⟶ M} {q : M ⟶ S} {U : D ⟶ S} (_ : P ≫ q = U) {m : M _⦋0⦌}
      (_ : IsInitialOver q m) {d : D _⦋0⦌} {η : SSet.Edge m (P.app _ d)}
      (_ : IsUniversalArrow P η), ∃ v : (underObjects U (q.app _ m)) _⦋0⦌, IsStronglyInitial v := by
    rintro D M S _ _ _ P q _ rfl m hm d η hη
    exact ⟨_, underObjects.isStronglyInitial_of_isUniversalArrow
      (hη.map_of_isInitialOver hm (η.map q) rfl)⟩
  have e : (MonoidalClosed.pre (nerveMap (Stage.proj (fun b : J => b = a) (identityArrows J)))).app
      X.obj ≫ SSet.evalAt X.obj (further a) =
      SSet.evalAt X.obj (K := nerve J) (ComposableArrows.mk₀ a) := SSet.pre_app_comp_evalAt _ _ _
  exact key e hm hη

/-- **Evaluation of functors at an object has a left adjoint** when the arrows out of this object
form small sets and the target is cocomplete. -/
theorem exists_leftAdjoint_evalAt (hX : SSet.IsCocomplete.{w} X.obj) (a : J)
    [∀ b, Small.{w} (a ⟶ b)] :
    ∃ L : X ⟶ funQCat (nerve J) X, Nonempty (InfinityCat.Adjunction L
      (ObjectProperty.homMk (SSet.evalAt X.obj (ComposableArrows.mk₀ a)))) := by
  have : SSet.Quasicategory X.obj := X.property
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_of_underObjects (C := X) (D := funQCat (nerve J) X)
    (ObjectProperty.homMk (SSet.evalAt X.obj (ComposableArrows.mk₀ a))) fun x => by
      obtain ⟨F, hx, hF⟩ := exists_isColimitOver (a := a)
        (fun s => hasColimitsOfShape_of_isCocomplete hX (small_nerve_below s)) x
      rw [← hx, ← SSet.evalAt_app_diagramVertex]
      exact exists_isStronglyInitial_evalAt (isInitialOver_of_isColimitOver hF)
  exact ⟨L, hL.nonempty_adjunction⟩

end FurtherTheory
