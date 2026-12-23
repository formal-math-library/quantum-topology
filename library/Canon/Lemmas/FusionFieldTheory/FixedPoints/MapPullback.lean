import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison

/-!
# Homotopy fixed points of a pullback

Equivariant maps out of a simplicial set, among them the homotopy fixed points of a group action,
preserve pullback squares.

## Main result

* `FusionFieldTheory.isPullback_equivariantPostcomp`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial HigherCat Limits

noncomputable section

namespace FusionFieldTheory

open CobordismLow (equivariantPostcomp app_smulApp)

variable {G P W X Y Z : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G W] [ModObj G X] [ModObj G Y]
  [ModObj G Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [IsModHom G a] [IsModHom G b]
  [IsModHom G f] [IsModHom G g]

/-- Equivariant maps to the corner of a pullback square are pairs of equivariant maps. -/
theorem isPullback_equivariantPostcomp (h : IsPullback a b f g) :
    IsPullback (equivariantPostcomp (G := G) P a) (equivariantPostcomp P b)
      (equivariantPostcomp P f) (equivariantPostcomp P g) := by
  have hp (c : SimplexCategoryᵒᵖ) := (Types.isPullback_iff _ _ _ _).1
    (h.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj c))
  refine .of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Functor.functorHom_ext fun c θ =>
      ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact ConcreteCategory.congr_hom (hp c).1 (x.1.app c θ p)
  · rintro x y ⟨h₁, h₂⟩
    refine Subtype.ext (Functor.functorHom_ext fun c θ => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact (hp c).2.1 _ _
      ⟨congrArg (fun z : (equivariantHom G P X).toSSet.obj n => z.1.app c θ p) h₁,
        congrArg (fun z : (equivariantHom G P Y).toSSet.obj n => z.1.app c θ p) h₂⟩
  · intro x y e
    choose w hw using fun c θ p => (hp c).2.2 (x.1.app c θ p) (y.1.app c θ p)
      (congrArg (fun z : (equivariantHom G P Z).toSSet.obj n => z.1.app c θ p) e)
    refine ⟨⟨{ app c θ := ↾fun p => w c θ p
               naturality := fun {c d} φ θ => ConcreteCategory.hom_ext _ _ fun p => ?_ },
      fun c θ s p => ?_⟩, ?_, ?_⟩
    · refine (hp d).2.1 _ _ ⟨?_, ?_⟩
      · refine (hw _ _ _).1.trans ((ihom_app_map x.1 θ φ p).trans ?_)
        exact (congrArg (X.map φ) (hw c θ p).1.symm).trans (NatTrans.naturality_apply a φ _).symm
      · refine (hw _ _ _).2.trans ((ihom_app_map y.1 θ φ p).trans ?_)
        exact (congrArg (Y.map φ) (hw c θ p).2.symm).trans (NatTrans.naturality_apply b φ _).symm
    · refine (hp c).2.1 _ _ ⟨?_, ?_⟩
      · refine (hw _ _ _).1.trans ((x.2 c θ s p).trans ?_)
        exact (congrArg (smulApp G X s) (hw c θ p).1.symm).trans (app_smulApp a s _).symm
      · refine (hw _ _ _).2.trans ((y.2 c θ s p).trans ?_)
        exact (congrArg (smulApp G Y s) (hw c θ p).2.symm).trans (app_smulApp b s _).symm
    · exact Subtype.ext (Functor.functorHom_ext fun c θ => ConcreteCategory.hom_ext _ _ fun p =>
        (hw c θ p).1)
    · exact Subtype.ext (Functor.functorHom_ext fun c θ => ConcreteCategory.hom_ext _ _ fun p =>
        (hw c θ p).2)

end FusionFieldTheory
