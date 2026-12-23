import Canon.Lemmas.InfinityCat.KanExtension.ApexEdge
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion

/-!
# Colimit cones with a given apex

A diagram over a cone `γ` in the base of a coCartesian fibration, transported to the fibre over the
apex of `γ`, has a colimit cone over `γ` with the same apex as any colimit cone of the transported
diagram (Lurie, *Higher topos theory*, Proposition 4.3.1.9).

## Main results

* `InfinityCat.NerveCone.exists_isColimitOver_apex`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.NerveCone

variable {K D : Type u} [Category.{v} K] [Category.{v} D] {X : SSet.{max u v}} {p : X ⟶ nerve D}

/-- **Colimit cones with a given apex.**  If a coCartesian homotopy takes a diagram to the diagram
of a colimit cone in the fibre over the apex of `γ`, the diagram has a colimit cone over `γ` with
the same apex. -/
theorem exists_isColimitOver_apex (hp : IsCoCartesianFibration p) (γ : Join K (Fin 1) ⥤ D)
    {l : Δ[1] ⊗ nerve K ⟶ X}
    (hlp : l ≫ p = Δ[1] ◁ nerveMap (Join.inclLeft K (Fin 1)) ≫ toApex γ)
    (hl : ∀ k, IsCoCartesianEdge p (component l k)) {F₁ : nerve (Join K (Fin 1)) ⟶ X}
    (hF₁ : IsColimitOver p F₁)
    (hF₁p : F₁ ≫ p = SSet.const (nerveEquiv.symm (γ.obj (.right 0))))
    (hF₁d : nerveMap (Join.inclLeft K (Fin 1)) ≫ F₁ = atEnd 1 l) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ F = atEnd 0 l ∧
      F ≫ p = nerveMap γ ∧ F.app _ (rightVertex K 0 0) = F₁.app _ (rightVertex K 0 0) ∧
        IsColimitOver p F := by
  have := hp.1
  obtain ⟨H, hHp, hH₁, hHL, hH⟩ := exists_homotopy_toApex γ hlp hl hF₁p hF₁d
  -- the time of the vertices of `K ⋆ [1]`
  let m : nerve (Join K (Fin 2)) ⟶ Δ[1] :=
    { app := fun d ↦ ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ((x : ComposableArrows (Join K (Fin 2)) d.unop.len) ⋙ position K 1).toOrderHom)
      naturality := fun _ _ _ ↦ rfl }
  let P : nerve (Join K (Fin 2)) ⟶ X := lift m (nerveMap (collapse K 1)) ≫ H
  have hP : nerveMap (inclZero K 1) ≫ P = atEnd 0 H := by
    rw [← Category.assoc, comp_lift]
    refine congrArg (· ≫ H) (congrArg₂ lift ?_ (congrArg nerveMap (inclZero_comp_collapse K 1)))
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      SSet.stdSimplex.ext _ _ fun i ↦ ?_
    change (position K 1).obj ((inclZero K 1).obj
      ((x : ComposableArrows (Join K (Fin 1)) _).obj i)) = 0
    rcases (x : ComposableArrows (Join K (Fin 1)) _).obj i with a | j <;> rfl
  have hPe : rightSimplex K 1 ≫ P = lift (𝟙 Δ[1]) (const (rightVertex K 0 0)) ≫ H := by
    rw [← Category.assoc, comp_lift]
    refine congrArg (· ≫ H) (congrArg₂ lift ?_ ?_)
    · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        SSet.stdSimplex.ext _ _ fun i ↦ ?_
      rfl
    · exact SSet.yonedaEquiv.injective
        (ComposableArrows.ext₁ rfl rfl (ULift.down_injective (Subsingleton.elim _ _)))
  have h := IsColimitOver.of_isCoCartesianEdge P
    (hP ▸ isColimitOver_of_toApex hp γ hH hHp (hH₁.symm ▸ hF₁))
    (Eq.mpr (congrArg (fun φ ↦ IsCoCartesianEdge p (SSet.yonedaEquiv φ)) hPe) (hH _))
  refine ⟨_, ?_, ?_, ?_, h⟩
  · rw [← hHL, atEnd_whiskerLeft, ← hP]
    rfl
  · have key : (mapVertices K (succVertices 0) ⋙ (position K 1).prod' (collapse K 1)) ⋙
        transformationFunctor (Functor.whiskerRight (toPosition K 0) γ) = γ := by
      refine CategoryTheory.Functor.hext (fun z ↦ ?_) fun z z' f ↦ ?_
      · rcases z with a | j
        · rfl
        · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
          rfl
      · cases f with
        | left a b g => exact heq_of_eq (Category.id_comp _)
        | right i j g =>
          obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
          obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact heq_of_eq (Category.id_comp _)
        | edge a j =>
          obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact heq_of_eq ((congrArg (γ.map (Join.edge a 0) ≫ ·) (γ.map_id _)).trans
            (Category.comp_id _))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hHp))).trans ?_)
    exact SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      congrArg ((x : ComposableArrows (Join K (Fin 1)) d.unop.len) ⋙ ·) key
  · rw [← hH₁]
    rfl

end InfinityCat.NerveCone
