import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveCone
import Canon.Lemmas.InfinityCat.KanExtension.TerminalCone

/-!
# Colimit cones on categories with a terminal object

A diagram on a category with a terminal object `t` and a coCartesian edge out of its value at `t`
over the arrow of a cone in the base give a colimit cone over that cone (compare Lurie, *Higher
topos theory*, Example 4.3.1.4 and Proposition 4.3.1.7).

## Main results

* `InfinityCat.NerveCone.exists_isColimitOver_of_isTerminal`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite Limits
open InfinityCat.Reflective

noncomputable section

namespace InfinityCat.NerveCone

variable (K : Type u) [Category.{v} K]

/-- The end of the arrow of a cone to which an object goes: the category to the start and the
apex to the end. -/
def arrowEnd : Join K (Fin 1) → Fin 2
  | .left _ => 0
  | .right _ => 1

/-- A cone over a category, seen as an arrow from the category to the apex. -/
def toArrow : nerve (Join K (Fin 1)) ⟶ (Δ[1] : SSet.{max u v}) where
  app m := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k ↦ arrowEnd K ((x : ComposableArrows (Join K (Fin 1)) m.unop.len).obj k),
      fun i j h ↦ by
      have f := (x : ComposableArrows (Join K (Fin 1)) m.unop.len).map (homOfLE h)
      revert f
      dsimp only
      rcases (x : ComposableArrows (Join K (Fin 1)) m.unop.len).obj i with a | a <;>
        rcases (x : ComposableArrows (Join K (Fin 1)) m.unop.len).obj j with b | b <;> intro f
      · exact le_rfl
      · exact Fin.zero_le _
      · exact (Join.false_of_right_to_left f).elim
      · exact le_rfl⟩)
  naturality _ _ _ := rfl

variable {K} {X S : SSet.{max u v}} {p : X ⟶ S}

/-- A cone with one leg is determined by the two ends and the leg. -/
theorem toArrow_map (t : K) :
    (toArrow K).app _ (nerve.edgeMk (Join.edge t (0 : Fin 1))).edge =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) :=
  stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl

/-- **A diagram on a category with a terminal object extends to a colimit cone** with a given
coCartesian edge at that object over the given cone in the base. -/
theorem exists_isColimitOver_of_isTerminal [InnerFibration p] {t : K} (ht : IsTerminal t)
    (D : nerve K ⟶ X) (w : nerve (Join K (Fin 1)) ⟶ S)
    (hD : D ≫ p = nerveMap (Join.inclLeft K (Fin 1)) ≫ w) (e : X _⦋1⦌)
    (he₀ : X.δ 1 e = D.app (op ⦋0⦌) (nerveEquiv.symm t))
    (he : p.app _ e = w.app _ (nerve.edgeMk (Join.edge t (0 : Fin 1))).edge)
    (hco : IsCoCartesianEdge p e) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ F = D ∧
      F ≫ p = w ∧ IsColimitOver p F ∧
      F.app _ (nerve.edgeMk (Join.edge t (0 : Fin 1))).edge = e := by
  let P : ObjectProperty K := fun k ↦ k = t
  have hP : Reflective.HasReflections P := fun e' _ ↦
    ⟨t, ht.from e', ⟨rfl, fun {z'} hz g ↦ by
      have e'' : t = z' := hz.symm
      refine ⟨eqToHom e'', ?_, fun k _ ↦ ?_⟩
      · exact (cancel_mono (eqToHom e''.symm)).1 (ht.hom_ext _ _)
      · exact (cancel_mono (eqToHom e''.symm)).1 (ht.hom_ext _ _)⟩⟩
  let t' : P.FullSubcategory := ⟨t, rfl⟩
  have hsub : ∀ k : P.FullSubcategory, k = t' := fun k ↦
    ObjectProperty.FullSubcategory.ext k.property
  have hhom : ∀ k k' : P.FullSubcategory, Subsingleton (k ⟶ k') := fun k k' ↦ by
    obtain rfl := hsub k
    obtain rfl := hsub k'
    exact ⟨fun a b ↦ ObjectProperty.hom_ext _ (ht.hom_ext _ _)⟩
  let F₁ : nerve (Join P.FullSubcategory (Fin 1)) ⟶ X := toArrow _ ≫ SSet.yonedaEquiv.symm e
  have hedge : F₁.app _ (nerve.edgeMk (Join.edge t' (0 : Fin 1))).edge = e :=
    (congrArg ((SSet.yonedaEquiv.symm e).app _) (toArrow_map t')).trans
      (SSet.yonedaEquiv.apply_symm_apply e)
  let ψ : (Δ[1] : SSet.{max u v}) ⟶ nerve (Join P.FullSubcategory (Fin 1)) :=
    SSet.yonedaEquiv.symm (nerve.edgeMk (Join.edge t' (0 : Fin 1))).edge
  have hψ : toArrow P.FullSubcategory ≫ ψ = 𝟙 _ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change ComposableArrows _ m.unop.len at x
    have key : ∀ i, (show ComposableArrows _ _ from
        (toArrow P.FullSubcategory ≫ ψ).app m x).obj i = x.obj i := fun i ↦ by
      change (ComposableArrows.mk₁ (Join.edge t' (0 : Fin 1))).obj
        (stdSimplex.asOrderHom ((toArrow _).app m x) i) = x.obj i
      rcases hi : x.obj i with a | a
      · have h : stdSimplex.asOrderHom ((toArrow _).app m x) i = (0 : Fin 2) := by
          change arrowEnd _ (x.obj i) = _
          rw [hi]; rfl
        rw [h]
        exact congrArg Join.left (hsub a).symm
      · have h : stdSimplex.asOrderHom ((toArrow _).app m x) i = (1 : Fin 2) := by
          change arrowEnd _ (x.obj i) = _
          rw [hi]; rfl
        rw [h]
        exact congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _)
    have : ∀ A B : Join P.FullSubcategory (Fin 1), Subsingleton (A ⟶ B) := by
      rintro (a | a) (b | b)
      · exact ⟨fun g g' ↦ ULift.ext _ _ ((hhom a b).elim _ _)⟩
      · exact ⟨fun g g' ↦ Subsingleton.elim (α := PUnit) _ _⟩
      · exact ⟨fun g ↦ (Join.false_of_right_to_left g).elim⟩
      · exact ⟨fun g g' ↦ ULift.down_injective (Subsingleton.elim _ _)⟩
    exact CategoryTheory.Functor.hext key fun i j f ↦
      Subsingleton.helim (congrArg₂ Quiver.Hom (key i) (key j)) _ _
  have hF₁ : F₁ ≫ p = nerveMap (inclFull P 0) ≫ w := by
    rw [← Category.id_comp (nerveMap (inclFull P 0) ≫ w), ← hψ, Category.assoc, Category.assoc]
    refine congrArg (toArrow _ ≫ ·) ?_
    rw [SSet.yonedaEquiv_symm_comp, he]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      NatTrans.comp_app_apply]
    exact congrArg (w.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _))
  have hagree : nerveMap P.ι ≫ D =
      nerveMap (Join.inclLeft P.FullSubcategory (Fin 1)) ≫ F₁ := by
    let x₀ : (nerve P.FullSubcategory) _⦋0⦌ := nerveEquiv.symm t'
    have hD₀ : ∀ (m : SimplexCategoryᵒᵖ) (x : (nerve P.FullSubcategory).obj m),
        x = (nerve _).map (SimplexCategory.const m.unop ⦋0⦌ 0).op x₀ :=
      fun m x ↦ CategoryTheory.Functor.hext (fun i ↦ hsub _) fun i j f ↦
        @Subsingleton.helim _ _ (hhom _ _) (congrArg₂ Quiver.Hom (hsub _) (hsub _)) _ _
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine (congrArg ((nerveMap P.ι ≫ D).app m) (hD₀ m x)).trans ?_
    refine ((NatTrans.naturality_apply (nerveMap P.ι ≫ D) _ x₀).trans ?_).trans
      ((NatTrans.naturality_apply (nerveMap (Join.inclLeft P.FullSubcategory (Fin 1)) ≫ F₁) _
        x₀).symm.trans (congrArg _ (hD₀ m x).symm))
    refine congrArg (X.map _) ?_
    refine Eq.trans ?_ (he₀.symm.trans ?_)
    · exact congrArg (D.app _) (ComposableArrows.ext₀ rfl)
    rw [← hedge, ← δ_naturality_apply]
    exact congrArg (F₁.app _) (ComposableArrows.ext₀ rfl)
  obtain ⟨G, hG₁, hGD, hGw, hG⟩ := exists_isColimitOver_extension hP F₁ D w hF₁ hD hagree
    (isColimitOver_of_subsingleton t' hsub hhom (hedge.symm ▸ hco))
  refine ⟨G, hGD, hGw, hG, Eq.trans ?_ hedge⟩
  rw [← hG₁, NatTrans.comp_app_apply]
  exact congrArg (G.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _))

end InfinityCat.NerveCone
