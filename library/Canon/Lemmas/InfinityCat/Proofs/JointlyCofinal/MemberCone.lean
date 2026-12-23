import Canon.Bridge.Proofs.InfinityCat.NerveCone.CofinalChange
import Canon.Lemmas.InfinityCat.KanExtension.JoinCocone
import Canon.Lemmas.InfinityCat.KanExtension.TerminalCone

/-!
# Cones through a category with a terminal object

A diagram on a category with a terminal object has a colimit cone with the value at this object as
apex.  The same is true for a diagram that comes from it along a cofinal functor, up to a
coCartesian transformation.

## Main results

* `InfinityCat.NerveCone.isColimitOver_of_cofinal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.NerveCone

variable {K P L D : Type u} [Category.{0} K] [Category.{0} P] [Category.{0} L] [Category.{0} D]
  {X : SSet.{u}} {p : X ⟶ nerve D}

/-- **A cone through a category with a terminal object**, up to a coCartesian transformation, is a
colimit cone. -/
theorem isColimitOver_of_cofinal (hp : IsCoCartesianFibration p) (A : Join K (Fin 1) ⥤ L)
    {Ψ : K ⥤ P} (hΨ : IsCofinal (nerveMap Ψ)) {t : P} (ht : IsTerminal t) {G : P ⥤ L}
    (η : Join.inclLeft K (Fin 1) ⋙ A ⟶ Ψ ⋙ G) (f : A.obj (.right 0) ⟶ G.obj t) [IsIso f]
    (h : ∀ k, A.map (Join.edge k 0) ≫ f = η.app k ≫ G.map (ht.from (Ψ.obj k))) (M : nerve L ⟶ X)
    (hη : ∀ k, IsCoCartesianEdge p (M.app (op ⦋1⦌) (ComposableArrows.mk₁ (η.app k)))) :
    IsColimitOver p (nerveMap A ≫ M) := by
  have := hp.1
  let β : G ⟶ (Functor.const P).obj (G.obj t) :=
    { app := fun x ↦ G.map (ht.from x)
      naturality := fun _ _ _ ↦ ((G.map_comp _ _).symm.trans
        (congrArg G.map (ht.hom_ext _ _))).trans (Category.comp_id _).symm }
  have : IsIso (ht.from t) := ⟨𝟙 t, ht.hom_ext _ _, ht.hom_ext _ _⟩
  have : IsIso ((coneOfCocone β).map (Join.edge t 0)) := inferInstanceAs (IsIso (G.map (ht.from t)))
  have hB : IsColimitOver p (nerveMap (coneOfCocone β) ≫ M) := isColimitOver_of_isTerminal ht
    ((congrArg (fun e ↦ IsCoCartesianEdge p (M.app _ e)) (nerveMap_app_mk₁ _ _)).mpr
      (isCoCartesianEdge_app_of_isIso M _))
  let τ : A ⟶ coneOfCocone (Functor.whiskerLeft Ψ β) := toConeOfCocone η f h
  have hτ : τ.app (.right 0) = f := toConeOfCocone_app_right η f h
  let H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X := leftHomotopy τ ≫ M
  have h₀ : atEnd 0 H = nerveMap A ≫ M :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) (atEnd_zero_leftHomotopy _))
  have h₁ : atEnd 1 H = restrictIndex Ψ ≫ nerveMap (coneOfCocone β) ≫ M := by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ M) (atEnd_one_leftHomotopy _)).trans ?_)
    exact congrArg (fun B : Join K (Fin 1) ⥤ L ↦ nerveMap B ≫ M)
      (CategoryTheory.Functor.hext (fun a ↦ by cases a <;> rfl) fun _ _ g ↦ by cases g <;> rfl :
        coneOfCocone (Functor.whiskerLeft Ψ β) = Join.mapPair Ψ (𝟭 _) ⋙ coneOfCocone β)
  have hH (j) : component H (nerveEquiv.symm j) =
      M.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app j)) := by
    rw [← component_leftHomotopy _ j]
    exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ M).symm).trans (SSet.yonedaEquiv_comp _ M)
  have hH₀ : component H (nerveEquiv.symm (.right 0)) =
      M.app (op ⦋1⦌) (ComposableArrows.mk₁ f) := (hH _).trans (congrArg _ (congrArg _ hτ))
  rw [← h₀]
  refine IsColimitOver.atEnd_zero_of_nerve hp (h₁ ▸ (isColimitOver_restrictIndex_iff hΨ hp _).2 hB)
    (fun v ↦ ?_) ?_
  · obtain ⟨k | j, rfl⟩ := nerveEquiv.symm.surjective v
    · exact hH _ ▸ hη k
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hH₀ ▸ isCoCartesianEdge_app_of_isIso M f
  · obtain ⟨I⟩ := nerve.nonempty_invStruct_edgeMk f
    exact (congrArg (fun e ↦ IsIso (ComposableArrows.hom (p.app (op ⦋1⦌) e : ComposableArrows D 1)))
      hH₀).mpr (nerve.isIso_hom_of_invStruct (I.map (M ≫ p)))

end InfinityCat.NerveCone
