import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Classification
import Canon.Lemmas.InfinityCat.FunctorColimit
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex

/-!
# Maps from a product of two simplices to a nerve

These maps are the functors on the grid. So a chain of natural transformations between chains of
arrows of a category is a simplex of the simplicial set of maps from a simplex to the nerve, and the
components of the transformations lie in a class of arrows when the values of this simplex at the
vertices are chains of arrows in the class.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace Published3.NerveGrid

section WideSubcategory

variable {J : Type} [SmallCategory J] {D : Type*} [Category* D] {P : MorphismProperty D}
  [P.IsMultiplicative]

/-- A functor whose arrows lie in `P`, as a functor to the wide subcategory. -/
def liftWide (F : J ⥤ D) (h : ∀ ⦃i j : J⦄ (f : i ⟶ j), P (F.map f)) : J ⥤ WideSubcategory P where
  obj j := ⟨F.obj j⟩
  map f := ⟨F.map f, h f⟩

theorem exists_comp_inclusion_eq_iff {F : J ⥤ D} :
    (∃ G : J ⥤ WideSubcategory P, G ⋙ wideSubcategoryInclusion P = F) ↔
      ∀ ⦃i j : J⦄ (f : i ⟶ j), P (F.map f) :=
  ⟨by rintro ⟨G, rfl⟩ i j f; exact (G.map f).property, fun h => ⟨liftWide F h, rfl⟩⟩

theorem comp_inclusion_injective :
    Function.Injective fun F : J ⥤ WideSubcategory P => F ⋙ wideSubcategoryInclusion P := by
  intro F F' h
  have h' : ∀ G : J ⥤ D, F ⋙ wideSubcategoryInclusion P = G → ∀ hG, F = liftWide G hG := by
    rintro _ rfl _
    rfl
  exact h' _ h fun _ _ f => (F'.map f).property

end WideSubcategory

variable {C : Type u} [SmallCategory C]

/-- The poset of the grid, as a product of categories. -/
def gridFunctor (m l : ℕ) : ULift.{u} (Fin (m + 1) × Fin (l + 1)) ⥤ Fin (m + 1) × Fin (l + 1) where
  obj x := x.down
  map f := (homOfLE f.le.1, homOfLE f.le.2)

/-- The inverse of `gridFunctor`. -/
def gridInverse (m l : ℕ) : Fin (m + 1) × Fin (l + 1) ⥤ ULift.{u} (Fin (m + 1) × Fin (l + 1)) where
  obj x := ⟨x⟩
  map f := homOfLE ⟨f.1.le, f.2.le⟩

/-- The maps from the product of two simplices to the nerve are the functors on the grid. -/
def gridEquiv (m l : ℕ) : (Fin (l + 1) ⥤ Fin (m + 1) ⥤ C) ≃ (Δ[m] ⊗ Δ[l] ⟶ nerve C) :=
  calc
    _ ≃ (Fin (m + 1) × Fin (l + 1) ⥤ C) := Functor.curryingFlipEquiv
    _ ≃ (ULift.{u} (Fin (m + 1) × Fin (l + 1)) ⥤ C) :=
      ⟨fun F => gridFunctor m l ⋙ F, fun F => gridInverse m l ⋙ F, fun _ => rfl, fun _ => rfl⟩
    _ ≃ (nerve (ULift.{u} (Fin (m + 1) × Fin (l + 1))) ⟶ nerve C) :=
      (Functor.equivCatHom _ C).trans nerveFunctor.fullyfaithful.homEquiv
    _ ≃ _ := (prodStdSimplex.isoNerve m l).symm.homFromEquiv

theorem evalAt_curry_gridEquiv {m l : ℕ} (F : Fin (l + 1) ⥤ Fin (m + 1) ⥤ C)
    (a : (Δ[m] : SSet.{u}) _⦋0⦌) :
    (evalAt (nerve C) a).app (op ⦋l⦌) (yonedaEquiv (curry (gridEquiv m l F))) =
      F ⋙ (evaluation _ C).obj (stdSimplex.obj₀Equiv a) := by
  rw [← yonedaEquiv_comp, InfinityCat.comp_evalAt, uncurry_curry]
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (· ≫ (F.map f).app _) ((F.obj i).map_id _)).trans (Category.id_comp _)

variable (W : MorphismProperty C) [W.IsMultiplicative]

/-- The value of a chain of transformations between chains of arrows at the vertices of the simplex.
-/
def evalChain (m : SimplexCategoryᵒᵖ) :
    SSet.stdSimplex.{u}.obj m.unop ⊗ W.nerveClassificationDiagram.obj m ⟶ nerve C where
  app _ := ↾fun p => ((SimplexCategory.toCat.map (stdSimplex.objEquiv p.1)).toFunctor.prod'
    (p.2 ⋙ wideSubcategoryInclusion _)) ⋙ evaluationUncurried _ _
  naturality _ _ _ := by
    ext p
    rfl

theorem map_comp_curry_evalChain {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') :
    W.nerveClassificationDiagram.map θ ≫ curry (evalChain W m') =
      curry (evalChain W m) ≫
        (MonoidalClosed.pre (SSet.stdSimplex.{u}.map θ.unop)).app (nerve C) := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app, uncurry_curry]
  ext l p
  rfl

theorem curry_evalChain_app {m l : ℕ} (τ : (W.nerveClassificationDiagram.obj (op ⦋m⦌)) _⦋l⦌) :
    (curry (evalChain W (op ⦋m⦌))).app (op ⦋l⦌) τ =
      yonedaEquiv (curry (gridEquiv m l (τ ⋙ wideSubcategoryInclusion _))) := by
  have h : Δ[m] ◁ yonedaEquiv.symm τ ≫ evalChain W (op ⦋m⦌) =
      gridEquiv m l (τ ⋙ wideSubcategoryInclusion _) := rfl
  rw [← h, curry_natural_left, yonedaEquiv_comp, Equiv.apply_symm_apply]

instance mono_curry_evalChain (m : SimplexCategoryᵒᵖ) : Mono (curry (evalChain W m)) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun l => (mono_iff_injective _).2 fun τ τ' h => ?_
  have h' := (curry_evalChain_app W (m := m.unop.len) (l := l.unop.len) τ).symm.trans
    (h.trans (curry_evalChain_app W (m := m.unop.len) (l := l.unop.len) τ'))
  exact comp_inclusion_injective
    ((gridEquiv _ _).injective (curry_injective (yonedaEquiv.injective h')))

/-- The simplices that chains of transformations in `W` give are those whose values at the vertices
are chains of arrows in `W`. -/
theorem mem_range_curry_evalChain {m l : ℕ} {s : ((ihom Δ[m]).obj (nerve C)) _⦋l⦌} :
    s ∈ (Subcomplex.range (curry (evalChain W (op ⦋m⦌)))).obj (op ⦋l⦌) ↔
      ∀ a : (Δ[m] : SSet.{u}) _⦋0⦌, (evalAt (nerve C) a).app (op ⦋l⦌) s ∈
        (Subcomplex.range (nerveMap (wideSubcategoryInclusion W))).obj (op ⦋l⦌) := by
  obtain ⟨F, rfl⟩ : ∃ F, SSet.yonedaEquiv (curry (gridEquiv (C := C) m l F)) = s :=
    ⟨(gridEquiv m l).symm (uncurry (SSet.yonedaEquiv.symm s)), by
      rw [Equiv.apply_symm_apply, curry_uncurry, Equiv.apply_symm_apply]⟩
  constructor
  · rintro ⟨τ, hτ⟩ a
    rw [curry_evalChain_app] at hτ
    obtain rfl := (gridEquiv _ _).injective (curry_injective (yonedaEquiv.injective hτ))
    rw [evalAt_curry_gridEquiv]
    exact exists_comp_inclusion_eq_iff.2 fun i j f => (τ.map f).property _
  · intro h
    have h' : ∀ ⦃i j : Fin (l + 1)⦄ (f : i ⟶ j), W.functorCategory _ (F.map f) := fun i j f a => by
      have := h (stdSimplex.obj₀Equiv.symm a)
      rw [evalAt_curry_gridEquiv, Equiv.apply_symm_apply] at this
      exact exists_comp_inclusion_eq_iff.1 this f
    exact ⟨liftWide F h', curry_evalChain_app W _⟩

end Published3.NerveGrid

end
