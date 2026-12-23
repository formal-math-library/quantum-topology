/-
Maps of homotopy colimits.
-/
import Canon.Lemmas.StatementNotions.HomotopyColimit.Vertex

/-!
# Maps of homotopy colimits

A monotone map of the indices and a natural transformation of the diagrams give a chain map of the
homotopy colimits.

## Main definitions

* `FurtherNotions.HomotopyColimit.hocolimMap f α`: the chain map.

## Main results

* `FurtherNotions.HomotopyColimit.hocolimMap_id`, `FurtherNotions.HomotopyColimit.hocolimMap_comp`.
* `FurtherNotions.HomotopyColimit.ι_hocolimMap`: the map on the summands.
-/

open CategoryTheory Limits ChainFactorization

universe v u

noncomputable section

namespace FurtherNotions.HomotopyColimit

variable {P P' P'' : Type} [Preorder P] [Preorder P'] [Preorder P'']

section Simplicial

variable {A : Type u} [Category.{v} A] [∀ J : Type, HasColimitsOfShape (Discrete J) A]
  {F : P ⥤ A} {F' : P' ⥤ A} {F'' : P'' ⥤ A}

/-- The map of the simplicial objects of sequences. -/
def sequenceMap (f : P →o P') (α : F ⟶ f.monotone.functor ⋙ F') :
    sequenceObject F ⟶ sequenceObject F' where
  app n := Sigma.desc fun σ : Fin (n.unop.len + 1) →o P => α.app (σ 0) ≫
    Sigma.ι (fun τ : Fin (n.unop.len + 1) →o P' => F'.obj (τ 0)) (f.comp σ)
  naturality n n' θ := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    dsimp only [sequenceObject]
    erw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc, Category.assoc, Sigma.ι_desc,
      Sigma.ι_desc]
    exact α.naturality_assoc _ _

theorem ι_sequenceMap (f : P →o P') (α : F ⟶ f.monotone.functor ⋙ F') {m : ℕ}
    (σ : Fin (m + 1) →o P) :
    Sigma.ι (fun τ : Fin (m + 1) →o P => F.obj (τ 0)) σ ≫
        (sequenceMap f α).app (.op (SimplexCategory.mk m)) =
      α.app (σ 0) ≫ Sigma.ι (fun τ : Fin (m + 1) →o P' => F'.obj (τ 0)) (f.comp σ) :=
  Sigma.ι_desc _ _

theorem sequenceMap_id (α : F ⟶ (OrderHom.id : P →o P).monotone.functor ⋙ F)
    (h : ∀ x, α.app x = 𝟙 _) : sequenceMap OrderHom.id α = 𝟙 _ := by
  ext n : 2
  refine Sigma.hom_ext _ _ fun σ => (ι_sequenceMap _ _ σ).trans ?_
  rw [h]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem sequenceMap_comp (f : P →o P') (α : F ⟶ f.monotone.functor ⋙ F') (g : P' →o P'')
    (β : F' ⟶ g.monotone.functor ⋙ F'') (γ : F ⟶ (g.comp f).monotone.functor ⋙ F'')
    (h : ∀ x, γ.app x = α.app x ≫ β.app (f x)) :
    sequenceMap (g.comp f) γ = sequenceMap f α ≫ sequenceMap g β := by
  ext n : 2
  refine Sigma.hom_ext _ _ fun σ => (ι_sequenceMap _ _ σ).trans ?_
  rw [h]
  refine .symm ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (ι_sequenceMap f α σ)).trans ?_))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ι_sequenceMap g β (f.comp σ))).trans ?_)
  exact (Category.assoc _ _ _).symm

end Simplicial

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [∀ J : Type, HasColimitsOfShape (Discrete J) C] {F : P ⥤ ChainComplex C ℕ}
  {F' : P' ⥤ ChainComplex C ℕ} {F'' : P'' ⥤ ChainComplex C ℕ}

/-- The map of the homotopy colimits that a map of the simplicial objects of sequences gives. -/
def totalMap (φ : sequenceObject F ⟶ sequenceObject F') : hocolim F ⟶ hocolim F' :=
  HomologicalComplex₂.total.map ((HomologicalComplex₂.flipFunctor C _ _).map
    ((AlgebraicTopology.alternatingFaceMapComplex _).map φ)) (ComplexShape.down ℕ)

theorem totalMap_id : totalMap (𝟙 (sequenceObject F)) = 𝟙 (hocolim F) :=
  (congrArg (fun φ => HomologicalComplex₂.total.map φ (ComplexShape.down ℕ))
    ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans
      (CategoryTheory.Functor.map_id _ _))).trans (HomologicalComplex₂.total.map_id _ _)

theorem totalMap_comp (φ : sequenceObject F ⟶ sequenceObject F')
    (ψ : sequenceObject F' ⟶ sequenceObject F'') :
    totalMap (φ ≫ ψ) = totalMap φ ≫ totalMap ψ :=
  (congrArg (fun φ => HomologicalComplex₂.total.map φ (ComplexShape.down ℕ))
    ((congrArg _ (CategoryTheory.Functor.map_comp _ _ _)).trans
      (CategoryTheory.Functor.map_comp _ _ _))).trans (HomologicalComplex₂.total.map_comp _ _ _)

/-- The **map of the homotopy colimits**. -/
def hocolimMap (f : P →o P') (α : F ⟶ f.monotone.functor ⋙ F') : hocolim F ⟶ hocolim F' :=
  totalMap (sequenceMap f α)

/-- The map of the homotopy colimits for equal maps of the indices. -/
theorem hocolimMap_congr {f f' : P →o P'} (e : f = f') {α : F ⟶ f.monotone.functor ⋙ F'}
    {α' : F ⟶ f'.monotone.functor ⋙ F'}
    (h : ∀ x, α.app x ≫ eqToHom (congrArg F'.obj congr($e x)) = α'.app x) :
    hocolimMap f α = hocolimMap f' α' := by
  subst e
  obtain rfl : α = α' := by
    ext x : 2
    exact (Category.comp_id _).symm.trans (h x)
  rfl

theorem hocolimMap_id (α : F ⟶ (OrderHom.id : P →o P).monotone.functor ⋙ F)
    (h : ∀ x, α.app x = 𝟙 _) : hocolimMap OrderHom.id α = 𝟙 _ :=
  (congrArg totalMap (sequenceMap_id α h)).trans totalMap_id

theorem hocolimMap_comp (f : P →o P') (α : F ⟶ f.monotone.functor ⋙ F') (g : P' →o P'')
    (β : F' ⟶ g.monotone.functor ⋙ F'') (γ : F ⟶ (g.comp f).monotone.functor ⋙ F'')
    (h : ∀ x, γ.app x = α.app x ≫ β.app (f x)) :
    hocolimMap (g.comp f) γ = hocolimMap f α ≫ hocolimMap g β :=
  (congrArg totalMap (sequenceMap_comp f α g β γ h)).trans (totalMap_comp _ _)

/-- The map on a summand. -/
theorem ι_hocolimMap (f : P →o P') (α : F ⟶ f.monotone.functor ⋙ F') {m : ℕ}
    (σ : Fin (m + 1) →o P) (q : ℕ) {n : ℕ} (h : q + m = n) :
    hocolim.ι F σ q h ≫ (hocolimMap f α).f n =
      (α.app (σ 0)).f q ≫ hocolim.ι F' (f.comp σ) q h := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun t => (Sigma.ι (fun τ : Fin (m + 1) →o P => F.obj (τ 0)) σ).f q ≫ t)
    (HomologicalComplex₂.ιTotal_map _ _ _ _ _ _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) congr(HomologicalComplex.Hom.f $(ι_sequenceMap f α σ) q)).trans
    (Category.assoc _ _ _)

/-- The map on the objects of the diagram. -/
theorem vertex_hocolimMap (f : P →o P') (α : F ⟶ f.monotone.functor ⋙ F') (x : P) :
    hocolim.vertex F x ≫ hocolimMap f α = α.app x ≫ hocolim.vertex F' (f x) := by
  ext q : 1
  exact ι_hocolimMap f α (hocolim.point x) q rfl

end FurtherNotions.HomotopyColimit

end
