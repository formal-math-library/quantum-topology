import Canon.InfinityCat.NerveHomotopy
import Mathlib.CategoryTheory.Limits.Cones

/-!
# Prisms over the nerve of a category

For a category `J`, the map `prismMap J m` from `nerve J ⊗ Δ[m]` to the nerve of
`Fin (m + 1) × J` sends a chain of `J` with a monotone map to `Fin (m + 1)` to the chain of
pairs.  Through it a composable pair of natural transformations `α`, `β` between functors
`J ⥤ D` gives a map `nervePrism α β` from `nerve J ⊗ Δ[2]` to the nerve of `D`, whose three
faces are the maps of `α`, of the composite of `α` and `β`, and of `β`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {J D D' : Type u} [Category.{v} J] [Category.{v} D] [Category.{v} D']

/-- The map from `nerve J ⊗ Δ[m]` to the nerve of `Fin (m + 1) × J`: an `n`-simplex of the
source is a chain `σ : Fin (n + 1) ⥤ J` with a monotone map `t : Fin (n + 1) → Fin (m + 1)`,
and it is sent to the chain `i ↦ (t i, σ i)`. -/
def prismMap (J : Type u) [Category.{v} J] (m : ℕ) :
    nerve J ⊗ Δ[m] ⟶ nerve (Fin (m + 1) × J) where
  app n := ↾fun σt ↦
    (SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor.prod' σt.1
  naturality n k φ := by
    refine ConcreteCategory.hom_ext _ _ fun σt ↦ ?_
    rfl

/-- The map of a natural transformation is the prism map followed by the nerve of the functor
of the transformation. -/
theorem nerveHomotopy_eq_prismMap {F F' : J ⥤ D} (α : F ⟶ F') :
    nerveHomotopy α = prismMap J 1 ≫ nerveMap (transformationFunctor α) :=
  rfl

/-- The prism maps are compatible with the maps between the standard simplices. -/
theorem whiskerLeft_map_prismMap (J : Type u) [Category.{v} J] {m m' : ℕ} (f : ⦋m'⦌ ⟶ ⦋m⦌) :
    (nerve J ◁ stdSimplex.map f) ≫ prismMap J m =
      prismMap J m' ≫ nerveMap ((SimplexCategory.toCat.map f).toFunctor.prod (𝟭 J)) := by
  ext n ⟨σ, t⟩
  rfl

/-- If a natural transformation `θ` becomes, after a functor `P`, constant at an object `b`,
then the map of `θ` followed by the nerve of `P` is constant at the vertex of `b`. -/
theorem nerveHomotopy_comp_nerveMap_eq_const {F F' : J ⥤ D} (θ : F ⟶ F') (P : D ⥤ D') (b : D')
    (h : transformationFunctor θ ⋙ P = (Functor.const (Fin 2 × J)).obj b) :
    nerveHomotopy θ ≫ nerveMap P = SSet.const (nerveEquiv.symm b) :=
  (congrArg (prismMap J 1 ≫ ·) ((congrArg nerveMap h).trans (nerveMap_const b))).trans
    (comp_const _ _)

/-- The functor `Fin 3 × J ⥤ D` of a composable pair of natural transformations. -/
def prismFunctor {F₀ F₁ F₂ : J ⥤ D} (α : F₀ ⟶ F₁) (β : F₁ ⟶ F₂) : Fin 3 × J ⥤ D :=
  Functor.uncurry.obj (ComposableArrows.mk₂ α β)

/-- The map `nerve J ⊗ Δ[2] ⟶ nerve D` of a composable pair of natural transformations
`α : F₀ ⟶ F₁` and `β : F₁ ⟶ F₂` of functors `J ⥤ D`: it is the nerve of `F₀`, `F₁` and `F₂`
over the three vertices of `Δ[2]`. -/
def nervePrism {F₀ F₁ F₂ : J ⥤ D} (α : F₀ ⟶ F₁) (β : F₁ ⟶ F₂) : nerve J ⊗ Δ[2] ⟶ nerve D :=
  prismMap J 2 ≫ nerveMap (prismFunctor α β)

/-- The face of the prism of `α` and `β` opposite to the vertex `2` is the map of `α`. -/
theorem δ_two_nervePrism {F₀ F₁ F₂ : J ⥤ D} (α : F₀ ⟶ F₁) (β : F₁ ⟶ F₂) :
    (nerve J ◁ stdSimplex.δ 2) ≫ nervePrism α β = nerveHomotopy α :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ nerveMap (prismFunctor α β))
      (whiskerLeft_map_prismMap J (SimplexCategory.δ 2))).trans
      ((Category.assoc _ _ _).trans (congrArg (prismMap J 1 ≫ ·)
        (congrArg (fun X : ComposableArrows (J ⥤ D) 1 => nerveMap (Functor.uncurry.obj X))
          (nerve.δ₂_mk₂_eq α β)))))

/-- The face of the prism of `α` and `β` opposite to the vertex `1` is the map of the
composite of `α` and `β`. -/
theorem δ_one_nervePrism {F₀ F₁ F₂ : J ⥤ D} (α : F₀ ⟶ F₁) (β : F₁ ⟶ F₂) :
    (nerve J ◁ stdSimplex.δ 1) ≫ nervePrism α β = nerveHomotopy (α ≫ β) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ nerveMap (prismFunctor α β))
      (whiskerLeft_map_prismMap J (SimplexCategory.δ 1))).trans
      ((Category.assoc _ _ _).trans (congrArg (prismMap J 1 ≫ ·)
        (congrArg (fun X : ComposableArrows (J ⥤ D) 1 => nerveMap (Functor.uncurry.obj X))
          (nerve.δ₁_mk₂_eq α β)))))

/-- The face of the prism of `α` and `β` opposite to the vertex `0` is the map of `β`. -/
theorem δ_zero_nervePrism {F₀ F₁ F₂ : J ⥤ D} (α : F₀ ⟶ F₁) (β : F₁ ⟶ F₂) :
    (nerve J ◁ stdSimplex.δ 0) ≫ nervePrism α β = nerveHomotopy β :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ nerveMap (prismFunctor α β))
      (whiskerLeft_map_prismMap J (SimplexCategory.δ 0))).trans
      ((Category.assoc _ _ _).trans (congrArg (prismMap J 1 ≫ ·)
        (congrArg (fun X : ComposableArrows (J ⥤ D) 1 => nerveMap (Functor.uncurry.obj X))
          (nerve.δ₀_mk₂_eq α β)))))

/-- The functor of the legs of the image of a cocone under a functor `P` is the functor of the
legs of the cocone followed by `P`. -/
theorem transformationFunctor_mapCocone {G : J ⥤ D} (c : Cocone G) (P : D ⥤ D') :
    transformationFunctor c.ι ⋙ P = transformationFunctor (P.mapCocone c).ι := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases i'
    · refine heq_of_eq ?_
      change P.map (𝟙 (G.obj j) ≫ G.map g) = 𝟙 _ ≫ (G ⋙ P).map g
      simp
    · refine heq_of_eq ?_
      change P.map (c.ι.app j ≫ 𝟙 c.pt) = P.map (c.ι.app j) ≫ 𝟙 (P.obj c.pt)
      simp
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · refine heq_of_eq ?_
      change P.map (𝟙 c.pt ≫ 𝟙 c.pt) = 𝟙 (P.obj c.pt) ≫ 𝟙 (P.obj c.pt)
      simp

/-- The nerve of a functor `P` carries the map of a cocone to the map of the image of the
cocone under `P`. -/
theorem nerveCocone_comp_nerveMap {G : J ⥤ D} (c : Cocone G) (P : D ⥤ D') :
    nerveCocone c ≫ nerveMap P = nerveCocone (P.mapCocone c) :=
  congrArg (fun X => prismMap J 1 ≫ nerveMap X) (transformationFunctor_mapCocone c P)

/-- A coface map of standard simplices sends the vertex `i` of `Δ[1]` to the vertex of `Δ[2]`
given by the coface map of the simplex category. -/
theorem stdSimplex_δ_app_obj₀Equiv_symm (a : Fin 3) (i : Fin 2) :
    (stdSimplex.δ a).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.{u}.symm i) =
      stdSimplex.obj₀Equiv.symm ((SimplexCategory.δ a).toOrderHom i) := by
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The faces of the prism `K ⊗ Δ[2]` opposite to the vertices `0` and `1` have the same end:
the copy of `K` over the vertex `2`. -/
theorem ι₁_whiskerLeft_δ_zero (K : SSet.{u}) :
    (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ (K ◁ stdSimplex.δ 0) = ι₁ ≫ (K ◁ stdSimplex.δ 1) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, whiskerLeft_snd, ι₁_snd_assoc, const_comp]
    rw [stdSimplex_δ_app_obj₀Equiv_symm, stdSimplex_δ_app_obj₀Equiv_symm]
    rfl

/-- The face of the prism `K ⊗ Δ[2]` opposite to the vertex `0` begins where the face opposite
to the vertex `2` ends: at the copy of `K` over the vertex `1`. -/
theorem ι₀_whiskerLeft_δ_zero (K : SSet.{u}) :
    (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ (K ◁ stdSimplex.δ 0) = ι₁ ≫ (K ◁ stdSimplex.δ 2) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, ι₁_snd_assoc, const_comp]
    rw [stdSimplex_δ_app_obj₀Equiv_symm, stdSimplex_δ_app_obj₀Equiv_symm]
    rfl

/-- The faces of the prism `K ⊗ Δ[2]` opposite to the vertices `2` and `1` have the same
beginning: the copy of `K` over the vertex `0`. -/
theorem ι₀_whiskerLeft_δ_two (K : SSet.{u}) :
    (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ (K ◁ stdSimplex.δ 2) = ι₀ ≫ (K ◁ stdSimplex.δ 1) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, const_comp]
    rw [stdSimplex_δ_app_obj₀Equiv_symm, stdSimplex_δ_app_obj₀Equiv_symm]
    rfl

end InfinityCat
