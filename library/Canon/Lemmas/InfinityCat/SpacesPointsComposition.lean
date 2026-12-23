import Canon.Lemmas.InfinityCat.CoherentChains
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

/-!
# Composition with the points of a simplicial set

Let `Z` be a simplicial set with one simplex in each dimension.  A simplex of maps from `X` to `T`
is the same as a natural way to send the simplices of maps from `Z` to `X` to simplices of maps
from `Z` to `T`, by composition: simplices of maps out of `Z` are simplices of the target.
In the same way a simplex of maps out of a product `W ⊗ X` is a natural family over `W` of
simplices of maps out of `X`, by composition with the sections.

## Main results

* `SSet.existsUnique_sComp_points`, `SSet.existsUnique_sComp_pairs`
-/

universe v

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite CoherentNerve

namespace SSet

variable {Z X T : SSet.{v}} [∀ c, Unique (Z.obj c)]

/-- The simplex of maps out of `Z` with a given value. -/
def pointSimplex {d : SimplexCategoryᵒᵖ} (x : X.obj d) : (sHom Z X).obj d where
  app c θ := ↾fun _ => X.map θ x
  naturality {c c'} g θ := by
    ext z
    exact (ConcreteCategory.congr_hom (X.map_comp θ g) x)

omit [∀ c, Unique (Z.obj c)] in
theorem pointSimplex_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : X.obj d) :
    (sHom Z X).map θ (pointSimplex x) = pointSimplex (X.map θ x) := by
  refine Functor.functorHom_ext fun c g => ?_
  ext z
  exact (ConcreteCategory.congr_hom (X.map_comp θ g) x)

/-- The value of a simplex of maps out of `Z`. -/
def pointValue {d : SimplexCategoryᵒᵖ} (w : (sHom Z X).obj d) : X.obj d :=
  w.app d (𝟙 d) default

theorem pointSimplex_pointValue {d : SimplexCategoryᵒᵖ} (w : (sHom Z X).obj d) :
    pointSimplex (pointValue w) = w := by
  refine Functor.functorHom_ext fun c g => ?_
  ext z
  have h := ConcreteCategory.congr_hom (w.naturality g (𝟙 d)) (default : Z.obj d)
  refine h.symm.trans ?_
  change w.app c (𝟙 d ≫ g) (Z.map g default) = w.app c g z
  rw [Category.id_comp, Subsingleton.elim (Z.map g default) z]

theorem pointValue_pointSimplex {d : SimplexCategoryᵒᵖ} (x : X.obj d) :
    pointValue (pointSimplex (Z := Z) x) = x :=
  X.map_id_apply _ x

/-- A natural family of maps from the simplices of maps `Z ⟶ X` to those of maps `Z ⟶ T` is the
composition with exactly one simplex of maps `X ⟶ T`. -/
theorem existsUnique_sComp_points {d : SimplexCategoryᵒᵖ}
    (ψ : ∀ (c : SimplexCategoryᵒᵖ), (d ⟶ c) → (sHom Z X).obj c → (sHom Z T).obj c)
    (hψ : ∀ (c c' : SimplexCategoryᵒᵖ) (θ : d ⟶ c) (g : c ⟶ c') (w : (sHom Z X).obj c),
      ψ c' (θ ≫ g) ((sHom Z X).map g w) = (sHom Z T).map g (ψ c θ w)) :
    ∃! f : (sHom X T).obj d,
      ∀ (c : SimplexCategoryᵒᵖ) (θ : d ⟶ c) (w : (sHom Z X).obj c),
        sComp w ((sHom X T).map θ f) = ψ c θ w := by
  have hc : ∀ (f : (sHom X T).obj d) (c : SimplexCategoryᵒᵖ) (θ : d ⟶ c)
      (w : (sHom Z X).obj c),
      pointValue (sComp w ((sHom X T).map θ f)) = f.app c θ (pointValue w) := fun f c θ w => by
    change f.app c (θ ≫ 𝟙 c) (w.app c (𝟙 c) default) = _
    rw [Category.comp_id]
    rfl
  let f : (sHom X T).obj d :=
    { app := fun c θ => ↾fun x => pointValue (ψ c θ (pointSimplex x))
      naturality := fun {c c'} g θ => by
        ext x
        change pointValue (ψ c' (θ ≫ g) (pointSimplex (X.map g x))) =
          T.map g (pointValue (ψ c θ (pointSimplex x)))
        rw [← pointSimplex_map, hψ]
        conv_lhs => rw [← pointSimplex_pointValue (ψ c θ (pointSimplex x)), pointSimplex_map,
          pointValue_pointSimplex] }
  refine ⟨f, fun c θ w => ?_, fun f' hf' => ?_⟩
  · rw [← pointSimplex_pointValue (sComp w _), hc]
    change pointSimplex (pointValue (ψ c θ (pointSimplex (pointValue w)))) = _
    rw [pointSimplex_pointValue, pointSimplex_pointValue]
  · refine Functor.functorHom_ext fun c θ => ?_
    ext x
    refine Eq.trans ?_ (congrArg pointValue (hf' c θ (pointSimplex x)))
    rw [hc, pointValue_pointSimplex]
    rfl

omit [∀ c, Unique (Z.obj c)]

variable {W : SSet.{v}}

/-- The simplex of sections of a product at a simplex of the first factor. -/
def pairSimplex (X : SSet.{v}) {d : SimplexCategoryᵒᵖ} (w : W.obj d) :
    (sHom X (W ⊗ X)).obj d where
  app c θ := ↾fun x => (W.map θ w, x)
  naturality {c c'} g θ := by
    ext x
    refine Prod.ext ?_ rfl
    exact ConcreteCategory.congr_hom (W.map_comp θ g) w

theorem pairSimplex_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (w : W.obj d) :
    (sHom X (W ⊗ X)).map θ (pairSimplex X w) = pairSimplex X (W.map θ w) := by
  refine Functor.functorHom_ext fun c g => ?_
  ext x
  refine Prod.ext ?_ rfl
  exact ConcreteCategory.congr_hom (W.map_comp θ g) w

/-- The sections as a family of maps into a product. -/
def pairSections (W X : SSet.{v}) : W ⟶ sHom X (W ⊗ X) where
  app _ := ↾fun w => pairSimplex X w
  naturality _ _ θ := by
    ext w
    exact (pairSimplex_map θ w).symm

/-- A natural family over `W` of simplices of maps out of `X` is the composition with exactly one
simplex of maps out of `W ⊗ X`. -/
theorem existsUnique_sComp_pairs {d : SimplexCategoryᵒᵖ}
    (ψ : ∀ (c : SimplexCategoryᵒᵖ), (d ⟶ c) → W.obj c → (sHom X T).obj c)
    (hψ : ∀ (c c' : SimplexCategoryᵒᵖ) (θ : d ⟶ c) (g : c ⟶ c') (w : W.obj c),
      ψ c' (θ ≫ g) (W.map g w) = (sHom X T).map g (ψ c θ w)) :
    ∃! f : (sHom (W ⊗ X) T).obj d,
      ∀ (c : SimplexCategoryᵒᵖ) (θ : d ⟶ c) (w : W.obj c),
        sComp ((pairSections W X).app c w) ((sHom (W ⊗ X) T).map θ f) = ψ c θ w := by
  let f : (sHom (W ⊗ X) T).obj d :=
    { app := fun c θ => ↾fun p => (ψ c θ p.1).app c (𝟙 c) p.2
      naturality := fun {c c'} g θ => by
        ext p
        change (ψ c' (θ ≫ g) (W.map g p.1)).app c' (𝟙 c') (X.map g p.2) =
          T.map g ((ψ c θ p.1).app c (𝟙 c) p.2)
        rw [hψ]
        refine Eq.trans ?_ (ConcreteCategory.congr_hom ((ψ c θ p.1).naturality g (𝟙 c)) p.2)
        change (ψ c θ p.1).app c' (g ≫ 𝟙 c') _ = (ψ c θ p.1).app c' (𝟙 c ≫ g) _
        rw [Category.comp_id, Category.id_comp]
        rfl }
  refine ⟨f, fun c θ w => ?_, fun f' hf' => ?_⟩
  · refine Functor.functorHom_ext fun c' g => ?_
    ext x
    change (ψ c' (θ ≫ g) (W.map g w)).app c' (𝟙 c') x = (ψ c θ w).app c' g x
    rw [hψ]
    change (ψ c θ w).app c' (g ≫ 𝟙 c') x = _
    rw [Category.comp_id]
  · refine Functor.functorHom_ext fun c θ => ?_
    ext p
    change _ = (ψ c θ p.1).app c (𝟙 c) p.2
    rw [← hf' c θ p.1]
    change f'.app c θ p = f'.app c (θ ≫ 𝟙 c) (W.map (𝟙 c) p.1, p.2)
    rw [Category.comp_id, W.map_id_apply]
    rfl

end SSet
