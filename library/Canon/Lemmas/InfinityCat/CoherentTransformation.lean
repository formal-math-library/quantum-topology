import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.CoherentRetract
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Natural transformations of simplicial functors on coherent nerves

Two simplicial functors `F₀`, `F₁` and morphisms `η X : F₀ X ⟶ F₁ X` that commute with all
simplices of the mapping objects give a homotopy between the maps of coherent nerves of `F₀`
and `F₁`, whose edge at an object `X` is that of `η X`.

## Main definitions and results

* `CoherentNerve.transformation`, with `ι₀_comp_transformation`, `ι₁_comp_transformation` and
  `transformation_app_edge`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] {F₀ F₁ : EnrichedFunctor SSet.{v} C D}
  (η : ∀ X : C, F₀.obj X ⟶ F₁.obj X)

/-- Morphisms between the values of two simplicial functors commute with the simplices of the
mapping objects. -/
def IsNatural : Prop :=
  ∀ (X Y : C) (d : SimplexCategoryᵒᵖ) (x : (sHom X Y).obj d),
    sComp (constSimplex (η X) d) ((F₁.map X Y).app d x) =
      sComp ((F₀.map X Y).app d x) (constSimplex (η Y) d)

/-- The values of two functors at the two ends. -/
def endValue (F₀ F₁ : EnrichedFunctor SSet.{v} C D) (s : Fin 2) (X : C) : D :=
  match s with
  | 0 => F₀.obj X
  | 1 => F₁.obj X

/-- The value of a simplex of a mapping object between two ends: that of `F₀`, that of `F₁`,
or the composite of that of `F₀` with `η`. -/
noncomputable def endApp (s t : Fin 2) (h : s ≤ t) {X Y : C} {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) : (sHom (endValue F₀ F₁ s X) (endValue F₀ F₁ t Y)).obj d :=
  match s, t, h with
  | 0, 0, _ => (F₀.map X Y).app d x
  | 0, 1, _ => sComp ((F₀.map X Y).app d x) (constSimplex (η Y) d)
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => (F₁.map X Y).app d x

/-- The values between ends commute with the simplicial operators. -/
theorem endApp_map (s t : Fin 2) (h : s ≤ t) {X Y : C} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : (sHom X Y).obj d) :
    endApp η s t h ((sHom X Y).map θ x) =
      (sHom (endValue F₀ F₁ s X) (endValue F₀ F₁ t Y)).map θ (endApp η s t h x) := by
  fin_cases s <;> fin_cases t
  · exact NatTrans.naturality_apply (F₀.map X Y) θ x
  · exact (congrArg₂ sComp (NatTrans.naturality_apply (F₀.map X Y) θ x)
      (map_constSimplex (η Y) θ).symm).trans (sComp_map θ _ _).symm
  · exact absurd h (by decide)
  · exact NatTrans.naturality_apply (F₁.map X Y) θ x

/-- The values between ends preserve the identity simplices. -/
theorem endApp_sId (s : Fin 2) (X : C) (d : SimplexCategoryᵒᵖ) :
    endApp η s s le_rfl (sId X d) = sId (endValue F₀ F₁ s X) d := by
  fin_cases s
  · exact congrArg (fun φ => φ.app d PUnit.unit) (F₀.map_id X)
  · exact congrArg (fun φ => φ.app d PUnit.unit) (F₁.map_id X)

/-- The values between ends commute with composition. -/
theorem endApp_sComp (hη : IsNatural η) (r s t : Fin 2) (hrs : r ≤ s) (hst : s ≤ t)
    {X Y Z : C} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) (y : (sHom Y Z).obj d) :
    endApp η r t (hrs.trans hst) (sComp x y) = sComp (endApp η r s hrs x) (endApp η s t hst y) := by
  fin_cases r <;> fin_cases s <;> fin_cases t <;>
    first
    | exact absurd hrs (by decide)
    | exact absurd hst (by decide)
    | exact map_app_sComp F₀ x y
    | exact map_app_sComp F₁ x y
    | skip
  · exact (congrArg (fun z => sComp z (constSimplex (η Z) d)) (map_app_sComp F₀ x y)).trans
      (sComp_assoc _ _ _)
  · exact (congrArg (fun z => sComp z (constSimplex (η Z) d)) (map_app_sComp F₀ x y)).trans
      ((sComp_assoc _ _ _).trans ((congrArg (sComp _) (hη Y Z d y).symm).trans
        (sComp_assoc _ _ _).symm))

variable (hη : IsNatural η)

/-- The simplex of the homotopy over a simplex of the coherent nerve and a simplex of the
interval. -/
noncomputable def transformationDiagram {m : ℕ}
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1)))) C)
    (τ : Fin (m + 1) →o Fin 2) :
    Diagram fun i : ULift.{v} (Fin (m + 1)) => endValue F₀ F₁ (τ i.down) (S.obj ⟨i⟩) where
  app i j d s :=
    endApp η (τ i.down) (τ j.down) (τ.monotone (Chains.le_of_chain s : i ≤ j))
      ((S.map ⟨i⟩ ⟨j⟩).app d s)
  app_map i j d d' θ s := by
    rw [NatTrans.naturality_apply (S.map ⟨i⟩ ⟨j⟩) θ s, endApp_map]
  app_id i d := by
    rw [map_app_chainsId S i d]
    exact endApp_sId η _ _ _
  app_comp i j k d s t := by
    rw [map_app_chainsComp S s t]
    exact endApp_sComp η hη _ _ _ (τ.monotone (Chains.le_of_chain s : i ≤ j))
      (τ.monotone (Chains.le_of_chain t : j ≤ k)) _ _

/-- The homotopy of maps of coherent nerves given by a natural family of morphisms. -/
noncomputable def transformation : SimplicialNerve C ⊗ Δ[1] ⟶ SimplicialNerve D where
  app d := ↾fun q => (transformationDiagram η hη q.1 (stdSimplex.asOrderHom q.2)).toFunctor
  naturality d d' g := by
    ext q
    exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

/-- The homotopy starts at the map of the first functor. -/
theorem ι₀_comp_transformation : ι₀ ≫ transformation η hη = mapOfEnriched F₀ := by
  ext d S
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

/-- The homotopy ends at the map of the second functor. -/
theorem ι₁_comp_transformation : ι₁ ≫ transformation η hη = mapOfEnriched F₁ := by
  ext d S
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

/-- The edge of the homotopy at an object is that of its morphism. -/
theorem transformation_app_edge
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C) :
    (transformation η hη).app (op ⦋1⦌)
        ((SimplicialNerve C).σ 0 (S : (SimplicialNerve C) _⦋0⦌), stdSimplex.objMk₁ 1) =
      (ofNerve D).app (op ⦋1⦌) (ComposableArrows.mk₁ (η (S.obj ⟨⟨0⟩⟩))) := by
  let T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) D :=
    (transformation η hη).app (op ⦋1⦌)
      ((SimplicialNerve C).σ 0 (S : (SimplicialNerve C) _⦋0⦌), stdSimplex.objMk₁ 1)
  have hT : (underlying T).map
      (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
      η (S.obj ⟨⟨0⟩⟩) := by
    rw [underlying_map]
    refine (homEquiv' _ _).symm_apply_eq.2 (((constSimplex_zero _).symm.trans ?_).symm)
    have hx : ∀ s : (Chains (ULift.up.{v} (0 : Fin 1)) (ULift.up 0)).obj (op ⦋0⦌),
        (S.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app _ s = sId (S.obj ⟨⟨0⟩⟩) _ := fun s => by
      rw [Chains.eq_id s]
      exact map_app_chainsId S _ _
    refine Eq.symm ?_
    change sComp ((F₀.map (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨0⟩⟩)).app _ ((S.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app _ _))
      (constSimplex (η (S.obj ⟨⟨0⟩⟩)) (op ⦋0⦌)) = _
    refine (congrArg (fun z => sComp ((F₀.map _ _).app _ z)
      (constSimplex (η (S.obj ⟨⟨0⟩⟩)) (op ⦋0⦌))) (hx _)).trans ?_
    refine (congrArg (fun z => sComp z _) (endApp_sId η 0 _ _)).trans (sId_comp _)
  exact (eq_ofOrderFunctor_mk₁ T).trans
    (congrArg (fun f => ofOrderFunctor (C := D) (down.{v} 1 ⋙ ComposableArrows.mk₁ f)) hT)

end CoherentNerve
