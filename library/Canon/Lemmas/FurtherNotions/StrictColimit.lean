import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpacesColimit

/-!
# Strict cocones of Kan complexes that are colimit cocones

A cocone `c` of Kan complexes over a small category `A` gives a map out of the formula of Bousfield
and Kan. If it is a weak equivalence, then the nerve of `c`, read in the coherent nerve of Kan
complexes, is a colimit cocone in the infinity-category of spaces. The nerve of `A` may be replaced
by that of a category `J` of a larger universe that is isomorphic to `A`.

## Main definitions

* `FurtherNotions.StrictColimit.coconeLabelling`: the labelling of the chains of `A` by the legs of `c`.

## Main results

* `FurtherNotions.StrictColimit.lowerNerve_cylinder`: the strict cocone of this labelling is the nerve
  of `c`.
* `FurtherNotions.StrictColimit.isColimitCocone_nerveCocone`
-/

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite CoherentNerve
  InfinityCat Limits

noncomputable section

universe v u

namespace FurtherNotions.StrictColimit

variable {A : Type} [Category.{v} A] {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {G : A ⥤ C}

/-- The labelling of the nerve by the legs of a cocone. -/
def coconeLabelling (c : Cocone G) : PointsLabelling G c.pt (nerve A) where
  chain x := x
  chain_map _ _ := rfl
  point {d} x := constSimplex (c.ι.app ((x : ComposableArrows A d.unop.len).obj 0)) d
  map_point {d d'} θ x h := by
    rw [map_constSimplex, sComp_constSimplex]
    exact congrArg (constSimplex · d') (c.w _).symm

variable {J : Type u} [Category.{v} J] (F : J ⥤ A)

/-- Chains along a functor to a category in a smaller universe. -/
def lowerNerve : nerve J ⟶ SSet.uliftFunctor.{u, v}.obj (nerve A) where
  app d := ↾fun x => ⟨(x : ComposableArrows J d.unop.len) ⋙ F⟩
  naturality _ _ _ := rfl

/-- A map with its ends. -/
abbrev Total (C : Type u) [Category.{v} C] : Type _ :=
  Σ X Y : C, X ⟶ Y

section Transformation

variable {H H' : J ⥤ C} (α : H ⟶ H') {a b : J} (f : a ⟶ b)

omit [SimplicialCategory C]

/-- A transformation over the vertex `0` of the interval is its source. -/
theorem sigma_transformation_zero {ε ε' : Fin 2} (g : ε ⟶ ε') (h : ε' = 0) :
    (⟨_, _, (transformationFunctor α).map ((g, f) : (ε, a) ⟶ (ε', b))⟩ : Total C) =
      ⟨_, _, H.map f⟩ := by
  obtain rfl := h
  obtain rfl : ε = 0 := le_antisymm (leOfHom g) (Fin.zero_le _)
  exact congrArg (fun w => (⟨_, _, w⟩ : Total C)) (Category.id_comp (H.map f))

/-- A transformation across the interval. -/
theorem sigma_transformation_cross {ε ε' : Fin 2} (g : ε ⟶ ε') (h : ε = 0) (h' : ε' = 1) :
    (⟨_, _, (transformationFunctor α).map ((g, f) : (ε, a) ⟶ (ε', b))⟩ : Total C) =
      ⟨_, _, α.app a ≫ H'.map f⟩ := by
  obtain rfl := h
  obtain rfl := h'
  rfl

/-- A transformation over the vertex `1` of the interval is its target. -/
theorem sigma_transformation_one {ε ε' : Fin 2} (g : ε ⟶ ε') (h : ε = 1) :
    (⟨_, _, (transformationFunctor α).map ((g, f) : (ε, a) ⟶ (ε', b))⟩ : Total C) =
      ⟨_, _, H'.map f⟩ := by
  obtain rfl := h
  obtain rfl : ε' = 1 := le_antisymm (Fin.le_last _) (leOfHom g)
  exact congrArg (fun w => (⟨_, _, w⟩ : Total C)) (Category.id_comp (H'.map f))

end Transformation

/-- Equal maps have equal constant simplices. -/
theorem sigma_constSimplex_congr {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : (⟨X, Y, f⟩ : Total C) = ⟨X', Y', f'⟩) (d : SimplexCategoryᵒᵖ) :
    (⟨X, Y, constSimplex f d⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X', Y', constSimplex f' d⟩ :=
  congrArg (fun t : Total C => (⟨t.1, t.2.1, constSimplex t.2.2 d⟩ : Σ X Y : C, (sHom X Y).obj d)) h

/-- The strict cocone of the labelling by the legs of a cocone is the nerve of the cocone. -/
theorem lowerNerve_cylinder (c : Cocone G) :
    lowerNerve F ▷ Δ[1] ≫ (coconeLabelling c).toStrictCocone.cylinder =
      nerveCocone (c.whisker F) ≫ ofNerve C := by
  rw [PointsLabelling.cylinder_toStrictCocone]
  ext e ⟨x, t⟩
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d s => ?_
  let P' := (coconeLabelling c).comap (CartesianMonoidalCategory.fst (nerve A) Δ[1])
  let τ := CartesianMonoidalCategory.snd (nerve A) Δ[1]
  let σ : (nerve A ⊗ Δ[1] : SSet.{v}).obj e :=
    ((x : ComposableArrows J e.unop.len) ⋙ F,
      SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t))
  let y : ComposableArrows C e.unop.len :=
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor.prod'
      (x : ComposableArrows J e.unop.len) ⋙ transformationFunctor (c.whisker F).ι
  have hij : i.down ≤ j.down := ULift.down_le.2 (SimplicialThickening.Path.le (s.obj 0))
  change (⟨((P'.nerveMap τ).app e ⟨σ⟩).obj ⟨i⟩, ((P'.nerveMap τ).app e ⟨σ⟩).obj ⟨j⟩,
      (((P'.nerveMap τ).app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
    ⟨y.obj i.down, y.obj j.down, constSimplex (y.map (homOfLE hij)) d⟩
  rcases Fin.exists_fin_two.1 ⟨thr τ σ j, rfl⟩ with hj | hj
  · refine (P'.sigma_nerveMap_zero τ σ s hj).trans (sigma_constSimplex_congr ?_ d).symm
    exact sigma_transformation_zero (c.whisker F).ι _ _ hj
  rcases Fin.exists_fin_two.1 ⟨thr τ σ i, rfl⟩ with hi | hi
  · refine (P'.sigma_nerveMap_cross τ σ s hi hj).trans ?_
    refine Eq.trans ?_ (sigma_constSimplex_congr
      (sigma_transformation_cross (c.whisker F).ι _ _ hi hj) d).symm
    refine congrArg (fun w => (⟨_, _, w⟩ : Σ X Y : C, (sHom X Y).obj d)) ?_
    refine (sComp_constSimplex _ _ d).trans (congrArg (constSimplex · d) ?_)
    exact (c.w _).trans (Category.comp_id _).symm
  · refine (P'.sigma_nerveMap_one τ σ s hi).trans ?_
    refine Eq.trans ?_ (sigma_constSimplex_congr
      (sigma_transformation_one (c.whisker F).ι _ _ hi) d).symm
    exact congrArg (fun w => (⟨_, _, w⟩ : Σ X Y : C, (sHom X Y).obj d)) (constSimplex_id _ d).symm

/-- A functor with a strict inverse is an isomorphism on chains. -/
theorem isIso_lowerNerve (F' : A ⥤ J) (h : F ⋙ F' = 𝟭 J) (h' : F' ⋙ F = 𝟭 A) :
    IsIso (lowerNerve F) := by
  refine ⟨{ app := fun d => ↾fun x => (x.down : ComposableArrows A d.unop.len) ⋙ F'
            naturality := fun _ _ _ => rfl }, ?_, ?_⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg ((x : ComposableArrows J d.unop.len) ⋙ ·) h
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (fun F => ULift.up ((x.down : ComposableArrows A d.unop.len) ⋙ F)) h'

/-- **A cocone of Kan complexes is a colimit cocone in the infinity-category of spaces** when its
map out of the formula of Bousfield and Kan is a weak equivalence. -/
theorem isColimitCocone_nerveCocone {J : Type (v + 1)} [Category.{v} J] (F : J ⥤ A)
    [IsIso (lowerNerve F)] {G : A ⥤ Kan.{v}} (c : Cocone G)
    (hc : HigherCat.IsWeakEquivalence
      (SatakeTheory.AnimatedEquivalence.labelledValues (coconeLabelling c))) :
    IsColimitCocone (nerveCocone (c.whisker F) ≫ ofNerve Kan.{v}) (vertexOf c.pt) := by
  rw [← lowerNerve_cylinder]
  exact (isColimitCocone_whiskerRight_iff (asIso (lowerNerve F)) _ _
    (coconeLabelling c).toStrictCocone.ι₁_cylinder).2
    (SatakeTheory.AnimatedEquivalence.isColimitCocone_labelling _ hc)

end FurtherNotions.StrictColimit
