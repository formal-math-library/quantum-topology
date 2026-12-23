import Canon.Lemmas.InfinityCat.CoherentCoconeCylinder
import Canon.Lemmas.InfinityCat.CoherentPointsCocone

/-!
# Maps to the coherent nerve from labellings

A labelling of a shape over `Δ[1]` gives a map to the coherent nerve: the chains over `0`, the
apex over `1`, and between them the strict cocone of the labelling. This map commutes with maps
into the shape, depends on the labelling only through the images of its chains and through its
points, and a simplicial functor takes it to the map of the image labelling.

## Main definitions and results

* `CoherentNerve.PointsLabelling.nerveMap`, with `comp_nerveMap`, `cylinder_toStrictCocone` and
  its values `sigma_nerveMap_zero`, `sigma_nerveMap_cross`, `sigma_nerveMap_one`.
* `CoherentNerve.PointsLabelling.nerveMap_congr`.
* `CoherentNerve.PointsLabelling.mapFunctor`, `CoherentNerve.PointsLabelling.nerveMap_mapFunctor_app`.
-/

universe v u u₁ v' u' v'' u''

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd)

noncomputable section

namespace CoherentNerve

variable {A : Type u'} [Category.{v'} A] {A' : Type u''} [Category.{v''} A'] {C : Type u}
  [Category.{v} C] [SimplicialCategory C]

/-- Composites of a constant and a simplex agree when the two maps and the two simplices do. -/
theorem sigma_constSimplex_sComp_congr {X Y X' Y' S : C} {f : X ⟶ Y} {f' : X' ⟶ Y'} {d : SimplexCategoryᵒᵖ}
    {q : (sHom Y S).obj d} {q' : (sHom Y' S).obj d}
    (hf : (⟨X, Y, f⟩ : Σ P Q : C, P ⟶ Q) = ⟨X', Y', f'⟩)
    (hq : (⟨Y, q⟩ : Σ Q : C, (sHom Q S).obj d) = ⟨Y', q'⟩) :
    (⟨X, sComp (constSimplex f d) q⟩ : Σ Q : C, (sHom Q S).obj d) =
      ⟨X', sComp (constSimplex f' d) q'⟩ := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hf
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hq).2
  rfl

omit [SimplicialCategory C] in
/-- An identification at the end of a map does not change it, as a map with its ends. -/
theorem sigma_map_comp_eqToHom (G : A ⥤ C) {X Y Y' : A} (f : X ⟶ Y) (e : Y = Y') :
    (⟨G.obj X, G.obj Y', G.map (f ≫ eqToHom e)⟩ : Σ P Q : C, P ⟶ Q) =
      ⟨G.obj X, G.obj Y, G.map f⟩ := by
  subst e
  simp

section EnrichedFunctor

variable {D : Type u₁} [Category.{v} D] [SimplicialCategory D]

/-- A simplicial functor takes composites of simplices to composites. -/
theorem enrichedFunctor_sComp (F : EnrichedFunctor SSet.{v} C D) {X Y Z : C}
    {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) (y : (sHom Y Z).obj d) :
    (F.map X Z).app d (sComp x y) = sComp ((F.map X Y).app d x) ((F.map Y Z).app d y) :=
  congrArg (fun φ : (sHom X Y ⊗ sHom Y Z : SSet.{v}) ⟶ sHom (F.obj X) (F.obj Z) =>
    φ.app d (show (sHom X Y ⊗ sHom Y Z : SSet.{v}).obj d from (x, y))) (F.map_comp X Y Z)

/-- A simplicial functor takes identity simplices to identity simplices. -/
theorem enrichedFunctor_sId (F : EnrichedFunctor SSet.{v} C D) (X : C) (d : SimplexCategoryᵒᵖ) :
    (F.map X X).app d (sId X d) = sId (F.obj X) d :=
  congrArg (fun φ : 𝟙_ SSet.{v} ⟶ sHom (F.obj X) (F.obj X) => φ.app d PUnit.unit) (F.map_id X)

/-- A simplicial functor takes the simplex constant at a map to the simplex constant at the image
of the map under the underlying functor. -/
theorem enrichedFunctor_constSimplex (F : EnrichedFunctor SSet.{v} C D) {X Y : C} (f : X ⟶ Y)
    (d : SimplexCategoryᵒᵖ) :
    (F.map X Y).app d (constSimplex f d) = constSimplex ((underlying F).map f) d := by
  unfold constSimplex
  refine (NatTrans.naturality_apply (F.map X Y) _ _).trans (congrArg _ ?_)
  rw [underlying_map]
  exact ((homEquiv' _ _).apply_symm_apply _).symm

end EnrichedFunctor

namespace PointsLabelling

variable {G : A ⥤ C} {G' : A' ⥤ C} {S : C} {K K' : SSet.{v}}

/-- The map to the coherent nerve of a labelling of a shape over `Δ[1]`. -/
def nerveMap (P : PointsLabelling G S K) (τ : K ⟶ Δ[1]) :
    SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C :=
  P.toStrictCocone.glue (StrictCocone.isBasedAt_vertexOf S τ)

/-- The map of a labelling commutes with maps into the shape. -/
theorem comp_nerveMap (P : PointsLabelling G S K) (f : K' ⟶ K) (τ : K ⟶ Δ[1]) :
    SSet.uliftFunctor.{u, v}.map f ≫ P.nerveMap τ = (P.comap f).nerveMap (f ≫ τ) := by
  rw [nerveMap, StrictCocone.comp_glue, comap_toStrictCocone]
  rfl

/-- The cylinder of a labelling is the map of the labelling of the cylinder on the shape. -/
theorem cylinder_toStrictCocone (P : PointsLabelling G S K) :
    P.toStrictCocone.cylinder =
      StrictCocone.lowerCylinder K ≫ (P.comap (fst K Δ[1])).nerveMap (snd K Δ[1]) := by
  rw [StrictCocone.cylinder, comap_toStrictCocone]
  rfl

variable (P : PointsLabelling G S K) (τ : K ⟶ Δ[1]) {e : SimplexCategoryᵒᵖ} (σ : K.obj e)
  {i j : ULift.{v} (Fin (e.unop.len + 1))} {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d)

/-- Over `0` the map is the image of the chain. -/
theorem nerveMap_app_of_zero (hσ : ∀ c, thr.{v, v} τ σ c = 0) :
    (P.nerveMap τ).app e ⟨σ⟩ = (ofNerve C).app e (P.chain σ ⋙ G) :=
  StrictCocone.glue_app_of_zero _ _ σ hσ

/-- Over `1` the map is constant at the vertex of the apex. -/
theorem nerveMap_app_of_one (hσ : ∀ c, thr.{v, v} τ σ c = 1) :
    (P.nerveMap τ).app e ⟨σ⟩ =
      (SimplicialNerve C).map (SimplexCategory.const e.unop ⦋0⦌ 0).op (vertexOf S) :=
  StrictCocone.glue_app_of_one _ _ σ hσ

/-- The values on chains of paths over `0`. -/
theorem sigma_nerveMap_zero (hj : thr.{v, v} τ σ j = 0) :
    (⟨((P.nerveMap τ).app e ⟨σ⟩).obj ⟨i⟩, ((P.nerveMap τ).app e ⟨σ⟩).obj ⟨j⟩,
        (((P.nerveMap τ).app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨_, _, constSimplex (G.map ((P.chain σ).map
        (homOfLE (ULift.down_le.2 (SimplicialThickening.Path.le (s.obj 0)))))) d⟩ :=
  StrictCocone.glueApp_sigma_zero (le_antisymm
    (hj ▸ (thr τ σ).monotone (SimplicialThickening.Path.le (s.obj 0))) (Fin.zero_le _)) hj _ _ _ _ _

/-- The values on chains of paths from `0` to `1`. -/
theorem sigma_nerveMap_cross (hi : thr.{v, v} τ σ i = 0) (hj : thr.{v, v} τ σ j = 1) :
    (⟨((P.nerveMap τ).app e ⟨σ⟩).obj ⟨i⟩, ((P.nerveMap τ).app e ⟨σ⟩).obj ⟨j⟩,
        (((P.nerveMap τ).app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨_, S, P.pointAt σ (lastOperator (Chains.cut (thr τ σ) hi s)) i.down (le_lastOperator _)⟩ := by
  have key : ∀ (ε ε' : Fin 2) (_ : ε = 0) (_ : ε' = 1) (hle : ε ≤ ε') {x x' y y' : C}
      (hy : ε = 0 → y = S) (p : (sHom x x').obj d) (q : (sHom y y').obj d)
      (w : ε = 0 → (sHom x S).obj d) (h : ε = 0),
      (⟨y, y', q⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨S, S, sId S d⟩ →
        (⟨_, _, StrictCocone.glueApp ε ε' hle hy p q w⟩ : Σ X Y : C, (sHom X Y).obj d) =
          ⟨x, S, w h⟩ := by
    rintro _ _ rfl rfl hle x x' y y' hy p q w h hq
    obtain rfl := hy rfl
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hq
    obtain ⟨rfl, hq⟩ := hq
    obtain rfl := eq_of_heq hq
    exact congrArg (fun z => (⟨x, _, z⟩ : Σ X Y : C, (sHom X Y).obj d)) (sComp_id _)
  exact key _ _ hi hj _ _ _ _ _ hi (vertexOf_sigma S _ _
    (Chains.push (SimplexCategory.const e.unop ⦋0⦌ 0).toOrderHom.uliftMap s))

/-- The values on chains of paths over `1`. -/
theorem sigma_nerveMap_one (hi : thr.{v, v} τ σ i = 1) :
    (⟨((P.nerveMap τ).app e ⟨σ⟩).obj ⟨i⟩, ((P.nerveMap τ).app e ⟨σ⟩).obj ⟨j⟩,
        (((P.nerveMap τ).app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨S, S, sId S d⟩ :=
  (StrictCocone.glueApp_sigma_one hi (le_antisymm (Fin.le_last _)
    (hi ▸ (thr τ σ).monotone (SimplicialThickening.Path.le (s.obj 0)))) _ _ _ _ _).trans
    (vertexOf_sigma S _ _
      (Chains.push (SimplexCategory.const e.unop ⦋0⦌ 0).toOrderHom.uliftMap s))

/-- The map to the coherent nerve only depends on the images of the chains and on the points. -/
theorem nerveMap_congr (P' : PointsLabelling G' S K)
    (hc : ∀ {d : SimplexCategoryᵒᵖ} (x : K.obj d), P.chain x ⋙ G = P'.chain x ⋙ G')
    (hp : ∀ {d : SimplexCategoryᵒᵖ} (x : K.obj d),
      (⟨_, P.point x⟩ : Σ Q : C, (sHom Q S).obj d) = ⟨_, P'.point x⟩) :
    P.nerveMap τ = P'.nerveMap τ := by
  have key : ∀ (p p' : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C)
      (U : StrictCocone p S) (U' : StrictCocone p' S), p = p' →
      (∀ {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j : ULift.{v} (Fin (e.unop.len + 1)))
        {d : SimplexCategoryᵒᵖ}
        (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d),
        (⟨_, U.app σ j s⟩ : Σ Q : C, (sHom Q S).obj d) = ⟨_, U'.app σ j s⟩) →
      U.glue (StrictCocone.isBasedAt_vertexOf S τ) =
        U'.glue (StrictCocone.isBasedAt_vertexOf S τ) := by
    rintro p _ U U' rfl h
    rw [show U = U' from StrictCocone.ext (by
      funext e σ j d s
      exact eq_of_heq (Sigma.mk.inj_iff.1 (h σ j s)).2)]
  refine key _ _ _ _ ?_ fun σ j d s => ?_
  · ext d x
    exact congrArg ((ofNerve C).app d) (hc x.down)
  · have hm : ∀ {i l : Fin _} (h : i ≤ l),
        (⟨_, _, G.map ((P.chain σ).map (homOfLE h))⟩ : Σ X Y : C, X ⟶ Y) =
          ⟨_, _, G'.map ((P'.chain σ).map (homOfLE h))⟩ := fun {i l} h =>
      congrArg (fun F : ComposableArrows C _ => (⟨_, _, F.map (homOfLE h)⟩ : Σ X Y : C, X ⟶ Y))
        (hc σ)
    exact sigma_constSimplex_sComp_congr ((sigma_map_comp_eqToHom G _ _).trans
      ((hm (le_lastOperator s)).trans (sigma_map_comp_eqToHom G' _ _).symm)) (hp _)

/-- The image of a labelling under a simplicial functor. -/
def mapFunctor {D : Type u₁} [Category.{v} D] [SimplicialCategory D]
    (P : PointsLabelling G S K) (F : EnrichedFunctor SSet.{v} C D) :
    PointsLabelling (G ⋙ underlying F) (F.obj S) K where
  chain x := P.chain x
  chain_map θ x := P.chain_map θ x
  point {d} x := (F.map _ _).app d (P.point x)
  map_point {d d'} θ x h := by
    refine ((NatTrans.naturality_apply (F.map _ _) θ (P.point x)).symm.trans
      (congrArg ((F.map _ _).app d') (P.map_point θ x h))).trans ?_
    rw [enrichedFunctor_sComp, enrichedFunctor_constSimplex]
    rfl

/-- The map of the image of a labelling is the composite with the simplicial functor. -/
theorem nerveMap_mapFunctor_app {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) :
    ((P.mapFunctor F).nerveMap τ).app e ⟨σ⟩ =
      EnrichedFunctor.comp SSet.{v} ((P.nerveMap τ).app e ⟨σ⟩) F := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d s => ?_
  let push : (Σ X Y : C, (sHom X Y).obj d) → Σ X Y : D, (sHom X Y).obj d := fun m =>
    ⟨F.obj m.1, F.obj m.2.1, (F.map m.1 m.2.1).app d m.2.2⟩
  change _ = push ⟨_, _, (((P.nerveMap τ).app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d s⟩
  rcases Fin.exists_fin_two.1 ⟨thr τ σ j, rfl⟩ with hj | hj
  · rw [P.sigma_nerveMap_zero τ σ s hj]
    refine ((P.mapFunctor F).sigma_nerveMap_zero τ σ s hj).trans ?_
    exact congrArg (fun z => (⟨_, _, z⟩ : Σ X Y : D, (sHom X Y).obj d))
      (enrichedFunctor_constSimplex F _ d).symm
  rcases Fin.exists_fin_two.1 ⟨thr τ σ i, rfl⟩ with hi | hi
  · rw [P.sigma_nerveMap_cross τ σ s hi hj]
    refine ((P.mapFunctor F).sigma_nerveMap_cross τ σ s hi hj).trans ?_
    refine congrArg (fun z => (⟨_, _, z⟩ : Σ X Y : D, (sHom X Y).obj d)) ?_
    exact ((enrichedFunctor_sComp F _ _).trans
      (congrArg (sComp · _) (enrichedFunctor_constSimplex F _ d))).symm
  · rw [P.sigma_nerveMap_one τ σ s hi]
    refine ((P.mapFunctor F).sigma_nerveMap_one τ σ s hi).trans ?_
    exact congrArg (fun z => (⟨_, _, z⟩ : Σ X Y : D, (sHom X Y).obj d))
      (enrichedFunctor_sId F S d).symm

end PointsLabelling

end CoherentNerve

end
