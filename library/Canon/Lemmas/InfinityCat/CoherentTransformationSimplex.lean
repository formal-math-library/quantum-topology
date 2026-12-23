import Canon.Lemmas.InfinityCat.CoherentTransformation

/-!
# Chains of natural transformations of simplicial functors on coherent nerves

A functor from `{0, …, n}` to simplicial functors and natural families of morphisms between them
gives a map from the product of the coherent nerve with the `n`-simplex to the coherent nerve,
whose edges are the homotopies of the transformations.  For `n = 2` it says that the composite of
two such homotopies is the homotopy of the composite.

## Main definitions and results

* `CoherentNerve.TransformationChain`: the data.
* `CoherentNerve.TransformationChain.simplex`, with
  `CoherentNerve.TransformationChain.whiskerLeft_comp_simplex`: its edges are homotopies of
  transformations.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet

namespace CoherentNerve

/-- Simplicial functors indexed by `{0, …, n}` with natural morphisms between them which compose.
-/
structure TransformationChain (n : ℕ) (C D : Type u) [Category.{v} C] [SimplicialCategory C]
    [Category.{v} D] [SimplicialCategory D] where
  /-- The functors. -/
  functor : Fin (n + 1) → EnrichedFunctor SSet.{v} C D
  /-- The morphisms. -/
  hom : ∀ (s t : Fin (n + 1)), s ≤ t → ∀ X : C, (functor s).obj X ⟶ (functor t).obj X
  hom_self : ∀ (s : Fin (n + 1)) (X : C), hom s s le_rfl X = 𝟙 _
  hom_comp : ∀ (r s t : Fin (n + 1)) (hrs : r ≤ s) (hst : s ≤ t) (X : C),
    hom r t (hrs.trans hst) X = hom r s hrs X ≫ hom s t hst X
  isNatural : ∀ (s t : Fin (n + 1)) (h : s ≤ t),
    IsNatural (F₀ := functor s) (F₁ := functor t) (hom s t h)

namespace TransformationChain

variable {n : ℕ} {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (T : TransformationChain n C D)

/-- The value of a simplex of a mapping object between two of the functors. -/
noncomputable def app (s t : Fin (n + 1)) (h : s ≤ t) {X Y : C} {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) : (sHom ((T.functor s).obj X) ((T.functor t).obj Y)).obj d :=
  sComp (((T.functor s).map X Y).app d x) (constSimplex (T.hom s t h Y) d)

/-- The values commute with composition. -/
theorem app_sComp (r s t : Fin (n + 1)) (hrs : r ≤ s) (hst : s ≤ t) {X Y Z : C}
    {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) (y : (sHom Y Z).obj d) :
    T.app r t (hrs.trans hst) (sComp x y) = sComp (T.app r s hrs x) (T.app s t hst y) := by
  refine (congrArg (fun z => sComp z (constSimplex (T.hom r t (hrs.trans hst) Z) d))
    (map_app_sComp (T.functor r) x y)).trans ?_
  refine (congrArg (sComp _) ((congrArg (fun f => constSimplex f d) 
    (T.hom_comp r s t hrs hst Z)).trans
    (sComp_constSimplex _ _ d).symm)).trans ?_
  refine ((sComp_assoc _ _ _).trans (congrArg (sComp _) ((sComp_assoc _ _ _).symm.trans
    (congrArg (fun z => sComp z (constSimplex (T.hom s t hst Z) d))
      (T.isNatural r s hrs Y Z d y).symm)))).trans ?_
  exact ((congrArg (sComp _) (sComp_assoc _ _ _)).trans (sComp_assoc _ _ _).symm)

/-- The simplex over a simplex of the coherent nerve and a simplex of the standard simplex. -/
noncomputable def diagram {m : ℕ}
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1)))) C)
    (τ : Fin (m + 1) →o Fin (n + 1)) :
    Diagram fun i : ULift.{v} (Fin (m + 1)) => (T.functor (τ i.down)).obj (S.obj ⟨i⟩) where
  app i j d s :=
    T.app (τ i.down) (τ j.down) (τ.monotone (Chains.le_of_chain s : i ≤ j))
      ((S.map ⟨i⟩ ⟨j⟩).app d s)
  app_map i j d d' θ s := by
    rw [NatTrans.naturality_apply (S.map ⟨i⟩ ⟨j⟩) θ s]
    exact (congrArg₂ sComp (NatTrans.naturality_apply ((T.functor _).map _ _) θ _)
      (map_constSimplex (T.hom _ _ _ _) θ).symm).trans (sComp_map θ _ _).symm
  app_id i d := by
    rw [map_app_chainsId S i d]
    unfold app
    rw [T.hom_self, constSimplex_id, sComp_id]
    exact congrArg (fun φ => φ.app d PUnit.unit) ((T.functor (τ i.down)).map_id (S.obj ⟨i⟩))
  app_comp i j k d s t := by
    rw [map_app_chainsComp S s t]
    exact T.app_sComp _ _ _ (τ.monotone (Chains.le_of_chain s : i ≤ j))
      (τ.monotone (Chains.le_of_chain t : j ≤ k)) _ _

/-- The map out of the product with the standard simplex. -/
noncomputable def simplex : SimplicialNerve C ⊗ Δ[n] ⟶ SimplicialNerve D where
  app d := ↾fun q => (T.diagram q.1 (stdSimplex.asOrderHom q.2)).toFunctor
  naturality d d' g := by
    ext q
    exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

/-- The edges of the simplex are the homotopies of the transformations. -/
theorem whiskerLeft_comp_simplex (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    SimplicialNerve C ◁ SSet.stdSimplex.map θ ≫ T.simplex =
      transformation (F₀ := T.functor (θ.toOrderHom 0)) (F₁ := T.functor (θ.toOrderHom 1))
        (T.hom _ _ (θ.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))))
        (T.isNatural _ _ _) := by
  ext d ⟨S, t⟩
  let τ := stdSimplex.asOrderHom t
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  have hle : τ i.as.down ≤ τ j.as.down :=
    τ.monotone (Chains.le_of_chain (show (Chains i.as j.as).obj e from s) : i.as ≤ j.as)
  have key : ∀ (a b : Fin 2) (hab : a ≤ b) {X Y : C} (x : (sHom X Y).obj e),
      (⟨_, _, T.app (θ.toOrderHom a) (θ.toOrderHom b) (θ.toOrderHom.monotone hab) x⟩ :
        Σ P Q : D, (sHom P Q).obj e) =
      ⟨_, _, endApp (F₀ := T.functor (θ.toOrderHom 0)) (F₁ := T.functor (θ.toOrderHom 1))
        (T.hom _ _ (θ.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))) a b hab x⟩ := by
    intro a b hab X Y x
    match a, b, hab with
    | 0, 0, _ =>
      refine congrArg (fun q => (⟨_, _, q⟩ : Σ P Q : D, (sHom P Q).obj e)) ?_
      unfold app
      rw [T.hom_self, constSimplex_id, sComp_id]
      rfl
    | 0, 1, _ => rfl
    | 1, 0, h => exact absurd h (by decide)
    | 1, 1, _ =>
      refine congrArg (fun q => (⟨_, _, q⟩ : Σ P Q : D, (sHom P Q).obj e)) ?_
      unfold app
      rw [T.hom_self, constSimplex_id, sComp_id]
      rfl
  exact key (τ i.as.down) (τ j.as.down) hle ((S.map i j).app e s)

end TransformationChain

end CoherentNerve
