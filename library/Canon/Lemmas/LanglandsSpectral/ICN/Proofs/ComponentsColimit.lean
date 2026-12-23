import Canon.Bridge.Proofs.DerivedGeometry.Laft.TruncatedColimit
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverDescent
import Canon.Lemmas.InfinityCat.StageComponents

/-!
# Components of filtered colimits of animated algebras

A component of a filtered colimit of animated algebras comes from a stage.

See more: Lurie, *Higher topos theory*, Corollary 5.3.4.15.

## Main results

* `LanglandsSpectral.exists_stage_piZero`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.animatedAlgebras
open InfinityCat.SpacesProduct (exists_edgeOfHom_eq exists_vertexOf_eq)

noncomputable section

namespace LanglandsSpectral

/-- The Kan complex of a vertex of the infinity-category of spaces. -/
abbrev spaceOf (z : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) : InfinityCat.Kan.{u} :=
  (show EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 1))) InfinityCat.Kan.{u} from
    z).obj ⟨⟨0⟩⟩

/-- A natural map of invariants commutes with the values at edges of spaces. -/
theorem app_homEquiv_map {P Q : InfinityCat.Kan.{u} ⥤ Type u}
    (hP : CoherentNerve.IsConstantOnEdges P) (hQ : CoherentNerve.IsConstantOnEdges Q) (η : P ⟶ Q)
    {z w : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (ε : SSet.Edge z w)
    (c : nerveEquiv ((invariantMap hP).app _ z)) :
    nerve.homEquiv (ε.map (invariantMap hQ)) (η.app (spaceOf z) c) =
      η.app (spaceOf w) (nerve.homEquiv (ε.map (invariantMap hP)) c) := by
  obtain ⟨Z, rfl⟩ := exists_vertexOf_eq z
  obtain ⟨W, rfl⟩ := exists_vertexOf_eq w
  obtain ⟨f, rfl⟩ := exists_edgeOfHom_eq ε
  refine (ConcreteCategory.congr_hom (eq_of_heq (homEquiv_edgeOfHom_map_invariantMap hQ f))
    (η.app Z c)).trans ?_
  refine (ConcreteCategory.congr_hom (η.naturality f) c).symm.trans ?_
  exact congrArg (η.app W)
    (ConcreteCategory.congr_hom (eq_of_heq (homEquiv_edgeOfHom_map_invariantMap hP f)) c).symm

/-- Values at edges of spaces agree when the edges and the arguments do. -/
theorem invariantMap_map_heq {P : InfinityCat.Kan.{u} ⥤ Type u}
    (hP : CoherentNerve.IsConstantOnEdges P)
    {x y x' y' : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (e : SSet.Edge x y)
    (e' : SSet.Edge x' y') (h : e.edge = e'.edge) (c : nerveEquiv ((invariantMap hP).app _ x))
    (c' : nerveEquiv ((invariantMap hP).app _ x')) (hc : c ≍ c') :
    nerve.homEquiv (e.map (invariantMap hP)) c ≍
      nerve.homEquiv (e'.map (invariantMap hP)) c' := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl := SSet.Edge.ext h
  rw [eq_of_heq hc]

/-- The legs of a cocone after a map. -/
theorem cylinderLeg_comp_map {K X Y : SSet.{u + 1}} (g : K ⊗ Δ[1] ⟶ X) (T : X ⟶ Y) {x : X _⦋0⦌}
    (hg : ι₁ ≫ g = SSet.const x) (hT : ι₁ ≫ g ≫ T = SSet.const (T.app _ x)) (v : K _⦋0⦌) :
    (cylinderLeg (g ≫ T) hT v).edge = ((cylinderLeg g hg v).map T).edge :=
  rfl

variable {k : Type u} [CommRing k]

/-- Maps conjugated by equalities take equal values at equal arguments. -/
theorem eqToHom_conj_apply_heq {A A' B B' : CommAlgCat.{u} k} (p : A' = A) (q : B = B') (f : A ⟶ B)
    (c : A') (c₀ : A) (hc : c ≍ c₀) : (eqToHom p ≫ f ≫ eqToHom q).hom c ≍ f.hom c₀ := by
  subst p q
  obtain rfl := eq_of_heq hc
  rfl

/-- The algebra of components at a vertex is carried by the components of its space at one
variable. -/
theorem pointRing_piZero_carrier (a : (animatedAlgebras k) _⦋0⦌) :
    (pointRing (piZero k) (𝟙 _) a : Type u) =
      nerveEquiv (InfinityCat.componentsMap.app _ ((lineSpace k).app _ a)) := by
  change nerveEquiv (InfinityCat.componentsMap.app _ ((simplexValues a).app (op ⦋0⦌)
    (nerveEquiv.symm (AsSmall.up.obj ((0 : Fin 1), op (⟨1⟩ : PolynomialAlgebraCat k)))))) = _
  refine congrArg (fun z => nerveEquiv (InfinityCat.componentsMap.app (op ⦋0⦌) z)) ?_
  refine simplexValues_eq_lineSpace a _ _ ?_ ?_
  · exact (ComposableArrows.ext₀ rfl).trans (SSet.const_app_vertex _ _).symm
  · exact (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => ((ihom (opIndex
      (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}).map θ.op a.1)
        (Subsingleton.elim _ (𝟙 _))).trans (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)

/-- The algebra at the start of an edge is the first of the chain of the edge. -/
theorem pointRing_eq_chain_zero {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    {a b : B _⦋0⦌} (e : SSet.Edge a b) :
    pointRing π (𝟙 B) a =
      (show ComposableArrows (CommAlgCat.{u} k) 1 from π.app (op ⦋1⦌) e.edge).obj 0 := by
  have h₀ : π.app (op ⦋0⦌) a = π.app (op ⦋0⦌) (B.δ 1 e.edge) :=
    congrArg (π.app (op ⦋0⦌)) e.src_eq.symm
  have h₁ := congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0)
    (h₀.trans (NatTrans.naturality_apply π (SimplexCategory.δ (1 : Fin 2)).op e.edge))
  exact h₁

/-- The map of algebras along an edge is that of the chain of the edge. -/
theorem edgeMap_apply_heq {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) {a b : B _⦋0⦌}
    (e : SSet.Edge a b) (c : pointRing π (𝟙 B) a)
    (c₀ : (show ComposableArrows (CommAlgCat.{u} k) 1 from π.app (op ⦋1⦌) e.edge).obj 0)
    (hc : c ≍ c₀) :
    (edgeMap π e).hom c ≍
      ((show ComposableArrows (CommAlgCat.{u} k) 1 from π.app (op ⦋1⦌) e.edge).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom c₀ :=
  eqToHom_conj_apply_heq _ _ _ c c₀ hc

/-- The map of components along an edge is that of the edge of spaces. -/
theorem edgeMap_piZero_heq {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b)
    (c : pointRing (piZero k) (𝟙 _) a)
    (c' : nerveEquiv (InfinityCat.componentsMap.app _ ((lineSpace k).app _ a))) (hc : c ≍ c') :
    (edgeMap (piZero k) e).hom c ≍
      nerve.homEquiv ((e.map (lineSpace k)).map InfinityCat.componentsMap) c' := by
  have p := pointRing_eq_chain_zero (piZero k) e
  refine HEq.trans (edgeMap_apply_heq (piZero k) e c (cast (congrArg
      (fun A : CommAlgCat.{u} k => (A : Type u)) p) c) (cast_heq _ _).symm) ?_
  refine HEq.trans (heq_of_eq (invariantAlgebra_map_apply isProductInvariant_componentsFunctor
    e.edge (homOfLE (Fin.zero_le (1 : Fin 2))) _)) ?_
  rw [valuesFunctor_map_eq]
  refine invariantMap_map_heq _ _ _ ?_ _ _ ((cast_heq _ _).trans hc)
  change (simplexValues e.edge).app _ (nerve.edgeMk _).edge = (lineSpace k).app _ e.edge
  refine simplexValues_eq_lineSpace (d := op ⦋1⦌) e.edge _ _ ?_ ?_
  · exact ComposableArrows.ext₁ rfl rfl rfl
  · refine (congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => ((ihom (opIndex
      (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}).map θ.op e.edge.1)
        (?_ : _ = 𝟙 _)).trans (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by fin_cases j <;> rfl))

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {x : (animatedAlgebras k) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x)

include hh

/-- **A component of a filtered colimit of animated algebras comes from a stage.** -/
theorem exists_stage_piZero (c : pointRing (piZero k) (𝟙 _) x) :
    ∃ (v : (nerve (AsSmall.{u + 1} J)) _⦋0⦌)
      (d : pointRing (piZero k) (𝟙 _) ((ι₀ ≫ h).app _ v)),
      (edgeMap (piZero k) (cylinderLeg h hh.1 v)).hom d = c := by
  have := small_nerve_asSmall J
  obtain ⟨v, d, hd⟩ := (isColimitCocone_comp_lineSpace hh).exists_stage_component
    (cast (pointRing_piZero_carrier x) c)
  refine ⟨v, cast (pointRing_piZero_carrier _).symm d, eq_of_heq ?_⟩
  refine (edgeMap_piZero_heq _ _ d (cast_heq _ _)).trans ?_
  refine HEq.trans ?_ ((heq_of_eq hd).trans (cast_heq _ c))
  exact invariantMap_map_heq _ _ _ (cylinderLeg_comp_map h (lineSpace k) _ _ v).symm _ _ HEq.rfl

end LanglandsSpectral

end
