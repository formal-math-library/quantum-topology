/-
Framed manifolds among locally compact spaces.
-/
import Canon.FurtherTheory.OverLink
import Canon.Lemmas.InfinityCat.TopologicalFunctor
import Canon.Lemmas.FurtherNotions.OverLink.Points

/-!
# The infinity-category of locally compact spaces

Locally compact spaces and their continuous maps form a topological category.  The functor from
framed manifolds to the infinity-category of spaces, which sends a manifold to the singular complex
of its points, factors over the coherent nerve of this category.

## Main definitions and results

* `FurtherTheory.OverLink.points n`: the functor from framed manifolds to spaces.
* `FurtherTheory.OverLink.link d n`: the link of `ℝ^d` as a space.
* `FurtherTheory.OverLink.LCSpace`: the topological category of locally compact spaces.
* `FurtherTheory.OverLink.toLCNerve_comp_singular`: the factorisation.
-/

open CategoryTheory Simplicial SimplicialCategory Opposite Topology MonoidalCategory
open FactorizationHomology InfinityCat InfinityCat.OperadicNerve
open InfinityCat.SpacesProduct (Kan)
open FurtherNotions.OverLink (singular familyMap pointsFunctor simplexFun simplexFun_injective)

noncomputable section

namespace FurtherTheory.OverLink

variable {n : ℕ}

/-- The coherent nerve of the topological category of framed manifolds as the part of the operad
that consists of the families with one member. -/
def toFramed (n : ℕ) : SimplicialNerve (EmbClass.Obj.{1} (EmbClass.all n)) ⟶
    (underlying (FrOp.proj.{1} n) : SSet.{1}) :=
  SSet.Subcomplex.lift (EmbClass.nerveMap.{1} (EmbClass.all n)) (by
    rintro m _ ⟨T, rfl⟩
    exact (range_nerveMap_all m).le ⟨T, rfl⟩)

instance isIso_toFramed : IsIso (toFramed n) := by
  have : ∀ m, IsIso ((toFramed n).app m) := fun m =>
    (isIso_iff_bijective _).2
      ⟨fun T T' h => EmbClass.nerveMap_app_injective _ m (congrArg Subtype.val h),
        fun S => ((range_nerveMap_all m).ge S.2).imp fun T hT => Subtype.ext hT⟩
  exact NatIso.isIso_of_isIso_app _

/-- The functor from the infinity-category of framed manifolds to that of spaces that sends a
manifold to the singular complex of its points. -/
def points (n : ℕ) :
    (underlying (FrOp.proj.{1} n) : SSet.{1}) ⟶ SSet.infinityCategoryOfSpaces.{0} :=
  inv (toFramed n) ≫ CoherentNerve.mapOfEnriched (pointsFunctor (EmbClass.all n))

/-- The link of `ℝ^d` in `ℝ^n` as an object of the infinity-category of spaces. -/
def link (d n : ℕ) : SSet.infinityCategoryOfSpaces.{0} _⦋0⦌ :=
  CoherentNerve.vertexOf (singular (Link d n))

/-- A locally compact space. -/
structure LCSpace : Type 1 where
  /-- The set of points. -/
  carrier : Type
  [topology : TopologicalSpace carrier]
  [locallyCompact : LocallyCompactSpace carrier]

namespace LCSpace

attribute [instance] topology locallyCompact

instance instCategory : Category.{0} LCSpace where
  Hom X Y := C(X.carrier, Y.carrier)
  id X := .id X.carrier
  comp f g := g.comp f

instance instTopologicalSpaceHom (X Y : LCSpace) : TopologicalSpace (X ⟶ Y) :=
  inferInstanceAs (TopologicalSpace C(X.carrier, Y.carrier))

/-- Composition is continuous in both maps. -/
theorem continuous_comp (X Y Z : LCSpace) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 :=
  ContinuousMap.continuous_comp'

end LCSpace

/-- The objects of the simplicial category of locally compact spaces. -/
abbrev LCObj : Type 1 := Objects LCSpace.continuous_comp

/-- The space of an object. -/
def LCObj.space (X : LCObj) : LCSpace := X

/-- The infinity-category of locally compact spaces. -/
abbrev LCNerve : SSet.{1} := SimplicialNerve LCObj

/-- The points of a framed manifold as a locally compact space. -/
def lcPoints (P : Piece n) : LCObj := LCSpace.mk P.pts

/-- The maps of points of framed embeddings. -/
def lcPointsMap (a b : EmbClass.Obj.{1} (EmbClass.all n)) :
    C(a ⟶ b, (lcPoints a.down.1 ⟶ lcPoints b.down.1)) :=
  ⟨fun e => e.1.map, (Emb1.continuous_map _ _).comp continuous_subtype_val⟩

/-- The simplicial functor that sends a framed manifold to its locally compact space of points. -/
def lcPointsFunctor (n : ℕ) : EnrichedFunctor SSet.{0} (EmbClass.Obj.{1} (EmbClass.all n))
    LCObj where
  obj a := lcPoints a.down.1
  map a b := TopCat.toSSet.map (TopCat.ofHom (lcPointsMap a b))
  map_id a := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    rfl
  map_comp a b c := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

/-- The functor from framed manifolds to the infinity-category of locally compact spaces. -/
def toLCNerve (n : ℕ) : (underlying (FrOp.proj.{1} n) : SSet.{1}) ⟶ LCNerve :=
  inv (toFramed n) ≫ CoherentNerve.mapOfEnriched (lcPointsFunctor n)

/-- The values of the continuous maps between two locally compact spaces. -/
def lcEval (X Y : LCObj) : C((X ⟶ Y) × X.space.carrier, Y.space.carrier) :=
  ⟨fun p => (show C(X.space.carrier, Y.space.carrier) from p.1) p.2,
    continuous_eval (F := C(X.space.carrier, Y.space.carrier))⟩

/-- The simplicial functor that sends a locally compact space to its singular complex. -/
def singularFunctor : EnrichedFunctor SSet.{0} LCObj Kan.{0} where
  obj X := singular X.space.carrier
  map X Y := familyMap (lcEval X Y)
  map_id X := by
    ext d u
    refine Functor.functorHom_ext fun e g => ?_
    rfl
  map_comp X Y Z := by
    ext d ⟨x, y⟩
    refine Functor.functorHom_ext fun e g => ?_
    ext s
    refine simplexFun_injective (ContinuousMap.ext fun t => ?_)
    exact congrArg (fun f : X ⟶ Z => lcEval X Z (f, simplexFun s t))
      (Objects.simplexMap_sComp x y (stdSimplex.map g.unop t))

/-- The singular complex of the points of a framed manifold is taken in two steps. -/
theorem toLCNerve_comp_singular (n : ℕ) :
    toLCNerve n ≫ CoherentNerve.mapOfEnriched singularFunctor = points n := by
  refine (Category.assoc _ _ _).trans (congrArg (inv (toFramed n) ≫ ·) ?_)
  ext m S
  exact CoherentNerve.enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

/-- The link is a closed part of `ℝ^n`, hence locally compact. -/
instance instLocallyCompactSpaceLink (d n : ℕ) : LocallyCompactSpace (Link d n) := by
  refine (⟨IsEmbedding.subtypeVal, ?_⟩ :
    IsClosedEmbedding (Subtype.val : Link d n → Fin n → ℝ)).locallyCompactSpace
  rw [Subtype.range_val_subtype]
  refine IsClosed.inter (?_ : IsClosed (Set.ofPred fun v : Fin n → ℝ =>
    ∀ i : Fin n, (i : ℕ) < d → v i = 0)) (isClosed_eq (by fun_prop) continuous_const)
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

/-- The link of `ℝ^d` as a locally compact space. -/
def lcLink (d n : ℕ) : LCObj := LCSpace.mk (Link d n)

/-- The singular complex of the link. -/
theorem mapOfEnriched_singularFunctor_lcLink (d n : ℕ) :
    (CoherentNerve.mapOfEnriched singularFunctor).app (op ⦋0⦌)
      (CoherentNerve.vertexOf (lcLink d n)) = link d n :=
  CoherentNerve.mapOfEnriched_vertexOf singularFunctor (lcLink d n)

end FurtherTheory.OverLink
