import Canon.Lemmas.InfinityCat.CatLimits.BotStages
import Canon.Lemmas.InfinityCat.CatLimits.MappingAction

/-!
# Cones over a diagram of infinity-categories with a simplicial set as apex

Let `p` be a diagram of shape `K` in the infinity-category of infinity-categories.  A simplex
`σ` of `K` is sent to a simplicial functor on the thickening of the finite linear order of its
vertices.  A cone over `p` with apex a simplicial set `D` extends all these functors to a new
least element that goes to `D`, together with the transported images of its projections: it
gives, for every vertex `j` of `σ`, a map from the product with `D` of the stages at `j` to the
infinity-category at `j`.  A stage is a start, the new element or a vertex, and a path from it
to `j`; the stages starting at the new element are the paths of a cone, those starting at a
vertex give a section of the elements of `p`.  The edges between stages are asked to go to
invertible edges at every vertex of `D`.

The cones of this kind are represented by a simplicial set `InfinityCat.coneLim p`, the strict
model of the limit of `p`: its `n`-simplices are the cones with apex `Δ[n]`.

## Main definitions and results

* `InfinityCat.ConeData p D`: the cones over `p` with apex `D`.
* `InfinityCat.coneLim p`: the simplicial set that represents them.
* `InfinityCat.coneLimEquiv`: maps into it are cones.
* `InfinityCat.coneEval`: its evaluation at a vertex of `K`.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

variable {K : SSet.{u}}

/-- The value of a diagram of infinity-categories at a simplex, a simplicial functor on the
thickening of its vertices. -/
noncomputable abbrev simplexValue (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
    {e : SimplexCategoryᵒᵖ} (σ : K.obj e) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (Idx.{u} e)) CatObj.{u} :=
  p.app e ⟨σ⟩

/-- The value of a diagram commutes with the simplicial operators. -/
theorem simplexValue_map (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
    {e e' : SimplexCategoryᵒᵖ} (φ : e ⟶ e') (σ : K.obj e) :
    simplexValue p (K.map φ σ) =
      (SimplicialThickening.functor (idxMap φ)).comp SSet (simplexValue p σ) :=
  NatTrans.naturality_apply p φ ⟨σ⟩

/-- A cone over a diagram `p` of infinity-categories with apex a simplicial set `D`: for every
simplex `σ` of the shape and every vertex `j` of it, a map from the stages at `j`, with a new
least element, times `D`, to the infinity-category at `j`.  It respects composition with
the values of `p` and the simplicial operators of the shape, and takes the edges between stages
at every vertex of `D` to invertible edges. -/
@[ext]
structure ConeData (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) (D : SSet.{u}) :
    Type u where
  /-- The value at a simplex of the chains to the vertex `j` and a simplex of the apex. -/
  leg {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j : Idx.{u} e) {d : SimplexCategoryᵒᵖ}
    (v : (BotStages e j).obj d) (t : D.obj d) :
    ((simplexValue p σ).obj ⟨j⟩).carrier.obj d
  leg_map {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j : Idx.{u} e) {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') (v : (BotStages e j).obj d) (t : D.obj d) :
    leg σ j ((BotStages e j).map θ v) (D.map θ t) =
      ((simplexValue p σ).obj ⟨j⟩).carrier.map θ (leg σ j v t)
  leg_comp {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (i j : Idx.{u} e) {d : SimplexCategoryᵒᵖ}
    (v : (BotStages e i).obj d) (w : (Chains i j).obj d) (t : D.obj d) :
    leg σ j (BotStages.comp v w) t =
      CatObj.act (((simplexValue p σ).map ⟨i⟩ ⟨j⟩).app d w) (leg σ i v t)
  leg_push {e e' : SimplexCategoryᵒᵖ} (φ : e ⟶ e') (σ : K.obj e) (j : Idx.{u} e')
    {d : SimplexCategoryᵒᵖ} (v : (BotStages e' j).obj d) (t : D.obj d) :
    (⟨_, leg (K.map φ σ) j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, leg σ (idxMap φ j) (BotStages.push φ v) t⟩
  leg_mem_core {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j : Idx.{u} e) {d : SimplexCategoryᵒᵖ}
    (v : (BotStages e j).obj d) (t : D.obj (op ⦋0⦌)) :
    leg σ j v (D.map (SimplexCategory.const d.unop ⦋0⦌ 0).op t) ∈
      (core ((simplexValue p σ).obj ⟨j⟩).carrier).obj d

namespace ConeData

variable {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {D D' D'' : SSet.{u}}

/-- The cone obtained by composition with a map into the apex. -/
@[simps]
def comap (f : D' ⟶ D) (L : ConeData p D) : ConeData p D' where
  leg {e} σ j {d} v t := L.leg σ j v (f.app d t)
  leg_map {e} σ j {d d'} θ v t := by
    rw [NatTrans.naturality_apply f θ t, L.leg_map]
  leg_comp {e} σ i j {d} v w t := L.leg_comp σ i j v w _
  leg_push {e e'} φ σ j {d} v t := L.leg_push φ σ j v _
  leg_mem_core {e} σ j {d} v t := by
    rw [NatTrans.naturality_apply f _ t]
    exact L.leg_mem_core σ j v _

@[simp]
theorem comap_id (L : ConeData p D) : L.comap (𝟙 D) = L :=
  rfl

theorem comap_comp (f : D' ⟶ D) (g : D'' ⟶ D') (L : ConeData p D) :
    L.comap (g ≫ f) = (L.comap f).comap g :=
  rfl

/-- The restriction of a cone along a map of shapes. -/
@[simps]
def shapeMap {K' : SSet.{u}} (g : K' ⟶ K) (L : ConeData p D) :
    ConeData (SSet.uliftFunctor.{u + 1, u}.map g ≫ p) D where
  leg {e} σ j {d} v t := L.leg (g.app e σ) j v t
  leg_map {e} σ j {d d'} θ v t := L.leg_map (g.app e σ) j θ v t
  leg_comp {e} σ i j {d} v w t := L.leg_comp (g.app e σ) i j v w t
  leg_push {e e'} φ σ j {d} v t := by
    exact (congrArg (fun x => (⟨_, L.leg x j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d))
      (NatTrans.naturality_apply g φ σ)).trans (L.leg_push φ (g.app e σ) j v t)
  leg_mem_core {e} σ j {d} v t := L.leg_mem_core (g.app e σ) j v t

end ConeData

variable (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The simplicial set of cones over a diagram of infinity-categories: its `n`-simplices are
the cones with apex `Δ[n]`. -/
def coneLim : SSet.{u} where
  obj n := ConeData p (SSet.stdSimplex.obj n.unop)
  map θ := ↾(ConeData.comap (SSet.stdSimplex.map θ.unop))
  map_id n := congrArg (fun f => ↾(ConeData.comap f))
    (CategoryTheory.Functor.map_id SSet.stdSimplex n.unop)
  map_comp θ θ' := congrArg (fun f => ↾(ConeData.comap f))
    (CategoryTheory.Functor.map_comp SSet.stdSimplex θ'.unop θ.unop)

/-- The tautological simplex of `Δ[n]`. -/
def topSimplex (n : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.{u}.obj n.unop).obj n :=
  SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)

theorem stdSimplex_map_topSimplex {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (SSet.stdSimplex.{u}.map θ.unop).app m (topSimplex m) =
      (SSet.stdSimplex.{u}.obj n.unop).map θ (topSimplex n) := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  rfl

variable {p}

/-- The cone that a map into the simplicial set of cones is. -/
def coneOfMap {D : SSet.{u}} (f : D ⟶ coneLim p) : ConeData p D where
  leg {e} σ j {d} v t := (f.app d t : ConeData p _).leg σ j v (topSimplex d)
  leg_map {e} σ j {d d'} θ v t := by
    rw [NatTrans.naturality_apply f θ t]
    change (f.app d t : ConeData p _).leg σ j _ ((SSet.stdSimplex.map θ.unop).app d' _) = _
    rw [stdSimplex_map_topSimplex]
    exact (f.app d t : ConeData p _).leg_map σ j θ v _
  leg_comp {e} σ i j {d} v w t := (f.app d t : ConeData p _).leg_comp σ i j v w _
  leg_push {e e'} φ σ j {d} v t := (f.app d t : ConeData p _).leg_push φ σ j v _
  leg_mem_core {e} σ j {d} v t := by
    rw [NatTrans.naturality_apply f _ t]
    change (f.app _ t : ConeData p _).leg σ j v ((SSet.stdSimplex.map _).app d _) ∈ _
    rw [stdSimplex_map_topSimplex]
    exact (f.app _ t : ConeData p _).leg_mem_core σ j v _

/-- The map into the simplicial set of cones that a cone gives. -/
def mapOfCone {D : SSet.{u}} (L : ConeData p D) : D ⟶ coneLim p where
  app n := ↾fun t => L.comap (yonedaEquiv.symm t)
  naturality n m θ := by
    ext t
    change L.comap (yonedaEquiv.symm (D.map θ t)) =
      (L.comap (yonedaEquiv.symm t)).comap (SSet.stdSimplex.map θ.unop)
    rw [← ConeData.comap_comp]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change D.map θ t = D.map (Quiver.Hom.op (𝟙 m.unop ≫ θ.unop)) t
    rw [Category.id_comp]
    rfl

/-- Maps into the simplicial set of cones are cones. -/
def coneLimEquiv (D : SSet.{u}) : (D ⟶ coneLim p) ≃ ConeData p D where
  toFun := coneOfMap
  invFun := mapOfCone
  left_inv f := by
    ext n t
    refine ConeData.ext ?_
    funext e σ j d v s
    change (f.app d ((yonedaEquiv.symm t).app d s) : ConeData p _).leg σ j v (topSimplex d) = _
    rw [show (yonedaEquiv.symm t).app d s = D.map (SSet.stdSimplex.objEquiv s).op t from rfl,
      NatTrans.naturality_apply f]
    change (f.app n t : ConeData p _).leg σ j v
      ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv s)).app d (topSimplex d)) = _
    congr 1
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    rfl
  right_inv L := by
    refine ConeData.ext ?_
    funext e σ j d v t
    change L.leg σ j v ((yonedaEquiv.symm t).app d (topSimplex d)) = L.leg σ j v t
    congr 1
    exact SSet.yonedaEquiv.apply_symm_apply t

/-- The identification of maps with cones commutes with composition. -/
theorem coneLimEquiv_comp {D D' : SSet.{u}} (g : D' ⟶ D) (f : D ⟶ coneLim p) :
    coneLimEquiv D' (g ≫ f) = (coneLimEquiv D f).comap g :=
  rfl

/-- The universal cone. -/
noncomputable def coneUniv (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) :
    ConeData p (coneLim p) :=
  coneLimEquiv _ (𝟙 _)

/-- The evaluation of the simplicial set of cones at a vertex of the shape. -/
noncomputable def coneEval (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
    (k : K _⦋0⦌) : coneLim p ⟶ ((simplexValue p k).obj ⟨⟨0⟩⟩).carrier where
  app d := ↾fun t => (coneUniv p).leg k ⟨0⟩
    (BotStages.vertexStage (⟨0⟩ : Idx.{u} (op ⦋0⦌)) d) t
  naturality d d' θ := by
    ext t
    exact (coneUniv p).leg_map k ⟨0⟩ θ
      (BotStages.vertexStage (⟨0⟩ : Idx.{u} (op ⦋0⦌)) d) t

end InfinityCat
