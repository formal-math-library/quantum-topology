import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.Nerve

/-!
# Spaces of arrows of a simplicial space with discrete levels

A simplicial set `N` gives a 1-uple simplicial space `discreteSpace.obj N` whose level at `(k)`
is the discrete simplicial set on the `k`-simplices of `N`. Its objects are the vertices of `N`.
This file computes its spaces of arrows and of composition witnesses, which are homotopy fibres
of maps between discrete simplicial sets:

* the objects of the space of arrows from `x` to `y` are the edges of `N` from `x` to `y`
  (`discreteSpace.homObjEquiv`), two of them lie in the same path component only if they are
  equal (`discreteSpace.π₀_mk_eq_iff`), and the identity arrow is the degenerate edge
  (`discreteSpace.homObjEquiv_idHom`);
* composition witnesses are the triangles of `N`, with the three faces of the triangle as their
  two sides and their composite (`discreteSpace.exists_comp_iff`);
* a map of simplicial sets induces a weak homotopy equivalence on spaces of arrows exactly when
  it is bijective on the corresponding sets of edges
  (`discreteSpace.isWeakEquivalence_homSpaceMap_iff`);
* for the nerve of a category, the objects of the spaces of arrows are the morphisms of the
  category (`discreteSpace.nerveHomEquiv`), the identity arrows are the identity morphisms, and
  the composition witnesses are the composable pairs (`discreteSpace.nerve_exists_comp_iff`).
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- The 1-uple simplicial space with discrete levels of a simplicial set. -/
def discreteSpace : SSet.{u} ⥤ NUpleSimplicialSpace.{u} 1 :=
  (Functor.whiskeringRight _ _ _).obj discrete ⋙ ofSimplicial

namespace discreteSpace

variable (N : SSet.{u}) (x y z : N _⦋0⦌)

/-- The product of two discrete simplicial sets has only constant paths. -/
theorem hasConstantPaths₂ (S T : Type u) : HasConstantPaths (discrete.obj S ⊗ discrete.obj T) :=
  (hasConstantPaths_discrete S).tensor (hasConstantPaths_discrete T)

/-- The product of three discrete simplicial sets has only constant paths. -/
theorem hasConstantPaths₃ (S T U : Type u) :
    HasConstantPaths (discrete.obj S ⊗ (discrete.obj T ⊗ discrete.obj U)) :=
  (hasConstantPaths_discrete S).tensor (hasConstantPaths₂ T U)

/-- The degenerate image of a vertex in level `0` is the vertex itself. -/
theorem objPoint_app (x : N _⦋0⦌) :
    ((discreteSpace.obj N).objPoint x).app (op (zeroIndex 0)) =
      (SSet.const (Y := discrete.obj (N _⦋0⦌)) x : Δ[0] ⟶ _) := by
  have h : N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
    rw [SimplexCategory.const_eq_id]
    simp
  exact congrArg (fun v => (SSet.const (Y := discrete.obj (N _⦋0⦌)) v : Δ[0] ⟶ _)) h

/-- The underlying edge of an object of the space of arrows from `x` to `y`. -/
noncomputable def homEdge (u : ((discreteSpace.obj N).homSpace x y).Obj) : N _⦋1⦌ :=
  (hoPullback.fst _ _).app (op ⦋0⦌) u

/-- The map sending an edge to its source and target, between discrete simplicial sets: the
map whose homotopy fibres are the spaces of arrows of the discrete simplicial space. -/
noncomputable abbrev endsMap :
    discrete.obj (N _⦋1⦌) ⟶ discrete.obj (N _⦋0⦌) ⊗ discrete.obj (N _⦋0⦌) :=
  (lift ((discreteSpace.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((discreteSpace.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
      (op (zeroIndex 0))

/-- The map from the point picking a pair of vertices. -/
noncomputable abbrev endsPoint : Δ[0] ⟶ discrete.obj (N _⦋0⦌) ⊗ discrete.obj (N _⦋0⦌) :=
  (lift ((discreteSpace.obj N).objPoint x) ((discreteSpace.obj N).objPoint y)).app
    (op (zeroIndex 0))

/-- The level of the space of arrows is the homotopy fibre of the source and target map. -/
theorem homSpace_obj :
    ((discreteSpace.obj N).homSpace x y).obj (op (zeroIndex 0)) =
      hoPullback (endsMap N) (endsPoint N x y) :=
  rfl

/-- The source and target map on vertices. -/
theorem endsMap_app (e : N _⦋1⦌) :
    (endsMap N).app (op ⦋0⦌) e = (N.δ 1 e, N.δ 0 e) := by
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
  change (N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e,
    N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) = _
  rw [e₁, e₀]
  rfl

/-- The vertex picked by the map from the point. -/
theorem endsPoint_app : (endsPoint N x y).app (op ⦋0⦌) pointVertex = (x, y) := by
  have hx := congrArg (fun φ : Δ[0] ⟶ discrete.obj (N _⦋0⦌) => φ.app (op ⦋0⦌) pointVertex)
    (objPoint_app N x)
  have hy := congrArg (fun φ : Δ[0] ⟶ discrete.obj (N _⦋0⦌) => φ.app (op ⦋0⦌) pointVertex)
    (objPoint_app N y)
  exact Prod.ext hx hy

/-- An edge lies in the fibre of the source and target map over `(x, y)` exactly when its
source is `x` and its target is `y`. -/
theorem endsMap_app_eq_iff (e : N _⦋1⦌) :
    (endsMap N).app (op ⦋0⦌) e = (endsPoint N x y).app (op ⦋0⦌) pointVertex ↔
      N.δ 1 e = x ∧ N.δ 0 e = y := by
  rw [endsMap_app, endsPoint_app]
  constructor
  · intro h
    exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

/-- The source of the underlying edge of an arrow from `x` to `y` is `x`, and its target
is `y`. -/
theorem homEdge_ends (u : ((discreteSpace.obj N).homSpace x y).Obj) :
    N.δ 1 (homEdge N x y u) = x ∧ N.δ 0 (homEdge N x y u) = y :=
  (endsMap_app_eq_iff N x y _).1
    (discreteFibre.fst_mem (F := endsMap N) (g := endsPoint N x y) (hasConstantPaths₂ _ _) u)

/-- The objects of the space of arrows from `x` to `y` of the discrete simplicial space of `N`
are the edges of `N` from `x` to `y`. -/
noncomputable def homObjEquiv : ((discreteSpace.obj N).homSpace x y).Obj ≃ N.Edge x y where
  toFun u := SSet.Edge.mk (homEdge N x y u) (homEdge_ends N x y u).1 (homEdge_ends N x y u).2
  invFun e := (discreteFibre.vertexEquiv (hasConstantPaths₂ _ _) (endsMap N)
    (endsPoint N x y)).symm ⟨e.edge, (endsMap_app_eq_iff N x y _).2 ⟨e.src_eq, e.tgt_eq⟩⟩
  left_inv u := by
    apply (discreteFibre.vertexEquiv (hasConstantPaths₂ _ _) (endsMap N)
      (endsPoint N x y)).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (discreteFibre.vertexEquiv_val _ _ _ u).symm
  right_inv e := by
    apply SSet.Edge.ext
    exact discreteFibre.fst_vertexEquiv_symm (hasConstantPaths₂ _ _) (endsMap N)
      (endsPoint N x y) _

/-- The underlying edge of the arrow attached to an edge. -/
theorem homObjEquiv_edge (u : ((discreteSpace.obj N).homSpace x y).Obj) :
    (homObjEquiv N x y u).edge = homEdge N x y u :=
  rfl

/-- Two arrows from `x` to `y` lie in the same path component of the space of arrows exactly
when their underlying edges are equal. -/
theorem π₀_mk_eq_iff (u v : ((discreteSpace.obj N).homSpace x y).Obj) :
    SSet.π₀.mk u = SSet.π₀.mk v ↔ homObjEquiv N x y u = homObjEquiv N x y v := by
  refine (discreteFibre.π₀_mk_eq_iff (hasConstantPaths₂ _ _) (endsMap N)
    (endsPoint N x y) u v).trans ?_
  constructor
  · intro h
    exact SSet.Edge.ext h
  · intro h
    exact congrArg SSet.Edge.edge h

/-- The underlying edge of the identity arrow of `x` is the degenerate edge on `x`. -/
theorem homObjEquiv_idHom :
    homObjEquiv N x x ((discreteSpace.obj N).idHom x) = SSet.Edge.id x := by
  apply SSet.Edge.ext
  change homEdge N x x _ = N.σ 0 x
  unfold homEdge idHom
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) (hoPullback.fst _ _)).symm.trans ?_
  rw [hoPullback.lift_fst, SSet.yonedaEquiv_comp, objPoint_app]
  exact congrArg (N.σ 0) (SSet.yonedaEquiv_const (X := discrete.obj (N _⦋0⦌)) x)

/-- The map sending a triangle to its three vertices, between discrete simplicial sets: the
map whose homotopy fibres are the spaces of composition witnesses of the discrete simplicial
space. -/
noncomputable abbrev verticesMap :
    discrete.obj (N _⦋2⦌) ⟶
      discrete.obj (N _⦋0⦌) ⊗ (discrete.obj (N _⦋0⦌) ⊗ discrete.obj (N _⦋0⦌)) :=
  (lift ((discreteSpace.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    (lift ((discreteSpace.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
      ((discreteSpace.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app
        (op (zeroIndex 0))

/-- The map from the point picking a triple of vertices. -/
noncomputable abbrev verticesPoint :
    Δ[0] ⟶ discrete.obj (N _⦋0⦌) ⊗ (discrete.obj (N _⦋0⦌) ⊗ discrete.obj (N _⦋0⦌)) :=
  (lift ((discreteSpace.obj N).objPoint x)
    (lift ((discreteSpace.obj N).objPoint y) ((discreteSpace.obj N).objPoint z))).app
      (op (zeroIndex 0))

/-- The level of the space of composition witnesses is the homotopy fibre of the map to the
three vertices. -/
theorem compSpace_obj :
    ((discreteSpace.obj N).compSpace x y z).obj (op (zeroIndex 0)) =
      hoPullback (verticesMap N) (verticesPoint N x y z) :=
  rfl

/-- The triple of vertices picked by the map from the point. -/
theorem verticesPoint_app : (verticesPoint N x y z).app (op ⦋0⦌) pointVertex = (x, (y, z)) := by
  have hx := congrArg (fun φ : Δ[0] ⟶ discrete.obj (N _⦋0⦌) => φ.app (op ⦋0⦌) pointVertex)
    (objPoint_app N x)
  have hy := congrArg (fun φ : Δ[0] ⟶ discrete.obj (N _⦋0⦌) => φ.app (op ⦋0⦌) pointVertex)
    (objPoint_app N y)
  have hz := congrArg (fun φ : Δ[0] ⟶ discrete.obj (N _⦋0⦌) => φ.app (op ⦋0⦌) pointVertex)
    (objPoint_app N z)
  exact Prod.ext hx (Prod.ext hy hz)

/-- A triangle lies in the fibre of the map to the three vertices over `(x, y, z)` exactly when
its vertices are `x`, `y` and `z`. -/
theorem verticesMap_app_eq_iff (t : N _⦋2⦌) :
    (verticesMap N).app (op ⦋0⦌) t = (verticesPoint N x y z).app (op ⦋0⦌) pointVertex ↔
      N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op t = x ∧
        N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op t = y ∧
          N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op t = z := by
  rw [verticesPoint_app]
  change (N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op t,
    (N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op t,
      N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op t)) = (x, (y, z)) ↔ _
  constructor
  · intro h
    exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1,
      (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  · rintro ⟨h₁, h₂, h₃⟩
    rw [h₁, h₂, h₃]

/-- The underlying triangle of a composition witness over `(x, y, z)`. -/
noncomputable def compSimplex (t : ((discreteSpace.obj N).compSpace x y z).Obj) : N _⦋2⦌ :=
  (hoPullback.fst _ _).app (op ⦋0⦌) t

/-- The vertices of the underlying triangle of a composition witness over `(x, y, z)` are `x`,
`y` and `z`. -/
theorem compSimplex_vertices (t : ((discreteSpace.obj N).compSpace x y z).Obj) :
    N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op (compSimplex N x y z t) = x ∧
      N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op (compSimplex N x y z t) = y ∧
        N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op (compSimplex N x y z t) = z :=
  (verticesMap_app_eq_iff N x y z _).1
    (discreteFibre.fst_mem (F := verticesMap N) (g := verticesPoint N x y z)
      (hasConstantPaths₃ _ _ _) t)

/-- Every triangle of `N` with vertices `x`, `y`, `z` underlies a composition witness over
`(x, y, z)`. -/
theorem exists_compSimplex_eq (τ : N _⦋2⦌)
    (h₀ : N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op τ = x)
    (h₁ : N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op τ = y)
    (h₂ : N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op τ = z) :
    ∃ t : ((discreteSpace.obj N).compSpace x y z).Obj, compSimplex N x y z t = τ :=
  ⟨(discreteFibre.vertexEquiv (hasConstantPaths₃ _ _ _) (verticesMap N)
      (verticesPoint N x y z)).symm ⟨τ, (verticesMap_app_eq_iff N x y z τ).2 ⟨h₀, h₁, h₂⟩⟩,
    discreteFibre.fst_vertexEquiv_symm (hasConstantPaths₃ _ _ _) (verticesMap N)
      (verticesPoint N x y z) _⟩

/-- The first arrow of a composition witness is the face of its triangle opposite to the last
vertex. -/
theorem homEdge_compFirst (t : ((discreteSpace.obj N).compSpace x y z).Obj) :
    homEdge N x y (objMap ((discreteSpace.obj N).compFirst x y z) t) =
      N.δ 2 (compSimplex N x y z t) :=
  by
  unfold homEdge compSimplex objMap
  dsimp only [compFirst, hoPullbackFunctor.map]
  exact congrArg (fun φ : hoPullback (verticesMap N) (verticesPoint N x y z) ⟶
    discrete.obj (N _⦋1⦌) => φ.app (op ⦋0⦌) t) (hoPullback.map_fst _ _ _ _ _)

/-- The second arrow of a composition witness is the face of its triangle opposite to the first
vertex. -/
theorem homEdge_compSecond (t : ((discreteSpace.obj N).compSpace x y z).Obj) :
    homEdge N y z (objMap ((discreteSpace.obj N).compSecond x y z) t) =
      N.δ 0 (compSimplex N x y z t) :=
  by
  unfold homEdge compSimplex objMap
  dsimp only [compSecond, hoPullbackFunctor.map]
  exact congrArg (fun φ : hoPullback (verticesMap N) (verticesPoint N x y z) ⟶
    discrete.obj (N _⦋1⦌) => φ.app (op ⦋0⦌) t) (hoPullback.map_fst _ _ _ _ _)

/-- The composite arrow of a composition witness is the face of its triangle opposite to the
middle vertex. -/
theorem homEdge_compComposite (t : ((discreteSpace.obj N).compSpace x y z).Obj) :
    homEdge N x z (objMap ((discreteSpace.obj N).compComposite x y z) t) =
      N.δ 1 (compSimplex N x y z t) :=
  by
  unfold homEdge compSimplex objMap
  dsimp only [compComposite, hoPullbackFunctor.map]
  exact congrArg (fun φ : hoPullback (verticesMap N) (verticesPoint N x y z) ⟶
    discrete.obj (N _⦋1⦌) => φ.app (op ⦋0⦌) t) (hoPullback.map_fst _ _ _ _ _)

/-- In the discrete simplicial space of `N`, three arrows `f` from `x` to `y`, `g` from `y` to
`z` and `h` from `x` to `z` are, up to path components, the two sides and the composite of some
composition witness exactly when some triangle of `N` has the edges of `f`, `g` and `h` as its
three faces. -/
theorem exists_comp_iff (f : ((discreteSpace.obj N).homSpace x y).Obj)
    (g : ((discreteSpace.obj N).homSpace y z).Obj)
    (h : ((discreteSpace.obj N).homSpace x z).Obj) :
    (∃ t : ((discreteSpace.obj N).compSpace x y z).Obj,
        SSet.π₀.mk (objMap ((discreteSpace.obj N).compFirst x y z) t) = SSet.π₀.mk f ∧
        SSet.π₀.mk (objMap ((discreteSpace.obj N).compSecond x y z) t) = SSet.π₀.mk g ∧
        SSet.π₀.mk (objMap ((discreteSpace.obj N).compComposite x y z) t) = SSet.π₀.mk h) ↔
      Nonempty (SSet.Edge.CompStruct (homObjEquiv N x y f) (homObjEquiv N y z g)
        (homObjEquiv N x z h)) := by
  constructor
  · rintro ⟨t, h₁, h₂, h₃⟩
    refine ⟨SSet.Edge.CompStruct.mk (compSimplex N x y z t) ?_ ?_ ?_⟩
    · rw [← homEdge_compFirst]
      exact congrArg SSet.Edge.edge ((π₀_mk_eq_iff N x y _ _).1 h₁)
    · rw [← homEdge_compSecond]
      exact congrArg SSet.Edge.edge ((π₀_mk_eq_iff N y z _ _).1 h₂)
    · rw [← homEdge_compComposite]
      exact congrArg SSet.Edge.edge ((π₀_mk_eq_iff N x z _ _).1 h₃)
  · rintro ⟨c⟩
    have e₀ : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 := by
      decide
    have e₁ : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 = SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 := by
      decide
    have e₂ : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 = SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 := by
      decide
    have v₀ : N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op c.simplex = x := by
      rw [e₀, op_comp, Functor.map_comp_apply]
      exact (congrArg (N.δ 1) c.d₂).trans (homObjEquiv N x y f).src_eq
    have v₁ : N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op c.simplex = y := by
      rw [e₁, op_comp, Functor.map_comp_apply]
      exact (congrArg (N.δ 0) c.d₂).trans (homObjEquiv N x y f).tgt_eq
    have v₂ : N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op c.simplex = z := by
      rw [e₂, op_comp, Functor.map_comp_apply]
      exact (congrArg (N.δ 0) c.d₀).trans (homObjEquiv N y z g).tgt_eq
    obtain ⟨t, ht⟩ := exists_compSimplex_eq N x y z c.simplex v₀ v₁ v₂
    refine ⟨t, ?_, ?_, ?_⟩
    · refine (π₀_mk_eq_iff N x y _ _).2 (SSet.Edge.ext ?_)
      exact (homEdge_compFirst N x y z t).trans ((congrArg (N.δ 2) ht).trans c.d₂)
    · refine (π₀_mk_eq_iff N y z _ _).2 (SSet.Edge.ext ?_)
      exact (homEdge_compSecond N x y z t).trans ((congrArg (N.δ 0) ht).trans c.d₀)
    · refine (π₀_mk_eq_iff N x z _ _).2 (SSet.Edge.ext ?_)
      exact (homEdge_compComposite N x y z t).trans ((congrArg (N.δ 1) ht).trans c.d₁)

/-- The edges of `N` from `x` to `y` are the elements of the fibre of the source and target
map over `(x, y)`. -/
def edgeEquivFibre : N.Edge x y ≃ discreteFibre (endsMap N) (endsPoint N x y) where
  toFun e := ⟨e.edge, (endsMap_app_eq_iff N x y _).2 ⟨e.src_eq, e.tgt_eq⟩⟩
  invFun s := SSet.Edge.mk s.val ((endsMap_app_eq_iff N x y _).1 s.property).1
    ((endsMap_app_eq_iff N x y _).1 s.property).2
  left_inv _ := SSet.Edge.ext rfl
  right_inv _ := Subtype.ext rfl

variable {N} {M : SSet.{u}} (φ : N ⟶ M)

/-- The map of discrete simplicial spaces induced by a map of simplicial sets acts on objects
as that map acts on vertices. -/
theorem objMap_map (x : N _⦋0⦌) :
    objMap (discreteSpace.map φ) x = φ.app (op ⦋0⦌) x :=
  rfl

/-- The map induced on spaces of arrows by a map of simplicial sets acts on underlying edges as
that map. -/
theorem homObjEquiv_homSpaceMap (u : ((discreteSpace.obj N).homSpace x y).Obj) :
    homObjEquiv M _ _ (objMap (homSpaceMap (discreteSpace.map φ) x y) u) =
      (homObjEquiv N x y u).map φ := by
  apply SSet.Edge.ext
  change homEdge M _ _ _ = φ.app _ (homEdge N x y u)
  unfold homEdge objMap
  dsimp only [homSpaceMap, hoPullbackFunctor.map]
  exact congrArg (fun ψ : hoPullback (endsMap N) (endsPoint N x y) ⟶
    discrete.obj (M _⦋1⦌) => ψ.app (op ⦋0⦌) u) (hoPullback.map_fst _ _ _ _ _)

/-- The map induced on spaces of arrows from `x` to `y` by a map `φ` of simplicial sets is a
weak homotopy equivalence exactly when `φ` induces a bijection from the edges from `x` to `y`
to the edges between their images. -/
theorem isWeakEquivalence_homSpaceMap_iff :
    IsWeakEquivalence ((homSpaceMap (discreteSpace.map φ) x y).app (op (zeroIndex 0))) ↔
      Function.Bijective (fun e : N.Edge x y => e.map φ) := by
  dsimp only [homSpaceMap, hoPullbackFunctor.map]
  refine (isWeakEquivalence_hoPullback_map_discrete_iff (hasConstantPaths₂ _ _)
    (hasConstantPaths₂ _ _) (F := endsMap N) (g := endsPoint N x y)
    (F' := endsMap M) (g' := endsPoint M (φ.app _ x) (φ.app _ y))
    (fun e : N _⦋1⦌ => φ.app (op ⦋1⦌) e) _ _ _).trans ?_
  rw [← Equiv.comp_bijective _ (edgeEquivFibre M (φ.app _ x) (φ.app _ y)),
    ← Equiv.bijective_comp (edgeEquivFibre N x y).symm]
  rfl

/-! ### The nerve of a category -/

section Nerve

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

/-- The objects of the space of arrows from `x` to `y` of the nerve of a category, viewed as a
1-uple simplicial space with discrete levels, are the morphisms from `x` to `y`. -/
noncomputable def nerveHomEquiv (x y : C) :
    ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj ≃
      (x ⟶ y) :=
  (homObjEquiv (nerve C) (nerveEquiv.symm x) (nerveEquiv.symm y)).trans nerve.homEquiv

/-- The underlying edge of an arrow of the nerve is the edge of the corresponding morphism. -/
theorem homObjEquiv_eq_edgeMk {x y : C}
    (f : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj) :
    homObjEquiv (nerve C) _ _ f = nerve.edgeMk (nerveHomEquiv x y f) := by
  apply nerve.homEquiv.injective
  rw [nerve.homEquiv_edgeMk]
  rfl

/-- The identity arrow of an object of the nerve corresponds to the identity morphism. -/
theorem nerveHomEquiv_idHom (x : C) :
    nerveHomEquiv x x ((discreteSpace.obj (nerve C)).idHom (nerveEquiv.symm x)) = 𝟙 x := by
  have h := homObjEquiv_idHom (nerve C) (nerveEquiv.symm x)
  have h' := congrArg nerve.homEquiv h
  rw [nerve.homEquiv_id] at h'
  exact h'

/-- Two arrows of the nerve lie in the same path component of the space of arrows exactly when
they correspond to the same morphism. -/
theorem nerve_π₀_mk_eq_iff {x y : C}
    (f g : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj) :
    SSet.π₀.mk f = SSet.π₀.mk g ↔ nerveHomEquiv x y f = nerveHomEquiv x y g :=
  (π₀_mk_eq_iff (nerve C) _ _ f g).trans (nerve.homEquiv.apply_eq_iff_eq).symm

/-- In the nerve of a category, three arrows are, up to path components, the two sides and the
composite of some composition witness exactly when the third of the corresponding morphisms is
the composite of the first two. -/
theorem nerve_exists_comp_iff {x y z : C}
    (f : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj)
    (g : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm y) (nerveEquiv.symm z)).Obj)
    (h : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm z)).Obj) :
    (∃ t : ((discreteSpace.obj (nerve C)).compSpace (nerveEquiv.symm x) (nerveEquiv.symm y)
          (nerveEquiv.symm z)).Obj,
        SSet.π₀.mk (objMap ((discreteSpace.obj (nerve C)).compFirst _ _ _) t) = SSet.π₀.mk f ∧
        SSet.π₀.mk (objMap ((discreteSpace.obj (nerve C)).compSecond _ _ _) t) = SSet.π₀.mk g ∧
        SSet.π₀.mk (objMap ((discreteSpace.obj (nerve C)).compComposite _ _ _) t) =
          SSet.π₀.mk h) ↔
      nerveHomEquiv x y f ≫ nerveHomEquiv y z g = nerveHomEquiv x z h := by
  refine (exists_comp_iff (nerve C) _ _ _ f g h).trans ?_
  rw [homObjEquiv_eq_edgeMk f, homObjEquiv_eq_edgeMk g, homObjEquiv_eq_edgeMk h]
  exact nerve.nonempty_compStruct_iff _ _ _

/-- The map induced by a functor on the spaces of arrows between two objects of the nerves is a
weak homotopy equivalence exactly when the functor is bijective on the morphisms between those
objects. -/
theorem isWeakEquivalence_homSpaceMap_nerveMap_iff (F : C ⥤ D) (x y : (nerve C) _⦋0⦌) :
    IsWeakEquivalence
        ((homSpaceMap (discreteSpace.map (nerveMap F)) x y).app (op (zeroIndex 0))) ↔
      Function.Bijective (F.map : (nerveEquiv x ⟶ nerveEquiv y) → _) :=
  (isWeakEquivalence_homSpaceMap_iff x y (nerveMap F)).trans
    (bijective_edge_map_nerveMap_iff F x y)

end Nerve

end discreteSpace

end HigherCat
