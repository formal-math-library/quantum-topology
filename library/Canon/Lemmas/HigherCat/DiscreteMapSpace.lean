import Canon.Lemmas.HigherCat.DiscreteFibre
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Arrows and composition in a simplicial space with discrete levels

For a simplicial set `Y`, the simplicial space with discrete levels `Y ⋙ discrete` has, over two
vertices `x` and `y` of `Y`, the homotopy fibre of the map `(source, target)` from its level `1`
to the square of its level `0`. Its vertices, and its path components, are the edges of `Y` from
`x` to `y`. Likewise the vertices of the homotopy fibre of level `2` over three vertices are the
`2`-simplices of `Y` with these vertices, and the three edge maps between these homotopy fibres
are the three faces.

The file starts with facts about any simplicial space: maps of homotopy fibres induced by maps
of cospans send vertices with constant paths to vertices with constant paths
(`hoPullback.map_app_yonedaEquiv_lift_const`), and a triangle lies over its three vertices
(`const_comp_lift_vertices_eq`).

All statements are about explicit homotopy fibre products, so that they apply to any definition
of spaces of arrows that unfolds to them. For the nerve of a category, edges are arrows and
`2`-simplices witness composition, which gives the dictionary used to test spaces of arrows,
composition and invertibility on nerves.

A simplicial subset of a discrete simplicial set is discrete, so the degeneracy from level `0`
to level `1` is a weak homotopy equivalence onto a simplicial subset of level `1` exactly when
the vertices of that subset are the degenerate edges. For a nerve, the edges of isomorphisms
are the degenerate edges exactly when every isomorphism is an identity arrow.

## Main results

* `HigherCat.edgePoint`: the vertex of the homotopy fibre given by an edge of `Y`.
* `HigherCat.bijective_π₀_mk_edgePoint`: edges from `x` to `y` are the path components of the
  homotopy fibre.
* `HigherCat.exists_π₀_mk_app_hoPullback_map_eq_iff`: a vertex of the homotopy fibre of level `2`
  with prescribed classes of its three edges exists exactly when the three edges bound a
  `2`-simplex.
* `HigherCat.exists_compStruct_edgeOfSimplex_mk₁_iff_isIso`: an arrow of a category is an
  isomorphism exactly when its edge of the nerve has a right and a left inverse witnessed by
  `2`-simplices.
* `HigherCat.exists_isWeakEquivalence_σ_comp_discrete_iff`: the degeneracy as a weak homotopy
  equivalence onto a simplicial subset of level `1`.
* `HigherCat.forall_isIso_hom_iff_exists_σ_eq_iff`: the edges of isomorphisms in a nerve are the
  degenerate ones exactly when all isomorphisms are identity arrows.
-/

universe v u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section general

variable {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- The first component of the simplex of a homotopy fibre product given by the comparison map
of a commuting square with corner a standard simplex. -/
theorem hoPullback.fst_app_yonedaEquiv_lift {n : SimplexCategory}
    {a : SSet.stdSimplex.obj n ⟶ X} {b : SSet.stdSimplex.obj n ⟶ Y} (w : a ≫ f = b ≫ g) :
    (hoPullback.fst f g).app (op n) (SSet.yonedaEquiv (hoPullback.lift w)) =
      SSet.yonedaEquiv a := by
  rw [← SSet.yonedaEquiv_comp, hoPullback.lift_fst]

/-- The first component of the vertex of a homotopy fibre product given by a vertex `e` of the
first factor and a commuting square. -/
theorem hoPullback.fst_app_yonedaEquiv_lift_const (e : X _⦋0⦌) {b : Δ[0] ⟶ Y}
    (w : SSet.const e ≫ f = b ≫ g) :
    (hoPullback.fst f g).app (op ⦋0⦌) (SSet.yonedaEquiv (hoPullback.lift w)) = e :=
  (hoPullback.fst_app_yonedaEquiv_lift w).trans (SSet.yonedaEquiv_const e)

/-- The first component of the image of a simplex under the map of homotopy fibre products
induced by a map of cospans. -/
theorem hoPullback.map_fst_app (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (h₁ : f ≫ c = a ≫ f')
    (h₂ : g ≫ c = b ≫ g') (n : SimplexCategoryᵒᵖ) (t : (hoPullback f g).obj n) :
    (hoPullback.fst f' g').app n ((hoPullback.map a b c h₁ h₂).app n t) =
      a.app n ((hoPullback.fst f g).app n t) :=
  congrArg (fun φ : hoPullback f g ⟶ X' => φ.app n t) (hoPullback.map_fst a b c h₁ h₂)

/-- The map of homotopy fibres induced by a map of cospans sends the vertex given by a vertex
`s` of `X` with the constant path to the vertex given by the image of `s` with the constant
path. -/
theorem hoPullback.map_app_yonedaEquiv_lift_const {s : X _⦋0⦌} {q : Δ[0] ⟶ Z}
    (w : (SSet.const s : Δ[0] ⟶ X) ≫ f = 𝟙 Δ[0] ≫ q) (a : X ⟶ X') (c : Z ⟶ Z') {q' : Δ[0] ⟶ Z'}
    (h₁ : f ≫ c = a ≫ f') (h₂ : q ≫ c = 𝟙 Δ[0] ≫ q') {e : X' _⦋0⦌} (he : a.app (op ⦋0⦌) s = e)
    (w' : (SSet.const e : Δ[0] ⟶ X') ≫ f' = 𝟙 Δ[0] ≫ q') :
    (hoPullback.map a (𝟙 Δ[0]) c h₁ h₂).app (op ⦋0⦌) (SSet.yonedaEquiv (hoPullback.lift w)) =
      SSet.yonedaEquiv (hoPullback.lift w') := by
  rw [← SSet.yonedaEquiv_comp, hoPullback.lift_map]
  exact congrArg _ (hoPullback.lift_congr _ (by rw [SSet.const_comp, he]) (Category.comp_id _))

/-- A triangle of a simplicial space lies over its three vertices: if the edge of a point `s` of
level `2` from vertex `0` to vertex `1` lies over the pair of points `(x, y)` of level `0`, and
its edge from vertex `1` to vertex `2` over `(y, z)`, then `s` lies over `(x, y, z)`. -/
theorem const_comp_lift_vertices_eq (S : SimplicialObject SSet.{u}) {x y z : (S _⦋0⦌) _⦋0⦌}
    (s : (S _⦋2⦌) _⦋0⦌) {e₁ e₂ : (S _⦋1⦌) _⦋0⦌} (h₁ : (S.δ 2).app (op ⦋0⦌) s = e₁)
    (h₂ : (S.δ 0).app (op ⦋0⦌) s = e₂)
    (w₁ : (SSet.const e₁ : Δ[0] ⟶ S _⦋1⦌) ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const y))
    (w₂ : (SSet.const e₂ : Δ[0] ⟶ S _⦋1⦌) ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      𝟙 Δ[0] ≫ lift (SSet.const y) (SSet.const z)) :
    (SSet.const s : Δ[0] ⟶ S _⦋2⦌) ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) := by
  have hm₁ : (SSet.const s : Δ[0] ⟶ S _⦋2⦌) ≫ S.δ 2 = SSet.const e₁ := by
    rw [SSet.const_comp, h₁]
  have hm₂ : (SSet.const s : Δ[0] ⟶ S _⦋2⦌) ≫ S.δ 0 = SSet.const e₂ := by
    rw [SSet.const_comp, h₂]
  have v0 : S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op =
      S.δ 2 ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
    simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
    rfl
  have v1 : S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op =
      S.δ 2 ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := by
    simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
    rfl
  have v2 : S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op =
      S.δ 0 ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := by
    simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
    rfl
  have a₁ := congrArg (· ≫ fst _ _) w₁
  have b₁ := congrArg (· ≫ snd _ _) w₁
  have b₂ := congrArg (· ≫ snd _ _) w₂
  simp only [Category.assoc, lift_fst, lift_snd, Category.id_comp] at a₁ b₁ b₂
  ext : 1
  · simp only [Category.assoc, lift_fst, Category.id_comp]
    rw [v0, reassoc_of% hm₁, a₁]
  · ext : 1
    · simp only [Category.assoc, lift_fst, lift_snd, Category.id_comp]
      rw [v1, reassoc_of% hm₁, b₁]
    · simp only [Category.assoc, lift_snd, Category.id_comp]
      rw [v2, reassoc_of% hm₂, b₂]

/-- The three edges of the doubly degenerate triangle on a point `x` of a simplicial space are
the degenerate arrow on `x`. -/
theorem δ_app_map_const_two_zero (S : SimplicialObject SSet.{u}) (x : (S _⦋0⦌) _⦋0⦌) (i : Fin 3) :
    (S.δ i).app (op ⦋0⦌) ((S.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) x) =
      (S.σ 0).app (op ⦋0⦌) x := by
  have e : SimplexCategory.δ i ≫ SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 :=
    Subsingleton.elim _ _
  simp only [SimplicialObject.δ, SimplicialObject.σ, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, ← op_comp, e]

/-- A vertex lies over a point of a product exactly when it lies over its two components. -/
theorem lift_app_eq_lift_app_pointVertex_iff {A Z₁ Z₂ : SSet.{u}} (f₁ : A ⟶ Z₁) (f₂ : A ⟶ Z₂)
    (q₁ : Δ[0] ⟶ Z₁) (q₂ : Δ[0] ⟶ Z₂) (e : A _⦋0⦌) :
    (lift f₁ f₂).app (op ⦋0⦌) e = (lift q₁ q₂).app (op ⦋0⦌) pointVertex ↔
      f₁.app (op ⦋0⦌) e = q₁.app (op ⦋0⦌) pointVertex ∧
        f₂.app (op ⦋0⦌) e = q₂.app (op ⦋0⦌) pointVertex :=
  Prod.ext_iff

/-- A product of two discrete simplicial sets has only constant paths. -/
theorem hasConstantPaths_discrete_tensor (V W : Type u) :
    HasConstantPaths (discrete.obj V ⊗ discrete.obj W) :=
  (hasConstantPaths_discrete V).tensor (hasConstantPaths_discrete W)

/-- A product of three discrete simplicial sets has only constant paths. -/
theorem hasConstantPaths_discrete_tensor₃ (U V W : Type u) :
    HasConstantPaths (discrete.obj U ⊗ (discrete.obj V ⊗ discrete.obj W)) :=
  (hasConstantPaths_discrete U).tensor (hasConstantPaths_discrete_tensor V W)

end general

section arrows

variable (Y : SSet.{u})

/-- The source of a `1`-simplex, written as its restriction to the vertex `0`, is its face
`d₁`. -/
theorem map_const_zero_eq_δ (e : Y _⦋1⦌) :
    Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = Y.δ 1 e :=
  congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => Y.map φ.op e) SimplexCategory.δ_one_eq_const.symm

/-- The target of a `1`-simplex, written as its restriction to the vertex `1`, is its face
`d₀`. -/
theorem map_const_one_eq_δ (e : Y _⦋1⦌) :
    Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = Y.δ 0 e :=
  congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => Y.map φ.op e) SimplexCategory.δ_zero_eq_const.symm

/-- The vertex `0` of a `2`-simplex is the source of its face `d₂`. -/
theorem map_const_two_zero_eq (τ : Y _⦋2⦌) :
    Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op τ = Y.δ 1 (Y.δ 2 τ) := by
  have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 := by
    decide
  rw [h, op_comp, Functor.map_comp_apply]
  rfl

/-- The vertex `1` of a `2`-simplex is the target of its face `d₂`. -/
theorem map_const_two_one_eq (τ : Y _⦋2⦌) :
    Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op τ = Y.δ 0 (Y.δ 2 τ) := by
  have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 = SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 := by
    decide
  rw [h, op_comp, Functor.map_comp_apply]
  rfl

/-- The vertex `2` of a `2`-simplex is the target of its face `d₀`. -/
theorem map_const_two_two_eq (τ : Y _⦋2⦌) :
    Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op τ = Y.δ 0 (Y.δ 0 τ) := by
  have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 = SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 := by
    decide
  rw [h, op_comp, Functor.map_comp_apply]
  rfl

/-- A `1`-simplex of a simplicial set as an edge from its restriction to the vertex `0` to its
restriction to the vertex `1`. -/
def edgeOfSimplex (e : Y _⦋1⦌) :
    Y.Edge (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e)
      (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) :=
  SSet.Edge.mk e (map_const_zero_eq_δ Y e).symm (map_const_one_eq_δ Y e).symm

/-- The map sending an arrow of the simplicial space with discrete levels of `Y`, a point of
level `1`, to its source and its target. -/
noncomputable abbrev arrowEnds :
    (Y ⋙ discrete) _⦋1⦌ ⟶ (Y ⋙ discrete) _⦋0⦌ ⊗ (Y ⋙ discrete) _⦋0⦌ :=
  lift ((Y ⋙ discrete).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((Y ⋙ discrete).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The map sending a triangle of the simplicial space with discrete levels of `Y`, a point of
level `2`, to its three vertices. -/
noncomputable abbrev triangleVertices :
    (Y ⋙ discrete) _⦋2⦌ ⟶
      (Y ⋙ discrete) _⦋0⦌ ⊗ ((Y ⋙ discrete) _⦋0⦌ ⊗ (Y ⋙ discrete) _⦋0⦌) :=
  lift ((Y ⋙ discrete).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    (lift ((Y ⋙ discrete).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
      ((Y ⋙ discrete).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))

variable {Y} {x y z : Y _⦋0⦌}

/-- The point `(x, y)` of the square of level `0` of the simplicial space with discrete levels
of `Y`. -/
noncomputable abbrev pairPoint (x y : Y _⦋0⦌) :
    Δ[0] ⟶ (Y ⋙ discrete) _⦋0⦌ ⊗ (Y ⋙ discrete) _⦋0⦌ :=
  lift (SSet.const x) (SSet.const y)

/-- The point `(x, y, z)` of the cube of level `0` of the simplicial space with discrete levels
of `Y`. -/
noncomputable abbrev triplePoint (x y z : Y _⦋0⦌) :
    Δ[0] ⟶ (Y ⋙ discrete) _⦋0⦌ ⊗ ((Y ⋙ discrete) _⦋0⦌ ⊗ (Y ⋙ discrete) _⦋0⦌) :=
  lift (SSet.const x) (lift (SSet.const y) (SSet.const z))

/-- An edge of `Y` from `x` to `y`, viewed as a point of level `1` of the simplicial space with
discrete levels, has source `x` and target `y`. -/
theorem const_edge_comp_arrowEnds (e : Y.Edge x y) :
    SSet.const (X := Δ[0]) (Y := (Y ⋙ discrete) _⦋1⦌) e.edge ≫ arrowEnds Y =
      𝟙 Δ[0] ≫ pairPoint x y := by
  ext : 1
  · simp only [lift_fst, Category.id_comp, SSet.const_comp]
    exact congrArg SSet.const ((map_const_zero_eq_δ Y e.edge).trans e.src_eq)
  · simp only [lift_snd, Category.id_comp, SSet.const_comp]
    exact congrArg SSet.const ((map_const_one_eq_δ Y e.edge).trans e.tgt_eq)

/-- The vertex given by an edge `e` of `Y` from `x` to `y` in the homotopy fibre over `(x, y)`
of the map `(source, target)` of the simplicial space with discrete levels of `Y`: the edge
itself, with constant paths. -/
noncomputable def edgePoint (e : Y.Edge x y) :
    (hoPullback (arrowEnds Y) (pairPoint x y)) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (const_edge_comp_arrowEnds e))

/-- The component in level `1` of the vertex given by an edge is the edge. -/
theorem fst_edgePoint (e : Y.Edge x y) :
    (hoPullback.fst (arrowEnds Y) (pairPoint x y)).app (op ⦋0⦌) (edgePoint e) = e.edge :=
  hoPullback.fst_app_yonedaEquiv_lift_const (X := (Y ⋙ discrete) _⦋1⦌) e.edge
    (const_edge_comp_arrowEnds e)

/-- Two vertices of the homotopy fibre of `(source, target)` over `(x, y)` lie in the same path
component exactly when their components in level `1` are the same `1`-simplex of `Y`. -/
theorem π₀_mk_eq_mk_iff_fst_eq (v v' : (hoPullback (arrowEnds Y) (pairPoint x y)) _⦋0⦌) :
    SSet.π₀.mk v = SSet.π₀.mk v' ↔
      (hoPullback.fst (arrowEnds Y) (pairPoint x y)).app (op ⦋0⦌) v =
        (hoPullback.fst (arrowEnds Y) (pairPoint x y)).app (op ⦋0⦌) v' :=
  discreteFibre.π₀_mk_eq_iff (hasConstantPaths_discrete_tensor (Y _⦋0⦌) (Y _⦋0⦌))
    (A := Y _⦋1⦌) (arrowEnds Y) (pairPoint x y) v v'

/-- The path component of a vertex of the homotopy fibre of `(source, target)` over `(x, y)` is
that of the vertex given by an edge `e` exactly when its component in level `1` is `e`. -/
theorem π₀_mk_eq_mk_edgePoint_iff (v : (hoPullback (arrowEnds Y) (pairPoint x y)) _⦋0⦌)
    (e : Y.Edge x y) :
    SSet.π₀.mk v = SSet.π₀.mk (edgePoint e) ↔
      (hoPullback.fst (arrowEnds Y) (pairPoint x y)).app (op ⦋0⦌) v = e.edge := by
  rw [π₀_mk_eq_mk_iff_fst_eq, fst_edgePoint]

/-- The edges of `Y` from `x` to `y` are the path components of the homotopy fibre over `(x, y)`
of the map `(source, target)` of the simplicial space with discrete levels of `Y`. -/
theorem bijective_π₀_mk_edgePoint (x y : Y _⦋0⦌) :
    Function.Bijective (fun e : Y.Edge x y => SSet.π₀.mk (edgePoint e)) := by
  constructor
  · intro e e' h
    have h' := (π₀_mk_eq_mk_edgePoint_iff (edgePoint e) e').1 h
    rw [fst_edgePoint] at h'
    exact SSet.Edge.ext h'
  · intro u
    induction u with | _ v
    obtain ⟨h₀, h₁⟩ := (lift_app_eq_lift_app_pointVertex_iff _ _ _ _ _).1
      (discreteFibre.fst_mem (A := Y _⦋1⦌) (F := arrowEnds Y) (g := pairPoint x y)
        (hasConstantPaths_discrete_tensor (Y _⦋0⦌) (Y _⦋0⦌)) v)
    refine ⟨SSet.Edge.mk ((hoPullback.fst (arrowEnds Y) (pairPoint x y)).app (op ⦋0⦌) v)
      ((map_const_zero_eq_δ Y _).symm.trans h₀) ((map_const_one_eq_δ Y _).symm.trans h₁), ?_⟩
    exact ((π₀_mk_eq_mk_edgePoint_iff v _).2 rfl).symm

/-- A `2`-simplex of `Y` with vertices `x`, `y`, `z` is the component in level `2` of a vertex
of the homotopy fibre over `(x, y, z)` of the map sending a triangle to its vertices. -/
theorem exists_hoPullback_fst_app_eq_of_vertices (τ : Y _⦋2⦌)
    (h₀ : Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op τ = x)
    (h₁ : Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op τ = y)
    (h₂ : Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op τ = z) :
    ∃ t : (hoPullback (triangleVertices Y) (triplePoint x y z)) _⦋0⦌,
      (hoPullback.fst (triangleVertices Y) (triplePoint x y z)).app (op ⦋0⦌) t = τ :=
  ⟨(discreteFibre.vertexEquiv (hasConstantPaths_discrete_tensor₃ (Y _⦋0⦌) (Y _⦋0⦌) (Y _⦋0⦌))
      (A := Y _⦋2⦌) (triangleVertices Y) (triplePoint x y z)).symm
      ⟨τ, (lift_app_eq_lift_app_pointVertex_iff _ _ _ _ _).2
        ⟨h₀, (lift_app_eq_lift_app_pointVertex_iff _ _ _ _ _).2 ⟨h₁, h₂⟩⟩⟩,
    discreteFibre.fst_vertexEquiv_symm _ _ _ _⟩

/-- In the simplicial space with discrete levels of `Y`, a vertex of the homotopy fibre of
level `2` over `(x, y, z)` whose three edges, taken by maps of homotopy fibres over the faces
`d₂`, `d₀` and `d₁`, lie in the path components of three given edges of `Y` exists exactly when
these edges bound a `2`-simplex of `Y`. The maps `c₁`, `c₂`, `c₃` of the bases are arbitrary
maps compatible with the faces. -/
theorem exists_π₀_mk_app_hoPullback_map_eq_iff (e₀₁ : Y.Edge x y) (e₁₂ : Y.Edge y z)
    (e₀₂ : Y.Edge x z)
    (c₁ c₂ c₃ : (Y ⋙ discrete) _⦋0⦌ ⊗ ((Y ⋙ discrete) _⦋0⦌ ⊗ (Y ⋙ discrete) _⦋0⦌) ⟶
      (Y ⋙ discrete) _⦋0⦌ ⊗ (Y ⋙ discrete) _⦋0⦌)
    (h₁ : triangleVertices Y ≫ c₁ =
      SimplicialObject.δ (Y ⋙ discrete) (2 : Fin 3) ≫ arrowEnds Y)
    (h₁' : triplePoint x y z ≫ c₁ = 𝟙 Δ[0] ≫ pairPoint x y)
    (h₂ : triangleVertices Y ≫ c₂ =
      SimplicialObject.δ (Y ⋙ discrete) (0 : Fin 3) ≫ arrowEnds Y)
    (h₂' : triplePoint x y z ≫ c₂ = 𝟙 Δ[0] ≫ pairPoint y z)
    (h₃ : triangleVertices Y ≫ c₃ =
      SimplicialObject.δ (Y ⋙ discrete) (1 : Fin 3) ≫ arrowEnds Y)
    (h₃' : triplePoint x y z ≫ c₃ = 𝟙 Δ[0] ≫ pairPoint x z) :
    (∃ t : (hoPullback (triangleVertices Y) (triplePoint x y z)) _⦋0⦌,
      SSet.π₀.mk ((hoPullback.map (SimplicialObject.δ (Y ⋙ discrete) (2 : Fin 3)) (𝟙 Δ[0])
          c₁ h₁ h₁').app (op ⦋0⦌) t) = SSet.π₀.mk (edgePoint e₀₁) ∧
      SSet.π₀.mk ((hoPullback.map (SimplicialObject.δ (Y ⋙ discrete) (0 : Fin 3)) (𝟙 Δ[0])
          c₂ h₂ h₂').app (op ⦋0⦌) t) = SSet.π₀.mk (edgePoint e₁₂) ∧
      SSet.π₀.mk ((hoPullback.map (SimplicialObject.δ (Y ⋙ discrete) (1 : Fin 3)) (𝟙 Δ[0])
          c₃ h₃ h₃').app (op ⦋0⦌) t) = SSet.π₀.mk (edgePoint e₀₂)) ↔
      Nonempty (SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  constructor
  · rintro ⟨t, a₁, a₂, a₃⟩
    have b₁ := (π₀_mk_eq_mk_edgePoint_iff _ e₀₁).1 a₁
    have b₂ := (π₀_mk_eq_mk_edgePoint_iff _ e₁₂).1 a₂
    have b₃ := (π₀_mk_eq_mk_edgePoint_iff _ e₀₂).1 a₃
    rw [hoPullback.map_fst_app] at b₁ b₂ b₃
    exact ⟨SSet.Edge.CompStruct.mk
      ((hoPullback.fst (triangleVertices Y) (triplePoint x y z)).app (op ⦋0⦌) t) b₁ b₂ b₃⟩
  · rintro ⟨c⟩
    obtain ⟨t, ht⟩ := exists_hoPullback_fst_app_eq_of_vertices (x := x) (y := y) (z := z)
      c.simplex
      ((map_const_two_zero_eq Y _).trans (by rw [c.d₂]; exact e₀₁.src_eq))
      ((map_const_two_one_eq Y _).trans (by rw [c.d₂]; exact e₀₁.tgt_eq))
      ((map_const_two_two_eq Y _).trans (by rw [c.d₀]; exact e₁₂.tgt_eq))
    refine ⟨t, (π₀_mk_eq_mk_edgePoint_iff _ _).2 ?_, (π₀_mk_eq_mk_edgePoint_iff _ _).2 ?_,
      (π₀_mk_eq_mk_edgePoint_iff _ _).2 ?_⟩
    · rw [hoPullback.map_fst_app, ht]
      exact c.d₂
    · rw [hoPullback.map_fst_app, ht]
      exact c.d₀
    · rw [hoPullback.map_fst_app, ht]
      exact c.d₁

end arrows

section faces

/-- The face `d₀` of the face `d₂` of a `2`-simplex is the face `d₁` of its face `d₀`. -/
theorem δ_zero_δ_two (Y : SSet.{u}) (τ : Y _⦋2⦌) :
    Y.δ (0 : Fin 2) (Y.δ (2 : Fin 3) τ) = Y.δ (1 : Fin 2) (Y.δ (0 : Fin 3) τ) :=
  congrArg (fun φ : Y _⦋2⦌ ⟶ Y _⦋0⦌ => φ τ)
    (SimplicialObject.δ_comp_δ (X := Y) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))

/-- The face `d₀` of the face `d₁` of a `2`-simplex is the face `d₀` of its face `d₀`. -/
theorem δ_zero_δ_one (Y : SSet.{u}) (τ : Y _⦋2⦌) :
    Y.δ (0 : Fin 2) (Y.δ (1 : Fin 3) τ) = Y.δ (0 : Fin 2) (Y.δ (0 : Fin 3) τ) :=
  congrArg (fun φ : Y _⦋2⦌ ⟶ Y _⦋0⦌ => φ τ)
    (SimplicialObject.δ_comp_δ (X := Y) (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide))

/-- The face `d₁` of the face `d₂` of a `2`-simplex is the face `d₁` of its face `d₁`. -/
theorem δ_one_δ_two (Y : SSet.{u}) (τ : Y _⦋2⦌) :
    Y.δ (1 : Fin 2) (Y.δ (2 : Fin 3) τ) = Y.δ (1 : Fin 2) (Y.δ (1 : Fin 3) τ) :=
  congrArg (fun φ : Y _⦋2⦌ ⟶ Y _⦋0⦌ => φ τ)
    (SimplicialObject.δ_comp_δ (X := Y) (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide))

/-- The faces `d₀` and `d₁` of a degenerate edge are its vertex. -/
theorem δ_σ_zero (Y : SSet.{u}) (w : Y _⦋0⦌) :
    Y.δ (0 : Fin 2) (Y.σ (0 : Fin 1) w) = w ∧ Y.δ (1 : Fin 2) (Y.σ (0 : Fin 1) w) = w :=
  ⟨congrArg (fun φ : Y _⦋0⦌ ⟶ Y _⦋0⦌ => φ w)
      (SimplicialObject.δ_comp_σ_self (X := Y) (i := (0 : Fin 1))),
    congrArg (fun φ : Y _⦋0⦌ ⟶ Y _⦋0⦌ => φ w)
      (SimplicialObject.δ_comp_σ_succ (X := Y) (i := (0 : Fin 1)))⟩

/-- A `1`-simplex `e` and some edge back from its target to its source bound a `2`-simplex with
the degenerate edge on the source of `e` exactly when some `2`-simplex has face `d₂` equal to
`e` and face `d₁` degenerate on the source of `e`. -/
theorem exists_compStruct_edgeOfSimplex_id_iff (Y : SSet.{u}) (e : Y _⦋1⦌) :
    (∃ g : Y.Edge (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e)
        (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e),
      Nonempty (SSet.Edge.CompStruct (edgeOfSimplex Y e) g (SSet.Edge.id _))) ↔
    ∃ τ : Y _⦋2⦌, Y.δ (2 : Fin 3) τ = e ∧
      Y.δ (1 : Fin 3) τ = Y.σ (0 : Fin 1) (Y.δ (1 : Fin 2) e) := by
  constructor
  · rintro ⟨g, ⟨c⟩⟩
    refine ⟨c.simplex, c.d₂, c.d₁.trans ?_⟩
    rw [SSet.Edge.id_edge, map_const_zero_eq_δ]
  · rintro ⟨τ, h₂, h₁⟩
    refine ⟨SSet.Edge.mk (Y.δ (0 : Fin 3) τ) ?_ ?_, ⟨SSet.Edge.CompStruct.mk τ h₂ rfl ?_⟩⟩
    · rw [map_const_one_eq_δ, ← δ_zero_δ_two, h₂]
    · rw [map_const_zero_eq_δ, ← δ_zero_δ_one, h₁, (δ_σ_zero Y _).1]
    · rw [SSet.Edge.id_edge, map_const_zero_eq_δ, h₁]

/-- Some edge back from the target of a `1`-simplex `e` to its source and `e` bound a
`2`-simplex with the degenerate edge on the target of `e` exactly when some `2`-simplex has
face `d₀` equal to `e` and face `d₁` degenerate on the target of `e`. -/
theorem exists_compStruct_id_edgeOfSimplex_iff (Y : SSet.{u}) (e : Y _⦋1⦌) :
    (∃ h : Y.Edge (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e)
        (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e),
      Nonempty (SSet.Edge.CompStruct h (edgeOfSimplex Y e) (SSet.Edge.id _))) ↔
    ∃ τ : Y _⦋2⦌, Y.δ (0 : Fin 3) τ = e ∧
      Y.δ (1 : Fin 3) τ = Y.σ (0 : Fin 1) (Y.δ (0 : Fin 2) e) := by
  constructor
  · rintro ⟨g, ⟨c⟩⟩
    refine ⟨c.simplex, c.d₀, c.d₁.trans ?_⟩
    rw [SSet.Edge.id_edge, map_const_one_eq_δ]
  · rintro ⟨τ, h₀, h₁⟩
    refine ⟨SSet.Edge.mk (Y.δ (2 : Fin 3) τ) ?_ ?_, ⟨SSet.Edge.CompStruct.mk τ rfl h₀ ?_⟩⟩
    · rw [map_const_one_eq_δ, δ_one_δ_two, h₁, (δ_σ_zero Y _).2]
    · rw [map_const_zero_eq_δ, δ_zero_δ_two, h₀]
    · rw [SSet.Edge.id_edge, map_const_one_eq_δ, h₁]

end faces

section degenerate

variable {E V : Type u}

/-- A simplicial subset of a discrete simplicial set has the same simplices in every degree. -/
theorem mem_subcomplex_discrete_iff (A : (discrete.obj E).Subcomplex) (n : SimplexCategoryᵒᵖ)
    (e : E) : e ∈ A.obj n ↔ e ∈ A.obj (op ⦋0⦌) := by
  induction n using Opposite.rec with | _ n
  exact ⟨fun h => A.map (SimplexCategory.const ⦋0⦌ n 0).op h,
    fun h => A.map (SimplexCategory.const n ⦋0⦌ 0).op h⟩

/-- A simplicial subset of a discrete simplicial set is the discrete simplicial set on its set
of vertices. -/
def subcomplexDiscreteIso (A : (discrete.obj E).Subcomplex) :
    (A : SSet.{u}) ≅ discrete.obj (A.obj (op ⦋0⦌)) where
  hom :=
    { app := fun n => ↾fun s => ⟨s.1, (mem_subcomplex_discrete_iff A n s.1).1 s.2⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun n => ↾fun s => ⟨s.1, (mem_subcomplex_discrete_iff A n s.1).2 s.2⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A function `d : V → E` lifts to a map from the discrete simplicial set on `V` to a
simplicial subset `A` of the discrete simplicial set on `E` exactly when the values of `d` are
vertices of `A`. -/
theorem exists_lift_subcomplex_discrete_iff (d : V → E) (A : (discrete.obj E).Subcomplex) :
    (∃ φ : discrete.obj V ⟶ (A : SSet.{u}), φ ≫ A.ι = discrete.map (↾d)) ↔
      ∀ v, d v ∈ A.obj (op ⦋0⦌) := by
  constructor
  · rintro ⟨φ, hφ⟩ v
    have hd : A.ι.app (op ⦋0⦌) (φ.app (op ⦋0⦌) v) = d v :=
      congrArg (fun ψ : discrete.obj V ⟶ discrete.obj E => ψ.app (op ⦋0⦌) v) hφ
    rw [← hd]
    exact (φ.app (op ⦋0⦌) v).2
  · intro h
    exact ⟨discrete.map (↾(fun v => ⟨d v, h v⟩ : V → A.obj (op ⦋0⦌))) ≫
      (subcomplexDiscreteIso A).inv, rfl⟩

/-- A function `d : V → E` lifts to a weak homotopy equivalence from the discrete simplicial set
on `V` onto a simplicial subset `A` of the discrete simplicial set on `E` exactly when `d` is
injective and its image is the set of vertices of `A`. -/
theorem exists_isWeakEquivalence_subcomplex_discrete_iff (d : V → E)
    (A : (discrete.obj E).Subcomplex) :
    (∃ φ : discrete.obj V ⟶ (A : SSet.{u}),
        φ ≫ A.ι = discrete.map (↾d) ∧ IsWeakEquivalence φ) ↔
      Function.Injective d ∧ ∀ e : E, e ∈ A.obj (op ⦋0⦌) ↔ ∃ v, d v = e := by
  constructor
  · rintro ⟨φ, hφ, hw⟩
    have hd : ∀ v, A.ι.app (op ⦋0⦌) (φ.app (op ⦋0⦌) v) = d v := fun v =>
      congrArg (fun ψ : discrete.obj V ⟶ discrete.obj E => ψ.app (op ⦋0⦌) v) hφ
    have e : φ ≫ (subcomplexDiscreteIso A).hom =
        discrete.map (↾(fun v => φ.app (op ⦋0⦌) v : V → A.obj (op ⦋0⦌))) :=
      discrete_hom_ext fun v => rfl
    have hw' : IsWeakEquivalence (φ ≫ (subcomplexDiscreteIso A).hom) :=
      hw.comp (isWeakEquivalence_of_isIso (subcomplexDiscreteIso A).hom)
    rw [e] at hw'
    have hb := (isWeakEquivalence_discrete_map_iff _).1 hw'
    refine ⟨fun v v' h => hb.1 (Subtype.ext ((hd v).trans (h.trans (hd v').symm))), fun e => ?_⟩
    constructor
    · intro he
      obtain ⟨v, hv⟩ := hb.2 ⟨e, he⟩
      exact ⟨v, (hd v).symm.trans (congrArg Subtype.val hv)⟩
    · rintro ⟨v, rfl⟩
      rw [← hd v]
      exact (φ.app (op ⦋0⦌) v).2
  · rintro ⟨hi, hs⟩
    let d' : V → A.obj (op ⦋0⦌) := fun v => ⟨d v, (hs _).2 ⟨v, rfl⟩⟩
    have hb : Function.Bijective d' :=
      ⟨fun v v' h => hi (congrArg Subtype.val h), fun e => by
        obtain ⟨v, hv⟩ := (hs e.1).1 e.2
        exact ⟨v, Subtype.ext hv⟩⟩
    refine ⟨discrete.map (↾d') ≫ (subcomplexDiscreteIso A).inv, rfl, ?_⟩
    exact ((isWeakEquivalence_discrete_map_iff d').2 hb).comp (isWeakEquivalence_of_isIso _)

/-- The degeneracy from vertices to edges of a simplicial set is injective. -/
theorem σ_zero_injective (Y : SSet.{u}) : Function.Injective (Y.σ (0 : Fin 1)) := by
  intro v v' h
  have e := congrArg (Y.δ (0 : Fin 2)) h
  have hv : ∀ w : Y _⦋0⦌, Y.δ (0 : Fin 2) (Y.σ (0 : Fin 1) w) = w := fun w =>
    congrArg (fun φ : Y _⦋0⦌ ⟶ Y _⦋0⦌ => φ w)
      (SimplicialObject.δ_comp_σ_self (X := Y) (i := (0 : Fin 1)))
  rwa [hv, hv] at e

/-- In the simplicial space with discrete levels of a simplicial set `Y`, the degeneracy from
level `0` to level `1` lifts to a map into a simplicial subset `A` of level `1` exactly when
the degenerate edges of `Y` are vertices of `A`. -/
theorem exists_lift_σ_comp_discrete_iff (Y : SSet.{u})
    (A : ((Y ⋙ discrete) _⦋1⦌).Subcomplex) :
    (∃ φ : (Y ⋙ discrete) _⦋0⦌ ⟶ (A : SSet.{u}),
        φ ≫ A.ι = SimplicialObject.σ (Y ⋙ discrete) (0 : Fin 1)) ↔
      ∀ v, Y.σ (0 : Fin 1) v ∈ A.obj (op ⦋0⦌) :=
  exists_lift_subcomplex_discrete_iff (fun v => Y.σ (0 : Fin 1) v) A

/-- In the simplicial space with discrete levels of a simplicial set `Y`, the degeneracy from
level `0` to level `1` lifts to a weak homotopy equivalence onto a simplicial subset `A` of
level `1` exactly when the vertices of `A` are the degenerate edges of `Y`. -/
theorem exists_isWeakEquivalence_σ_comp_discrete_iff (Y : SSet.{u})
    (A : ((Y ⋙ discrete) _⦋1⦌).Subcomplex) :
    (∃ φ : (Y ⋙ discrete) _⦋0⦌ ⟶ (A : SSet.{u}),
        φ ≫ A.ι = SimplicialObject.σ (Y ⋙ discrete) (0 : Fin 1) ∧ IsWeakEquivalence φ) ↔
      ∀ e : Y _⦋1⦌, e ∈ A.obj (op ⦋0⦌) ↔ ∃ v, Y.σ (0 : Fin 1) v = e :=
  (exists_isWeakEquivalence_subcomplex_discrete_iff (fun v => Y.σ (0 : Fin 1) v) A).trans
    (and_iff_right (σ_zero_injective Y))

end degenerate

section nerve

variable {C : Type u} [Category.{v} C]

/-- The arrows of a category from `a` to `b` are the edges of its nerve from `a` to `b`. -/
theorem bijective_nerve_edgeMk (a b : C) :
    Function.Bijective (nerve.edgeMk : (a ⟶ b) → (nerve C).Edge _ _) :=
  ⟨fun f f' h => by
    rw [← nerve.homEquiv_edgeMk f, ← nerve.homEquiv_edgeMk f', h], nerve.edgeMk_surjective⟩

/-- An arrow `f` of a category has a right inverse exactly when, in the nerve, the edge of `f`
and some edge `g` compose to the identity edge of the source of `f`. -/
theorem exists_compStruct_edgeMk_id_iff {a b : C} (f : a ⟶ b) :
    (∃ g : (nerve C).Edge (nerveEquiv.symm b) (nerveEquiv.symm a),
        Nonempty (SSet.Edge.CompStruct (nerve.edgeMk f) g (SSet.Edge.id _))) ↔
      ∃ g : b ⟶ a, f ≫ g = 𝟙 a := by
  refine nerve.edgeMk_surjective.exists.trans (exists_congr fun g => ?_)
  rw [← nerve.edgeMk_id]
  exact nerve.nonempty_compStruct_iff f g (𝟙 a)

/-- An arrow `f` of a category has a left inverse exactly when, in the nerve, some edge `h` and
the edge of `f` compose to the identity edge of the target of `f`. -/
theorem exists_compStruct_id_edgeMk_iff {a b : C} (f : a ⟶ b) :
    (∃ h : (nerve C).Edge (nerveEquiv.symm b) (nerveEquiv.symm a),
        Nonempty (SSet.Edge.CompStruct h (nerve.edgeMk f) (SSet.Edge.id _))) ↔
      ∃ h : b ⟶ a, h ≫ f = 𝟙 b := by
  refine nerve.edgeMk_surjective.exists.trans (exists_congr fun h => ?_)
  rw [← nerve.edgeMk_id]
  exact nerve.nonempty_compStruct_iff h f (𝟙 b)

/-- An arrow of a category is an isomorphism exactly when it has a right inverse and a left
inverse. -/
theorem isIso_iff_exists_comp_eq_id {a b : C} (f : a ⟶ b) :
    IsIso f ↔ (∃ g : b ⟶ a, f ≫ g = 𝟙 a) ∧ ∃ h : b ⟶ a, h ≫ f = 𝟙 b := by
  constructor
  · intro hf
    exact ⟨⟨inv f, IsIso.hom_inv_id f⟩, ⟨inv f, IsIso.inv_hom_id f⟩⟩
  · rintro ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
    have e : h = g := by
      calc h = h ≫ 𝟙 a := (Category.comp_id h).symm
        _ = h ≫ f ≫ g := by rw [hg]
        _ = (h ≫ f) ≫ g := (Category.assoc _ _ _).symm
        _ = g := by rw [hh, Category.id_comp]
    exact ⟨g, hg, e ▸ hh⟩

/-- An arrow `f` of a category is an isomorphism exactly when, in the nerve, the edge of its
`1`-simplex has a right inverse and a left inverse, each witnessed by a `2`-simplex. -/
theorem exists_compStruct_edgeOfSimplex_mk₁_iff_isIso {a b : C} (f : a ⟶ b) :
    ((∃ g : (nerve C).Edge
          ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (ComposableArrows.mk₁ f))
          ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (ComposableArrows.mk₁ f)),
        Nonempty (SSet.Edge.CompStruct (edgeOfSimplex (nerve C) (ComposableArrows.mk₁ f)) g
          (SSet.Edge.id _))) ∧
      ∃ h : (nerve C).Edge
          ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (ComposableArrows.mk₁ f))
          ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (ComposableArrows.mk₁ f)),
        Nonempty (SSet.Edge.CompStruct h (edgeOfSimplex (nerve C) (ComposableArrows.mk₁ f))
          (SSet.Edge.id _))) ↔
      IsIso f :=
  (and_congr (exists_compStruct_edgeMk_id_iff f) (exists_compStruct_id_edgeMk_iff f)).trans
    (isIso_iff_exists_comp_eq_id f).symm

/-- If the `1`-simplex of an arrow `f` of a category is the `1`-simplex of an identity arrow,
then the source and the target of `f` are equal and `f` is the identity arrow. -/
theorem exists_eq_eqToHom_of_mk₁_id_eq {a b c : C} (f : a ⟶ b)
    (h : ComposableArrows.mk₁ (𝟙 c) = ComposableArrows.mk₁ f) : ∃ h : a = b, f = eqToHom h := by
  have ha : c = a := congrArg (fun X : ComposableArrows C 1 => X.obj 0) h
  have hb : c = b := congrArg (fun X : ComposableArrows C 1 => X.obj 1) h
  subst ha hb
  have hh : HEq (ComposableArrows.mk₁ (𝟙 c)).hom (ComposableArrows.mk₁ f).hom :=
    congr_arg_heq (fun X : ComposableArrows C 1 => X.hom) h
  exact ⟨rfl, (eq_of_heq hh).symm⟩

/-- The `1`-simplex of the identity arrow given by an equality of objects is the `1`-simplex of
the identity. -/
theorem mk₁_eqToHom {a b : C} (h : a = b) :
    ComposableArrows.mk₁ (eqToHom h) = ComposableArrows.mk₁ (𝟙 a) := by
  subst h
  rfl

variable (C) in
/-- In the nerve of a category, the `1`-simplices of isomorphisms are exactly the degenerate
ones if and only if every isomorphism of the category is an identity arrow. -/
theorem forall_isIso_hom_iff_exists_σ_eq_iff :
    (∀ e : ComposableArrows C 1,
        IsIso e.hom ↔ ∃ v : (nerve C) _⦋0⦌, (nerve C).σ (0 : Fin 1) v = e) ↔
      ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h := by
  constructor
  · intro H a b f hf
    obtain ⟨v, hv⟩ := (H (ComposableArrows.mk₁ f)).1 hf
    obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective v
    rw [nerve.σ_zero_nerveEquiv_symm] at hv
    exact exists_eq_eqToHom_of_mk₁_id_eq f hv
  · intro H e
    constructor
    · intro he
      obtain ⟨h, hh⟩ := H _ _ e.hom he
      refine ⟨nerveEquiv.symm e.left, ?_⟩
      rw [nerve.σ_zero_nerveEquiv_symm, ← mk₁_eqToHom h, ← hh, ComposableArrows.mk₁_hom]
    · rintro ⟨v, rfl⟩
      obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective v
      rw [nerve.σ_zero_nerveEquiv_symm]
      exact inferInstanceAs (IsIso (𝟙 c))

/-- In a partially ordered set, viewed as a category, every isomorphism is an identity
arrow. -/
theorem forall_isIso_eq_eqToHom_of_partialOrder (P : Type u) [PartialOrder P] (a b : P)
    (f : a ⟶ b) (hf : IsIso f) : ∃ h : a = b, f = eqToHom h :=
  ⟨le_antisymm (leOfHom f) (leOfHom (inv f)), Subsingleton.elim _ _⟩

/-- In the category with two objects and exactly one arrow between any two of them, the two
objects are isomorphic but different: not every isomorphism is an identity arrow. -/
theorem not_forall_isIso_eq_eqToHom_codiscrete_bool :
    ¬ ∀ (a b : Codiscrete Bool) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h := by
  intro H
  obtain ⟨h, -⟩ := H (Codiscrete.mk false) (Codiscrete.mk true) default
    ⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact Bool.false_ne_true (congrArg Codiscrete.as h)

end nerve

end HigherCat
