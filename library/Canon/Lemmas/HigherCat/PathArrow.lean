import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# Arrows of a simplicial space from paths of objects

In a simplicial space `X` a point of the space of arrows from `x` to `y` is a point `a` of `X_1`
with a path of objects from the source of `a` to `x` and a path from its target to `y`. This file
builds such points, and points of the spaces of composition witnesses, from arbitrary paths
(`mapSpace.pathPoint`, `compSpace.pathPoint`) and computes the three faces of a witness.

The application is that a path `γ` of objects from `x` to `y` makes `x` and `y` isomorphic in
the homotopy category: the degenerate arrow on `x`, with `γ` as one of its two paths, is an
arrow from `x` to `y` or from `y` to `x`; the doubly degenerate triangle on `x` composes the two
in either order; one composite is the identity arrow of `x`, and the other is joined to the
identity arrow of `y` by an edge of the space of arrows (`exists_inverse_arrows_of_path`). The
edge slides the degenerate arrow along `γ`, using the maximum map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`.

Conversely every point of a space of arrows is of this form (`mapSpace.exists_eq_pathPoint`).

For an (n+1)-uple simplicial space the levels `X_{m, 0, …, 0}` form a simplicial space
(`NUpleSimplicialSpace.zeroSlice`) whose spaces of arrows are the levels `(0, …, 0)` of the
n-uple spaces of arrows of `X`. For the 1-uple simplicial space of a simplicial space `Z` it is
`Z` (`NUpleSimplicialSpace.ofSimplicial_zeroSlice`).

When the space of objects of a simplicial space has at most one simplex in each dimension, the
homotopy fibres that define the spaces of arrows are isomorphic to the level `1` itself
(`hoPullback.isIso_fst_of_subsingleton`, `NUpleSimplicialSpace.ofSimplicial_exists_homSpace_iso`).
An isomorphism of n-uple simplicial spaces induces isomorphisms of the spaces of arrows
(`hoPullback.isIso_map`, `NUpleSimplicialSpace.isIso_homSpaceMap`).

A map of (n+1)-uple simplicial spaces also induces maps of the spaces of composition witnesses
(`NUpleSimplicialSpace.compSpaceMap`). These commute with the three faces of a witness, the
induced maps on spaces of arrows preserve identity arrows
(`NUpleSimplicialSpace.objMap_homSpaceMap_idHom`) and are compatible with composition of maps
(`NUpleSimplicialSpace.homSpaceMap_comp`). For a map `φ` of simplicial spaces they are weak
homotopy equivalences exactly when the maps `mapSpace.map φ x y` are
(`NUpleSimplicialSpace.isWeakEquivalence_homSpaceMap_ofSimplicial_iff`), and these send the
classes of identity arrows to such classes (`mapSpace.mapπ₀_map_idPoint`).
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section Paths

variable {Z Z' : SSet.{u}}

/-- The image of the path along `γ` under a map `φ` is the path along `γ ≫ φ`. -/
theorem pathSpace.ofHom_map (γ : Δ[1] ⟶ Z) (φ : Z ⟶ Z') :
    pathSpace.ofHom γ ≫ (ihom Δ[1]).map φ = pathSpace.ofHom (γ ≫ φ) := by
  unfold pathSpace.ofHom
  rw [← MonoidalClosed.curry_natural_right, Category.assoc]

/-- The constant path at a vertex `z` is the path along the constant map at `z`. -/
theorem pathSpace.const_comp_const (z : Z _⦋0⦌) :
    (SSet.const z : Δ[0] ⟶ Z) ≫ pathSpace.const Z = pathSpace.ofHom (SSet.const z) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, pathSpace.const, MonoidalClosed.uncurry_curry,
    pathSpace.ofHom, MonoidalClosed.uncurry_curry]
  simp [SSet.comp_const]

/-- Whiskering the end point `i` of the interval into the second factor of `Δ[1] ⊗ Δ[0]`. -/
theorem whiskerLeft_intervalVertex (i : Fin 2) :
    (Δ[1] : SSet.{u}) ◁ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) =
      fst Δ[1] Δ[0] ≫ lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := by
  ext : 1
  · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const, SSet.comp_const]

/-- The family of paths `t ↦ (s ↦ ρ (max s t))` starts, at `t = 0`, at the path along `ρ`. -/
theorem pathSpace.vertex_zero_comp_curry_intervalMax (ρ : Δ[1] ⟶ Z) :
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫
        MonoidalClosed.curry (intervalMax ≫ ρ) = pathSpace.ofHom ρ := by
  rw [← MonoidalClosed.curry_natural_left, pathSpace.ofHom, whiskerLeft_intervalVertex,
    Category.assoc, reassoc_of% lift_id_const_zero_intervalMax]

/-- The family of paths `t ↦ (s ↦ ρ (max s t))` ends, at `t = 1`, at the constant path at the
end point of `ρ`. -/
theorem pathSpace.vertex_one_comp_curry_intervalMax (ρ : Δ[1] ⟶ Z) :
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫
        MonoidalClosed.curry (intervalMax ≫ ρ) =
      ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ ρ) ≫
        pathSpace.const Z := by
  rw [← MonoidalClosed.curry_natural_left, pathSpace.const, ← MonoidalClosed.curry_natural_left,
    whiskerLeft_intervalVertex, Category.assoc, reassoc_of% lift_id_const_one_intervalMax,
    whiskerLeft_snd, ← Category.assoc, SSet.comp_const, ← Category.assoc (snd _ _),
    SSet.comp_const]

end Paths

section Points

variable (X : SimplicialObject SSet.{u})

/-- The point of the space of arrows from `x` to `y` given by an arrow `a` together with a path
`p` of objects from the source of `a` to `x` and a path `q` from the target of `a` to `y`. -/
noncomputable def mapSpace.pathPoint {x y : (X _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ X _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y) : Δ[0] ⟶ mapSpace X x y :=
  hoPullback.mk (SSet.const a) (𝟙 Δ[0]) (pathSpace.ofHom (lift p q))
    (by
      rw [pathSpace.ofHom_ev, comp_lift, comp_lift, hp₀, hq₀, SSet.const_comp, SSet.const_comp])
    (by rw [pathSpace.ofHom_ev, Category.id_comp, comp_lift, hp₁, hq₁])

/-- With constant paths, the point of an arrow is the point `mapSpace.point`. -/
theorem mapSpace.yonedaEquiv_pathPoint_const {x y : (X _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌)
    (hx : edgeSource X a = x) (hy : edgeTarget X a = y) :
    SSet.yonedaEquiv (mapSpace.pathPoint X a (SSet.const x) (SSet.const y)
      (by rw [SSet.comp_const, hx]) (SSet.comp_const _ _) (by rw [SSet.comp_const, hy])
      (SSet.comp_const _ _)) = mapSpace.point X a hx hy := by
  subst hx hy
  unfold mapSpace.pathPoint mapSpace.point
  congr 1
  rw [hoPullback.lift_eq_mk]
  congr 1
  rw [← Category.assoc, SSet.const_comp, pathSpace.const_comp_const]
  congr 1

/-- The point of an arrow with paths depends only on the arrow and the paths. -/
theorem mapSpace.pathPoint_congr {x y : (X _⦋0⦌) _⦋0⦌} {a a' : (X _⦋1⦌) _⦋0⦌} (ha : a = a')
    (p q : Δ[1] ⟶ X _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y)
    (hp₀' : intervalVertex 0 ≫ p = SSet.const (edgeSource X a'))
    (hq₀' : intervalVertex 0 ≫ q = SSet.const (edgeTarget X a')) :
    mapSpace.pathPoint X a p q hp₀ hp₁ hq₀ hq₁ = mapSpace.pathPoint X a' p q hp₀' hp₁ hq₀' hq₁ := by
  subst ha
  rfl

/-- A point of a homotopy fibre product built from components, followed by an induced map of
homotopy fibre products, is built from the images of the components. -/
theorem hoPullback.mk_map {K A B C A' B' C' : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'}
    {g' : B' ⟶ C'} (a : K ⟶ A) (b : K ⟶ B) (p : K ⟶ pathSpace C)
    (h₀ : a ≫ f = p ≫ pathSpace.ev C 0) (h₁ : b ≫ g = p ≫ pathSpace.ev C 1)
    (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C') (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    hoPullback.mk a b p h₀ h₁ ≫ hoPullback.map α β γ hf hg =
      hoPullback.mk (a ≫ α) (b ≫ β) (p ≫ (ihom Δ[1]).map γ)
        (by rw [Category.assoc, ← hf, reassoc_of% h₀, Category.assoc, pathSpace.map_ev])
        (by rw [Category.assoc, ← hg, reassoc_of% h₁, Category.assoc, pathSpace.map_ev]) :=
  hoPullback.hom_ext (by simp) (by simp) (by simp)

/-- Maps into a homotopy fibre product built from equal components are equal. -/
theorem hoPullback.mk_congr {K A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {a a' : K ⟶ A}
    {b b' : K ⟶ B} {p p' : K ⟶ pathSpace C} (h₀ : a ≫ f = p ≫ pathSpace.ev C 0)
    (h₁ : b ≫ g = p ≫ pathSpace.ev C 1) (ha : a = a') (hb : b = b') (hp : p = p') :
    hoPullback.mk a b p h₀ h₁ = hoPullback.mk a' b' p' (by rw [← ha, ← hp, h₀])
      (by rw [← hb, ← hp, h₁]) := by
  subst ha hb hp
  rfl

/-- The point of the space of composition witnesses over `(x, y, z)` given by a triangle `t`
together with paths of objects from the three vertices of `t` to `x`, `y` and `z`. -/
noncomputable def compSpace.pathPoint {x y z : (X _⦋0⦌) _⦋0⦌} (t : (X _⦋2⦌) _⦋0⦌)
    (p q r : Δ[1] ⟶ X _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (triangleVertex X t 0))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (triangleVertex X t 1))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y)
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (triangleVertex X t 2))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const z) : Δ[0] ⟶ compSpace X x y z :=
  hoPullback.mk (SSet.const t) (𝟙 Δ[0]) (pathSpace.ofHom (lift p (lift q r)))
    (by
      rw [pathSpace.ofHom_ev, comp_lift, comp_lift, comp_lift, comp_lift, hp₀, hq₀, hr₀,
        SSet.const_comp, SSet.const_comp, SSet.const_comp])
    (by rw [pathSpace.ofHom_ev, Category.id_comp, comp_lift, comp_lift, hp₁, hq₁, hr₁])

variable {x y z : (X _⦋0⦌) _⦋0⦌} (t : (X _⦋2⦌) _⦋0⦌) (p q r : Δ[1] ⟶ X _⦋0⦌)
  (hp₀ : intervalVertex 0 ≫ p = SSet.const (triangleVertex X t 0))
  (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
  (hq₀ : intervalVertex 0 ≫ q = SSet.const (triangleVertex X t 1))
  (hq₁ : intervalVertex 1 ≫ q = SSet.const y)
  (hr₀ : intervalVertex 0 ≫ r = SSet.const (triangleVertex X t 2))
  (hr₁ : intervalVertex 1 ≫ r = SSet.const z)

/-- The first arrow of the composition witness of a triangle with paths is the point of its
face `d₂` with the first two paths. -/
theorem compSpace.pathPoint_first :
    compSpace.pathPoint X t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ ≫ compSpace.first X x y z =
      mapSpace.pathPoint X ((X.δ 2).app (op ⦋0⦌) t) p q
        (hp₀.trans (congrArg SSet.const (edgeSource_δ X t 2).symm)) hp₁
        (hq₀.trans (congrArg SSet.const (edgeTarget_δ X t 2).symm)) hq₁ := by
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.mk_congr _ _ (SSet.const_comp _ _) (Category.comp_id _) ?_)
  rw [pathSpace.ofHom_map, comp_lift, lift_fst, lift_snd_assoc, lift_fst]

/-- The second arrow of the composition witness of a triangle with paths is the point of its
face `d₀` with the last two paths. -/
theorem compSpace.pathPoint_second :
    compSpace.pathPoint X t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ ≫ compSpace.second X x y z =
      mapSpace.pathPoint X ((X.δ 0).app (op ⦋0⦌) t) q r
        (hq₀.trans (congrArg SSet.const (edgeSource_δ X t 0).symm)) hq₁
        (hr₀.trans (congrArg SSet.const (edgeTarget_δ X t 0).symm)) hr₁ := by
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.mk_congr _ _ (SSet.const_comp _ _) (Category.comp_id _) ?_)
  rw [pathSpace.ofHom_map, lift_snd]

/-- The composite arrow of the composition witness of a triangle with paths is the point of
its face `d₁` with the first and the last path. -/
theorem compSpace.pathPoint_composite :
    compSpace.pathPoint X t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ ≫ compSpace.composite X x y z =
      mapSpace.pathPoint X ((X.δ 1).app (op ⦋0⦌) t) p r
        (hp₀.trans (congrArg SSet.const (edgeSource_δ X t 1).symm)) hp₁
        (hr₀.trans (congrArg SSet.const (edgeTarget_δ X t 1).symm)) hr₁ := by
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.mk_congr _ _ (SSet.const_comp _ _) (Category.comp_id _) ?_)
  rw [pathSpace.ofHom_map, comp_lift, lift_fst, lift_snd_assoc, lift_snd]

/-- The degenerate arrow on an object has that object as its source and as its target: the
degeneracy map `X_0 ⟶ X_1` followed by either end point map is the identity. -/
theorem σ_comp_map_const (j : Fin 2) :
    X.σ 0 ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op = 𝟙 _ := by
  have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  rw [SimplicialObject.σ, ← X.map_comp, ← op_comp, h, op_id, X.map_id]

/-- For a path `γ` of objects ending at `y`, the edge of the space of arrows from `y` to `y`
that runs through the degenerate arrows on the points `γ t`, each with the rest of the path
`γ` from `γ t` to `y` as both of its paths. -/
noncomputable def mapSpace.pathEdge {y : (X _⦋0⦌) _⦋0⦌} (γ : Δ[1] ⟶ X _⦋0⦌)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const y) : Δ[1] ⟶ mapSpace X y y :=
  hoPullback.mk (γ ≫ X.σ 0) (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
    (MonoidalClosed.curry (intervalMax ≫ lift γ γ))
    (by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
        reassoc_of% lift_const_zero_id_intervalMax, Category.assoc, comp_lift,
        σ_comp_map_const, σ_comp_map_const, comp_lift, Category.comp_id])
    (by
      have h : intervalVertex 1 ≫ lift γ γ = lift (SSet.const y) (SSet.const y) := by
        rw [comp_lift, h₁]
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
        reassoc_of% lift_const_one_id_intervalMax,
        ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
          (SSet.stdSimplex.obj₀Equiv.symm 1), Category.assoc, h])

/-- The edge `mapSpace.pathEdge` starts at the degenerate arrow on the start `x` of the path,
with the path `γ` as both of its paths. -/
theorem mapSpace.vertex_zero_comp_pathEdge {x y : (X _⦋0⦌) _⦋0⦌} (γ : Δ[1] ⟶ X _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ γ = SSet.const x) (h₁ : intervalVertex 1 ≫ γ = SSet.const y) :
    intervalVertex 0 ≫ mapSpace.pathEdge X γ h₁ =
      mapSpace.pathPoint X ((X.σ 0).app (op ⦋0⦌) x) γ γ
        (h₀.trans (congrArg SSet.const (mapSpace.edgeSource_σ X x).symm)) h₁
        (h₀.trans (congrArg SSet.const (mapSpace.edgeTarget_σ X x).symm)) h₁ := by
  refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
  · rw [← Category.assoc, h₀, SSet.const_comp]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact pathSpace.vertex_zero_comp_curry_intervalMax _

/-- The edge `mapSpace.pathEdge` ends at the identity arrow of the end `y` of the path. -/
theorem mapSpace.vertex_one_comp_pathEdge {y : (X _⦋0⦌) _⦋0⦌} (γ : Δ[1] ⟶ X _⦋0⦌)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const y) :
    intervalVertex 1 ≫ mapSpace.pathEdge X γ h₁ = hoPullback.lift (mapSpace.idPoint_comm X y) := by
  rw [hoPullback.lift_eq_mk]
  refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
  · rw [← Category.assoc, h₁, SSet.const_comp]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [pathSpace.vertex_one_comp_curry_intervalMax, comp_lift, h₁, ← Category.assoc,
      mapSpace.idPoint_comm, Category.id_comp]

/-- The edge of a simplicial set given by a map from the interval, between the vertices given
by the restrictions of the map to the two end points. -/
noncomputable def edgeOfEndpoints {K : SSet.{u}} (E : Δ[1] ⟶ K) {a b : Δ[0] ⟶ K}
    (ha : intervalVertex 0 ≫ E = a) (hb : intervalVertex 1 ≫ E = b) :
    SSet.Edge (SSet.yonedaEquiv a) (SSet.yonedaEquiv b) :=
  SSet.Edge.mk (SSet.yonedaEquiv E)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const, ha])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const, hb])

/-- Every point of the space of arrows from `x` to `y` is given by an arrow together with a
path of objects from its source to `x` and a path from its target to `y`. -/
theorem mapSpace.exists_eq_pathPoint {x y : (X _⦋0⦌) _⦋0⦌} (φ : Δ[0] ⟶ mapSpace X x y) :
    ∃ (a : (X _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ X _⦋0⦌)
      (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X a))
      (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
      (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X a))
      (hq₁ : intervalVertex 1 ≫ q = SSet.const y),
      φ = mapSpace.pathPoint X a p q hp₀ hp₁ hq₀ hq₁ := by
  obtain ⟨ρ, hρ⟩ := pathSpace.exists_ofHom_eq (φ ≫ hoPullback.path _ _)
  have ha := eq_const_yonedaEquiv (φ ≫ hoPullback.fst _ _)
  have c₀ : (φ ≫ hoPullback.fst _ _) ≫ lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      (φ ≫ hoPullback.path _ _) ≫ pathSpace.ev _ 0 :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hoPullback.condition₀ _ _)).trans
      (Category.assoc _ _ _).symm)
  have c₁ : (φ ≫ hoPullback.snd _ _) ≫
      (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌) =
      (φ ≫ hoPullback.path _ _) ≫ pathSpace.ev _ 1 :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hoPullback.condition₁ _ _)).trans
      (Category.assoc _ _ _).symm)
  rw [← hρ, pathSpace.ofHom_ev] at c₀ c₁
  rw [ha] at c₀
  have hb : φ ≫ hoPullback.snd _ _ = 𝟙 Δ[0] := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hb, Category.id_comp] at c₁
  refine ⟨SSet.yonedaEquiv (φ ≫ hoPullback.fst _ _), ρ ≫ fst _ _, ρ ≫ snd _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← c₀, Category.assoc, lift_fst, SSet.const_comp]
  · rw [← Category.assoc, ← c₁, lift_fst]
  · rw [← Category.assoc, ← c₀, Category.assoc, lift_snd, SSet.const_comp]
  · rw [← Category.assoc, ← c₁, lift_snd]
  · refine (hoPullback.mk_eta φ).symm.trans (hoPullback.mk_congr _ _ ha hb ?_)
    refine hρ.symm.trans (congrArg pathSpace.ofHom ?_)
    ext : 1
    · rw [lift_fst]
    · rw [lift_snd]

/-- Every point of the space of arrows from `x` to `y` comes with an arrow whose source is
joined to `x` and whose target is joined to `y` by an edge of the space of objects. -/
theorem mapSpace.exists_edges {x y : (X _⦋0⦌) _⦋0⦌} (f : (mapSpace X x y) _⦋0⦌) :
    ∃ a : (X _⦋1⦌) _⦋0⦌, Nonempty (SSet.Edge (edgeSource X a) x) ∧
      Nonempty (SSet.Edge (edgeTarget X a) y) := by
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, -⟩ :=
    mapSpace.exists_eq_pathPoint X (SSet.yonedaEquiv.symm f)
  refine ⟨a, ⟨?_⟩, ⟨?_⟩⟩
  · have e := edgeOfEndpoints p hp₀ hp₁
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
  · have e := edgeOfEndpoints q hq₀ hq₁
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e

/-- A path `γ` of objects of a simplicial space from `x` to `y` gives an arrow `f` from `x` to
`y` and an arrow `g` from `y` to `x`, both the degenerate arrow on `x` with the path `γ` on one
side, together with two composition witnesses, both the doubly degenerate triangle on `x`: one
has the arrows `f`, `g` and the identity arrow of `x` as its three faces, the other has the
arrows `g`, `f` and an arrow joined to the identity arrow of `y` by an edge of the space of
arrows from `y` to `y`. -/
theorem exists_inverse_arrows_of_path {x y : (X _⦋0⦌) _⦋0⦌} (γ : Δ[1] ⟶ X _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ γ = SSet.const x) (h₁ : intervalVertex 1 ≫ γ = SSet.const y) :
    ∃ (f : (mapSpace X x y) _⦋0⦌) (g : (mapSpace X y x) _⦋0⦌) (t : (compSpace X x y x) _⦋0⦌)
      (t' : (compSpace X y x y) _⦋0⦌),
      (compSpace.first X x y x).app (op ⦋0⦌) t = f ∧
      (compSpace.second X x y x).app (op ⦋0⦌) t = g ∧
      (compSpace.composite X x y x).app (op ⦋0⦌) t = mapSpace.idPoint X x ∧
      (compSpace.first X y x y).app (op ⦋0⦌) t' = g ∧
      (compSpace.second X y x y).app (op ⦋0⦌) t' = f ∧
      Nonempty (SSet.Edge ((compSpace.composite X y x y).app (op ⦋0⦌) t')
        (mapSpace.idPoint X y)) := by
  have hc : ∀ j : Fin 3, intervalVertex 0 ≫ (SSet.const x : Δ[1] ⟶ X _⦋0⦌) =
      SSet.const (triangleVertex X ((X.σ 0).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) x)) j) := by
    intro j
    rw [SSet.comp_const]
    congr 1
    have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.σ (0 : Fin 2) ≫
        SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    simp only [triangleVertex, SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
      ← op_comp, h, op_id, X.map_id]
    rfl
  have hγ : ∀ j : Fin 3, intervalVertex 0 ≫ γ =
      SSet.const (triangleVertex X ((X.σ 0).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) x)) j) :=
    fun j => h₀.trans ((SSet.comp_const _ _).symm.trans (hc j))
  have hx₁ : intervalVertex 1 ≫ (SSet.const x : Δ[1] ⟶ X _⦋0⦌) = SSet.const x :=
    SSet.comp_const _ _
  have hs : intervalVertex 0 ≫ (SSet.const x : Δ[1] ⟶ X _⦋0⦌) =
      SSet.const (edgeSource X ((X.σ 0).app (op ⦋0⦌) x)) := by
    rw [SSet.comp_const, mapSpace.edgeSource_σ]
  have ht : intervalVertex 0 ≫ (SSet.const x : Δ[1] ⟶ X _⦋0⦌) =
      SSet.const (edgeTarget X ((X.σ 0).app (op ⦋0⦌) x)) := by
    rw [SSet.comp_const, mapSpace.edgeTarget_σ]
  have hs' : intervalVertex 0 ≫ γ = SSet.const (edgeSource X ((X.σ 0).app (op ⦋0⦌) x)) := by
    rw [h₀, mapSpace.edgeSource_σ]
  have ht' : intervalVertex 0 ≫ γ = SSet.const (edgeTarget X ((X.σ 0).app (op ⦋0⦌) x)) := by
    rw [h₀, mapSpace.edgeTarget_σ]
  refine ⟨SSet.yonedaEquiv (mapSpace.pathPoint X ((X.σ 0).app (op ⦋0⦌) x) (SSet.const x) γ
      hs hx₁ ht' h₁),
    SSet.yonedaEquiv (mapSpace.pathPoint X ((X.σ 0).app (op ⦋0⦌) x) γ (SSet.const x)
      hs' h₁ ht hx₁),
    SSet.yonedaEquiv (compSpace.pathPoint X ((X.σ 0).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) x))
      (SSet.const x) γ (SSet.const x) (hc 0) hx₁ (hγ 1) h₁ (hc 2) hx₁),
    SSet.yonedaEquiv (compSpace.pathPoint X ((X.σ 0).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) x))
      γ (SSet.const x) γ (hγ 0) h₁ (hc 1) hx₁ (hγ 2) h₁), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_first X _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr X (δ_σ_σ x 2) _ _ _ _ _ _ _ _)))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_second X _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr X (δ_σ_σ x 0) _ _ _ _ _ _ _ _)))
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_composite X _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr X (δ_σ_σ x 1) _ _ _ _ _ _ hs ht))).trans ?_)
    exact mapSpace.yonedaEquiv_pathPoint_const X _ (mapSpace.edgeSource_σ X x)
      (mapSpace.edgeTarget_σ X x)
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_first X _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr X (δ_σ_σ x 2) _ _ _ _ _ _ _ _)))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_second X _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr X (δ_σ_σ x 0) _ _ _ _ _ _ _ _)))
  · have h : (compSpace.composite X y x y).app (op ⦋0⦌)
        (SSet.yonedaEquiv (compSpace.pathPoint X
          ((X.σ 0).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) x)) γ (SSet.const x) γ (hγ 0) h₁ (hc 1) hx₁
          (hγ 2) h₁)) =
        SSet.yonedaEquiv (mapSpace.pathPoint X ((X.σ 0).app (op ⦋0⦌) x) γ γ hs' h₁ ht' h₁) :=
      (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
        ((compSpace.pathPoint_composite X _ _ _ _ _ _ _ _ _ _).trans
          (mapSpace.pathPoint_congr X (δ_σ_σ x 1) _ _ _ _ _ _ _ _)))
    rw [h]
    exact ⟨edgeOfEndpoints (mapSpace.pathEdge X γ h₁) (mapSpace.vertex_zero_comp_pathEdge X γ h₀ h₁)
      (mapSpace.vertex_one_comp_pathEdge X γ h₁)⟩

/-- An edge of the space of objects of a simplicial space from `x` to `y` gives an arrow `f`
from `x` to `y`, an arrow `g` from `y` to `x` and two composition witnesses: one has the arrows
`f`, `g` and the identity arrow of `x` as its three faces, the other has the arrows `g`, `f` and
an arrow joined to the identity arrow of `y` by an edge of the space of arrows from `y`
to `y`. -/
theorem exists_inverse_arrows_of_edge {x y : (X _⦋0⦌) _⦋0⦌} (e : SSet.Edge x y) :
    ∃ (f : (mapSpace X x y) _⦋0⦌) (g : (mapSpace X y x) _⦋0⦌) (t : (compSpace X x y x) _⦋0⦌)
      (t' : (compSpace X y x y) _⦋0⦌),
      (compSpace.first X x y x).app (op ⦋0⦌) t = f ∧
      (compSpace.second X x y x).app (op ⦋0⦌) t = g ∧
      (compSpace.composite X x y x).app (op ⦋0⦌) t = mapSpace.idPoint X x ∧
      (compSpace.first X y x y).app (op ⦋0⦌) t' = g ∧
      (compSpace.second X y x y).app (op ⦋0⦌) t' = f ∧
      Nonempty (SSet.Edge ((compSpace.composite X y x y).app (op ⦋0⦌) t')
        (mapSpace.idPoint X y)) :=
  exists_inverse_arrows_of_path X _ (intervalVertex_zero_comp_edge e)
    (intervalVertex_one_comp_edge e)

end Points

/-! ### Homotopy fibres over a base with one simplex in each dimension -/

section Point

variable {X Z : SSet.{u}}

/-- Two maps into a simplicial set with at most one simplex in each dimension are equal. -/
theorem hom_ext_of_subsingleton (hZ : ∀ n, Subsingleton (Z.obj n)) {K : SSet.{u}}
    (φ ψ : K ⟶ Z) : φ = ψ := by
  ext n x
  exact (hZ n).elim _ _

/-- Over a base with at most one simplex in each dimension, the homotopy fibre of a map `f`
over a point is isomorphic to the source of `f`, by the projection. -/
theorem hoPullback.isIso_fst_of_subsingleton (hZ : ∀ n, Subsingleton (Z.obj n)) (f : X ⟶ Z)
    (g : Δ[0] ⟶ Z) : IsIso (hoPullback.fst f g) := by
  have w : 𝟙 X ≫ f = SSet.stdSimplex.isTerminalObj₀.from X ≫ g := hom_ext_of_subsingleton hZ _ _
  refine ⟨hoPullback.lift w, ?_, hoPullback.lift_fst w⟩
  apply hoPullback.hom_ext
  · rw [Category.assoc, hoPullback.lift_fst, Category.comp_id, Category.id_comp]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply MonoidalClosed.uncurry_injective
    exact hom_ext_of_subsingleton hZ _ _

end Point

/-! ### Isomorphisms of cospans -/

section IsoMap

variable {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- A map of cospans whose three components are isomorphisms induces an isomorphism of homotopy
fibre products. -/
theorem hoPullback.isIso_map (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') [IsIso α] [IsIso β]
    [IsIso γ] (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    IsIso (hoPullback.map α β γ hf hg) := by
  have hf' : f' ≫ inv γ = inv α ≫ f := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← hf, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hg' : g' ≫ inv γ = inv β ≫ g := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← hg, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine ⟨hoPullback.map (inv α) (inv β) (inv γ) hf' hg', ?_, ?_⟩
  · apply hoPullback.hom_ext <;> simp
  · apply hoPullback.hom_ext <;> simp

end IsoMap

namespace NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The simplicial space of the levels `X_{m, 0, …, 0}` of an (n+1)-uple simplicial space `X`.
Its space of arrows between two objects is the level `(0, …, 0)` of the n-uple space of arrows
of `X`, and likewise for composition witnesses and their three faces. -/
def zeroSlice : SimplicialObject SSet.{u} :=
  X.curry ⋙ (evaluation _ _).obj (op (zeroIndex n))

/-- An object of `X`, as a point of level `0` of the simplicial space `X.zeroSlice`. -/
def objZero (x : X.Obj) : (X.zeroSlice _⦋0⦌) _⦋0⦌ :=
  (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) x

/-- The level `(0, …, 0)` of the n-uple space of arrows of `X` is the space of arrows of the
simplicial space `X.zeroSlice`. -/
theorem homSpace_obj_zeroIndex (x y : X.Obj) :
    (X.homSpace x y).obj (op (zeroIndex n)) =
      mapSpace X.zeroSlice (X.objZero x) (X.objZero y) :=
  rfl

/-- The identity arrow of an object of `X` is the identity point of the space of arrows of the
simplicial space `X.zeroSlice`. -/
theorem idHom_eq_idPoint (x : X.Obj) :
    X.idHom x = mapSpace.idPoint X.zeroSlice (X.objZero x) := by
  unfold idHom mapSpace.idPoint
  congr 1
  apply hoPullback.lift_congr
  · exact SSet.const_comp _ _
  · rfl

variable {X} {Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- An isomorphism of (n+1)-uple simplicial spaces induces isomorphisms of the spaces of
arrows. -/
theorem isIso_homSpaceMap (f : X ⟶ Y) [IsIso f] (x y : X.Obj) : IsIso (homSpaceMap f x y) := by
  have h : ∀ k, IsIso ((homSpaceMap f x y).app k) := by
    intro k
    have h1 : ∀ a : SimplexCategoryᵒᵖ, IsIso (((curryMap f).app a).app k) := fun a =>
      inferInstanceAs (IsIso (f.app _))
    have := h1 (op ⦋1⦌)
    have := h1 (op ⦋0⦌)
    dsimp only [homSpaceMap, hoPullbackFunctor.map]
    have h3 : IsIso (((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app k) :=
      inferInstanceAs (IsIso (((curryMap f).app (op ⦋0⦌)).app k ⊗ₘ
        ((curryMap f).app (op ⦋0⦌)).app k))
    have h2 : IsIso (NatTrans.app
        (𝟙 ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}))) k) :=
      inferInstanceAs (IsIso (𝟙 _))
    exact hoPullback.isIso_map _ _ _ _ _
  exact NatIso.isIso_of_isIso_app _

/-- The map induced on spaces of arrows covers the map of the levels `X_{1, •}`. -/
theorem homSpaceMap_app_comp_fst (f : X ⟶ Y) (x y : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (homSpaceMap f x y).app k ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ ((curryMap f).app (op ⦋1⦌)).app k := by
  dsimp only [homSpaceMap, hoPullbackFunctor.map]
  exact hoPullback.map_fst _ _ _ _ _

/-- The simplicial space of levels of the 1-uple simplicial space of a simplicial space `Z` is
`Z` itself. -/
theorem ofSimplicial_zeroSlice (Z : SimplicialObject SSet.{u}) :
    (ofSimplicial.obj Z).zeroSlice = Z :=
  rfl

/-- An object of the 1-uple simplicial space of a simplicial space `Z`, as a point of level `0`
of its simplicial space of levels, is the same point of `Z_0`. -/
theorem ofSimplicial_objZero (Z : SimplicialObject SSet.{u}) (x : (Z _⦋0⦌) _⦋0⦌) :
    (ofSimplicial.obj Z).objZero x = x := by
  have h : Z.map ((toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) 0).op = 𝟙 _ := by
    rw [show (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) 0 = 𝟙 ⦋0⦌ from
      Subsingleton.elim _ _]
    exact Z.map_id _
  change (Z.map ((toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) 0).op).app (op ⦋0⦌) x = x
  rw [h]
  rfl

/-- For a map `φ` of simplicial spaces whose spaces of objects have at most one simplex in each
dimension, the spaces of arrows between any objects are isomorphic to the levels `1`, and the
map induced by `φ` on spaces of arrows corresponds to the component of `φ` at level `1`. -/
theorem ofSimplicial_exists_homSpace_iso {Z Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z')
    (hZ : ∀ n, Subsingleton ((Z _⦋0⦌).obj n)) (hZ' : ∀ n, Subsingleton ((Z' _⦋0⦌).obj n))
    (x x' : (ofSimplicial.obj Z).Obj) :
    ∃ (e : ((ofSimplicial.obj Z).homSpace x x').obj (op (zeroIndex 0)) ≅ Z _⦋1⦌)
      (e' : ((ofSimplicial.obj Z').homSpace (objMap (ofSimplicial.map φ) x)
        (objMap (ofSimplicial.map φ) x')).obj (op (zeroIndex 0)) ≅ Z' _⦋1⦌),
      (homSpaceMap (ofSimplicial.map φ) x x').app (op (zeroIndex 0)) ≫ e'.hom =
        e.hom ≫ φ.app (op ⦋1⦌) := by
  have i₁ := hoPullback.isIso_fst_of_subsingleton (Z := Z _⦋0⦌ ⊗ Z _⦋0⦌)
    (fun n => by
      change Subsingleton ((Z _⦋0⦌).obj n × (Z _⦋0⦌).obj n)
      have := hZ n
      infer_instance)
    ((lift ((ofSimplicial.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((ofSimplicial.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
        (op (zeroIndex 0)))
    ((lift ((ofSimplicial.obj Z).objPoint x) ((ofSimplicial.obj Z).objPoint x')).app
      (op (zeroIndex 0)))
  have i₂ := hoPullback.isIso_fst_of_subsingleton (Z := Z' _⦋0⦌ ⊗ Z' _⦋0⦌)
    (fun n => by
      change Subsingleton ((Z' _⦋0⦌).obj n × (Z' _⦋0⦌).obj n)
      have := hZ' n
      infer_instance)
    ((lift ((ofSimplicial.obj Z').curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((ofSimplicial.obj Z').curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
        (op (zeroIndex 0)))
    ((lift ((ofSimplicial.obj Z').objPoint (objMap (ofSimplicial.map φ) x))
      ((ofSimplicial.obj Z').objPoint (objMap (ofSimplicial.map φ) x'))).app
      (op (zeroIndex 0)))
  exact ⟨@asIso _ _ _ _ _ i₁, @asIso _ _ _ _ _ i₂,
    homSpaceMap_app_comp_fst (ofSimplicial.map φ) x x' (op (zeroIndex 0))⟩

end NUpleSimplicialSpace

section Levelwise

variable {J : Type*} [Category J] {F G H F' G' H' F'' G'' H'' : J ⥤ SSet.{u}}

/-- Two maps of levelwise homotopy fibre products induced by equal maps of cospans are equal. -/
theorem hoPullbackFunctor.map_congr {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'}
    {a a' : F ⟶ F'} {b b' : G ⟶ G'} {c c' : H ⟶ H'} (h₁ : f ≫ c = a ≫ f')
    (h₂ : g ≫ c = b ≫ g') (ha : a = a') (hb : b = b') (hc : c = c') :
    hoPullbackFunctor.map a b c h₁ h₂ =
      hoPullbackFunctor.map a' b' c' (by rw [← ha, ← hc, h₁]) (by rw [← hb, ← hc, h₂]) := by
  subst ha hb hc
  rfl

/-- The maps of levelwise homotopy fibre products induced by maps of cospans compose. -/
theorem hoPullbackFunctor.map_comp {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'}
    {f'' : F'' ⟶ H''} {g'' : G'' ⟶ H''}
    (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g')
    (a' : F' ⟶ F'') (b' : G' ⟶ G'') (c' : H' ⟶ H'') (h₁' : f' ≫ c' = a' ≫ f'')
    (h₂' : g' ≫ c' = b' ≫ g'') :
    hoPullbackFunctor.map a b c h₁ h₂ ≫ hoPullbackFunctor.map a' b' c' h₁' h₂' =
      hoPullbackFunctor.map (a ≫ a') (b ≫ b') (c ≫ c')
        (by rw [← Category.assoc, h₁, Category.assoc, h₁', Category.assoc])
        (by rw [← Category.assoc, h₂, Category.assoc, h₂', Category.assoc]) := by
  ext j : 2
  exact hoPullback.map_comp (a.app j) (b.app j) (c.app j)
    (by rw [← NatTrans.comp_app, h₁, NatTrans.comp_app])
    (by rw [← NatTrans.comp_app, h₂, NatTrans.comp_app]) (a'.app j) (b'.app j) (c'.app j)
    (by rw [← NatTrans.comp_app, h₁', NatTrans.comp_app])
    (by rw [← NatTrans.comp_app, h₂', NatTrans.comp_app])

/-- Two composites of maps of levelwise homotopy fibre products induced by maps of cospans are
equal as soon as the composites of the maps of cospans are equal. -/
theorem hoPullbackFunctor.map_comp_eq {E₁ E₂ E₃ : J ⥤ SSet.{u}} {p : E₁ ⟶ E₃} {q : E₂ ⟶ E₃}
    {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'}
    {f'' : F'' ⟶ H''} {g'' : G'' ⟶ H''}
    {a : F ⟶ F'} {b : G ⟶ G'} {c : H ⟶ H'} (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g')
    {a' : F' ⟶ F''} {b' : G' ⟶ G''} {c' : H' ⟶ H''} (h₁' : f' ≫ c' = a' ≫ f'')
    (h₂' : g' ≫ c' = b' ≫ g'')
    {d : F ⟶ E₁} {e : G ⟶ E₂} {l : H ⟶ E₃} (k₁ : f ≫ l = d ≫ p) (k₂ : g ≫ l = e ≫ q)
    {d' : E₁ ⟶ F''} {e' : E₂ ⟶ G''} {l' : E₃ ⟶ H''} (k₁' : p ≫ l' = d' ≫ f'')
    (k₂' : q ≫ l' = e' ≫ g'')
    (ha : a ≫ a' = d ≫ d') (hb : b ≫ b' = e ≫ e') (hc : c ≫ c' = l ≫ l') :
    hoPullbackFunctor.map a b c h₁ h₂ ≫ hoPullbackFunctor.map a' b' c' h₁' h₂' =
      hoPullbackFunctor.map d e l k₁ k₂ ≫ hoPullbackFunctor.map d' e' l' k₁' k₂' := by
  rw [hoPullbackFunctor.map_comp, hoPullbackFunctor.map_comp]
  exact hoPullbackFunctor.map_congr _ _ ha hb hc

end Levelwise

namespace NUpleSimplicialSpace

section Maps

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (n + 1)}

/-- The map induced by a map `f` of (n+1)-uple simplicial spaces on the spaces of composition
witnesses over three objects and over their images. -/
noncomputable def compSpaceMap (f : X ⟶ Y) (x y z : X.Obj) :
    X.compSpace x y z ⟶ Y.compSpace (objMap f x) (objMap f y) (objMap f z) :=
  hoPullbackFunctor.map ((curryMap f).app (op ⦋2⦌)) (𝟙 _)
    ((curryMap f).app (op ⦋0⦌) ⊗ₘ ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)))
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)
    (by
      ext : 1
      · simp [objPoint_comp_curryMap]
      · ext : 1 <;> simp [objPoint_comp_curryMap])

/-- The map of simplicial objects associated with a map of (n+1)-uple simplicial spaces
commutes with the structure maps of the first direction. -/
theorem curryMap_naturality (f : X ⟶ Y) {a b : SimplexCategoryᵒᵖ} (φ : a ⟶ b) :
    X.curry.map φ ≫ (curryMap f).app b = (curryMap f).app a ≫ Y.curry.map φ :=
  (curryMap f).naturality φ

/-- The first arrow of the image of a composition witness is the image of its first arrow. -/
theorem compSpaceMap_comp_compFirst (f : X ⟶ Y) (x y z : X.Obj) :
    compSpaceMap f x y z ≫ Y.compFirst _ _ _ = X.compFirst x y z ≫ homSpaceMap f x y := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · exact (curryMap_naturality f _).symm
  · ext : 1 <;> simp

/-- The second arrow of the image of a composition witness is the image of its second arrow. -/
theorem compSpaceMap_comp_compSecond (f : X ⟶ Y) (x y z : X.Obj) :
    compSpaceMap f x y z ≫ Y.compSecond _ _ _ = X.compSecond x y z ≫ homSpaceMap f y z := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · exact (curryMap_naturality f _).symm
  · ext : 1 <;> simp

/-- The composite arrow of the image of a composition witness is the image of its composite
arrow. -/
theorem compSpaceMap_comp_compComposite (f : X ⟶ Y) (x y z : X.Obj) :
    compSpaceMap f x y z ≫ Y.compComposite _ _ _ =
      X.compComposite x y z ≫ homSpaceMap f x z := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · exact (curryMap_naturality f _).symm
  · ext : 1 <;> simp

/-- A map of (n+1)-uple simplicial spaces carries identity arrows to identity arrows. -/
theorem objMap_homSpaceMap_idHom (f : X ⟶ Y) (x : X.Obj) :
    objMap (homSpaceMap f x x) (X.idHom x) = Y.idHom (objMap f x) := by
  unfold idHom
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _)
    ((homSpaceMap f x x).app (op (zeroIndex n)))).symm.trans ?_
  congr 1
  dsimp only [homSpaceMap, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · have h₁ : X.curry.σ 0 ≫ (curryMap f).app (op ⦋1⦌) =
        (curryMap f).app (op ⦋0⦌) ≫ Y.curry.σ 0 := curryMap_naturality f _
    have h₂ := objPoint_comp_curryMap f x
    rw [Category.assoc, ← NatTrans.comp_app, h₁, NatTrans.comp_app, ← Category.assoc,
      ← NatTrans.comp_app, h₂]
  · exact Category.comp_id _

/-- The map of simplicial objects associated with a composite of maps of (n+1)-uple simplicial
spaces is the composite of the associated maps. -/
theorem curryMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) : curryMap (f ≫ g) = curryMap f ≫ curryMap g := by
  ext a k : 4
  rfl

/-- The map induced on spaces of arrows by a composite is the composite of the induced maps. -/
theorem homSpaceMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x y : X.Obj) :
    homSpaceMap (f ≫ g) x y = homSpaceMap f x y ≫ homSpaceMap g (objMap f x) (objMap f y) := by
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  apply hoPullbackFunctor.map_congr
  · rw [curryMap_comp]; rfl
  · exact (Category.comp_id _).symm
  · rw [curryMap_comp]
    ext : 1 <;> simp

end Maps

/-- For a map `φ` of simplicial spaces, the map induced on the spaces of arrows of the
associated 1-uple simplicial spaces is, at the level `(0)`, a weak homotopy equivalence exactly
when the map `mapSpace.map φ x y` of spaces of arrows is one: the two maps differ only in the
names of the base points. -/
theorem isWeakEquivalence_homSpaceMap_ofSimplicial_iff {Z Z' : SimplicialObject SSet.{u}}
    (φ : Z ⟶ Z') (x y : (Z _⦋0⦌) _⦋0⦌) :
    IsWeakEquivalence ((homSpaceMap (ofSimplicial.map φ) x y).app (op (zeroIndex 0))) ↔
      IsWeakEquivalence (mapSpace.map φ x y) := by
  have key : ∀ {A B C A' B' C' : SSet.{u}} {f : A ⟶ C} {g₁ g₂ : B ⟶ C} {f' : A' ⟶ C'}
      {g₁' g₂' : B' ⟶ C'} (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C') (hf : f ≫ γ = α ≫ f')
      (hg₁ : g₁ ≫ γ = β ≫ g₁') (hg₂ : g₂ ≫ γ = β ≫ g₂'), g₁ = g₂ → g₁' = g₂' →
      (IsWeakEquivalence (hoPullback.map α β γ hf hg₁) ↔
        IsWeakEquivalence (hoPullback.map α β γ hf hg₂)) := by
    rintro A B C A' B' C' f g₁ g₂ f' g₁' g₂' α β γ hf hg₁ hg₂ rfl rfl
    exact Iff.rfl
  have h : ∀ (W : NUpleSimplicialSpace.{u} 1) (a b : W.Obj),
      (lift (W.objPoint a) (W.objPoint b)).app (op (zeroIndex 0)) =
        (lift (SSet.const (W.objZero a)) (SSet.const (W.objZero b)) :
          Δ[0] ⟶ W.zeroSlice _⦋0⦌ ⊗ W.zeroSlice _⦋0⦌) := fun _ _ _ => rfl
  have h' : ∀ (W : SimplicialObject SSet.{u}) (a b : (W _⦋0⦌) _⦋0⦌),
      (lift ((ofSimplicial.obj W).objPoint a) ((ofSimplicial.obj W).objPoint b)).app
        (op (zeroIndex 0)) = lift (SSet.const a) (SSet.const b) := by
    intro W a b
    refine (h (ofSimplicial.obj W) a b).trans ?_
    rw [ofSimplicial_objZero, ofSimplicial_objZero]
    rfl
  dsimp only [homSpaceMap, hoPullbackFunctor.map, mapSpace.map]
  exact key (φ.app (op ⦋1⦌)) (𝟙 Δ[0]) (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) _ _ _ (h' Z x y)
    (h' Z' _ _)

end NUpleSimplicialSpace

/-- A map of simplicial spaces sends the class of an identity arrow to the class of the
identity arrow of the image. -/
theorem mapSpace.mapπ₀_map_idPoint {Z Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z')
    (x : (Z _⦋0⦌) _⦋0⦌) :
    SSet.mapπ₀ (mapSpace.map φ x x) (SSet.π₀.mk (mapSpace.idPoint Z x)) =
      SSet.π₀.mk (mapSpace.idPoint Z' ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)) :=
  eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (HoArrow.map_id_arrow φ x)).2)).2

end HigherCat
