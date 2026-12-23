import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.UnitEndomorphisms
import Canon.Lemmas.InfinityCat.NerveLift

/-!
# Maps from a simplicial space to a classification diagram

A map from a simplicial space to the classification diagram of a category is given by objects at
the vertices of the level `0`, isomorphisms at its edges and morphisms at the vertices of the
level `1`: the isomorphisms compose along triangles, the morphisms are natural along the edges,
compose along the vertices of the level `2` and are identities at degenerate ones.

## Main definitions

* `HigherFusion.Ribbon.LevelData X C`: the data.
* `HigherFusion.Ribbon.LevelData.toIsoNerve`: the map.

## Main results

* `HigherFusion.Ribbon.LevelData.toIsoNerve_app_point`, `toIsoNerve_app_edge`,
  `toIsoNerve_app_chainIso`: its values.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat SSet
open InfinityCat (nerveLift vertexOf)

noncomputable section

namespace HigherFusion.Ribbon

/-- Objects, isomorphisms and morphisms of a category at the vertices and edges of the level `0`
and the vertices of the level `1` of a simplicial space, respecting triangles, edges and
degeneracies. -/
structure LevelData (X : SimplicialObject SSet.{u}) (C : Type u) [SmallCategory C] where
  /-- The object at a vertex. -/
  obj : (X _⦋0⦌) _⦋0⦌ → C
  /-- The isomorphism at an edge. -/
  iso : ∀ {x y : (X _⦋0⦌) _⦋0⦌}, Edge x y → (obj x ≅ obj y)
  /-- The isomorphisms compose along triangles. -/
  iso_comp : ∀ {x y z : (X _⦋0⦌) _⦋0⦌} {e : Edge x y} {e' : Edge y z} {e'' : Edge x z},
    Edge.CompStruct e e' e'' → (iso e).hom ≫ (iso e').hom = (iso e'').hom
  /-- The morphism at an arrow. -/
  hom : ∀ {x y : (X _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌), edgeSource X a = x → edgeTarget X a = y →
    (obj x ⟶ obj y)
  /-- The morphisms are natural along the edges of arrows. -/
  hom_natural : ∀ {a a' : (X _⦋1⦌) _⦋0⦌} (ε : Edge a a') {x y x' y' : (X _⦋0⦌) _⦋0⦌}
    (hs : edgeSource X a = x) (ht : edgeTarget X a = y) (hs' : edgeSource X a' = x')
    (ht' : edgeTarget X a' = y') (ex : Edge x x') (ey : Edge y y'),
    ex.edge = (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋1⦌) ε.edge →
    ey.edge = (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋1⦌) ε.edge →
    hom a hs ht ≫ (iso ey).hom = (iso ex).hom ≫ hom a' hs' ht'
  /-- The morphisms compose along triangles of arrows. -/
  hom_comp : ∀ (t : (X _⦋2⦌) _⦋0⦌) {x y z : (X _⦋0⦌) _⦋0⦌}
    (hs₂ : edgeSource X ((X.δ 2).app (op ⦋0⦌) t) = x)
    (ht₂ : edgeTarget X ((X.δ 2).app (op ⦋0⦌) t) = y)
    (hs₀ : edgeSource X ((X.δ 0).app (op ⦋0⦌) t) = y)
    (ht₀ : edgeTarget X ((X.δ 0).app (op ⦋0⦌) t) = z)
    (hs₁ : edgeSource X ((X.δ 1).app (op ⦋0⦌) t) = x)
    (ht₁ : edgeTarget X ((X.δ 1).app (op ⦋0⦌) t) = z),
    hom _ hs₂ ht₂ ≫ hom _ hs₀ ht₀ = hom _ hs₁ ht₁
  /-- A degenerate arrow gives an identity. -/
  hom_degenerate : ∀ (x : (X _⦋0⦌) _⦋0⦌) (hs : edgeSource X ((X.σ 0).app (op ⦋0⦌) x) = x)
    (ht : edgeTarget X ((X.σ 0).app (op ⦋0⦌) x) = x), hom _ hs ht = 𝟙 (obj x)

namespace LevelData

variable {X : SimplicialObject SSet.{u}} {C : Type u} [SmallCategory C] (D : LevelData X C)

/-- A degenerate edge gives an identity. -/
theorem iso_id (x : (X _⦋0⦌) _⦋0⦌) : (D.iso (Edge.id x)).hom = 𝟙 (D.obj x) := by
  have h := D.iso_comp (Edge.CompStruct.idCompId x)
  refine (cancel_epi (D.iso (Edge.id x)).hom).1 ?_
  rw [Category.comp_id]
  exact h

/-- An isomorphism depends on the simplex of its edge alone. -/
theorem iso_eq_of_edge_eq {x y x' y' : (X _⦋0⦌) _⦋0⦌} (hx : x = x') (hy : y = y')
    (e : Edge x y) (e' : Edge x' y') (h : e.edge = e'.edge) :
    (D.iso e).hom = eqToHom (congrArg D.obj hx) ≫ (D.iso e').hom ≫
      eqToHom (congrArg D.obj hy).symm :=
  InfinityCat.map_eq_of_edge_eq.{u, u} D.obj (fun e => (D.iso e).hom) hx hy e e' h

/-- The vertices of the levels, as a simplicial set. -/
abbrev vertexRow (X : SimplicialObject SSet.{u}) : SSet.{u} :=
  X ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)

/-- The source of an edge of vertices. -/
theorem edgeSource_edge {x y : (vertexRow X) _⦋0⦌} (e : Edge x y) : edgeSource X e.edge = x := by
  refine Eq.trans ?_ e.src_eq
  change (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) e.edge =
    (X.map (SimplexCategory.δ 1).op).app (op ⦋0⦌) e.edge
  rw [SimplexCategory.δ_one_eq_const]

/-- The target of an edge of vertices. -/
theorem edgeTarget_edge {x y : (vertexRow X) _⦋0⦌} (e : Edge x y) : edgeTarget X e.edge = y := by
  refine Eq.trans ?_ e.tgt_eq
  change (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) e.edge =
    (X.map (SimplexCategory.δ 0).op).app (op ⦋0⦌) e.edge
  rw [SimplexCategory.δ_zero_eq_const]

/-- The morphism at an edge of vertices. -/
abbrev rowHom {x y : (vertexRow X) _⦋0⦌} (e : Edge x y) : D.obj x ⟶ D.obj y :=
  D.hom e.edge (edgeSource_edge e) (edgeTarget_edge e)

/-- The morphism at a degenerate edge of vertices is an identity. -/
theorem rowHom_id (x : (vertexRow X) _⦋0⦌) : D.rowHom (Edge.id x) = 𝟙 (D.obj x) :=
  D.hom_degenerate x (edgeSource_edge (Edge.id x)) (edgeTarget_edge (Edge.id x))

/-- The morphisms at the edges of a triangle of vertices compose. -/
theorem rowHom_comp {x y z : (vertexRow X) _⦋0⦌} {e : Edge x y} {e' : Edge y z} {e'' : Edge x z}
    (h : Edge.CompStruct e e' e'') : D.rowHom e ≫ D.rowHom e' = D.rowHom e'' := by
  have h₂ := h.d₂
  have h₀ := h.d₀
  have h₁ := h.d₁
  unfold rowHom
  have key : ∀ a b c (_ : a = e.edge) (_ : b = e'.edge) (_ : c = e''.edge)
      (hs ht hs' ht' hs'' ht''),
      D.hom (x := x) (y := y) a hs ht ≫ D.hom (y := z) b hs' ht' = D.hom c hs'' ht'' →
      D.rowHom e ≫ D.rowHom e' = D.rowHom e'' := by
    intro a b c ha hb hc hs ht hs' ht' hs'' ht'' h
    subst ha hb hc
    exact h
  exact key _ _ _ h₂ h₀ h₁ (h₂ ▸ edgeSource_edge e) (h₂ ▸ edgeTarget_edge e)
    (h₀ ▸ edgeSource_edge e') (h₀ ▸ edgeTarget_edge e') (h₁ ▸ edgeSource_edge e'')
    (h₁ ▸ edgeTarget_edge e'') (D.hom_comp h.simplex _ _ _ _ _ _)

/-- The chains of morphisms at the vertices of the levels. -/
def chainMap : vertexRow X ⟶ nerve C :=
  nerveLift.{u, u} (A := vertexRow X) D.obj D.rowHom D.rowHom_id D.rowHom_comp

/-- The chain of morphisms at a vertex of a level. -/
abbrev chain {n : SimplexCategoryᵒᵖ} (σ : (X.obj n) _⦋0⦌) : Fin (n.unop.len + 1) ⥤ C :=
  D.chainMap.app n σ

/-- The image of an edge of a level at one of its objects. -/
abbrev edgeAt {n : SimplexCategoryᵒᵖ} {σ σ' : (X.obj n) _⦋0⦌} (e : Edge σ σ')
    (j : Fin (n.unop.len + 1)) :=
  e.map (X.map (SimplexCategory.const ⦋0⦌ n.unop j).op)

/-- The isomorphism of chains at an edge of a level. -/
def chainIso {n : SimplexCategoryᵒᵖ} {σ σ' : (X.obj n) _⦋0⦌} (e : Edge σ σ') :
    D.chain σ ≅ D.chain σ' :=
  NatIso.ofComponents (fun j => D.iso (edgeAt e j)) fun {i j} f => by
    refine D.hom_natural
      (e.map (X.map (SimplexCategory.mkOfLe (n := n.unop.len) i j (leOfHom f)).op)) _ _ _ _
      (edgeAt e i) (edgeAt e j) ?_ ?_
    all_goals
      rw [Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, ← X.map_comp, ← op_comp]
      congr 5

/-- The map of one level. -/
def levelMap (n : SimplexCategoryᵒᵖ) : X.obj n ⟶ nerve (Core (Fin (n.unop.len + 1) ⥤ C)) :=
  nerveLift.{u, u} (A := X.obj n) (fun σ => Core.mk (D.chain σ))
    (fun e => ⟨D.chainIso e⟩)
    (fun σ => Core.hom_ext (NatTrans.ext (funext fun j => by
      change (D.iso ((Edge.id σ).map _)).hom = _
      rw [Edge.map_id]
      exact D.iso_id _)))
    fun h => Core.hom_ext (NatTrans.ext (funext fun j => D.iso_comp (h.map _)))

/-- The components of a conjugate by equalities in a groupoid of chains. -/
theorem core_conj_app {J : Type} [SmallCategory J] {a b a' b' : Core (J ⥤ C)} (h : a = a')
    (h' : b' = b) (g : a' ⟶ b') (j : J) :
    (eqToHom h ≫ g ≫ eqToHom h').iso.hom.app j =
      eqToHom (congrArg (fun Z : Core (J ⥤ C) => Z.of.obj j) h) ≫ g.iso.hom.app j ≫
        eqToHom (congrArg (fun Z : Core (J ⥤ C) => Z.of.obj j) h') := by
  subst h h'
  simp

/-- The maps of the levels commute with the operators. -/
theorem levelMap_naturality {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    X.map θ ≫ D.levelMap m = D.levelMap n ≫ (isoNerve C).map θ := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  have hv : ∀ i : Fin (k.unop.len + 1), vertexOf ((X.map θ).app k σ) i =
      (X.map θ).app (op ⦋0⦌) (vertexOf σ i) := fun i =>
    (NatTrans.naturality_apply (X.map θ) _ σ).symm
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i i' f => ?_
  · exact congrArg Core.mk ((congrArg D.chain (hv i)).trans
      (NatTrans.naturality_apply D.chainMap θ (vertexOf σ i)))
  · refine Core.hom_ext (NatTrans.ext (funext fun j => ?_))
    refine Eq.trans ?_ (core_conj_app _ _ _ j).symm
    have hc : ∀ (w : Fin (k.unop.len + 1)),
        (X.map (SimplexCategory.const ⦋0⦌ m.unop j).op).app (op ⦋0⦌)
          (vertexOf ((X.map θ).app k σ) w) =
        (X.map (SimplexCategory.const ⦋0⦌ n.unop (θ.unop.toOrderHom j)).op).app (op ⦋0⦌)
          (vertexOf σ w) := fun w => by
      rw [hv w, ← NatTrans.comp_app_apply, ← X.map_comp]
      congr 4
    refine D.iso_eq_of_edge_eq (hc i) (hc i') _ _ ?_
    change (X.map _).app _ ((X.obj m).map _ ((X.map θ).app k σ)) =
      (X.map _).app _ ((X.obj n).map _ σ)
    rw [← NatTrans.naturality_apply (X.map θ), ← NatTrans.comp_app_apply, ← X.map_comp]
    congr 4

/-- **The map to the classification diagram** given by level data. -/
def toIsoNerve : X ⟶ isoNerve C where
  app := D.levelMap
  naturality _ _ θ := D.levelMap_naturality θ

/-- At a vertex of the level `0` the map is the point of its object. -/
theorem toIsoNerve_app_point (x : (X _⦋0⦌) _⦋0⦌) :
    (D.toIsoNerve.app (op ⦋0⦌)).app (op ⦋0⦌) x = isoNervePoint (D.obj x) := by
  refine Eq.trans (b := nerveEquiv.symm (Core.mk (D.chain x))) ?_ ?_
  · apply InfinityCat.nerveLift_app_zero.{u, u} (A := X _⦋0⦌)
    exact fun h => Core.hom_ext (NatTrans.ext (funext fun j => D.iso_comp (h.map _)))
  · refine congrArg nerveEquiv.symm (congrArg Core.mk ?_)
    refine ComposableArrows.ext₀ (congrArg D.obj ?_)
    exact InfinityCat.vertexOf_zero_self (X := vertexRow X) x

/-- At a vertex of the level `1` the map is the edge of its morphism. -/
theorem toIsoNerve_app_edge {x y : (X _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X a = x) (ht : edgeTarget X a = y) :
    (D.toIsoNerve.app (op ⦋1⦌)).app (op ⦋0⦌) a = isoNerveEdge (D.hom a hs ht) := by
  refine Eq.trans (b := nerveEquiv.symm (Core.mk (D.chain a))) ?_ ?_
  · apply InfinityCat.nerveLift_app_zero.{u, u} (A := X _⦋1⦌)
    exact fun h => Core.hom_ext (NatTrans.ext (funext fun j => D.iso_comp (h.map _)))
  · refine congrArg nerveEquiv.symm (congrArg Core.mk ?_)
    subst hs ht
    refine ComposableArrows.ext₁ rfl rfl ?_
    have hid : SimplexCategory.mkOfLe (n := 1) 0 1 (Fin.zero_le _) = 𝟙 _ :=
      SimplexCategory.Hom.ext_one_left _ _
    have key : ∀ (a' : (X _⦋1⦌) _⦋0⦌) (_ : a' = a) (hs' ht'),
        D.hom (x := edgeSource X a) (y := edgeTarget X a) a' hs' ht' = D.hom a rfl rfl := by
      intro a' h hs' ht'
      subst h
      rfl
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine key _ ?_ _ _
    change (X.map (SimplexCategory.mkOfLe (n := 1) 0 1 (Fin.zero_le _)).op).app (op ⦋0⦌) a = a
    rw [hid, op_id, X.map_id]
    rfl

/-- At an edge of the level `0` the map is the isomorphism of chains at this edge. -/
theorem toIsoNerve_app_chainIso {x y : (X _⦋0⦌) _⦋0⦌} (g : Edge x y) :
    (D.toIsoNerve.app (op ⦋0⦌)).app (op ⦋1⦌) g.edge =
      ComposableArrows.mk₁ (C := Core (Fin 1 ⥤ C)) (X₀ := Core.mk (D.chain x))
        (X₁ := Core.mk (D.chain y)) (CoreHom.mk (D.chainIso g)) := by
  apply InfinityCat.nerveLift_app_edge.{u, u} (A := X _⦋0⦌)
  exact fun h => Core.hom_ext (NatTrans.ext (funext fun j => D.iso_comp (h.map _)))

end LevelData

end HigherFusion.Ribbon
