import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.LegDiagrams
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleVertices

/-!
# Families on two charts with connections along part of the diagram

A connection of a family of torsors along vertices of the diagram of connections with poles is a
displacement at each of them, between the inclusion and the map of the field, compatible with the
arrows out of the vertices that are not charts.  Along all vertices these are the connections with
poles, along the polar vertices the polar parts, which restriction takes the former to.  A
connection has exactly one image under a map of families.

## Main definitions

* `LanglandsSpectral.PoleChart.Connection`: connections along vertices.
* `LanglandsSpectral.PoleChart.PoleFamily`, `PolarFamily`: the categories with connections with
  poles and with polar parts, special cases of `ConnectionFamily`.
* `LanglandsSpectral.PoleChart.ConnectionFamily.forget`, `restrict`: the functors.
* `LanglandsSpectral.PoleChart.Connection.zero`: the zero connection along polar vertices.

## Main results

* `LanglandsSpectral.PoleChart.Connection.existsUnique_isPushforward`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
open LanglandsSpectral.LocallyTrivialTorsor (Displacement pushCarry pushHom retraction)

namespace LanglandsSpectral.PoleChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X)

/-- A displacement at a vertex from the inclusion to the map of the field. -/
abbrev VertexDisplacement (a : ChartFamily H P.C) (v : PoleVertex.{u}) : Type u :=
  Displacement ((vertexTorsors H P).obj (a, v)) (P.vertexValue a v) (P.vertexTwist a v)
    (P.vertexReduce a v) (P.vertexValue_vertexReduce a v)

variable {P} {a b c : ChartFamily H P.C}

/-- The second displacement is the image of the first under a map of families and an arrow. -/
def IsCarriedAt (φ : a ⟶ b) {v w : PoleVertex.{u}} (f : v ⟶ w) (hv : isPrimed v = false)
    (m : P.VertexDisplacement a v) (m' : P.VertexDisplacement b w) : Prop :=
  Displacement.IsCarried ((vertexTorsors H P).map ((φ, f) : (a, v) ⟶ (b, w)))
    ((vertexAlgebras H P).map ((φ, f) : (a, v) ⟶ (b, w))) (P.vertexValue_naturality φ f hv) m m'

/-- At a chart there is one displacement. -/
theorem subsingleton_vertexDisplacement {v : PoleVertex.{u}} (hv : IsChartVertex v) :
    Subsingleton (P.VertexDisplacement a v) := by
  have hπ : IsIso (P.vertexReduce a v) := by
    cases v <;> first
      | exact hv.elim
      | exact ⟨P.vertexValue a _, CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl),
          P.vertexValue_vertexReduce a _⟩
  have : IsIso (retraction ((vertexTorsors H P).obj (a, v)) (P.vertexValue a v)
      (P.vertexReduce a v) (P.vertexValue_vertexReduce a v)).base := hπ
  have := LocallyTrivialTorsor.isIso_of_isIso_base
    (retraction ((vertexTorsors H P).obj (a, v)) (P.vertexValue a v)
      (P.vertexReduce a v) (P.vertexValue_vertexReduce a v))
  exact ⟨fun m m' ↦ Displacement.ext
    ((cancel_mono _).1 (m.comp_retraction.trans m'.comp_retraction.symm))⟩

/-- Images compose. -/
theorem IsCarriedAt.comp {v w x : PoleVertex.{u}} {f : v ⟶ w} {g : w ⟶ x} {φ : a ⟶ b} {ψ : b ⟶ c}
    {hv : isPrimed v = false} {hw : isPrimed w = false} {m : P.VertexDisplacement a v}
    {m' : P.VertexDisplacement b w} {m'' : P.VertexDisplacement c x}
    (i : IsCarriedAt φ f hv m m') (i' : IsCarriedAt ψ g hw m' m'') :
    IsCarriedAt (φ ≫ ψ) (f ≫ g) hv m m'' := by
  have e₁ := (vertexTorsors H P).map_comp ((φ, f) : (a, v) ⟶ (b, w)) ((ψ, g) : (b, w) ⟶ (c, x))
  have e₂ := (vertexAlgebras H P).map_comp ((φ, f) : (a, v) ⟶ (b, w))
    ((ψ, g) : (b, w) ⟶ (c, x))
  exact Displacement.IsCarried.of_eq (Displacement.IsCarried.comp i i' (by
    rw [← e₁, ← e₂]
    exact P.vertexValue_naturality (φ ≫ ψ) (f ≫ g) hv)) e₁.symm e₂.symm

/-- Every displacement is its own image. -/
theorem isCarriedAt_id {v : PoleVertex.{u}} (hv : isPrimed v = false)
    (m : P.VertexDisplacement a v) : IsCarriedAt (𝟙 a) (𝟙 v) hv m m :=
  Displacement.IsCarried.of_eq (m.isCarried_id (by
    rw [Category.comp_id]
    exact (Category.id_comp _).symm)) ((vertexTorsors H P).map_id _).symm
    ((vertexAlgebras H P).map_id _).symm

/-- A displacement has exactly one image. -/
theorem existsUnique_isCarriedAt (φ : a ⟶ b) {v w : PoleVertex.{u}} (f : v ⟶ w)
    (hv : isPrimed v = false) (hvw : IsChartVertex v → v = w) (m : P.VertexDisplacement a v) :
    ∃! m' : P.VertexDisplacement b w, IsCarriedAt φ f hv m m' :=
  Displacement.existsUnique_isCarried _ _ (P.vertexValue_naturality φ f hv)
    (P.vertexTwist_naturality φ f hvw) (P.vertexTwist_vertexReduce b w)
    (P.vertexReduce_naturality φ f hvw) m

variable {J J' : Type (u + 1)} [Category.{u} J] [Category.{u} J']

variable (P) in
/-- **A connection of a family along vertices of the diagram.** -/
structure Connection (ι : J ⥤ PoleVertex.{u}) (a : ChartFamily H P.C) where
  /-- The displacements. -/
  disp : ∀ j, P.VertexDisplacement a (ι.obj j)
  /-- They correspond along the arrows out of vertices that are not charts. -/
  comm : ∀ {j j' : J} (g : j ⟶ j') (h : ¬ IsChartVertex (ι.obj j)),
    IsCarriedAt (𝟙 a) (ι.map g) (isPrimed_eq_false h) (disp j) (disp j')

namespace Connection

variable {ι : J ⥤ PoleVertex.{u}}

/-- Connections are equal when they are at the vertices that are not charts. -/
theorem ext_of_not_chart {A A' : P.Connection ι a}
    (h : ∀ j, ¬ IsChartVertex (ι.obj j) → A.disp j = A'.disp j) : A = A' := by
  obtain ⟨x, hx⟩ := A
  obtain ⟨y, hy⟩ := A'
  obtain rfl : x = y := funext fun j ↦ by
    by_cases hj : IsChartVertex (ι.obj j)
    · exact (subsingleton_vertexDisplacement hj).elim _ _
    · exact h j hj
  rfl

/-- The second connection is the image of the first. -/
def IsPushforward (φ : a ⟶ b) (A : P.Connection ι a) (A' : P.Connection ι b) : Prop :=
  ∀ j (h : ¬ IsChartVertex (ι.obj j)),
    IsCarriedAt φ (𝟙 (ι.obj j)) (isPrimed_eq_false h) (A.disp j) (A'.disp j)

/-- A connection is its own image. -/
theorem isPushforward_id (A : P.Connection ι a) : IsPushforward (𝟙 a) A A :=
  fun j h ↦ isCarriedAt_id (isPrimed_eq_false h) (A.disp j)

/-- Images compose. -/
theorem IsPushforward.comp {φ : a ⟶ b} {ψ : b ⟶ c} {A : P.Connection ι a}
    {A' : P.Connection ι b} {A'' : P.Connection ι c} (i : IsPushforward φ A A')
    (i' : IsPushforward ψ A' A'') : IsPushforward (φ ≫ ψ) A A'' := fun j h ↦ by
  have := (i j h).comp (i' j h)
  rwa [Category.comp_id] at this

/-- **A connection has exactly one image** under a map of families. -/
theorem existsUnique_isPushforward (φ : a ⟶ b) (A : P.Connection ι a) :
    ∃! A' : P.Connection ι b, IsPushforward φ A A' := by
  have hex : ∀ j, ∃ m' : P.VertexDisplacement b (ι.obj j), ∀ h : ¬ IsChartVertex (ι.obj j),
      IsCarriedAt φ (𝟙 _) (isPrimed_eq_false h) (A.disp j) m' := fun j ↦ by
    by_cases hp : isPrimed (ι.obj j) = false
    · obtain ⟨m', hm', -⟩ := existsUnique_isCarriedAt φ (𝟙 _) hp (fun _ ↦ rfl) (A.disp j)
      exact ⟨m', fun _ ↦ hm'⟩
    · refine ⟨⟨pushHom ((vertexTorsors H P).obj (b, ι.obj j)) _, ?_,
        LocallyTrivialTorsor.pushHom_retraction _ _⟩, fun h ↦ (hp (isPrimed_eq_false h)).elim⟩
      revert hp
      generalize ι.obj j = v
      intro hp
      cases v <;> first
        | rfl
        | exact (hp rfl).elim
  choose m' hm' using hex
  refine ⟨⟨m', fun {j j'} g h ↦ ?_⟩, hm', fun B hB ↦ ext_of_not_chart fun j h ↦
    (existsUnique_isCarriedAt φ _ _ (fun _ ↦ rfl) (A.disp j)).unique (hB j h) (hm' j h)⟩
  have h' := not_isChartVertex_of_arrow (ι.map g) h
  obtain ⟨n, hn, -⟩ := existsUnique_isCarriedAt (𝟙 b) (ι.map g) (isPrimed_eq_false h)
    (fun e ↦ (h e).elim) (m' j)
  have l := (A.comm g h).comp (hm' j' h')
  have r := (hm' j h).comp hn
  simp only [Category.id_comp, Category.comp_id] at l r
  rwa [(existsUnique_isCarriedAt φ (ι.map g) (isPrimed_eq_false h)
    (fun e ↦ (h e).elim) (A.disp j)).unique l r]

/-- The connection along the composite with a functor of vertices. -/
def restrict (G : J' ⥤ J) (A : P.Connection ι a) : P.Connection (G ⋙ ι) a where
  disp j := A.disp (G.obj j)
  comm g h := A.comm (G.map g) h

/-- Restriction keeps images. -/
theorem IsPushforward.restrict {φ : a ⟶ b} {A : P.Connection ι a} {A' : P.Connection ι b}
    (i : IsPushforward φ A A') (G : J' ⥤ J) :
    IsPushforward φ (A.restrict G) (A'.restrict G) :=
  fun j h ↦ i (G.obj j) h

end Connection

variable (H P) in
/-- A family of torsors on two charts with a connection along vertices of the diagram. -/
structure ConnectionFamily (ι : J ⥤ PoleVertex.{u}) : Type (u + 1) where
  /-- The family. -/
  family : ChartFamily H P.C
  /-- The connection. -/
  conn : P.Connection ι family

namespace ConnectionFamily

variable {ι : J ⥤ PoleVertex.{u}}

/-- A map of families carrying the connection of the source to that of the target. -/
@[ext]
structure Map (x y : ConnectionFamily H P ι) where
  /-- The map of families. -/
  map : x.family ⟶ y.family
  /-- The connections correspond. -/
  isPushforward : Connection.IsPushforward map x.conn y.conn

instance category : Category.{u} (ConnectionFamily H P ι) where
  Hom := Map
  id x := ⟨𝟙 x.family, x.conn.isPushforward_id⟩
  comp f g := ⟨f.map ≫ g.map, f.isPushforward.comp g.isPushforward⟩
  id_comp f := Map.ext (Category.id_comp f.map)
  comp_id f := Map.ext (Category.comp_id f.map)
  assoc f g h := Map.ext (Category.assoc f.map g.map h.map)

/-- Maps are equal when the maps of families are. -/
@[ext]
theorem hom_ext {x y : ConnectionFamily H P ι} {f g : x ⟶ y} (h : f.map = g.map) : f = g :=
  Map.ext h

variable (H P ι) in
/-- Forgetting the connection. -/
def forget : ConnectionFamily H P ι ⥤ ChartFamily H P.C where
  obj x := x.family
  map f := f.map

variable (H P ι) in
/-- Restricting the connection along a functor of vertices. -/
def restrict (G : J' ⥤ J) : ConnectionFamily H P ι ⥤ ConnectionFamily H P (G ⋙ ι) where
  obj x := ⟨x.family, x.conn.restrict G⟩
  map f := ⟨f.map, f.isPushforward.restrict G⟩

end ConnectionFamily

variable (H P)

/-- **Families with a connection with poles.** -/
abbrev PoleFamily : Type (u + 1) :=
  ConnectionFamily H P (𝟭 PoleVertex.{u})

/-- **Families with a polar part.** -/
abbrev PolarFamily : Type (u + 1) :=
  ConnectionFamily H P IsPolarVertex.{u}.ι

variable {H P} {J : Type (u + 1)} [Category.{u} J] {ι : J ⥤ PoleVertex.{u}}

/-- At a polar vertex the map of the field is the inclusion. -/
theorem vertexTwist_of_isPolarVertex (a : ChartFamily H P.C) {v : PoleVertex.{u}}
    (hv : IsPolarVertex v) : P.vertexTwist a v = P.vertexValue a v := by
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> rfl

variable (hι : ∀ j, IsPolarVertex (ι.obj j))

/-- The zero connection along polar vertices. -/
def Connection.zero (a : ChartFamily H P.C) : P.Connection ι a where
  disp j := ⟨pushHom ((vertexTorsors H P).obj (a, ι.obj j)) _,
    (vertexTwist_of_isPolarVertex a (hι j)).symm, LocallyTrivialTorsor.pushHom_retraction _ _⟩
  comm {_ _} _ _ := (LocallyTrivialTorsor.pushHom_pushCarry _ _ _).symm

end LanglandsSpectral.PoleChart

end
