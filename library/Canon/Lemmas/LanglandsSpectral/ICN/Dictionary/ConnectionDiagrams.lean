import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleTorsors
import Mathlib.CategoryTheory.Thin

/-!
# Diagrams of torsors are those of families with connections

Along vertices of the diagram of connections with poles on which the second copies of the charts
and the vertices that are not charts reach each other, a map of the torsors of two families with
connection that is given by a map of families on the first copies comes from a map of families with
connection, and a diagram of torsors that is that of a family on the first copies is that of a
connection on it.

## Main definitions

* `LanglandsSpectral.PoleChart.IsCovered`: the condition on the vertices.
* `LanglandsSpectral.PoleChart.toDiagram`, `toChart`: between the torsors of the charts and those
  of the diagram.

## Main results

* `LanglandsSpectral.PoleChart.exists_map_connectionTorsors`: maps come from connections.
* `LanglandsSpectral.PoleChart.exists_connectionTorsors_iso`: diagrams come from connections.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
open LanglandsSpectral.LocallyTrivialTorsor (Displacement pushCarry pushLift eq_pushLift
  hom_ext_of_comp pushHom pushObj retraction)

namespace LanglandsSpectral.PoleChart

variable {J : Type (u + 1)} [Category.{u} J]

/-- The second copies of charts and the vertices that are not charts reach each other. -/
structure IsCovered (ι : J ⥤ PoleVertex.{u}) : Prop where
  /-- A second copy of a chart has an initial arrow to a vertex that is not a chart, of the same
  chart. -/
  exists_target : ∀ q, isPrimed (ι.obj q) = true → ∃ (t : J) (_ : q ⟶ t),
    ¬ IsChartVertex (ι.obj t) ∧ vertexChart (ι.obj q) = vertexChart (ι.obj t) ∧
      ∀ t', ¬ IsChartVertex (ι.obj t') → ∀ _ : q ⟶ t', Nonempty (t ⟶ t')
  /-- A vertex that is not a chart has a terminal arrow from a second copy of its chart. -/
  exists_source : ∀ t, ¬ IsChartVertex (ι.obj t) → ∃ (p : J) (_ : p ⟶ t),
    isPrimed (ι.obj p) = true ∧ vertexChart (ι.obj p) = vertexChart (ι.obj t) ∧
      ∀ q, isPrimed (ι.obj q) = true → ∀ _ : q ⟶ t, Nonempty (q ⟶ p)

/-- A second copy of a chart is a chart. -/
theorem isChartVertex_of_isPrimed {v : PoleVertex.{u}} (hv : isPrimed v = true) :
    IsChartVertex v := by
  cases v <;> first
    | exact trivial
    | cases hv

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X} {a b : ChartFamily H P.C}
  {ι : J ⥤ PoleVertex.{u}}

/-- At a chart the retraction of algebras is an isomorphism. -/
theorem isIso_vertexReduce (a : ChartFamily H P.C) {v : PoleVertex.{u}} (hv : IsChartVertex v) :
    IsIso (P.vertexReduce a v) := by
  cases v <;> first
    | exact hv.elim
    | exact ⟨P.vertexValue a _, CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl),
        P.vertexValue_vertexReduce a _⟩

/-- The retractions commute with every arrow. -/
theorem vertexReduce_natural (φ : a ⟶ b) {v w : PoleVertex.{u}} (f : v ⟶ w) :
    (vertexAlgebras H P).map ((φ, f) : (a, v) ⟶ (b, w)) ≫ P.vertexReduce b w =
      P.vertexReduce a v ≫ ((vertexTorsors H P).map ((φ, f) : (a, v) ⟶ (b, w))).base := by
  by_cases hv : IsChartVertex v
  · have := isIso_vertexReduce a hv
    have e : CategoryTheory.inv (P.vertexReduce a v) = P.vertexValue a v :=
      IsIso.inv_eq_of_inv_hom_id (P.vertexValue_vertexReduce a v)
    refine (IsIso.inv_comp_eq _).1 ?_
    rw [e]
    cases hp : isPrimed v
    · rw [← Category.assoc, P.vertexValue_naturality φ f hp, Category.assoc,
        P.vertexValue_vertexReduce, Category.comp_id]
    · rw [← Category.assoc, P.vertexValue_naturality_twist φ f hp, Category.assoc,
        P.vertexTwist_vertexReduce, Category.comp_id]
  · exact P.vertexReduce_naturality φ f fun h ↦ absurd h hv

variable (ι) in
/-- The map of the torsors of the charts of a map of families and an arrow. -/
abbrev chartArrow (φ : a ⟶ b) {j j' : J} (g : j ⟶ j') :
    (vertexTorsors H P).obj (a, ι.obj j) ⟶ (vertexTorsors H P).obj (b, ι.obj j') :=
  (vertexTorsors H P).map ((φ, ι.map g) : (a, ι.obj j) ⟶ (b, ι.obj j'))

/-- They compose. -/
theorem chartArrow_comp {c : ChartFamily H P.C} (φ : a ⟶ b) (ψ : b ⟶ c) {i j l : J}
    (f : i ⟶ j) (g : j ⟶ l) :
    chartArrow ι φ f ≫ chartArrow ι ψ g = chartArrow ι (φ ≫ ψ) (f ≫ g) := by
  rw [chartArrow, chartArrow, chartArrow, ← Functor.map_comp]
  exact congrArg _ (Prod.ext rfl (ι.map_comp f g).symm)

/-- An arrow within a chart gives an isomorphism. -/
theorem isIso_chartArrow {j j' : J} (g : j ⟶ j')
    (h : vertexChart (ι.obj j) = vertexChart (ι.obj j')) : IsIso (chartArrow ι (𝟙 a) g) := by
  have h' : vertexSpan.obj (ι.obj j) = vertexSpan.obj (ι.obj j') := h
  have e : vertexSpan.map (ι.map g) = eqToHom h' := Subsingleton.elim _ _
  have : IsIso (vertexSpan.map (ι.map g)) := by
    rw [e]
    infer_instance
  exact ((Functor.uncurry.obj (spanTorsors H P.C)).mapIso
    (Iso.prod (Iso.refl a) (asIso (vertexSpan.map (ι.map g))))).isIso_hom

/-- The diagram of a family with connection. -/
abbrev connectionDiagram (x : ConnectionFamily H P ι) : J ⥤ LocallyTrivialTorsor k H :=
  (Functor.curry.obj (connectionTorsors H P ι)).obj x

variable {x y : ConnectionFamily H P ι}

/-- The torsor of the chart in that of the diagram. -/
def toDiagram (x : ConnectionFamily H P ι) (j : J) :
    (vertexTorsors H P).obj (x.family, ι.obj j) ⟶ (connectionDiagram x).obj j :=
  pushHom ((vertexTorsors H P).obj (x.family, ι.obj j)) (P.vertexValue x.family (ι.obj j))

/-- The retraction of the torsor of the diagram to that of the chart. -/
def toChart (x : ConnectionFamily H P ι) (j : J) :
    (connectionDiagram x).obj j ⟶ (vertexTorsors H P).obj (x.family, ι.obj j) :=
  retraction ((vertexTorsors H P).obj (x.family, ι.obj j)) (P.vertexValue x.family (ι.obj j))
    (P.vertexReduce x.family (ι.obj j)) (P.vertexValue_vertexReduce x.family (ι.obj j))

/-- The leg of either copy, in the diagram. -/
def diagramLeg (x : ConnectionFamily H P ι) (j : J) (s : Bool) :
    (vertexTorsors H P).obj (x.family, ι.obj j) ⟶ (connectionDiagram x).obj j :=
  vertexLeg x j s

/-- Maps out of the diagram are determined by their bases and composites. -/
theorem toDiagram_ext {j : J} {T : LocallyTrivialTorsor k H}
    {g g' : (connectionDiagram x).obj j ⟶ T} (h : g.base = g'.base)
    (h' : toDiagram x j ≫ g = toDiagram x j ≫ g') : g = g' :=
  hom_ext_of_comp (toDiagram x j) h h'

/-- The retraction retracts. -/
@[reassoc]
theorem toDiagram_toChart (x : ConnectionFamily H P ι) (j : J) :
    toDiagram x j ≫ toChart x j = 𝟙 _ :=
  LocallyTrivialTorsor.pushHom_retraction _ _

/-- Both copies reduce to the identity. -/
theorem diagramLeg_toChart (x : ConnectionFamily H P ι) (j : J) (s : Bool) :
    diagramLeg x j s ≫ toChart x j = 𝟙 _ := by
  cases s
  · exact LocallyTrivialTorsor.pushHom_retraction _ _
  · exact (x.conn.disp j).comp_retraction

/-- At a chart, and for the first copy, the leg is the map to the diagram. -/
theorem diagramLeg_eq {j : J} (x : ConnectionFamily H P ι) (s : Bool)
    (h : IsChartVertex (ι.obj j) ∨ s = false) : diagramLeg x j s = toDiagram x j := by
  rcases h with h | rfl
  · exact vertexLeg_of_isChartVertex x h s
  · rfl

/-- The maps of the diagrams from the charts. -/
@[reassoc]
theorem toDiagram_map (f : x ⟶ y) {j j' : J} (g : j ⟶ j') :
    toDiagram x j ≫ (connectionTorsors H P ι).map ((f, g) : (x, j) ⟶ (y, j')) =
      chartArrow ι f.map g ≫ diagramLeg y j' (isPrimed (ι.obj j)) :=
  (connectionLegs H P ι).pushHom_map ((f, g) : (x, j) ⟶ (y, j'))

/-- The retractions commute with the maps of the diagrams. -/
theorem map_toChart (f : x ⟶ y) {j j' : J} (g : j ⟶ j') :
    (connectionTorsors H P ι).map ((f, g) : (x, j) ⟶ (y, j')) ≫ toChart y j' =
      toChart x j ≫ chartArrow ι f.map g :=
  toDiagram_ext (vertexReduce_natural f.map (ι.map g)) (by
    rw [toDiagram_map_assoc, diagramLeg_toChart, Category.comp_id, toDiagram_toChart_assoc])

/-- At a chart the retraction is an isomorphism. -/
theorem isIso_toChart (x : ConnectionFamily H P ι) {j : J} (hj : IsChartVertex (ι.obj j)) :
    IsIso (toChart x j) := by
  have : IsIso (toChart x j).base := isIso_vertexReduce x.family hj
  exact LocallyTrivialTorsor.isIso_of_isIso_base _

/-- **A map of diagrams over a map of families comes from one with connections.** -/
theorem exists_map_connectionTorsors (hι : IsCovered ι) (φ : x.family ⟶ y.family)
    (θ : connectionDiagram x ⟶ connectionDiagram y)
    (hb : ∀ j, (θ.app j).base = (vertexAlgebras H P).map
      ((φ, ι.map (𝟙 j)) : (x.family, ι.obj j) ⟶ (y.family, ι.obj j)))
    (hθ : ∀ j, isPrimed (ι.obj j) = false →
      toDiagram x j ≫ θ.app j = chartArrow ι φ (𝟙 j) ≫ toDiagram y j) :
    ∃ f : x ⟶ y, f.map = φ ∧ (Functor.curry.obj (connectionTorsors H P ι)).map f = θ := by
  have hsq : ∀ {j j' : J} (g : j ⟶ j'),
      chartArrow ι φ (𝟙 j) ≫ chartArrow ι (𝟙 y.family) g =
        chartArrow ι (𝟙 x.family) g ≫ chartArrow ι φ (𝟙 j') := fun g ↦ by
    rw [chartArrow_comp, chartArrow_comp, Category.comp_id, Category.id_comp, Category.id_comp,
      Category.comp_id]
  have hn : ∀ {j j' : J} (g : j ⟶ j'),
      (connectionTorsors H P ι).map ((𝟙 x, g) : (x, j) ⟶ (x, j')) ≫ θ.app j' =
        θ.app j ≫ (connectionTorsors H P ι).map ((𝟙 y, g) : (y, j) ⟶ (y, j')) := fun g ↦
    θ.naturality g
  have hr : ∀ j, θ.app j ≫ toChart y j = toChart x j ≫ chartArrow ι φ (𝟙 j) := by
    have h0 : ∀ j, isPrimed (ι.obj j) = false →
        θ.app j ≫ toChart y j = toChart x j ≫ chartArrow ι φ (𝟙 j) := fun j hj ↦
      toDiagram_ext ((congrArg (· ≫ P.vertexReduce y.family (ι.obj j)) (hb j)).trans
        (vertexReduce_natural φ (ι.map (𝟙 j)))) (by
        rw [← Category.assoc, hθ j hj, Category.assoc, toDiagram_toChart, Category.comp_id,
          toDiagram_toChart_assoc])
    intro j
    cases hj : isPrimed (ι.obj j)
    · exact h0 j hj
    obtain ⟨t, g, ht, hc, -⟩ := hι.exists_target j hj
    have := isIso_chartArrow (a := y.family) g hc
    refine (cancel_mono (chartArrow ι (𝟙 y.family) g)).1 ?_
    rw [Category.assoc, Category.assoc, hsq g]
    have e₁ := map_toChart (𝟙 y) g
    have e₂ := map_toChart (𝟙 x) g
    exact (congrArg (θ.app j ≫ ·) e₁.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hn g).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (h0 t (isPrimed_eq_false ht))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) e₂).trans (Category.assoc _ _ _)))))))
  have hall : ∀ j, toDiagram x j ≫ θ.app j = chartArrow ι φ (𝟙 j) ≫ toDiagram y j := by
    intro j
    cases hj : isPrimed (ι.obj j)
    · exact hθ j hj
    have := isIso_toChart y (isChartVertex_of_isPrimed hj)
    refine (cancel_mono (toChart y j)).1 ?_
    rw [Category.assoc, Category.assoc, hr, toDiagram_toChart, Category.comp_id,
      toDiagram_toChart_assoc]
  have hcarry : Connection.IsPushforward φ x.conn y.conn := by
    intro t ht
    obtain ⟨p, g, hp, hc, -⟩ := hι.exists_source t ht
    have := isIso_chartArrow (a := x.family) g hc
    have e : chartArrow ι (𝟙 x.family) g ≫ diagramLeg x t true ≫ θ.app t =
        chartArrow ι (𝟙 x.family) g ≫ chartArrow ι φ (𝟙 t) ≫ diagramLeg y t true := by
      have l := toDiagram_map (𝟙 x) g
      have r := toDiagram_map (𝟙 y) g
      rw [hp] at l r
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ.app t) l.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hn g)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hall p)).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) r).trans
              ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hsq g)).trans
                (Category.assoc _ _ _))))))))))
    have hθt : θ.app t = pushCarry (chartArrow ι φ (𝟙 t))
        ((vertexAlgebras H P).map
          ((φ, ι.map (𝟙 t)) : (x.family, ι.obj t) ⟶ (y.family, ι.obj t)))
        (P.vertexValue_naturality φ (ι.map (𝟙 t)) (isPrimed_eq_false ht)) :=
      eq_pushLift _ (hb t) (hθ t (isPrimed_eq_false ht))
    have := (cancel_epi (chartArrow ι (𝟙 x.family) g)).1 e
    rw [hθt] at this
    exact Displacement.IsCarried.of_eq (h := P.vertexValue_naturality φ (ι.map (𝟙 t))
        (isPrimed_eq_false ht)) this.symm
      (congrArg (fun m ↦ (vertexTorsors H P).map
        ((φ, m) : (x.family, ι.obj t) ⟶ (y.family, ι.obj t))) (ι.map_id t))
      (congrArg (fun m ↦ (vertexAlgebras H P).map
        ((φ, m) : (x.family, ι.obj t) ⟶ (y.family, ι.obj t))) (ι.map_id t))
  let f : x ⟶ y := ⟨φ, hcarry⟩
  refine ⟨f, rfl, NatTrans.ext (funext fun j ↦ toDiagram_ext ?_ ?_)⟩
  · exact (hb j).symm
  · refine ((toDiagram_map f (𝟙 j)).trans ?_).trans (hall j).symm
    refine congrArg (chartArrow ι φ (𝟙 j) ≫ ·) (diagramLeg_eq y _ ?_)
    cases hj : isPrimed (ι.obj j)
    · exact Or.inr rfl
    · exact Or.inl (isChartVertex_of_isPrimed hj)

variable [Quiver.IsThin J] {S : J ⥤ LocallyTrivialTorsor k H}
  (e : ι ⋙ (Functor.curry.obj (vertexAlgebras H P)).obj a ≅ S ⋙ LocallyTrivialTorsor.forget k H)

include e in
/-- A diagram that is that of a family on the first copies retracts to the charts. -/
theorem exists_reduction (hι : IsCovered ι)
    (u : ∀ j, isPrimed (ι.obj j) = false → ((vertexTorsors H P).obj (a, ι.obj j) ⟶ S.obj j))
    (hu : ∀ j hj, P.vertexValue a (ι.obj j) ≫ e.hom.app j = (u j hj).base)
    (hnat : ∀ {j j' : J} (g : j ⟶ j') hj hj',
      u j hj ≫ S.map g = chartArrow ι (𝟙 a) g ≫ u j' hj') :
    ∃ ρ : ∀ j, S.obj j ⟶ (vertexTorsors H P).obj (a, ι.obj j),
      (∀ j, (ρ j).base = e.inv.app j ≫ P.vertexReduce a (ι.obj j)) ∧
      (∀ j hj, u j hj ≫ ρ j = 𝟙 _) ∧
      ∀ {j j' : J} (g : j ⟶ j'), S.map g ≫ ρ j' = ρ j ≫ chartArrow ι (𝟙 a) g := by
  have hθ : ∀ j hj, IsIso (pushLift (u j hj) (e.hom.app j) (hu j hj)) := fun j hj ↦ by
    have : IsIso (pushLift (u j hj) (e.hom.app j) (hu j hj)).base := (e.app j).isIso_hom
    exact LocallyTrivialTorsor.isIso_of_isIso_base _
  have h0 : ∀ j (hj : isPrimed (ι.obj j) = false),
      ∃ r : S.obj j ⟶ (vertexTorsors H P).obj (a, ι.obj j),
      r.base = e.inv.app j ≫ P.vertexReduce a (ι.obj j) ∧ u j hj ≫ r = 𝟙 _ ∧
      ∀ r', r'.base = r.base → u j hj ≫ r' = u j hj ≫ r → r' = r := by
    intro j hj
    have := hθ j hj
    let θ := pushLift (u j hj) (e.hom.app j) (hu j hj)
    let ret := retraction ((vertexTorsors H P).obj (a, ι.obj j)) (P.vertexValue a (ι.obj j))
      (P.vertexReduce a (ι.obj j)) (P.vertexValue_vertexReduce a (ι.obj j))
    have hinv : (CategoryTheory.inv θ).base = e.inv.app j :=
      (cancel_mono (e.hom.app j)).1 ((congrArg LocallyTrivialTorsor.Hom.base
        (IsIso.inv_hom_id θ)).trans (e.inv_hom_id_app j).symm)
    have hu' : u j hj ≫ CategoryTheory.inv θ ≫ ret = 𝟙 _ := by
      refine (congrArg (· ≫ CategoryTheory.inv θ ≫ ret)
        (LocallyTrivialTorsor.pushHom_pushLift (u j hj) (e.hom.app j) (hu j hj)).symm).trans ?_
      rw [Category.assoc]
      exact (congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc θ ret)).trans
        (LocallyTrivialTorsor.pushHom_retraction _ _)
    refine ⟨CategoryTheory.inv θ ≫ ret, congrArg (· ≫ P.vertexReduce a (ι.obj j)) hinv, hu',
      fun r' hb hc ↦ ?_⟩
    refine (cancel_epi θ).1 (hom_ext_of_comp (pushHom ((vertexTorsors H P).obj (a, ι.obj j)) _)
      (congrArg (θ.base ≫ ·) hb) ?_)
    rw [LocallyTrivialTorsor.pushHom_pushLift_assoc (u j hj) (e.hom.app j) (hu j hj),
      LocallyTrivialTorsor.pushHom_pushLift_assoc (u j hj) (e.hom.app j) (hu j hj)]
    exact hc
  choose r hrb hru hrext using h0
  have hbase : ∀ {j j' : J} (g : j ⟶ j'),
      (S.map g).base ≫ e.inv.app j' ≫ P.vertexReduce a (ι.obj j') =
        (e.inv.app j ≫ P.vertexReduce a (ι.obj j)) ≫ (chartArrow ι (𝟙 a) g).base :=
          fun {j j'} g ↦ by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.vertexReduce a (ι.obj j'))
      (e.inv.naturality g)).trans ((Category.assoc _ _ _).trans ((congrArg (e.inv.app j ≫ ·)
        (vertexReduce_natural (𝟙 a) (ι.map g))).trans (Category.assoc _ _ _).symm)))
  have hu0 : ∀ {t t' : J} (g : t ⟶ t') ht ht',
      S.map g ≫ r t' ht' = r t ht ≫ chartArrow ι (𝟙 a) g := by
    intro t t' g ht ht'
    have := hθ t ht
    refine (cancel_epi (pushLift (u t ht) (e.hom.app t) (hu t ht))).1 (hom_ext_of_comp
      (pushHom ((vertexTorsors H P).obj (a, ι.obj t)) _) (congrArg (_ ≫ ·) ?_) ?_)
    · change (S.map g).base ≫ (r t' ht').base = (r t ht).base ≫ _
      rw [hrb, hrb]
      exact hbase g
    · rw [LocallyTrivialTorsor.pushHom_pushLift_assoc (u t ht) (e.hom.app t) (hu t ht),
        LocallyTrivialTorsor.pushHom_pushLift_assoc (u t ht) (e.hom.app t) (hu t ht),
        reassoc_of% (hru t ht), reassoc_of% (hnat g ht ht'), hru, Category.comp_id]
  have h1 : ∀ q, isPrimed (ι.obj q) = true →
      ∃ w : S.obj q ⟶ (vertexTorsors H P).obj (a, ι.obj q),
        w.base = e.inv.app q ≫ P.vertexReduce a (ι.obj q) ∧
        ∀ (t : J) (g : q ⟶ t) (ht : ¬ IsChartVertex (ι.obj t)),
          S.map g ≫ r t (isPrimed_eq_false ht) = w ≫ chartArrow ι (𝟙 a) g := by
    intro q hq
    obtain ⟨t, g, ht, hc, huniv⟩ := hι.exists_target q hq
    have := isIso_chartArrow (a := a) g hc
    refine ⟨S.map g ≫ r t (isPrimed_eq_false ht) ≫ CategoryTheory.inv (chartArrow ι (𝟙 a) g),
      ?_, fun t' g' ht' ↦ ?_⟩
    · have : IsIso (chartArrow ι (𝟙 a) g).base :=
        ((LocallyTrivialTorsor.forget k H).mapIso (asIso (chartArrow ι (𝟙 a) g))).isIso_hom
      refine (cancel_mono (chartArrow ι (𝟙 a) g).base).1 (Eq.trans ?_ (hbase g))
      have h := congrArg LocallyTrivialTorsor.Hom.base
        (IsIso.inv_hom_id (chartArrow ι (𝟙 a) g))
      change ((S.map g).base ≫ (r t _).base ≫ _) ≫ _ = _
      rw [Category.assoc, Category.assoc, hrb]
      exact congrArg (fun m ↦ (S.map g).base ≫ m)
        ((congrArg (_ ≫ ·) h).trans (Category.comp_id _))
    · obtain ⟨s⟩ := huniv t' ht' g'
      obtain rfl : g ≫ s = g' := Subsingleton.elim _ _
      rw [S.map_comp, Category.assoc, hu0 s (isPrimed_eq_false ht) (isPrimed_eq_false ht'),
        Category.assoc, Category.assoc]
      refine congrArg (S.map g ≫ ·) (congrArg (r t _ ≫ ·) ?_)
      rw [IsIso.eq_inv_comp, chartArrow_comp, Category.comp_id]
  choose w hwb hwt using h1
  let ρ : ∀ j, S.obj j ⟶ (vertexTorsors H P).obj (a, ι.obj j) := fun j ↦
    if hj : isPrimed (ι.obj j) = false then r j hj else w j (eq_true_of_ne_false hj)
  have hρ₀ : ∀ j hj, ρ j = r j hj := fun j hj ↦ dif_pos hj
  have hρ₁ : ∀ j hj, ρ j = w j hj := fun j hj ↦ dif_neg (by simp [hj])
  refine ⟨ρ, fun j ↦ ?_, fun j hj ↦ (congrArg (_ ≫ ·) (hρ₀ j hj)).trans (hru j hj),
    fun {j j'} g ↦ ?_⟩
  · cases hj : isPrimed (ι.obj j)
    · rw [hρ₀ j hj]
      exact hrb j hj
    · rw [hρ₁ j hj]
      exact hwb j hj
  cases hj : isPrimed (ι.obj j)
  · have hj' : isPrimed (ι.obj j') = false := by
      by_cases h : IsChartVertex (ι.obj j')
      · exact (isPrimed_of_arrow (ι.map g) h).symm.trans hj
      · exact isPrimed_eq_false h
    rw [hρ₀ j hj, hρ₀ j' hj']
    exact hu0 g hj hj'
  by_cases hj' : IsChartVertex (ι.obj j')
  · have hp : isPrimed (ι.obj j') = true := (isPrimed_of_arrow (ι.map g) hj').symm.trans hj
    obtain ⟨t, g₀, ht, hc, -⟩ := hι.exists_target j' hp
    have := isIso_chartArrow (a := a) g₀ hc
    refine (cancel_mono (chartArrow ι (𝟙 a) g₀)).1 ?_
    rw [hρ₁ j hj, hρ₁ j' hp, Category.assoc, ← hwt j' hp t g₀ ht, Category.assoc,
      chartArrow_comp, Category.comp_id, ← hwt j hj t (g ≫ g₀) ht, S.map_comp, Category.assoc]
  · rw [hρ₁ j hj, hρ₀ j' (isPrimed_eq_false hj')]
    exact hwt j hj j' g hj'

/-- **A diagram that is that of a family on the first copies is that of a connection on it.** -/
theorem exists_connectionTorsors_iso (hι : IsCovered ι)
    (u : ∀ j, isPrimed (ι.obj j) = false → ((vertexTorsors H P).obj (a, ι.obj j) ⟶ S.obj j))
    (hu : ∀ j hj, P.vertexValue a (ι.obj j) ≫ e.hom.app j = (u j hj).base)
    (hnat : ∀ {j j' : J} (g : j ⟶ j') hj hj',
      u j hj ≫ S.map g = chartArrow ι (𝟙 a) g ≫ u j' hj') :
    ∃ (A : P.Connection ι a) (η : connectionDiagram ⟨a, A⟩ ≅ S),
      (∀ j, (η.hom.app j).base = e.hom.app j) ∧
        ∀ j hj, toDiagram ⟨a, A⟩ j ≫ η.hom.app j = u j hj := by
  obtain ⟨ρ, hρb, hρu, hρn⟩ := exists_reduction e hι u hu hnat
  have hiso : ∀ j, IsChartVertex (ι.obj j) → IsIso (ρ j) := fun j hj ↦ by
    have := isIso_vertexReduce a hj
    have : IsIso (ρ j).base := by
      rw [hρb]
      exact IsIso.comp_isIso' (e.app j).isIso_inv (isIso_vertexReduce a hj)
    exact LocallyTrivialTorsor.isIso_of_isIso_base _
  -- the maps from all the charts
  have hv : ∀ j, ∃ v : (vertexTorsors H P).obj (a, ι.obj j) ⟶ S.obj j,
      P.vertexValue a (ι.obj j) ≫ e.hom.app j = v.base ∧ v ≫ ρ j = 𝟙 _ ∧
        ∀ hj, v = u j hj := fun j ↦ by
    by_cases hj : isPrimed (ι.obj j) = false
    · exact ⟨u j hj, hu j hj, hρu j hj, fun _ ↦ rfl⟩
    · have hjc := isChartVertex_of_isPrimed (eq_true_of_ne_false hj)
      have := hiso j hjc
      refine ⟨CategoryTheory.inv (ρ j), ?_, IsIso.inv_hom_id _, fun h ↦ absurd h hj⟩
      have hb := hρb j
      have : IsIso (ρ j).base := by
        rw [hb]
        exact IsIso.comp_isIso' (e.app j).isIso_inv (isIso_vertexReduce a hjc)
      refine (cancel_mono (ρ j).base).1 ((Eq.trans ?_
        (congrArg LocallyTrivialTorsor.Hom.base (IsIso.inv_hom_id (ρ j))).symm))
      rw [hb]
      exact ((Category.assoc _ _ _).trans (congrArg (P.vertexValue a (ι.obj j) ≫ ·)
        (e.hom_inv_id_app_assoc j _))).trans (P.vertexValue_vertexReduce a _)
  choose v hvb hvρ hvu using hv
  have hvn : ∀ {j j' : J} (g : j ⟶ j'), IsChartVertex (ι.obj j') →
      v j ≫ S.map g = chartArrow ι (𝟙 a) g ≫ v j' := fun {j j'} g hj' ↦ by
    have := hiso j' hj'
    refine (cancel_mono (ρ j')).1 ?_
    rw [Category.assoc, hρn, reassoc_of% (hvρ j), Category.assoc, hvρ, Category.comp_id]
  let θ : ∀ j, pushObj ((vertexTorsors H P).obj (a, ι.obj j)) (P.vertexValue a (ι.obj j)) ⟶
      S.obj j := fun j ↦ pushLift (v j) (e.hom.app j) (hvb j)
  have hθi : ∀ j, IsIso (θ j) := fun j ↦ by
    have : IsIso (θ j).base := (e.app j).isIso_hom
    exact LocallyTrivialTorsor.isIso_of_isIso_base _
  have hθρ : ∀ j, θ j ≫ ρ j = retraction ((vertexTorsors H P).obj (a, ι.obj j))
      (P.vertexValue a (ι.obj j)) (P.vertexReduce a (ι.obj j))
      (P.vertexValue_vertexReduce a (ι.obj j)) := fun j ↦
    hom_ext_of_comp (pushHom ((vertexTorsors H P).obj (a, ι.obj j)) _)
      (by
        change e.hom.app j ≫ (ρ j).base = P.vertexReduce a (ι.obj j)
        rw [hρb, e.hom_inv_id_app_assoc])
      (by rw [LocallyTrivialTorsor.pushHom_pushLift_assoc (v j) (e.hom.app j) (hvb j), hvρ,
        LocallyTrivialTorsor.pushHom_retraction])
  -- the displacements
  have hd : ∀ t, ∃ m : P.VertexDisplacement a (ι.obj t), ∀ (_ : ¬ IsChartVertex (ι.obj t)) (q : J)
      (g : q ⟶ t), isPrimed (ι.obj q) = true →
        v q ≫ S.map g = chartArrow ι (𝟙 a) g ≫ m.hom ≫ θ t := by
    intro t
    by_cases ht : IsChartVertex (ι.obj t)
    · refine ⟨⟨pushHom ((vertexTorsors H P).obj (a, ι.obj t)) _, ?_,
        LocallyTrivialTorsor.pushHom_retraction _ _⟩, fun h ↦ absurd ht h⟩
      revert ht
      generalize ι.obj t = w
      intro ht
      cases w <;> first
        | rfl
        | exact ht.elim
    obtain ⟨p, g, hp, hc, huniv⟩ := hι.exists_source t ht
    have := isIso_chartArrow (a := a) g hc
    have := hθi t
    let m := CategoryTheory.inv (chartArrow ι (𝟙 a) g) ≫ v p ≫ S.map g ≫ CategoryTheory.inv (θ t)
    have hmθ : chartArrow ι (𝟙 a) g ≫ m ≫ θ t = v p ≫ S.map g := by simp [m]
    refine ⟨⟨m, ?_, ?_⟩, fun _ q g' hq ↦ ?_⟩
    · have h := congrArg LocallyTrivialTorsor.Hom.base hmθ
      have : IsIso (chartArrow ι (𝟙 a) g).base :=
        ((LocallyTrivialTorsor.forget k H).mapIso (asIso (chartArrow ι (𝟙 a) g))).isIso_hom
      refine (cancel_mono (e.hom.app t)).1 ((cancel_epi (chartArrow ι (𝟙 a) g).base).1 (h.trans ?_))
      change (v p).base ≫ (S.map g).base = _
      refine ((congrArg (· ≫ (S.map g).base) (hvb p).symm).trans (Category.assoc _ _ _)).trans ?_
      exact (congrArg (_ ≫ ·) (e.hom.naturality g).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (P.vertexValue_naturality_twist (𝟙 a) (ι.map g) hp)).trans
          (Category.assoc _ _ _)))
    · refine (cancel_epi (chartArrow ι (𝟙 a) g)).1 ?_
      rw [Category.comp_id, ← hθρ, ← Category.assoc m, ← Category.assoc, hmθ, Category.assoc,
        hρn, reassoc_of% (hvρ p)]
    · obtain ⟨s⟩ := huniv q hq g'
      obtain rfl : s ≫ g = g' := Subsingleton.elim _ _
      rw [S.map_comp, reassoc_of% (hvn s (isChartVertex_of_isPrimed hp))]
      refine (congrArg (chartArrow ι (𝟙 a) s ≫ ·) hmθ.symm).trans ?_
      rw [← Category.assoc, chartArrow_comp, Category.comp_id]
  choose d hd using hd
  have hθn : ∀ {t t' : J} (g : t ⟶ t') (ht : ¬ IsChartVertex (ι.obj t)),
      pushCarry (chartArrow ι (𝟙 a) g) ((vertexAlgebras H P).map
        ((𝟙 a, ι.map g) : (a, ι.obj t) ⟶ (a, ι.obj t')))
        (P.vertexValue_naturality (𝟙 a) (ι.map g) (isPrimed_eq_false ht)) ≫ θ t' =
        θ t ≫ S.map g := fun {t t'} g ht ↦
    hom_ext_of_comp (pushHom ((vertexTorsors H P).obj (a, ι.obj t)) _) (e.hom.naturality g) (by
      have ht' := not_isChartVertex_of_arrow (ι.map g) ht
      rw [LocallyTrivialTorsor.pushHom_pushCarry_assoc,
        LocallyTrivialTorsor.pushHom_pushLift (v t') (e.hom.app t') (hvb t'),
        LocallyTrivialTorsor.pushHom_pushLift_assoc (v t) (e.hom.app t) (hvb t),
        hvu t (isPrimed_eq_false ht), hvu t' (isPrimed_eq_false ht')]
      exact (hnat g _ _).symm)
  have hcomm : ∀ {j j' : J} (g : j ⟶ j') (h : ¬ IsChartVertex (ι.obj j)),
      IsCarriedAt (𝟙 a) (ι.map g) (isPrimed_eq_false h) (d j) (d j') := by
    intro t t' g ht
    obtain ⟨p, g₁, hp, hc, -⟩ := hι.exists_source t ht
    have := isIso_chartArrow (a := a) g₁ hc
    have := hθi t'
    refine (cancel_epi (chartArrow ι (𝟙 a) g₁)).1 ((cancel_mono (θ t')).1 ?_)
    simp only [Category.assoc]
    rw [hθn g ht, ← reassoc_of% (hd t ht p g₁ hp), ← S.map_comp,
      hd t' (not_isChartVertex_of_arrow (ι.map g) ht) p (g₁ ≫ g) hp, ← Category.assoc,
      chartArrow_comp, Category.comp_id]
  let x : ConnectionFamily H P ι := ⟨a, ⟨d, hcomm⟩⟩
  have happ : ∀ {j j' : J} (g : j ⟶ j'), (connectionDiagram x).map g ≫ θ j' = θ j ≫ S.map g := by
    intro j j' g
    refine toDiagram_ext (e.hom.naturality g) ?_
    refine (toDiagram_map_assoc (𝟙 x) g _).trans ?_
    refine Eq.trans ?_ (LocallyTrivialTorsor.pushHom_pushLift_assoc (v j) (e.hom.app j) (hvb j)
      (S.map g)).symm
    have hleg : diagramLeg x j' false ≫ θ j' = v j' :=
      LocallyTrivialTorsor.pushHom_pushLift (v j') (e.hom.app j') (hvb j')
    by_cases hj' : IsChartVertex (ι.obj j')
    · rw [diagramLeg_eq x _ (Or.inl hj'), ← diagramLeg_eq x false (Or.inr rfl), hleg]
      exact (hvn g hj').symm
    cases hj : isPrimed (ι.obj j)
    · rw [hleg, hvu j hj, hvu j' (isPrimed_eq_false hj')]
      exact (hnat g hj _).symm
    · exact (hd j' hj' j g hj).symm
  refine ⟨⟨d, hcomm⟩, NatIso.ofComponents (fun j ↦ @asIso _ _ _ _ (θ j) (hθi j)) happ,
    fun _ ↦ rfl, fun j hj ↦ ?_⟩
  exact (LocallyTrivialTorsor.pushHom_pushLift (v j) (e.hom.app j) (hvb j)).trans (hvu j hj)

end LanglandsSpectral.PoleChart

end
