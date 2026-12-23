import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleFamily

/-!
# The torsors of families with connections along the diagram

A family with a connection gives torsors on the algebras of the vertices: at each the torsor of
its chart pushed along the inclusion, where the arrows out of the second copies of the charts are
given by the displacements.  They are natural in the family and in the vertices, and restriction
to fewer vertices restricts them.

## Main definitions

* `LanglandsSpectral.PoleChart.connectionTorsors`: the torsors.
* `LanglandsSpectral.PoleChart.poleTorsors`, `polarTorsors`: on the two diagrams.

## Main results

* `LanglandsSpectral.PoleChart.connectionTorsors_forget`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
open LanglandsSpectral.LocallyTrivialTorsor (Displacement pushCarry pushLift eq_pushLift
  LegSystem pushHom pushObj)

namespace LanglandsSpectral.PoleChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X}

/-- At a chart a displacement is the map to the pushed torsor. -/
theorem hom_eq_pushHom {a : ChartFamily H P.C} {v : PoleVertex.{u}} (hv : IsChartVertex v)
    (m : P.VertexDisplacement a v) :
    m.hom = pushHom ((vertexTorsors H P).obj (a, v)) (P.vertexValue a v) := by
  have h : P.vertexTwist a v = P.vertexValue a v := by
    cases v <;> first
      | rfl
      | exact hv.elim
  exact congrArg Displacement.hom ((subsingleton_vertexDisplacement hv).elim m
    ⟨_, h.symm, LocallyTrivialTorsor.pushHom_retraction _ _⟩)

variable {J J' : Type (u + 1)} [Category.{u} J] [Category.{u} J'] {ι : J ⥤ PoleVertex.{u}}

/-- The map from the chart of a vertex to its torsor, in either copy. -/
def vertexLeg (x : ConnectionFamily H P ι) (j : J) :
    Bool → ((vertexTorsors H P).obj (x.family, ι.obj j) ⟶
      pushObj ((vertexTorsors H P).obj (x.family, ι.obj j)) (P.vertexValue x.family (ι.obj j)))
  | true => (x.conn.disp j).hom
  | false => pushHom ((vertexTorsors H P).obj (x.family, ι.obj j)) _

/-- At a chart both copies give the map to the pushed torsor. -/
theorem vertexLeg_of_isChartVertex (x : ConnectionFamily H P ι) {j : J}
    (hj : IsChartVertex (ι.obj j)) (s : Bool) : vertexLeg x j s = vertexLeg x j false := by
  cases s
  · rfl
  · exact hom_eq_pushHom hj _

variable (H P ι) in
/-- The algebras of the vertices over families with connection. -/
abbrev connectionAlgebras : ConnectionFamily H P ι × J ⥤ CommAlgCat.{u} k :=
  (ConnectionFamily.forget H P ι ⋙ ChartFamily.algebra H P.C).prod
    (ι ⋙ P.poleDiagram ⋙ ReductionPoint.forget X) ⋙ tensor (CommAlgCat.{u} k)

variable (H P ι) in
/-- The legs of the families with connection. -/
def connectionLegs : LegSystem (H := H) (connectionAlgebras H P ι) where
  obj z := (vertexTorsors H P).obj (z.1.family, ι.obj z.2)
  value z := P.vertexValue z.1.family (ι.obj z.2)
  leg {z z'} f := (vertexTorsors H P).map
      ((f.1.map, ι.map f.2) : (z.1.family, ι.obj z.2) ⟶ (z'.1.family, ι.obj z'.2)) ≫
    vertexLeg z'.1 z'.2 (isPrimed (ι.obj z.2))
  base_leg {z z'} f := by
    cases hv : isPrimed (ι.obj z.2)
    · exact (P.vertexValue_naturality f.1.map (ι.map f.2) hv).symm
    · exact ((congrArg (_ ≫ ·) (z'.1.conn.disp z'.2).base_eq).trans
        (P.vertexValue_naturality_twist f.1.map (ι.map f.2) hv).symm)

/-- The legs of the identities. -/
theorem connectionLegs_id (z : ConnectionFamily H P ι × J) :
    (connectionLegs H P ι).leg (𝟙 z) =
      pushHom ((connectionLegs H P ι).obj z) ((connectionLegs H P ι).value z) := by
  have h : vertexLeg z.1 z.2 (isPrimed (ι.obj z.2)) = vertexLeg z.1 z.2 false := by
    by_cases hj : IsChartVertex (ι.obj z.2)
    · exact vertexLeg_of_isChartVertex z.1 hj _
    · rw [isPrimed_eq_false hj]
  have e : (vertexTorsors H P).map
      ((𝟙 z.1.family, ι.map (𝟙 z.2)) : (z.1.family, ι.obj z.2) ⟶ (z.1.family, ι.obj z.2)) =
        𝟙 _ := by
    rw [ι.map_id]
    exact (vertexTorsors H P).map_id _
  exact ((congrArg₂ (· ≫ ·) e h)).trans (Category.id_comp _)

/-- The legs compose. -/
theorem connectionLegs_comp {x y z : ConnectionFamily H P ι × J} (f : x ⟶ y) (g : y ⟶ z) :
    (connectionLegs H P ι).leg (f ≫ g) =
      (connectionLegs H P ι).leg f ≫ (connectionLegs H P ι).map g := by
  let L := connectionLegs H P ι
  let gv : (y.1.family, ι.obj y.2) ⟶ (z.1.family, ι.obj z.2) := (g.1.map, ι.map g.2)
  let fv : (x.1.family, ι.obj x.2) ⟶ (y.1.family, ι.obj y.2) := (f.1.map, ι.map f.2)
  have key : vertexLeg y.1 y.2 (isPrimed (ι.obj x.2)) ≫ L.map g =
      (vertexTorsors H P).map gv ≫ vertexLeg z.1 z.2 (isPrimed (ι.obj x.2)) := by
    by_cases hy : IsChartVertex (ι.obj y.2)
    · rw [vertexLeg_of_isChartVertex y.1 hy, isPrimed_of_arrow (ι.map f.2) hy]
      exact L.pushHom_map g
    · cases isPrimed (ι.obj x.2)
      · refine (L.pushHom_map g).trans ?_
        change _ ≫ vertexLeg z.1 z.2 (isPrimed (ι.obj y.2)) = _
        rw [isPrimed_eq_false hy]
      · have i := (g.1.isPushforward y.2 hy).comp (z.1.conn.comm g.2 hy)
        simp only [Category.id_comp, Category.comp_id] at i
        have hmap : L.map g = pushCarry ((vertexTorsors H P).map gv)
            ((vertexAlgebras H P).map gv)
            (P.vertexValue_naturality g.1.map (ι.map g.2) (isPrimed_eq_false hy)) := by
          refine eq_pushLift _ rfl ((L.pushHom_map g).trans ?_)
          change _ ≫ vertexLeg z.1 z.2 (isPrimed (ι.obj y.2)) = _
          rw [isPrimed_eq_false hy]
          rfl
        exact (congrArg ((y.1.conn.disp y.2).hom ≫ ·) hmap).trans i.symm
  have e : (vertexTorsors H P).map
      (((f ≫ g).1.map, ι.map (f ≫ g).2) : (x.1.family, ι.obj x.2) ⟶ (z.1.family, ι.obj z.2)) =
        (vertexTorsors H P).map fv ≫ (vertexTorsors H P).map gv := by
    rw [← (vertexTorsors H P).map_comp]
    exact congrArg _ (Prod.ext rfl (ι.map_comp _ _))
  change (vertexTorsors H P).map _ ≫ vertexLeg z.1 z.2 (isPrimed (ι.obj x.2)) =
    ((vertexTorsors H P).map fv ≫ vertexLeg y.1 y.2 (isPrimed (ι.obj x.2))) ≫ L.map g
  rw [e, Category.assoc]
  exact (congrArg (_ ≫ ·) key.symm).trans (Category.assoc _ _ _).symm

variable (H P ι) in
/-- **The torsors of families with connection along vertices of the diagram.** -/
def connectionTorsors : ConnectionFamily H P ι × J ⥤ LocallyTrivialTorsor k H :=
  (connectionLegs H P ι).diagram connectionLegs_id connectionLegs_comp

/-- They lie over the tensor products. -/
theorem connectionTorsors_forget :
    connectionTorsors H P ι ⋙ LocallyTrivialTorsor.forget k H = connectionAlgebras H P ι :=
  rfl

variable (H P)

/-- **The torsors of families with connections with poles** along the diagram. -/
abbrev poleTorsors : PoleFamily H P × PoleVertex.{u} ⥤ LocallyTrivialTorsor k H :=
  connectionTorsors H P (𝟭 PoleVertex.{u})

/-- **The torsors of families with polar parts** along the diagram. -/
abbrev polarTorsors :
    PolarFamily H P × IsPolarVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H :=
  connectionTorsors H P IsPolarVertex.{u}.ι

/-- The torsors of families with connections with poles lie over their diagram. -/
theorem poleTorsors_forget :
    poleTorsors H P ⋙ LocallyTrivialTorsor.forget k H =
      (ConnectionFamily.forget H P _ ⋙ ChartFamily.algebra H P.C).prod
        (P.poleDiagram ⋙ ReductionPoint.forget X) ⋙ tensor (CommAlgCat.{u} k) :=
  rfl

/-- The torsors of families with polar parts lie over the diagram with a polar part. -/
theorem polarTorsors_forget :
    polarTorsors H P ⋙ LocallyTrivialTorsor.forget k H =
      (ConnectionFamily.forget H P _ ⋙ ChartFamily.algebra H P.C).prod
        (P.polarDiagram ⋙ ReductionPoint.forget X) ⋙ tensor (CommAlgCat.{u} k) :=
  rfl

end LanglandsSpectral.PoleChart

end
