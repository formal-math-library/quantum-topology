import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyCategory
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorDiagrams
import Canon.Lemmas.LanglandsSpectral.ICN.PoleDiagram
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# The torsors of families on two charts along the diagram of bundles

A family of torsors on two charts gives torsors on the two charts and the overlap, hence, pushing
the torsor of the first chart to the dual numbers modulo the poles, on the diagram of bundles,
over the tensor products of its algebra with those of the diagram, naturally in the family.

## Main definitions

* `LanglandsSpectral.spanTorsors`: the torsors on the charts and the overlap.
* `LanglandsSpectral.PoleChart.bundleTorsors`: the torsors along the diagram of bundles.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped TensorProduct

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [Infinite k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- A torsor over an algebra as a locally trivial one. -/
abbrev torsorOver {B : Type u} [CommRing B] [Algebra k B] (U : AffineTorsor k H B) :
    LocallyTrivialTorsor k H :=
  ⟨CommAlgCat.of k B, U, AffineTorsor.isLocallyTrivial_of_smooth U⟩

variable {C : TwoChartCurve k} (a : ChartFamily H C)

/-- The restriction from the first chart as a map of torsors. -/
def restriction₀ : torsorOver a.family.P₀ ⟶ torsorOver a.family.P where
  base := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k a.base) C.i₀)
  map := ⟨a.family.ι₀.toAlgHom, a.family.ι₀.isEquivariant, a.family.ι₀.map_algebraMap⟩

/-- The restriction from the second chart as a map of torsors. -/
def restriction₁ : torsorOver a.family.P₁ ⟶ torsorOver a.family.P where
  base := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k a.base) C.i₁)
  map := ⟨a.family.ι₁.toAlgHom, a.family.ι₁.isEquivariant, a.family.ι₁.map_algebraMap⟩

variable {a} {b : ChartFamily H C} (f : a ⟶ b)

/-- A map of families on the first chart, as a map of torsors. -/
def chartMap₀ : torsorOver a.family.P₀ ⟶ torsorOver b.family.P₀ :=
  ⟨CommAlgCat.ofHom (Algebra.TensorProduct.map f.base.hom (AlgHom.id k C.A₀)), f.map.hom₀⟩

/-- A map of families on the second chart, as a map of torsors. -/
def chartMap₁ : torsorOver a.family.P₁ ⟶ torsorOver b.family.P₁ :=
  ⟨CommAlgCat.ofHom (Algebra.TensorProduct.map f.base.hom (AlgHom.id k C.A₁)), f.map.hom₁⟩

/-- A map of families on the overlap, as a map of torsors. -/
def overlapMap : torsorOver a.family.P ⟶ torsorOver b.family.P :=
  ⟨CommAlgCat.ofHom (Algebra.TensorProduct.map f.base.hom (AlgHom.id k C.A)), f.map.homOverlap⟩

/-- The maps of torsors of a map of families commute with restriction from the first chart. -/
theorem restriction₀_overlapMap : restriction₀ a ≫ overlapMap f = chartMap₀ f ≫ restriction₀ b :=
  LocallyTrivialTorsor.Hom.ext (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl))
    f.map.comm₀

/-- The maps of torsors of a map of families commute with restriction from the second chart. -/
theorem restriction₁_overlapMap : restriction₁ a ≫ overlapMap f = chartMap₁ f ≫ restriction₁ b :=
  LocallyTrivialTorsor.Hom.ext (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl))
    f.map.comm₁

variable (H C) in
/-- **The torsors of a family on the charts and the overlap.** -/
def spanTorsors : ChartFamily H C ⥤ WalkingCospan ⥤ LocallyTrivialTorsor k H where
  obj a := cospan (restriction₀ a) (restriction₁ a)
  map f :=
    { app := fun
        | .left => chartMap₀ f
        | .right => chartMap₁ f
        | .one => overlapMap f
      naturality := by
        rintro _ _ (_ | (_ | _))
        · exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
            (Category.id_comp _)).trans
            ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm
        · exact restriction₀_overlapMap f
        · exact restriction₁_overlapMap f }
  map_id a := NatTrans.ext (funext fun z ↦ LocallyTrivialTorsor.Hom.ext
    (by rcases z with _ | (_ | _) <;> exact CommAlgCat.hom_ext Algebra.TensorProduct.map_id)
    (by rcases z with _ | (_ | _) <;> rfl))
  map_comp f g := NatTrans.ext (funext fun z ↦ LocallyTrivialTorsor.Hom.ext
    (by rcases z with _ | (_ | _) <;>
      exact CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl))
    (by rcases z with _ | (_ | _) <;> rfl))

namespace PoleChart

/-- The charts and the overlap among the bundle vertices. -/
def spanVertices : WalkingCospan ⥤ IsBundleVertex.{u}.FullSubcategory :=
  cospan (X := ⟨.chart₀, Or.inl rfl⟩) (Y := ⟨.chart₁, Or.inr (Or.inl rfl)⟩)
    (Z := ⟨.overlap, Or.inr (Or.inr (Or.inl rfl))⟩)
    (ObjectProperty.homMk (PoleArrow.chart₀_overlap))
    (ObjectProperty.homMk (PoleArrow.chart₁_overlap))

/-- The chart of a vertex. -/
def vertexChart : PoleVertex.{u} → WalkingCospan
  | .chart₁ | .chart₁' | .dual₁ => .right
  | .overlap | .overlap' | .dual => .one
  | _ => .left

/-- The chart of a bundle vertex, functorially. -/
def toSpan : IsBundleVertex.{u}.FullSubcategory ⥤ WalkingCospan where
  obj v := vertexChart v.obj
  map {v w} f := by
    obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    obtain ⟨f⟩ := f
    change PoleArrow v w at f
    change vertexChart v ⟶ vertexChart w
    cases f <;> first
      | exact 𝟙 _
      | exact WalkingCospan.Hom.inl
      | exact WalkingCospan.Hom.inr
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Every bundle vertex is reached from its chart. -/
theorem nonempty_spanVertices_hom : ∀ v : IsBundleVertex.{u}.FullSubcategory,
    Nonempty (spanVertices.obj (toSpan.obj v) ⟶ v) := by
  rintro ⟨v, rfl | rfl | rfl | rfl⟩
  · exact ⟨𝟙 _⟩
  · exact ⟨𝟙 _⟩
  · exact ⟨𝟙 _⟩
  · exact ⟨ObjectProperty.homMk PoleArrow.chart₀_polar⟩

/-- The arrows to the bundle vertices from their charts. -/
def spanCounit : toSpan.{u} ⋙ spanVertices ⟶ 𝟭 IsBundleVertex.{u}.FullSubcategory where
  app v := (nonempty_spanVertices_hom v).some
  naturality _ _ _ := InducedCategory.hom_ext (Subsingleton.elim (α := PoleArrow _ _) _ _)

/-- The chart of a chart is itself. -/
def spanUnit : spanVertices.{u} ⋙ toSpan ≅ 𝟭 WalkingCospan :=
  NatIso.ofComponents (fun z ↦ eqToIso (by rcases z with _ | (_ | _) <;> rfl))
    fun _ ↦ Subsingleton.elim _ _

/-- The counit at a chart is the identity of the chart. -/
theorem spanVertices_map_spanUnit (z : WalkingCospan) :
    spanVertices.map (spanUnit.{u}.hom.app z) = spanCounit.app (spanVertices.obj z) :=
  InducedCategory.hom_ext (Subsingleton.elim (α := PoleArrow _ _) _ _)

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X)

variable (H) in
/-- The torsors of a family at the charts of the bundle vertices. -/
def chartTorsors :
    ChartFamily H P.C × IsBundleVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H :=
  (𝟭 _).prod toSpan ⋙ Functor.uncurry.obj (spanTorsors H P.C)

/-- The algebras of the torsors on the charts and the overlap are the tensor products. -/
def spanAlgebras :
    (ChartFamily.algebra H P.C).prod (spanVertices ⋙ P.bundleDiagram ⋙ ReductionPoint.forget X) ⋙
        tensor (CommAlgCat.{u} k) ≅
      Functor.uncurry.obj (spanTorsors H P.C) ⋙ LocallyTrivialTorsor.forget k H :=
  NatIso.ofComponents (fun x ↦ eqToIso (by rcases x with ⟨a, _ | (_ | _)⟩ <;> rfl)) (by
    rintro ⟨a, z⟩ ⟨b, z'⟩ ⟨f, g⟩
    rcases g with _ | (_ | _) <;> (try rcases z with _ | (_ | _)) <;>
      exact CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl))

variable (H) in
/-- The maps from the algebras at the charts to those of the diagram. -/
def chartValues : chartTorsors H P ⋙ LocallyTrivialTorsor.forget k H ⟶
    (ChartFamily.algebra H P.C).prod (P.bundleDiagram ⋙ ReductionPoint.forget X) ⋙
      tensor (CommAlgCat.{u} k) :=
  Functor.whiskerLeft ((𝟭 _).prod toSpan) (spanAlgebras (H := H) P).inv ≫
    Functor.whiskerRight
      (NatTrans.prod (𝟙 (ChartFamily.algebra H P.C))
        (Functor.whiskerRight spanCounit (P.bundleDiagram ⋙ ReductionPoint.forget X)))
      (tensor (CommAlgCat.{u} k))

variable (H) in
/-- **The torsors of families along the diagram of bundles.** -/
def bundleTorsors :
    ChartFamily H P.C × IsBundleVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H :=
  LocallyTrivialTorsor.pushDiagram (chartTorsors H P) (chartValues H P)

omit [CharZero k] in
/-- They lie over the tensor products. -/
theorem bundleTorsors_forget :
    bundleTorsors H P ⋙ LocallyTrivialTorsor.forget k H =
      (ChartFamily.algebra H P.C).prod (P.bundleDiagram ⋙ ReductionPoint.forget X) ⋙
        tensor (CommAlgCat.{u} k) :=
  rfl

end PoleChart

end LanglandsSpectral

end
