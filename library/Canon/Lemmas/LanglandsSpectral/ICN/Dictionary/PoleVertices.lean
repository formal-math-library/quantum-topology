import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.BundleTorsors
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The vertices of the diagram of connections with poles over a family on two charts

Every vertex of the diagram of connections with poles lies over one chart, from which it receives
the inclusion and, through a second copy of the chart, the map of the field; both have a common
retraction.  Over a family of torsors on two charts this gives a torsor and three maps of algebras
at each vertex, compatible with the arrows.

## Main definitions

* `LanglandsSpectral.PoleChart.vertexTorsors`, `vertexAlgebras`: torsors of the chart, algebras.
* `LanglandsSpectral.PoleChart.vertexValue`, `vertexTwist`, `vertexReduce`: the maps.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry TrivSqZeroExt
open scoped TensorProduct

namespace LanglandsSpectral.PoleChart

/-- Is the vertex a second copy of a chart? -/
def isPrimed : PoleVertex.{u} → Bool
  | .chart₀' | .chart₁' | .overlap' => true
  | _ => false

/-- Is the vertex a chart or the overlap, in either copy? -/
def IsChartVertex : PoleVertex.{u} → Prop
  | .dual₀ | .dual₁ | .dual | .polar => False
  | _ => True

/-- The source of an arrow is the target, is unprimed, or the target is not a chart. -/
theorem isPrimed_of_arrow {v w : PoleVertex.{u}} (f : v ⟶ w) (h : IsChartVertex w) :
    isPrimed v = isPrimed w := by
  change PoleArrow v w at f
  cases f <;> first
    | rfl
    | exact h.elim

/-- A vertex that is not a chart is unprimed. -/
theorem isPrimed_eq_false {v : PoleVertex.{u}} (h : ¬ IsChartVertex v) : isPrimed v = false := by
  cases v <;> first
    | rfl
    | exact absurd trivial h

/-- Arrows out of a vertex that is not a chart do not end at one. -/
theorem not_isChartVertex_of_arrow {v w : PoleVertex.{u}} (f : v ⟶ w) (h : ¬ IsChartVertex v) :
    ¬ IsChartVertex w := by
  change PoleArrow v w at f
  cases f <;> first
    | exact id
    | exact absurd trivial h

/-- The chart of a vertex, functorially. -/
def vertexSpan : PoleVertex.{u} ⥤ WalkingCospan where
  obj := vertexChart
  map {v w} f := by
    change PoleArrow v w at f
    change vertexChart v ⟶ vertexChart w
    cases f <;> first
      | exact 𝟙 _
      | exact WalkingCospan.Hom.inl
      | exact WalkingCospan.Hom.inr
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X)

variable (H) in
/-- The torsors of the charts of the vertices. -/
def vertexTorsors : ChartFamily H P.C × PoleVertex.{u} ⥤ LocallyTrivialTorsor k H :=
  (𝟭 _).prod vertexSpan ⋙ Functor.uncurry.obj (spanTorsors H P.C)

variable (H) in
/-- The algebras of the vertices over a family. -/
abbrev vertexAlgebras : ChartFamily H P.C × PoleVertex.{u} ⥤ CommAlgCat.{u} k :=
  (ChartFamily.algebra H P.C).prod (P.poleDiagram ⋙ ReductionPoint.forget X) ⋙
    tensor (CommAlgCat.{u} k)

/-- A map of algebras over the parameters. -/
abbrev baseMap (R : CommAlgCat.{u} k) {A E : Type u} [CommRing A] [Algebra k A] [CommRing E]
    [Algebra k E] (f : A →ₐ[k] E) : CommAlgCat.of k (R ⊗[k] A) ⟶ CommAlgCat.of k (R ⊗[k] E) :=
  CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) f)

omit [CharZero k] in
/-- A square of algebras gives a square over a map of parameters. -/
theorem baseMap_square {R R' : CommAlgCat.{u} k} (χ : R ⟶ R') {A A' E E' : Type u} [CommRing A]
    [Algebra k A] [CommRing A'] [Algebra k A'] [CommRing E] [Algebra k E] [CommRing E']
    [Algebra k E'] {f : A →ₐ[k] E} {g : A →ₐ[k] A'} {f' : A' →ₐ[k] E'} {h : E →ₐ[k] E'}
    (w : h.comp f = f'.comp g) :
    baseMap R f ≫ CommAlgCat.ofHom (Algebra.TensorProduct.map χ.hom h) =
      CommAlgCat.ofHom (Algebra.TensorProduct.map χ.hom g) ≫ baseMap R' f' :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun r x ↦
    congrArg (χ.hom r ⊗ₜ[k] ·) (DFunLike.congr_fun w x))

omit [CharZero k] in
/-- Retracted maps of algebras, over the parameters. -/
theorem baseMap_retract {R : CommAlgCat.{u} k} {A E : Type u} [CommRing A] [Algebra k A]
    [CommRing E] [Algebra k E] {f : A →ₐ[k] E} {g : E →ₐ[k] A} (w : g.comp f = AlgHom.id k A) :
    baseMap R f ≫ baseMap R g = 𝟙 _ :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun r x ↦
    congrArg (r ⊗ₜ[k] ·) (DFunLike.congr_fun w x))

/-- The retraction of the polar dual numbers. -/
def polarFst : DualNumber P.C.A₀ ⧸ P.polarIdeal →ₐ[k] P.C.A₀ :=
  Ideal.Quotient.liftₐ P.polarIdeal (fstHom k P.C.A₀ P.C.A₀) fun x hx ↦ by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
    simp

omit [CharZero k] in
/-- Its values. -/
theorem polarFst_mk (x : DualNumber P.C.A₀) :
    P.polarFst (Ideal.Quotient.mk _ x) = x.fst :=
  rfl

/-- The inclusion of the chart in the algebra of a vertex. -/
def vertexValue (a : ChartFamily H P.C) : ∀ v : PoleVertex.{u},
    ((vertexTorsors H P).obj (a, v)).base ⟶ (vertexAlgebras H P).obj (a, v)
  | .chart₀ => baseMap a.base (AlgHom.id k P.C.A₀)
  | .chart₀' => baseMap a.base (AlgHom.id k P.C.A₀)
  | .chart₁ => baseMap a.base (AlgHom.id k P.C.A₁)
  | .chart₁' => baseMap a.base (AlgHom.id k P.C.A₁)
  | .overlap => baseMap a.base (AlgHom.id k P.C.A)
  | .overlap' => baseMap a.base (AlgHom.id k P.C.A)
  | .dual₀ => baseMap a.base (inlAlgHom k P.C.A₀ P.C.A₀)
  | .dual₁ => baseMap a.base (inlAlgHom k P.C.A₁ P.C.A₁)
  | .dual => baseMap a.base (inlAlgHom k P.C.A P.C.A)
  | .polar => baseMap a.base ((Ideal.Quotient.mkₐ k P.polarIdeal).comp (inlAlgHom k _ _))

/-- The map of the field to the algebra of a vertex. -/
def vertexTwist (a : ChartFamily H P.C) : ∀ v : PoleVertex.{u},
    ((vertexTorsors H P).obj (a, v)).base ⟶ (vertexAlgebras H P).obj (a, v)
  | .dual₀ => baseMap a.base (derivationHom P.F.D₀)
  | .dual₁ => baseMap a.base (derivationHom P.F.D₁)
  | .dual => baseMap a.base (derivationHom P.F.D)
  | v => P.vertexValue a v

/-- The retraction of the algebra of a vertex to its chart. -/
def vertexReduce (a : ChartFamily H P.C) : ∀ v : PoleVertex.{u},
    (vertexAlgebras H P).obj (a, v) ⟶ ((vertexTorsors H P).obj (a, v)).base
  | .chart₀ => baseMap a.base (AlgHom.id k P.C.A₀)
  | .chart₀' => baseMap a.base (AlgHom.id k P.C.A₀)
  | .chart₁ => baseMap a.base (AlgHom.id k P.C.A₁)
  | .chart₁' => baseMap a.base (AlgHom.id k P.C.A₁)
  | .overlap => baseMap a.base (AlgHom.id k P.C.A)
  | .overlap' => baseMap a.base (AlgHom.id k P.C.A)
  | .dual₀ => baseMap a.base (fstHom k P.C.A₀ P.C.A₀)
  | .dual₁ => baseMap a.base (fstHom k P.C.A₁ P.C.A₁)
  | .dual => baseMap a.base (fstHom k P.C.A P.C.A)
  | .polar => baseMap a.base P.polarFst

/-- The retraction retracts the inclusion. -/
theorem vertexValue_vertexReduce (a : ChartFamily H P.C) (v : PoleVertex.{u}) :
    P.vertexValue a v ≫ P.vertexReduce a v = 𝟙 _ := by
  cases v <;> refine baseMap_retract (AlgHom.ext fun x ↦ ?_) <;> first
    | exact P.polarFst_mk (inl x)
    | exact fst_inl _ x
    | rfl

/-- The retraction retracts the map of the field. -/
theorem vertexTwist_vertexReduce (a : ChartFamily H P.C) (v : PoleVertex.{u}) :
    P.vertexTwist a v ≫ P.vertexReduce a v = 𝟙 _ := by
  cases v <;> refine baseMap_retract (AlgHom.ext fun x ↦ ?_) <;> first
    | rfl
    | exact P.polarFst_mk (inl x)
    | exact add_zero x

variable {a b : ChartFamily H P.C} (φ : a ⟶ b) {v w : PoleVertex.{u}} (f : v ⟶ w)

/-- The inclusions commute with the arrows out of unprimed vertices. -/
theorem vertexValue_naturality (hv : isPrimed v = false) :
    P.vertexValue a v ≫ (vertexAlgebras H P).map ((φ, f) : (a, v) ⟶ (b, w)) =
      ((vertexTorsors H P).map ((φ, f) : (a, v) ⟶ (b, w))).base ≫ P.vertexValue b w := by
  change PoleArrow v w at f
  cases f <;> first
    | (simp [isPrimed] at hv; done)
    | (refine (baseMap_square φ.base (g := ?g) ?w).trans (congrArg (· ≫ _) ?e)
       case g => first | exact P.C.i₀ | exact P.C.i₁ | exact AlgHom.id k _
       case w => first | rfl | exact scaledHom_comp_inlAlgHom _ _
       case e => exact CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl))

/-- The arrows out of the second copies lie over the maps of the fields. -/
theorem vertexValue_naturality_twist (hv : isPrimed v = true) :
    P.vertexValue a v ≫ (vertexAlgebras H P).map ((φ, f) : (a, v) ⟶ (b, w)) =
      ((vertexTorsors H P).map ((φ, f) : (a, v) ⟶ (b, w))).base ≫ P.vertexTwist b w := by
  change PoleArrow v w at f
  cases f <;> first
    | (simp [isPrimed] at hv; done)
    | (refine (baseMap_square φ.base (g := ?g) ?w).trans (congrArg (· ≫ _) ?e)
       case g => first | exact P.C.i₀ | exact P.C.i₁ | exact AlgHom.id k _
       case w => rfl
       case e => exact CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl))

/-- The maps of the fields commute with the arrows out of vertices that are not charts and
with the identities. -/
theorem vertexTwist_naturality (hv : IsChartVertex v → v = w) :
    P.vertexTwist a v ≫ (vertexAlgebras H P).map ((φ, f) : (a, v) ⟶ (b, w)) =
      ((vertexTorsors H P).map ((φ, f) : (a, v) ⟶ (b, w))).base ≫ P.vertexTwist b w := by
  change PoleArrow v w at f
  cases f <;> first
    | (cases hv trivial; done)
    | (refine (baseMap_square φ.base (g := ?g) ?w).trans (congrArg (· ≫ _) ?e)
       case g => first | exact P.C.i₀ | exact P.C.i₁ | exact AlgHom.id k _
       case w => first
         | rfl
         | exact scaledHom_comp_derivationHom _ _ _ _ P.F.map₀
         | exact scaledHom_comp_derivationHom _ _ _ _ fun y ↦ (P.F.map₁ y).trans (one_mul _).symm
         | exact P.mkₐ_comp_derivationHom
       case e => exact CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl))

/-- The retractions commute with the arrows out of vertices that are not charts and
with the identities. -/
theorem vertexReduce_naturality (hv : IsChartVertex v → v = w) :
    (vertexAlgebras H P).map ((φ, f) : (a, v) ⟶ (b, w)) ≫ P.vertexReduce b w =
      P.vertexReduce a v ≫ ((vertexTorsors H P).map ((φ, f) : (a, v) ⟶ (b, w))).base := by
  change PoleArrow v w at f
  cases f <;> first
    | (cases hv trivial; done)
    | (refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun r x ↦ ?_)
       change φ.base.hom r ⊗ₜ[k] _ = φ.base.hom r ⊗ₜ[k] _
       refine congrArg _ ?_
       first
         | exact P.polarFst_mk x
         | exact add_zero _
         | rfl)

end LanglandsSpectral.PoleChart

end
