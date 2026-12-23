import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Cover
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.ReductionPoints
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Mathlib.Algebra.DualNumber

/-!
# The diagram of connections with poles on two charts

For two affine charts of a scheme with compatible vector fields, the one on the first chart
divisible by a function `h`, the algebras of the charts, of the overlap, of their dual numbers and
of the dual numbers modulo `h` form a finite diagram of classical points of the de Rham prestack:
the two maps into dual numbers, `a ↦ a` and `a ↦ a + D a ε`, are the same modulo nilpotents.  A
bundle on the first four algebras is a bundle on the scheme; the whole diagram carries a
connection with poles along `h`, and its part over `h` the polar part.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main definitions

* `LanglandsSpectral.PoleChart X`: the charts with their fields.
* `LanglandsSpectral.PoleChart.poleDiagram`, `polarDiagram`, `bundleDiagram`: the diagrams, with
  the inclusions `polarToPole`, `bundleToPolar` and the retraction `polarToBundle`.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry TrivSqZeroExt
open ClassicalLanglands.Picard (TwoChartCurve)
open DeRhamLine (finiteTypeAlgebras)

noncomputable section

namespace LanglandsSpectral

section DualNumber

variable {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The map `a ↦ a + D a ε` of a derivation. -/
def derivationHom (D : Derivation k A A) : A →ₐ[k] DualNumber A where
  toFun a := inl a + inr (D a)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [Derivation.leibniz, mul_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  commutes' r := by ext <;> simp [algebraMap_eq_inl']

/-- The map of dual numbers `a + b ε ↦ f a + c (f b) ε`. -/
def scaledHom (f : A →ₐ[k] B) (c : B) : DualNumber A →ₐ[k] DualNumber B where
  toFun x := inl (f x.fst) + inr (c * f x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [mul_add]
    ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add]
  commutes' r := by ext <;> simp [algebraMap_eq_inl']

/-- A scaled map commutes with the inclusions. -/
theorem scaledHom_comp_inlAlgHom (f : A →ₐ[k] B) (c : B) :
    (scaledHom f c).comp (inlAlgHom k A A) = (inlAlgHom k B B).comp f :=
  AlgHom.ext fun a => by ext <;> simp [scaledHom]

/-- A scaled map carries a derivation to one that restricts to `c` times it. -/
theorem scaledHom_comp_derivationHom (f : A →ₐ[k] B) (c : B) (D : Derivation k A A)
    (D' : Derivation k B B) (h : ∀ a, D' (f a) = c * f (D a)) :
    (scaledHom f c).comp (derivationHom D) = (derivationHom D').comp f :=
  AlgHom.ext fun a => by ext <;> simp [scaledHom, derivationHom, h]

/-- The map `a ↦ a + D a ε` is the inclusion modulo nilpotents. -/
theorem mk_nilradical_derivationHom (D : Derivation k A A) (a : A) :
    Ideal.Quotient.mk (nilradical (DualNumber A)) (derivationHom D a) =
      Ideal.Quotient.mk (nilradical (DualNumber A)) (inlAlgHom k A A a) :=
  Ideal.Quotient.eq.2 (mem_nilradical.2 ⟨2, by
    ext <;> simp [derivationHom, sq]⟩)

instance [Algebra.FiniteType k A] : Algebra.FiniteType k (DualNumber A) :=
  have : Module.Finite A (DualNumber A) := inferInstanceAs (Module.Finite A (A × A))
  Algebra.FiniteType.trans (S := A) ‹_› inferInstance

end DualNumber

variable {k : Type u} [Field k] [CharZero k]

/-- Two charts of a scheme over `k` with coordinate fields, the field of the first chart divisible
by a function `h`. -/
structure PoleChart (X : Over (Spec (CommRingCat.of k))) where
  /-- The functions on the charts and the overlap. -/
  C : TwoChartCurve k
  /-- The fields. -/
  F : C.CoordinateFields
  /-- The equation of the poles. -/
  h : C.A₀
  dvd_D₀ : ∀ a, h ∣ F.D₀ a
  /-- The first chart. -/
  ι₀ : (Spec (.of C.A₀)).asOver (Spec (.of k)) ⟶ X
  /-- The second chart. -/
  ι₁ : (Spec (.of C.A₁)).asOver (Spec (.of k)) ⟶ X
  ι_comm : algHomEquivSpec C.i₀ ≫ ι₀ = algHomEquivSpec C.i₁ ≫ ι₁

/-- The algebras of the diagram of connections with poles. -/
inductive PoleVertex : Type (u + 1)
  | chart₀ | chart₀' | chart₁ | chart₁' | overlap | overlap' | dual₀ | dual₁ | dual | polar

/-- Its arrows. -/
inductive PoleArrow : PoleVertex.{u} → PoleVertex.{u} → Type u
  | id_chart₀ : PoleArrow .chart₀ .chart₀
  | id_chart₀' : PoleArrow .chart₀' .chart₀'
  | id_chart₁ : PoleArrow .chart₁ .chart₁
  | id_chart₁' : PoleArrow .chart₁' .chart₁'
  | id_overlap : PoleArrow .overlap .overlap
  | id_overlap' : PoleArrow .overlap' .overlap'
  | id_dual₀ : PoleArrow .dual₀ .dual₀
  | id_dual₁ : PoleArrow .dual₁ .dual₁
  | id_dual : PoleArrow .dual .dual
  | id_polar : PoleArrow .polar .polar
  | chart₀_overlap : PoleArrow .chart₀ .overlap
  | chart₀_dual₀ : PoleArrow .chart₀ .dual₀
  | chart₀_dual : PoleArrow .chart₀ .dual
  | chart₀_polar : PoleArrow .chart₀ .polar
  | chart₀'_overlap' : PoleArrow .chart₀' .overlap'
  | chart₀'_dual₀ : PoleArrow .chart₀' .dual₀
  | chart₀'_dual : PoleArrow .chart₀' .dual
  | chart₀'_polar : PoleArrow .chart₀' .polar
  | chart₁_overlap : PoleArrow .chart₁ .overlap
  | chart₁_dual₁ : PoleArrow .chart₁ .dual₁
  | chart₁_dual : PoleArrow .chart₁ .dual
  | chart₁'_overlap' : PoleArrow .chart₁' .overlap'
  | chart₁'_dual₁ : PoleArrow .chart₁' .dual₁
  | chart₁'_dual : PoleArrow .chart₁' .dual
  | overlap_dual : PoleArrow .overlap .dual
  | overlap'_dual : PoleArrow .overlap' .dual
  | dual₀_dual : PoleArrow .dual₀ .dual
  | dual₀_polar : PoleArrow .dual₀ .polar
  | dual₁_dual : PoleArrow .dual₁ .dual

namespace PoleArrow

instance {v w : PoleVertex.{u}} : Subsingleton (PoleArrow v w) :=
  ⟨fun f g => by cases f <;> cases g <;> rfl⟩

/-- The identities. -/
def id : ∀ v : PoleVertex.{u}, PoleArrow v v
  | .chart₀ => .id_chart₀
  | .chart₀' => .id_chart₀'
  | .chart₁ => .id_chart₁
  | .chart₁' => .id_chart₁'
  | .overlap => .id_overlap
  | .overlap' => .id_overlap'
  | .dual₀ => .id_dual₀
  | .dual₁ => .id_dual₁
  | .dual => .id_dual
  | .polar => .id_polar

/-- Composition. -/
def comp {u' v w : PoleVertex.{u}} (f : PoleArrow u' v) (g : PoleArrow v w) : PoleArrow u' w := by
  cases f <;> cases g <;> constructor

instance : Category.{u} PoleVertex.{u} where
  Hom := PoleArrow
  id := PoleArrow.id
  comp := PoleArrow.comp
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

end PoleArrow

instance : Quiver.IsThin PoleVertex.{u} :=
  fun v w => inferInstanceAs (Subsingleton (PoleArrow v w))

instance {J : Type (u + 1)} [Category.{u} J] [Quiver.IsThin J] (P : ObjectProperty J) :
    Quiver.IsThin P.FullSubcategory :=
  fun _ _ => ⟨fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

namespace PoleChart

attribute [local instance] TwoChartCurve.finiteType₀ TwoChartCurve.finiteType₁
  TwoChartCurve.finiteType

variable {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X)

/-- The polar ideal of the dual numbers of the first chart. -/
abbrev polarIdeal : Ideal (DualNumber P.C.A₀) :=
  Ideal.span {(TrivSqZeroExt.inr P.h : DualNumber P.C.A₀)}

omit [CharZero k] in
/-- The map `a ↦ a + D₀ a ε` is the inclusion modulo the poles. -/
theorem mkₐ_comp_derivationHom :
    (Ideal.Quotient.mkₐ k P.polarIdeal).comp (derivationHom P.F.D₀) =
      (Ideal.Quotient.mkₐ k P.polarIdeal).comp (inlAlgHom k P.C.A₀ P.C.A₀) := by
  refine AlgHom.ext fun a => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)
  obtain ⟨b, hb⟩ := P.dvd_D₀ a
  exact ⟨inl b, by ext <;> simp [derivationHom, hb, mul_comm]⟩

/-- An algebra of finite type with its reduced point in a chart. -/
def chartPoint {A : Type u} [CommRing A] [Algebra k A]
    (ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) (E : Type u) [CommRing E] [Algebra k E]
    [Algebra.FiniteType k E] (σ : A →ₐ[k] E) : ReductionPoint X :=
  ⟨⟨CommAlgCat.of k E, ‹_›⟩,
    algHomEquivSpec ((Ideal.Quotient.mkₐ k (nilradical E)).comp σ) ≫ ι⟩

/-- A map of algebras over a map of charts, on reductions, gives a map of points. -/
def chartPointHom {A A' E E' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    [CommRing E] [Algebra k E] [Algebra.FiniteType k E] [CommRing E'] [Algebra k E']
    [Algebra.FiniteType k E'] {ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X}
    {ι' : (Spec (.of A')).asOver (Spec (.of k)) ⟶ X} {σ : A →ₐ[k] E} {σ' : A' →ₐ[k] E'}
    (m : E →ₐ[k] E') (r : A →ₐ[k] A') (hr : ∀ a,
      Ideal.Quotient.mk (nilradical E') (m (σ a)) = Ideal.Quotient.mk (nilradical E') (σ' (r a)))
    (hι : algHomEquivSpec r ≫ ι = ι') : chartPoint ι E σ ⟶ chartPoint ι' E' σ' :=
  CategoryOfElements.homMk _ _ (ObjectProperty.homMk (CommAlgCat.ofHom m)) (by
    subst hι
    change algHomEquivSpec (Ideal.quotientMapₐ _ m _) ≫
        algHomEquivSpec ((Ideal.Quotient.mkₐ k (nilradical E)).comp σ) ≫ ι =
      algHomEquivSpec ((Ideal.Quotient.mkₐ k (nilradical E')).comp σ') ≫ algHomEquivSpec r ≫ ι
    rw [← Category.assoc, ← Category.assoc, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    exact congrArg (fun f => algHomEquivSpec f ≫ ι) (AlgHom.ext hr))

/-- The classical point at a vertex of the diagram. -/
def point (v : PoleVertex.{u}) : ReductionPoint X :=
  match v with
  | .chart₀ => chartPoint P.ι₀ P.C.A₀ (AlgHom.id k _)
  | .chart₀' => chartPoint P.ι₀ P.C.A₀ (AlgHom.id k _)
  | .chart₁ => chartPoint P.ι₁ P.C.A₁ (AlgHom.id k _)
  | .chart₁' => chartPoint P.ι₁ P.C.A₁ (AlgHom.id k _)
  | .overlap => chartPoint (algHomEquivSpec P.C.i₀ ≫ P.ι₀) P.C.A (AlgHom.id k _)
  | .overlap' => chartPoint (algHomEquivSpec P.C.i₀ ≫ P.ι₀) P.C.A (AlgHom.id k _)
  | .dual₀ => chartPoint P.ι₀ (DualNumber P.C.A₀) (inlAlgHom k _ _)
  | .dual₁ => chartPoint P.ι₁ (DualNumber P.C.A₁) (inlAlgHom k _ _)
  | .dual => chartPoint (algHomEquivSpec P.C.i₀ ≫ P.ι₀) (DualNumber P.C.A) (inlAlgHom k _ _)
  | .polar => chartPoint P.ι₀ (DualNumber P.C.A₀ ⧸ P.polarIdeal)
      ((Ideal.Quotient.mkₐ k _).comp (inlAlgHom k _ _))

/-- The map of classical points at an arrow of the diagram. -/
def pointMap : ∀ {v w : PoleVertex.{u}}, (v ⟶ w) → (P.point v ⟶ P.point w)
  | _, _, .id_chart₀ => 𝟙 _
  | _, _, .id_chart₀' => 𝟙 _
  | _, _, .id_chart₁ => 𝟙 _
  | _, _, .id_chart₁' => 𝟙 _
  | _, _, .id_overlap => 𝟙 _
  | _, _, .id_overlap' => 𝟙 _
  | _, _, .id_dual₀ => 𝟙 _
  | _, _, .id_dual₁ => 𝟙 _
  | _, _, .id_dual => 𝟙 _
  | _, _, .id_polar => 𝟙 _
  | _, _, .chart₀_overlap => chartPointHom P.C.i₀ P.C.i₀ (fun _ => rfl) rfl
  | _, _, .chart₀_dual₀ => chartPointHom (inlAlgHom k _ _) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])
  | _, _, .chart₀_dual => chartPointHom ((inlAlgHom k _ _).comp P.C.i₀) P.C.i₀ (fun _ => rfl) rfl
  | _, _, .chart₀_polar => chartPointHom ((Ideal.Quotient.mkₐ k _).comp (inlAlgHom k _ _))
      (AlgHom.id k _) (fun _ => rfl) (by simp [algHomEquivSpec_id])
  | _, _, .chart₀'_overlap' => chartPointHom P.C.i₀ P.C.i₀ (fun _ => rfl) rfl
  | _, _, .chart₀'_dual₀ => chartPointHom (derivationHom P.F.D₀) (AlgHom.id k _)
      (mk_nilradical_derivationHom _) (by simp [algHomEquivSpec_id])
  | _, _, .chart₀'_dual => chartPointHom ((derivationHom P.F.D).comp P.C.i₀) P.C.i₀
      (fun _ => mk_nilradical_derivationHom _ _) rfl
  | _, _, .chart₀'_polar => chartPointHom ((Ideal.Quotient.mkₐ k _).comp (inlAlgHom k _ _))
      (AlgHom.id k _) (fun _ => rfl) (by simp [algHomEquivSpec_id])
  | _, _, .chart₁_overlap => chartPointHom P.C.i₁ P.C.i₁ (fun _ => rfl) P.ι_comm.symm
  | _, _, .chart₁_dual₁ => chartPointHom (inlAlgHom k _ _) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])
  | _, _, .chart₁_dual => chartPointHom ((inlAlgHom k _ _).comp P.C.i₁) P.C.i₁ (fun _ => rfl)
      P.ι_comm.symm
  | _, _, .chart₁'_overlap' => chartPointHom P.C.i₁ P.C.i₁ (fun _ => rfl) P.ι_comm.symm
  | _, _, .chart₁'_dual₁ => chartPointHom (derivationHom P.F.D₁) (AlgHom.id k _)
      (mk_nilradical_derivationHom _) (by simp [algHomEquivSpec_id])
  | _, _, .chart₁'_dual => chartPointHom ((derivationHom P.F.D).comp P.C.i₁) P.C.i₁
      (fun _ => mk_nilradical_derivationHom _ _) P.ι_comm.symm
  | _, _, .overlap_dual => chartPointHom (inlAlgHom k _ _) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])
  | _, _, .overlap'_dual => chartPointHom (derivationHom P.F.D) (AlgHom.id k _)
      (mk_nilradical_derivationHom _) (by simp [algHomEquivSpec_id])
  | _, _, .dual₀_dual => chartPointHom (scaledHom P.C.i₀ P.F.g) P.C.i₀
      (fun a => congrArg _ (by ext <;> simp [scaledHom])) rfl
  | _, _, .dual₀_polar => chartPointHom (Ideal.Quotient.mkₐ k _) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])
  | _, _, .dual₁_dual => chartPointHom (scaledHom P.C.i₁ 1) P.C.i₁
      (fun a => congrArg _ (by ext <;> simp [scaledHom])) P.ι_comm.symm

/-- **The diagram of connections with poles.** -/
def poleDiagram : PoleVertex.{u} ⥤ ReductionPoint X where
  obj := P.point
  map := P.pointMap
  map_id v := by cases v <;> rfl
  map_comp f g := by
    change PoleArrow _ _ at f g
    cases f <;> cases g <;>
      refine CategoryOfElements.ext _ _ _ (ObjectProperty.hom_ext _ (CommAlgCat.hom_ext ?_)) <;>
      first
        | rfl
        | exact (scaledHom_comp_inlAlgHom _ _).symm
        | exact (scaledHom_comp_derivationHom _ _ _ _ P.F.map₀).symm
        | exact (scaledHom_comp_derivationHom _ _ _ _ fun a =>
            (P.F.map₁ a).trans (one_mul _).symm).symm
        | exact (P.mkₐ_comp_derivationHom).symm

/-- The vertices of the diagram of bundles with a polar part. -/
abbrev IsPolarVertex : ObjectProperty PoleVertex.{u} := fun v =>
  v = .chart₀ ∨ v = .chart₀' ∨ v = .chart₁ ∨ v = .overlap ∨ v = .polar

/-- The vertices of the diagram of bundles. -/
abbrev IsBundleVertex : ObjectProperty PoleVertex.{u} := fun v =>
  v = .chart₀ ∨ v = .chart₁ ∨ v = .overlap ∨ v = .polar

/-- The diagram of bundles with a polar part. -/
def polarDiagram : IsPolarVertex.{u}.FullSubcategory ⥤ ReductionPoint X :=
  IsPolarVertex.ι ⋙ P.poleDiagram

/-- The diagram of bundles. -/
def bundleDiagram : IsBundleVertex.{u}.FullSubcategory ⥤ ReductionPoint X :=
  IsBundleVertex.ι ⋙ P.poleDiagram

/-- A bundle vertex is a polar vertex. -/
theorem isBundleVertex_le : IsBundleVertex.{u} ≤ IsPolarVertex := fun _ h =>
  h.imp id Or.inr

/-- The inclusion of the diagram of bundles. -/
abbrev bundleToPolar : IsBundleVertex.{u}.FullSubcategory ⥤ IsPolarVertex.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE isBundleVertex_le

/-- The second copy of the first chart, sent to the first. -/
def collapseVertex : PoleVertex.{u} → PoleVertex.{u}
  | .chart₀' => .chart₀
  | v => v

/-- The retraction of the polar vertices onto the bundle vertices. -/
def collapse : IsPolarVertex.{u}.FullSubcategory ⥤ PoleVertex.{u} where
  obj v := collapseVertex v.obj
  map {v w} f := by
    obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    obtain ⟨f⟩ := f
    change PoleArrow v w at f
    change PoleArrow (collapseVertex v) (collapseVertex w)
    cases f <;> first | constructor | (simp [IsPolarVertex] at hv hw)
  map_id _ := Subsingleton.elim (α := PoleArrow _ _) _ _
  map_comp _ _ := Subsingleton.elim (α := PoleArrow _ _) _ _

/-- The retraction of the diagram with a polar part to that of bundles. -/
def polarToBundle : IsPolarVertex.{u}.FullSubcategory ⥤ IsBundleVertex.{u}.FullSubcategory :=
  IsBundleVertex.lift collapse fun ⟨v, hv⟩ => by
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [IsBundleVertex, collapse, collapseVertex]

omit [CharZero k] in
/-- The retraction is compatible with the classical points. -/
theorem polarToBundle_bundleDiagram : polarToBundle ⋙ P.bundleDiagram = P.polarDiagram := by
  refine CategoryTheory.Functor.ext (h_map := fun v w f => ?_) fun v => ?_
  · obtain ⟨v, hv⟩ := v
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    obtain ⟨f⟩ := f
    change PoleArrow v w at f
    cases f <;> first
      | (simp [IsPolarVertex] at hv hw; done)
      | exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- A bundle is not moved by the retraction. -/
theorem bundleToPolar_polarToBundle : bundleToPolar.{u} ⋙ polarToBundle = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (h_map := fun v w f => ?_) fun v => ?_
  · obtain ⟨v, hv⟩ := v
    rcases hv with rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    exact InducedCategory.hom_ext (Subsingleton.elim (α := PoleArrow _ _) _ _)

omit [CharZero k] in
/-- The diagram of bundles lies in that of bundles with a polar part. -/
theorem bundleToPolar_polarDiagram : bundleToPolar ⋙ P.polarDiagram = P.bundleDiagram :=
  rfl

end PoleChart

end LanglandsSpectral

end
