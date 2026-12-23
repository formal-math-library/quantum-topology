import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.LanglandsSpectral.ICN.ChartSpan
import Canon.Lemmas.LanglandsSpectral.ICN.ConnectedDeformations
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartSplit
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramAdjunction
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramLocality
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PoleDeformations
import Canon.Lemmas.LanglandsStatement.LocalSystems.Proofs.PostnikovLocal

/-!
# Local systems on an affine chart and its diagram of a field

Both local systems on an affine chart and maps out of the diagram of a field on it have connected
deformations over `T ⊕ N[n]`, `n ≥ 1`, so they agree as soon as they agree over ordinary algebras.
The parts of the diagram of connections with poles on the second chart and on the overlap
coreflect onto such diagrams.

## Main results

* `LanglandsSpectral.isWeakEquivalence_fibre_span`
* `LanglandsSpectral.PoleChart.isWeakEquivalence_fibre_secondDiagram`,
  `LanglandsSpectral.PoleChart.isWeakEquivalence_fibre_overlapDiagram`
-/

universe u

open CategoryTheory

namespace LanglandsSpectral.PoleChart

/-- The vertices of the second chart retract onto those of its field. -/
def secondRetraction (v : PoleVertex.{u}) : PoleVertex.{u} :=
  match v with
  | .chart₁' | .overlap' => .chart₁'
  | .dual₁ | .dual => .dual₁
  | _ => .chart₁

/-- The vertices of the field of the overlap, named by those of a chart. -/
def spanOverlap (v : PoleVertex.{u}) : PoleVertex.{u} :=
  match v with
  | .chart₁' => .overlap'
  | .dual₁ => .dual
  | _ => .overlap

end LanglandsSpectral.PoleChart

open Limits Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsStatement TrivSqZeroExt
open SSet (overFibreMap)
open HigherCat (IsWeakEquivalence)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-- The dual numbers are under both copies of the chart and under nothing else. -/
theorem nonempty_spanVertex_hom (v : IsSpanVertex.{u}.FullSubcategory) :
    (Nonempty ((⟨.chart₁, Or.inl rfl⟩ : IsSpanVertex.{u}.FullSubcategory) ⟶ v) ∨
      Nonempty ((⟨.chart₁', Or.inr (Or.inl rfl)⟩ : IsSpanVertex.{u}.FullSubcategory) ⟶ v)) := by
  obtain ⟨v, rfl | rfl | rfl⟩ := v
  exacts [Or.inl ⟨𝟙 _⟩, Or.inr ⟨𝟙 _⟩,
    Or.inl (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁_dual₁⟩)]

/-- **Local systems on an affine chart are maps out of the diagram of a field** when they are
over ordinary algebras. -/
theorem isWeakEquivalence_fibre_span (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X)
    (D : Derivation k A A)
    {θ : diagramSupport (spanDiagram j D) ⟶
      (schemeDeRham ((Spec (.of A)).asOver (Spec (.of k)))).obj}
    (hZ : IsPostnikovLocal Z.obj) (hi : ∀ n : ℕ, InjectiveOnShift Z.obj n)
    (hLS : ∀ n : ℕ, InjectiveOnShift
      (localSystems ((Spec (.of A)).asOver (Spec (.of k))) Z).obj (n + 1 : ℕ))
    (hd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      IsWeakEquivalence (overFibreMap (mappingFibration.precomp θ Z.obj) (resolvedPoint B)))
    (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsWeakEquivalence (overFibreMap (mappingFibration.precomp θ Z.obj) s) := by
  have := animatedAlgebras.quasicategory k
  have hX : SSet.leftFibrations (localSystems ((Spec (.of A)).asOver (Spec (.of k))) Z).obj.hom :=
    (localSystems ((Spec (.of A)).asOver (Spec (.of k))) Z).property
  have hY := (diagramStack (spanDiagram j D) Z).property
  have : LocallyOfFiniteType ((Spec (.of A)).asOver (Spec (.of k))).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 ‹_›)
  have : IsSeparated ((Spec (.of A)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k A))))
  have hlX : IsPostnikovLocal (localSystems ((Spec (.of A)).asOver (Spec (.of k))) Z).obj :=
    isPostnikovLocal_mappingFibration_schemeDeRham (isEquivalence_toAnimated k) _ Z.property hZ
  have hiY : ∀ n : ℕ, InjectiveOnShift (diagramStack (spanDiagram j D) Z).obj (n + 1 : ℕ) := by
    intro n
    rw [Nat.cast_succ]
    exact injectiveOnShift_diagramStack_of_two (spanDiagram j D)
      (a := ⟨.chart₁, Or.inl rfl⟩) (b := ⟨.chart₁', Or.inr (Or.inl rfl)⟩)
      (m := ⟨.dual₁, Or.inr (Or.inr rfl)⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁_dual₁⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁'_dual₁⟩) nonempty_spanVertex_hom
      (fun w f g => nonempty_hom_fullSubcategory
        (PoleChart.nonempty_dual₁_hom f.some.hom g.some.hom)) hZ hi n
  exact PoleChart.isWeakEquivalence_overFibreMap_of_isEquivalenceOver hX hY
    (isEquivalenceOver_of_connectedDeformations (isEquivalence_toAnimated k) hX hY
      (mappingFibration.precomp θ Z.obj) hlX (isPostnikovLocal_diagramStack _ hZ) hd hLS hiY) s

namespace PoleChart

attribute [local instance] ClassicalLanglands.Picard.TwoChartCurve.finiteType₀
  ClassicalLanglands.Picard.TwoChartCurve.finiteType₁
  ClassicalLanglands.Picard.TwoChartCurve.finiteType

variable (P : PoleChart X)

/-- The diagram of the field of the second chart, in the part on it. -/
abbrev spanToSecond :
    IsSpanVertex.{u}.FullSubcategory ⥤ IsSecondVertex.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE fun _ h => h.imp id (Or.imp id Or.inl)

/-- The retraction is coreflective. -/
theorem exists_adjunction_spanToSecond :
    ∃ R : IsSecondVertex.{u}.FullSubcategory ⥤ IsSpanVertex.{u}.FullSubcategory,
      Nonempty (spanToSecond ⊣ R) := by
  have mem : ∀ v : PoleVertex.{u}, IsSpanVertex (secondRetraction v) := fun v => by
    cases v <;> simp [IsSpanVertex, secondRetraction]
  let R : IsSecondVertex.{u}.FullSubcategory ⥤ IsSpanVertex.{u}.FullSubcategory :=
    { obj := fun v => ⟨secondRetraction v.obj, mem _⟩
      map := fun {v w} f => ObjectProperty.homMk (by
        obtain ⟨v, hv⟩ := v
        obtain ⟨w, hw⟩ := w
        obtain ⟨f⟩ := f
        change PoleArrow v w at f
        change PoleArrow (secondRetraction v) (secondRetraction w)
        cases f <;> first | constructor | exact absurd hv (by simp [IsSecondVertex]))
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  refine ⟨R, ⟨Adjunction.mkOfUnitCounit
    { unit := { app := fun v => eqToHom (by
                  obtain ⟨v, rfl | rfl | rfl⟩ := v <;> rfl)
                naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit := { app := fun v => ObjectProperty.homMk (by
                    obtain ⟨v, hv⟩ := v
                    change PoleArrow (secondRetraction v) v
                    cases v <;> first | constructor | exact absurd hv (by simp [IsSecondVertex]))
                  naturality := fun _ _ _ => Subsingleton.elim _ _ }
      left_triangle := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
      right_triangle := NatTrans.ext (funext fun _ => Subsingleton.elim _ _) }⟩⟩

omit [CharZero k] in
/-- The part on the second chart restricts to the diagram of its field. -/
theorem spanToSecond_secondDiagram :
    spanToSecond ⋙ P.secondDiagram = spanDiagram P.ι₁ P.F.D₁ := by
  refine CategoryTheory.Functor.ext (fun v => ?_) fun v w f => ?_
  · obtain ⟨v, rfl | rfl | rfl⟩ := v <;> rfl
  · obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    obtain ⟨f⟩ := f
    change PoleArrow v w at f
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> cases f <;>
      exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

omit [CharZero k] in
/-- **On the second chart** local systems are the maps out of the part of the diagram on it when
they are those out of the diagram of its field. -/
theorem isWeakEquivalence_fibre_secondDiagram [IsOpenImmersion P.ι₁.left]
    (h : ∀ θ, θ ≫ chartDeRhamMap P.ι₁ = diagramToDeRham (spanDiagram P.ι₁ P.F.D₁) → ∀ s,
      IsWeakEquivalence (overFibreMap (mappingFibration.precomp θ Z.obj) s))
    (θ : diagramSupport P.secondDiagram ⟶ (schemeDeRham _).obj)
    (hθ : θ ≫ chartDeRhamMap P.ι₁ = diagramToDeRham P.secondDiagram)
    (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsWeakEquivalence (overFibreMap (mappingFibration.precomp θ Z.obj) s) := by
  obtain ⟨R, ⟨adj⟩⟩ := exists_adjunction_spanToSecond.{u}
  have hr := isWeakEquivalence_fibre_diagramRestrict_of_adjunction (F := P.secondDiagram) Z adj
    P.spanToSecond_secondDiagram s
  have hc := h (diagramSupportMap spanToSecond P.spanToSecond_secondDiagram ≫ θ)
    (by rw [Category.assoc, hθ, diagramSupportMap_toDeRham]) s
  rw [mappingFibration.precomp_comp', pathFibreProduct.overFibreMap_comp_eq] at hc
  exact HigherCat.IsWeakEquivalence.of_comp_right hr hc

/-- The diagram of the field of the overlap, in the part on it. -/
def spanToOverlap : IsSpanVertex.{u}.FullSubcategory ⥤
    (IsFirstVertex ⊓ IsSecondVertex : ObjectProperty PoleVertex.{u}).FullSubcategory where
  obj v := ⟨spanOverlap v.obj, by
    obtain ⟨v, rfl | rfl | rfl⟩ := v <;> simp [spanOverlap, IsFirstVertex, IsSecondVertex]⟩
  map {v w} f := ObjectProperty.homMk (by
    obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    obtain ⟨f⟩ := f
    change PoleArrow v w at f
    change PoleArrow (spanOverlap v) (spanOverlap w)
    cases f <;>
      first
        | constructor
        | (simp [IsSpanVertex] at hv; done)
        | simp [IsSpanVertex] at hw)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The two are isomorphic. -/
theorem exists_adjunction_spanToOverlap :
    ∃ R : (IsFirstVertex ⊓ IsSecondVertex : ObjectProperty PoleVertex.{u}).FullSubcategory ⥤
      IsSpanVertex.{u}.FullSubcategory, Nonempty (spanToOverlap ⊣ R) := by
  have mem : ∀ v : PoleVertex.{u}, IsSpanVertex (secondRetraction v) := fun v => by
    cases v <;> simp [IsSpanVertex, secondRetraction]
  let R : (IsFirstVertex ⊓ IsSecondVertex : ObjectProperty PoleVertex.{u}).FullSubcategory ⥤
      IsSpanVertex.{u}.FullSubcategory :=
    { obj := fun v => ⟨secondRetraction v.obj, mem _⟩
      map := fun {v w} f => ObjectProperty.homMk (by
        obtain ⟨v, hv, hv'⟩ := v
        obtain ⟨w, hw, hw'⟩ := w
        obtain ⟨f⟩ := f
        change PoleArrow v w at f
        change PoleArrow (secondRetraction v) (secondRetraction w)
        cases f <;> first | constructor | exact absurd hv' (by simp [IsSecondVertex]))
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  refine ⟨R, ⟨Adjunction.mkOfUnitCounit
    { unit := { app := fun v => eqToHom (by obtain ⟨v, rfl | rfl | rfl⟩ := v <;> rfl)
                naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit := { app := fun v => eqToHom (by
                    obtain ⟨v, hv, hv'⟩ := v
                    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;>
                      first | rfl | simp [IsFirstVertex] at hv)
                  naturality := fun _ _ _ => Subsingleton.elim _ _ }
      left_triangle := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
      right_triangle := NatTrans.ext (funext fun _ => Subsingleton.elim _ _) }⟩⟩

omit [CharZero k] in
/-- The part on the overlap is the diagram of its field. -/
theorem spanToOverlap_overlapDiagram :
    spanToOverlap ⋙ P.overlapDiagram =
      spanDiagram (algHomEquivSpec P.C.i₀ ≫ P.ι₀) P.F.D := by
  refine CategoryTheory.Functor.ext (fun v => ?_) fun v w f => ?_
  · obtain ⟨v, rfl | rfl | rfl⟩ := v <;> rfl
  · obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    obtain ⟨f⟩ := f
    change PoleArrow v w at f
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> cases f <;>
      exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

omit [CharZero k] in
/-- **On the overlap** local systems are the maps out of the part of the diagram on it when they
are those out of the diagram of its field. -/
theorem isWeakEquivalence_fibre_overlapDiagram
    [IsOpenImmersion (algHomEquivSpec P.C.i₀ ≫ P.ι₀).left]
    (h : ∀ θ, θ ≫ chartDeRhamMap (algHomEquivSpec P.C.i₀ ≫ P.ι₀) =
        diagramToDeRham (spanDiagram (algHomEquivSpec P.C.i₀ ≫ P.ι₀) P.F.D) → ∀ s,
      IsWeakEquivalence (overFibreMap (mappingFibration.precomp θ Z.obj) s))
    (θ : diagramSupport P.overlapDiagram ⟶ (schemeDeRham _).obj)
    (hθ : θ ≫ chartDeRhamMap (algHomEquivSpec P.C.i₀ ≫ P.ι₀) = diagramToDeRham P.overlapDiagram)
    (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsWeakEquivalence (overFibreMap (mappingFibration.precomp θ Z.obj) s) := by
  obtain ⟨R, ⟨adj⟩⟩ := exists_adjunction_spanToOverlap.{u}
  have hr := isWeakEquivalence_fibre_diagramRestrict_of_adjunction (F := P.overlapDiagram) Z adj
    P.spanToOverlap_overlapDiagram s
  have hc := h (diagramSupportMap spanToOverlap P.spanToOverlap_overlapDiagram ≫ θ)
    (by rw [Category.assoc, hθ, diagramSupportMap_toDeRham]) s
  rw [mappingFibration.precomp_comp', pathFibreProduct.overFibreMap_comp_eq] at hc
  exact HigherCat.IsWeakEquivalence.of_comp_right hr hc

end PoleChart

end LanglandsSpectral

end
