import Canon.Lemmas.LanglandsSpectral.ICN.ChartSpan
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartSplit
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.FrameSquare

/-!
# Local systems on the first chart

When the field of the first chart is a frame times the equation `h` of the poles, no zero divisor,
maps out of the part of the diagram on the first chart with zero polar part are maps out of the
diagram of the frame.  So local systems on the first chart are the zero locus of the polar part of
that part when they are the maps out of the diagram of the frame.

## Main results

* `LanglandsSpectral.PoleChart.isHomotopyPullback_fibre_firstDiagram`
-/

universe u

open CategoryTheory

noncomputable section

namespace LanglandsSpectral.PoleChart

/-- The vertices of the frame, named by those of a chart. -/
def spanFrame (v : PoleVertex.{u}) : FrameVertex.{u} :=
  match v with
  | .chart₁' => .chart'
  | .dual₁ => .frame
  | _ => .chart

/-- The vertices of the frame and the field retract onto those of the frame. -/
def frameSpan (v : FrameVertex.{u}) : PoleVertex.{u} :=
  match v with
  | .chart => .chart₁
  | .chart' => .chart₁'
  | _ => .dual₁

/-- The vertices without the frame, named by those on the first chart. -/
def frameFirst (v : FrameVertex.{u}) : PoleVertex.{u} :=
  match v with
  | .chart' => .chart₀'
  | .dual => .dual₀
  | .polar => .polar
  | _ => .chart₀

/-- The vertices without the frame, named by those of bundles on the first chart. -/
def frameBundle (v : FrameVertex.{u}) : PoleVertex.{u} :=
  match v with
  | .polar => .polar
  | _ => .chart₀

/-- The vertices on the first chart retract onto those of the field. -/
def firstFrame (v : PoleVertex.{u}) : FrameVertex.{u} :=
  match v with
  | .chart₀' => .chart'
  | .overlap' => .chart'
  | .dual₀ => .dual
  | .dual => .dual
  | .polar => .polar
  | _ => .chart

/-- The bundle vertices on the first chart retract onto the chart and the polar quotient. -/
def bundleFrame (v : PoleVertex.{u}) : FrameVertex.{u} :=
  match v with
  | .polar => .polar
  | _ => .base

end LanglandsSpectral.PoleChart

open Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsStatement TrivSqZeroExt
open SSet (overFibreMap)
open HigherCat (IsWeakEquivalence IsHomotopyPullback)

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

section

variable {J J' K : Type (u + 1)} [Category.{u} J] [Category.{u} J'] [Category.{u} K]
  {F : J ⥤ ReductionPoint X} {F' : J' ⥤ ReductionPoint X} {G : K ⥤ ReductionPoint X}
  (Z : Prestack k) (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)

omit [CharZero k] in
/-- A part of a thin diagram with a coreflection has the same maps out. -/
theorem isWeakEquivalence_fibre_diagramRestrict_of_thin [Quiver.IsThin J] [Quiver.IsThin J']
    (Φ : J' ⥤ J) (h : Φ ⋙ F = F') (r : J → J')
    (hr : ∀ {v w : J}, (v ⟶ w) → Nonempty (r v ⟶ r w))
    (η : ∀ v, Nonempty (v ⟶ r (Φ.obj v))) (ε : ∀ w, Nonempty (Φ.obj (r w) ⟶ w)) :
    IsWeakEquivalence (overFibreMap (diagramRestrict Z Φ h) s) := by
  let R : J ⥤ J' :=
    { obj := r
      map := fun f => (hr f).some
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  exact isWeakEquivalence_fibre_diagramRestrict_of_adjunction Z (R := R)
    (Adjunction.mkOfUnitCounit
      { unit := { app := fun v => (η v).some, naturality := fun _ _ _ => Subsingleton.elim _ _ }
        counit := { app := fun w => (ε w).some, naturality := fun _ _ _ => Subsingleton.elim _ _ }
        left_triangle := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
        right_triangle := NatTrans.ext (funext fun _ => Subsingleton.elim _ _) }) h s

omit [CharZero k] in
/-- Local systems on a chart restrict in one way to a diagram on it. -/
theorem overFibreMap_precomp_diagramRestrict {U : Over (Spec (CommRingCat.of k))} (c : U ⟶ X)
    [IsOpenImmersion c.left] {θ : diagramSupport F ⟶ (schemeDeRham U).obj}
    (hθ : θ ≫ chartDeRhamMap c = diagramToDeRham F) {θ' : diagramSupport F' ⟶ (schemeDeRham U).obj}
    (hθ' : θ' ≫ chartDeRhamMap c = diagramToDeRham F') (Φ : K ⥤ J) (h : Φ ⋙ F = G) (Φ' : K ⥤ J')
    (h' : Φ' ⋙ F' = G) :
    overFibreMap (mappingFibration.precomp θ Z.obj) s ≫ overFibreMap (diagramRestrict Z Φ h) s =
      overFibreMap (mappingFibration.precomp θ' Z.obj) s ≫
        overFibreMap (diagramRestrict Z Φ' h') s := by
  refine (pathFibreProduct.overFibreMap_comp_eq _ _).symm.trans
    ((PoleChart.overFibreMap_congr s ?_).trans (pathFibreProduct.overFibreMap_comp_eq _ _))
  refine (mappingFibration.precomp_comp' _ _ _).symm.trans
    ((congrArg (mappingFibration.precomp · Z.obj) ?_).trans (mappingFibration.precomp_comp' _ _ _))
  refine eq_of_comp_chartDeRhamMap c ?_
  rw [Category.assoc, hθ, diagramSupportMap_toDeRham, Category.assoc, hθ',
    diagramSupportMap_toDeRham]

end

namespace PoleChart

attribute [local instance] ClassicalLanglands.Picard.TwoChartCurve.finiteType₀

variable (P : PoleChart X) {D' : Derivation k P.C.A₀ P.C.A₀}
  (hD : ∀ a, P.F.D₀ a = P.h * D' a)

/-- The vertices of the field. -/
abbrev IsFieldVertex : ObjectProperty IsFramelessVertex.{u}.FullSubcategory := fun v =>
  v.obj ≠ .base

/-- The vertices of bundles. -/
abbrev IsBaseVertex : ObjectProperty IsFramelessVertex.{u}.FullSubcategory := fun v =>
  v.obj ≠ .dual

/-- The diagram of the frame, in that of the frame and the field. -/
def spanToFrame : IsSpanVertex.{u}.FullSubcategory ⥤ FrameVertex.{u} where
  obj v := spanFrame v.obj
  map {v w} f := by
    obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    obtain ⟨f⟩ := f
    change PoleArrow v w at f
    change FrameArrow (spanFrame v) (spanFrame w)
    cases f <;>
      first
        | constructor
        | (simp [IsSpanVertex] at hv; done)
        | (simp [IsSpanVertex] at hw)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The vertices of the field, on the first chart. -/
def fieldToFirst :
    IsFieldVertex.{u}.FullSubcategory ⥤ IsFirstVertex.{u}.FullSubcategory where
  obj v := ⟨frameFirst v.obj.obj, by
    obtain ⟨⟨v, hv⟩, hv'⟩ := v
    cases v <;> simp [frameFirst, IsFirstVertex]⟩
  map {v w} f := ObjectProperty.homMk (by
    obtain ⟨⟨v, hv⟩, hv'⟩ := v
    obtain ⟨⟨w, hw⟩, hw'⟩ := w
    obtain ⟨⟨f⟩⟩ := f
    change FrameArrow v w at f
    change PoleArrow (frameFirst v) (frameFirst w)
    cases f <;>
      first
        | constructor
        | (simp at hv; done)
        | (simp at hv'; done)
        | (simp at hw; done)
        | (simp at hw'))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The vertices of bundles, on the first chart. -/
def baseToBundle :
    IsBaseVertex.{u}.FullSubcategory ⥤ IsFirstBundleVertex.{u}.FullSubcategory where
  obj v := ⟨⟨frameBundle v.obj.obj, by
      obtain ⟨⟨v, hv⟩, hv'⟩ := v
      cases v <;> simp [frameBundle, IsPolarVertex]⟩, by
      obtain ⟨⟨v, hv⟩, hv'⟩ := v
      cases v <;> simp [frameBundle, IsBundleVertex, IsFirstPolarVertex, IsFirstVertex]⟩
  map {v w} f := ObjectProperty.homMk (ObjectProperty.homMk (by
    obtain ⟨⟨v, hv⟩, hv'⟩ := v
    obtain ⟨⟨w, hw⟩, hw'⟩ := w
    obtain ⟨⟨f⟩⟩ := f
    change FrameArrow v w at f
    change PoleArrow (frameBundle v) (frameBundle w)
    cases f <;> constructor))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The vertices common to the field and bundles, among the polar ones. -/
def commonToPolar :
    (IsFieldVertex ⊓ IsBaseVertex : ObjectProperty IsFramelessVertex.{u}.FullSubcategory
      ).FullSubcategory ⥤ IsFirstPolarVertex.{u}.FullSubcategory where
  obj v := ⟨⟨frameFirst v.obj.obj, by
      obtain ⟨⟨v, hv⟩, hv', hv''⟩ := v
      cases v <;> simp [frameFirst, IsPolarVertex] at hv hv' hv'' ⊢⟩, by
      obtain ⟨⟨v, hv⟩, hv', hv''⟩ := v
      cases v <;> simp [frameFirst, IsFirstPolarVertex, IsFirstVertex]⟩
  map {v w} f := ObjectProperty.homMk (ObjectProperty.homMk
    (fieldToFirst.map ((ObjectProperty.ιOfLE inf_le_left).map f)).hom)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

omit [CharZero k] in
/-- The diagram of the frame. -/
theorem spanToFrame_frameDiagram :
    spanToFrame ⋙ frameDiagram P.ι₀ P.h hD = spanDiagram P.ι₀ D' := by
  refine CategoryTheory.Functor.ext (fun v => ?_) fun v w f => ?_
  · obtain ⟨v, rfl | rfl | rfl⟩ := v <;> rfl
  · obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    obtain ⟨f⟩ := f
    change PoleArrow v w at f
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> cases f <;>
      exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

omit [CharZero k] in
/-- The field of the first chart. -/
theorem fieldToFirst_firstDiagram :
    fieldToFirst ⋙ P.firstDiagram = IsFieldVertex.ι ⋙ framelessDiagram P.h P.ι₀ hD := by
  refine CategoryTheory.Functor.ext (fun v => ?_) fun v w f => ?_
  · obtain ⟨⟨v, hv⟩, hv'⟩ := v
    cases v <;> first | rfl | (exact absurd rfl hv)
  · obtain ⟨⟨v, hv⟩, hv'⟩ := v
    obtain ⟨⟨w, hw⟩, hw'⟩ := w
    obtain ⟨⟨f⟩⟩ := f
    change FrameArrow v w at f
    cases f <;>
      first
        | (exact absurd rfl hv)
        | (exact absurd rfl hv')
        | (exact absurd rfl hw)
        | (exact absurd rfl hw')
        | exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

omit [CharZero k] in
/-- Bundles on the first chart. -/
theorem baseToBundle_firstBundleDiagram :
    baseToBundle ⋙ P.firstBundleDiagram = IsBaseVertex.ι ⋙ framelessDiagram P.h P.ι₀ hD := by
  refine CategoryTheory.Functor.ext (fun v => ?_) fun v w f => ?_
  · obtain ⟨⟨v, hv⟩, hv'⟩ := v
    cases v <;> first | rfl | (simp at hv; done) | (simp at hv')
  · obtain ⟨⟨v, hv⟩, hv'⟩ := v
    obtain ⟨⟨w, hw⟩, hw'⟩ := w
    obtain ⟨⟨f⟩⟩ := f
    change FrameArrow v w at f
    cases f <;>
      first
        | (simp at hv; done)
        | (simp at hv'; done)
        | (simp at hw; done)
        | (simp at hw'; done)
        | exact CategoryOfElements.ext _ _ _ (ObjectProperty.hom_ext _ (CommAlgCat.hom_ext rfl))

omit [CharZero k] in
/-- The common part. -/
theorem commonToPolar_firstPolarDiagram :
    commonToPolar ⋙ P.firstPolarDiagram =
      (IsFieldVertex ⊓ IsBaseVertex : ObjectProperty IsFramelessVertex.{u}.FullSubcategory).ι ⋙
        framelessDiagram P.h P.ι₀ hD :=
  congrArg (ObjectProperty.ιOfLE inf_le_left ⋙ ·) (P.fieldToFirst_firstDiagram hD)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {BG : DerivedGeometry.Prestack k}
  (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
  (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
      ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
  (hZ : IsPostnikovLocal BG.obj) (hi : ∀ n : ℕ, InjectiveOnShift BG.obj n)

include hψ hZ hi hD in
/-- **On the first chart** local systems are the zero locus of the polar part when they are the
maps out of the diagram of a frame whose multiple by the equation is the field. -/
theorem isHomotopyPullback_fibre_firstDiagram [IsOpenImmersion P.ι₀.left]
    (hh : IsSMulRegular P.C.A₀ P.h)
    (hspan : ∀ θ, θ ≫ chartDeRhamMap P.ι₀ = diagramToDeRham (spanDiagram P.ι₀ D') → ∀ s,
      IsWeakEquivalence (overFibreMap (mappingFibration.precomp θ BG.obj) s))
    (θ : diagramSupport P.firstDiagram ⟶ (schemeDeRham _).obj)
    (hθ : θ ≫ chartDeRhamMap P.ι₀ = diagramToDeRham P.firstDiagram)
    (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsHomotopyPullback (overFibreMap (mappingFibration.precomp θ BG.obj) s)
      (overFibreMap (mappingFibration.precomp θ BG.obj ≫
        diagramRestrict (F := P.firstDiagram) BG (firstBundleToPolar ⋙ firstPolarToFirst)
          (rfl : _ = P.firstBundleDiagram)) s)
      (overFibreMap (diagramRestrict (F := P.firstDiagram) BG firstPolarToFirst
        (rfl : _ = P.firstPolarDiagram)) s)
      (overFibreMap (diagramRestrict BG firstPolarToBundle
        P.firstPolarToBundle_firstBundleDiagram) s) := by
  let O := IsFramelessVertex.{u}
  let F₀ := frameDiagram P.ι₀ P.h hD
  let P₁ := IsFieldVertex.{u}
  let Q₁ := IsBaseVertex.{u}
  have hO := isHomotopyPullback_fibre_diagramRestrict (O.ι ⋙ F₀) P₁ Q₁ BG
    (fun x y f hx => by
      obtain ⟨x, hx'⟩ := x
      obtain ⟨y, hy'⟩ := y
      obtain ⟨f⟩ := f
      change FrameArrow x y at f
      cases f <;> simp [P₁, Q₁] at hx ⊢)
    (fun x y f hx => by
      obtain ⟨x, hx'⟩ := x
      obtain ⟨y, hy'⟩ := y
      obtain ⟨f⟩ := f
      change FrameArrow x y at f
      cases f <;> simp [P₁, Q₁] at hx ⊢) s
  -- local systems are the maps out of the diagram without the frame
  obtain ⟨θK, hθK⟩ := exists_diagramToChart P.ι₀ F₀ fun v => by cases v <;> exact ⟨_, rfl⟩
  have hK : IsWeakEquivalence (overFibreMap (mappingFibration.precomp θK BG.obj) s ≫
      overFibreMap (diagramRestrict BG O.ι (rfl : _ = O.ι ⋙ F₀)) s) := by
    refine HigherCat.IsWeakEquivalence.comp ?_
      (isWeakEquivalence_fibre_frameless P.h P.ι₀ hD ψ hψ hZ hi hh s)
    have hc := hspan (diagramSupportMap spanToFrame (P.spanToFrame_frameDiagram hD) ≫ θK)
      (by rw [Category.assoc, hθK, diagramSupportMap_toDeRham]) s
    rw [mappingFibration.precomp_comp', pathFibreProduct.overFibreMap_comp_eq] at hc
    refine HigherCat.IsWeakEquivalence.of_comp_right ?_ hc
    refine isWeakEquivalence_fibre_diagramRestrict_of_thin (F := F₀) BG s spanToFrame _
      (fun v => (⟨frameSpan v, by cases v <;> simp [frameSpan, IsSpanVertex]⟩ :
        IsSpanVertex.{u}.FullSubcategory)) (fun {v w} f => ?_)
      (fun v => ⟨eqToHom (by obtain ⟨v, rfl | rfl | rfl⟩ := v <;> rfl)⟩) (fun v => ?_)
    · change FrameArrow v w at f
      exact ⟨ObjectProperty.homMk (show PoleArrow _ _ by cases f <;> constructor)⟩
    · exact ⟨show FrameArrow (spanFrame (frameSpan v)) v by cases v <;> constructor⟩
  -- the parts on the first chart
  have hα := isWeakEquivalence_fibre_diagramRestrict_of_thin (F := P.firstDiagram) BG s
    fieldToFirst (P.fieldToFirst_firstDiagram hD)
    (fun v => ⟨⟨firstFrame v.obj, by
      obtain ⟨v, hv⟩ := v
      cases v <;> simp [IsFramelessVertex, firstFrame]⟩, by
      obtain ⟨v, hv⟩ := v
      cases v <;> simp [firstFrame]⟩)
    (fun {v w} f => ⟨ObjectProperty.homMk (ObjectProperty.homMk (show FrameArrow _ _ by
      obtain ⟨v, hv⟩ := v
      obtain ⟨w, hw⟩ := w
      obtain ⟨f⟩ := f
      change PoleArrow v w at f
      cases f <;> first | constructor | (simp [IsFirstVertex] at hv hw)))⟩)
    (fun v => ⟨eqToHom (by
      obtain ⟨⟨v, hv⟩, hv'⟩ := v
      cases v <;> first | rfl | (simp at hv; done) | (simp at hv'))⟩)
    (fun v => ⟨ObjectProperty.homMk (show PoleArrow _ _ by
      obtain ⟨v, hv⟩ := v
      cases v <;> first | constructor | (simp [IsFirstVertex] at hv))⟩)
  have hβ := isWeakEquivalence_fibre_diagramRestrict_of_thin (F := P.firstBundleDiagram) BG s
    baseToBundle (P.baseToBundle_firstBundleDiagram hD)
    (fun v => ⟨⟨bundleFrame v.obj.obj, by
      obtain ⟨⟨v, hv⟩, hv'⟩ := v
      cases v <;> simp [IsFramelessVertex, bundleFrame]⟩, by
      obtain ⟨⟨v, hv⟩, hv'⟩ := v
      cases v <;> simp [bundleFrame]⟩)
    (fun {v w} f => ⟨ObjectProperty.homMk (ObjectProperty.homMk (show FrameArrow _ _ by
      obtain ⟨⟨v, hv⟩, hv'⟩ := v
      obtain ⟨⟨w, hw⟩, hw'⟩ := w
      obtain ⟨⟨f⟩⟩ := f
      change PoleArrow v w at f
      cases f <;> constructor))⟩)
    (fun v => ⟨ObjectProperty.homMk (ObjectProperty.homMk (show FrameArrow _ _ by
      obtain ⟨⟨v, hv⟩, hv'⟩ := v
      cases v <;> first | constructor | (simp at hv; done) | (simp at hv')))⟩)
    (fun v => ⟨ObjectProperty.homMk (ObjectProperty.homMk (show PoleArrow _ _ by
      obtain ⟨⟨v, hv⟩, hv'⟩ := v
      cases v <;>
        first
          | constructor
          | (simp [IsBundleVertex, IsPolarVertex, IsFirstPolarVertex, IsFirstVertex] at hv hv')))⟩)
  have hγ := isWeakEquivalence_fibre_diagramRestrict_of_thin (F := P.firstPolarDiagram) BG s
    commonToPolar (P.commonToPolar_firstPolarDiagram hD)
    (fun v => ⟨⟨firstFrame v.obj.obj, by
      obtain ⟨⟨v, hv⟩, hv'⟩ := v
      cases v <;> simp [IsFramelessVertex, firstFrame]⟩, by
      obtain ⟨⟨v, hv⟩, hv'⟩ := v
      cases v <;> simp [firstFrame, IsPolarVertex, IsFirstPolarVertex, IsFirstVertex] at hv hv' ⊢⟩)
    (fun {v w} f => ⟨ObjectProperty.homMk (ObjectProperty.homMk (show FrameArrow _ _ by
      obtain ⟨⟨v, hv⟩, hv'⟩ := v
      obtain ⟨⟨w, hw⟩, hw'⟩ := w
      obtain ⟨⟨f⟩⟩ := f
      change PoleArrow v w at f
      cases f <;>
        first
          | constructor
          | (simp [IsPolarVertex] at hv hw hv' hw')))⟩)
    (fun v => ⟨eqToHom (by
      obtain ⟨⟨v, hv⟩, hv', hv''⟩ := v
      cases v <;> first | rfl | (simp at hv; done) | (simp at hv'))⟩)
    (fun v => ⟨ObjectProperty.homMk (ObjectProperty.homMk (show PoleArrow _ _ by
      obtain ⟨⟨v, hv⟩, hv'⟩ := v
      cases v <;>
        first
          | constructor
          | (simp [IsPolarVertex, IsFirstPolarVertex, IsFirstVertex] at hv hv')))⟩)
  refine (congrArg (fun m => IsHomotopyPullback _ m _ _)
    (pathFibreProduct.overFibreMap_comp_eq _ _)).mpr ?_
  refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence hK hα hβ hγ ?_ ?_ ?_ ?_ ?_
    hO.w).2 hO
  · exact (overFibreMap_precomp_diagramRestrict BG s P.ι₀ hθ hθK fieldToFirst _ (P₁.ι ⋙ O.ι)
      rfl).trans ((congrArg (_ ≫ ·) (overFibreMap_diagramRestrict_comp BG s (Φ := O.ι)
        (Ψ := P₁.ι) rfl rfl rfl rfl).symm).trans (Category.assoc _ _ _).symm)
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (overFibreMap_diagramRestrict_comp BG s (Φ := firstBundleToPolar ⋙ firstPolarToFirst) rfl
        (P.baseToBundle_firstBundleDiagram hD) (P.baseToBundle_firstBundleDiagram hD)
          rfl))).trans ?_
    exact (overFibreMap_precomp_diagramRestrict BG s P.ι₀ hθ hθK _ _ (Q₁.ι ⋙ O.ι)
      rfl).trans ((congrArg (_ ≫ ·) (overFibreMap_diagramRestrict_comp BG s (Φ := O.ι)
        (Ψ := Q₁.ι) rfl rfl rfl rfl).symm).trans (Category.assoc _ _ _).symm)
  · exact overFibreMap_diagramRestrict_comm BG s _ _ _ _ rfl
  · exact overFibreMap_diagramRestrict_comm BG s _ _ _ _
      (CategoryTheory.Functor.ext (fun v => by
        obtain ⟨⟨v, hv⟩, hv', hv''⟩ := v
        cases v <;> first | rfl | (simp at hv; done) | (simp at hv'; done) | (simp at hv''))
        fun _ _ _ => Subsingleton.elim _ _)
  · exact (overFibreMap_precomp_diagramRestrict BG s P.ι₀ hθ hθ firstPolarToFirst rfl
      (firstPolarToBundle ⋙ firstBundleToPolar ⋙ firstPolarToFirst)
      P.firstPolarToBundle_firstBundleDiagram).trans ((congrArg (_ ≫ ·)
        (overFibreMap_diagramRestrict_comp (F := P.firstDiagram) (F' := P.firstBundleDiagram)
          (F'' := P.firstPolarDiagram) BG s (Φ := firstBundleToPolar ⋙ firstPolarToFirst)
          (Ψ := firstPolarToBundle) rfl P.firstPolarToBundle_firstBundleDiagram
          P.firstPolarToBundle_firstBundleDiagram rfl).symm).trans (Category.assoc _ _ _).symm)

end PoleChart

end LanglandsSpectral

end
