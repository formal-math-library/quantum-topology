import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.BundleSections
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyPrestack
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleLiftLegs
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.DiagramPoints
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPartsArtin
import Canon.Lemmas.LanglandsSpectral.LS.NerveFibreObjects

/-!
# The bundle of a diagram of torsors

Over an ordinary algebra the bundle of a point of the maps out of the lifted vertices is, in the
stack of bundles, the family on two charts of the bundle of its diagram of torsors.  So a family
with the same point in the stack of bundles maps to that bundle over the identity.

## Main definitions

* `LanglandsSpectral.fibreFamilyPoint`: the point of a fibre given by a family.

## Main results

* `LanglandsSpectral.PoleChart.π₀_mk_fibreFamilyPoint_eq`: the point of the bundle of a diagram.
* `LanglandsSpectral.PoleChart.exists_bundleValues_hom`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat
open ClassicalLanglands.BunG (TwoChartTorsor)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- The point of a fibre given by an object of a category over ordinary algebras. -/
def fibreFamilyPoint {C : Type (u + 1)} [Category.{u} C] {r : C ⥤ CommAlgCat.{u} k}
    {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W) {y : C}
    {R : CommAlgCat.{u} k} (hy : r.obj y = R) :
    Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) (discretePoint R)) :=
  fibrePointOfObj r hy ≫ mapOver.fibrePushforward (P := Over.mk (nerveMap r)) f.left (Over.w f)
    (rfl : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R) = _)

omit [CharZero k] in
/-- The point is the image of the object. -/
theorem fibreFamilyPoint_fst {C : Type (u + 1)} [Category.{u} C] {r : C ⥤ CommAlgCat.{u} k}
    {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W) {y : C}
    {R : CommAlgCat.{u} k} (hy : r.obj y = R) :
    fibreFamilyPoint f hy ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm y) ≫ f.left := by
  exact (Category.assoc _ _ _).trans ((congrArg (fibrePointOfObj r hy ≫ ·)
    (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f.left) (fibrePointOfObj_fst r hy))))

namespace PoleChart

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X) {BG : DerivedGeometry.Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {fX : (chartFamilies H P.C).animatedPoints ⟶ (P.bundleStack BG).obj}
  (hfX : IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H P.C) ψ (bundleTorsors H P) fX)
  {fP : Over.mk (nerveMap (DiagramPoint.algebra H (liftedAlgebras P)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶
    (diagramStack (IsLiftedVertex.ι ⋙ P.poleDiagram) BG).obj}
  (hfP : IsDiagramFamily (IsLiftedVertex.ι ⋙ P.poleDiagram) _ ψ
    (DiagramPoint.values H (liftedAlgebras P)) fP)

/-- Forgetting a lifted diagram to its bundle. -/
abbrev liftedBundle (Z : DerivedGeometry.Prestack k) :
    (diagramStack (IsLiftedVertex.ι ⋙ P.poleDiagram) Z).obj ⟶ (P.bundleStack Z).obj :=
  diagramRestrict (F := IsLiftedVertex.ι ⋙ P.poleDiagram) Z bundleToLifted rfl

include hfX hfP in
/-- **The bundle of the point of a diagram is the point of the family of its bundle.** -/
theorem π₀_mk_fibreFamilyPoint_eq (a : DiagramPoint H (liftedAlgebras P))
    (T : TwoChartTorsor H P.C a.base)
    (η : bundleDiagramTorsors P ⟨a.base, T⟩ ≅ bundleValues P a)
    (hη : ∀ v, (η.hom.app v).base =
      eqToHom (Functor.congr_obj (bundleValues_forget P a) v).symm) :
    SSet.π₀.mk (SSet.yonedaEquiv (fibreFamilyPoint (r := ChartFamily.algebra H P.C) fX
        (y := (⟨a.base, T⟩ : ChartFamily H P.C)) rfl)) =
      SSet.π₀.mk (SSet.yonedaEquiv
        (DiagramPoint.point fP a ≫
          SSet.overFibreMap (P.liftedBundle BG) (discretePoint a.base))) := by
  let C := InducedCategory (CommAlgCat.{u} k) (fun _ : PUnit.{u + 2} ↦ a.base)
  let r : C ⥤ CommAlgCat.{u} k := (Functor.const C).obj a.base
  let iT : C ⥤ ChartFamily H P.C := (Functor.const C).obj ⟨a.base, T⟩
  let ia : C ⥤ DiagramPoint H (liftedAlgebras P) := (Functor.const C).obj a
  have hT : iT ⋙ ChartFamily.algebra H P.C = r :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp [iT, r]; rfl
  have ha : ia ⋙ DiagramPoint.algebra H (liftedAlgebras P) = r :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp [ia, r]; rfl
  let Φl := (𝟭 (DiagramPoint H (liftedAlgebras P))).prod bundleToLifted ⋙
    DiagramPoint.values H (liftedAlgebras P)
  have hl := hfP.diagramRestrict (DiagramPoint.values_forget H _) bundleToLifted
    (rfl : bundleToLifted ⋙ IsLiftedVertex.ι ⋙ P.poleDiagram = P.bundleDiagram)
  have hΦl : Φl ⋙ LocallyTrivialTorsor.forget k H =
      (DiagramPoint.algebra H (liftedAlgebras P)).prod
        (P.bundleDiagram ⋙ ReductionPoint.forget X) ⋙ tensor (CommAlgCat.{u} k) :=
    congrArg ((𝟭 (DiagramPoint H (liftedAlgebras P))).prod bundleToLifted ⋙ ·)
      (DiagramPoint.values_forget H (liftedAlgebras P))
  have h₁ := isClassifyingFamily_comp_index (bundleTorsors_forget (H := H) P) iT hT hfX
  have h₂ := isClassifyingFamily_comp_index hΦl ia ha hl
  have hΦ₁ : (iT.prod (𝟭 _) ⋙ bundleTorsors H P) ⋙ LocallyTrivialTorsor.forget k H =
      r.prod (P.bundleDiagram ⋙ ReductionPoint.forget X) ⋙ tensor (CommAlgCat.{u} k) := by
    rw [← hT]
    exact congrArg (iT.prod (𝟭 _) ⋙ ·) (bundleTorsors_forget (H := H) P)
  have hΦ₂ : (ia.prod (𝟭 _) ⋙ Φl) ⋙ LocallyTrivialTorsor.forget k H =
      r.prod (P.bundleDiagram ⋙ ReductionPoint.forget X) ⋙ tensor (CommAlgCat.{u} k) := by
    rw [← ha]
    exact congrArg (ia.prod (𝟭 _) ⋙ ·) hΦl
  let α : iT.prod (𝟭 _) ⋙ bundleTorsors H P ⟶ ia.prod (𝟭 _) ⋙ Φl :=
    { app := fun x ↦ η.hom.app x.2
      naturality := fun x y g ↦ η.hom.naturality g.2 }
  obtain ⟨K, hK₀, hK₁, hK⟩ := exists_homotopy_of_isDiagramFamily (F := P.bundleDiagram) hΦ₁ hΦ₂
    (π₀_mk_torsorPoints_eq_of_natTrans hΦ₁ hΦ₂ α fun x ↦ hη x.2) h₁ h₂
  let c : C := PUnit.unit
  let l : (Δ[1] : SSet.{u + 1}) ⟶ nerve C ⊗ Δ[1] :=
    lift (SSet.const (nerveEquiv.symm c)) (𝟙 _)
  let D : (Δ[1] : SSet.{u + 1}) ⟶
      pullback (P.bundleStack BG).obj.hom (SSet.const (X := Δ[0]) (discretePoint a.base)) :=
    pullback.lift (l ≫ K) (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, hK, lift_fst_assoc]
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.comp_const _ _).symm)
      exact congrArg SSet.const (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _)
        (ComposableArrows.ext₀ rfl)))
  have hl₀ : SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ l =
      SSet.const (nerveEquiv.symm c) ≫ SSet.ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [l]
      exact congrArg SSet.const (SSet.const_app_vertex _ _)
    · simp [l]
  have hl₁ : SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ l =
      SSet.const (nerveEquiv.symm c) ≫ SSet.ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [l]
      exact congrArg SSet.const (SSet.const_app_vertex _ _)
    · simp [l]
  have e₀ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ D =
      fibreFamilyPoint (r := ChartFamily.algebra H P.C) fX
        (y := (⟨a.base, T⟩ : ChartFamily H P.C)) rfl := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, reassoc_of% hl₀, hK₀]
    refine Eq.trans ?_ (fibreFamilyPoint_fst (r := ChartFamily.algebra H P.C) fX _).symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fX.left)
      ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))))
  have e₁ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ D =
      DiagramPoint.point fP a ≫ SSet.overFibreMap (P.liftedBundle BG) (discretePoint a.base) := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, reassoc_of% hl₁, hK₁, Category.assoc, pullback.lift_fst,
      reassoc_of% (DiagramPoint.point_fst fP a)]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fP.left ≫ (P.liftedBundle BG).left)
      ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))))
  have d₁ : SSet.stdSimplex.δ (1 : Fin 2) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
    SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl)
  have d₀ : SSet.stdSimplex.δ (0 : Fin 2) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
    SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl)
  exact SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv D)
    ((SSet.stdSimplex.yonedaEquiv_δ_comp D 1).symm.trans
      (congrArg SSet.yonedaEquiv ((congrArg (· ≫ D) d₁).trans e₀)))
    ((SSet.stdSimplex.yonedaEquiv_δ_comp D 0).symm.trans
      (congrArg SSet.yonedaEquiv ((congrArg (· ≫ D) d₀).trans e₁))))

include hfX hfP in
/-- **A family with the bundle of a diagram as its point maps to that bundle.** -/
theorem exists_bundleValues_hom
    (hwX : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (chartFamilies H P.C).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) (P.bundleStack BG).obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fX.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fX).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {c₀ b : ChartFamily H P.C} (u₀ : c₀ ⟶ b) (a : DiagramPoint H (liftedAlgebras P))
    (hb : b.base = a.base)
    (h : SSet.π₀.mk (SSet.yonedaEquiv (fibreFamilyPoint (r := ChartFamily.algebra H P.C) fX hb)) =
      SSet.π₀.mk (SSet.yonedaEquiv (DiagramPoint.point fP a ≫
        SSet.overFibreMap (P.liftedBundle BG) (discretePoint a.base)))) :
    ∃ (χ₀ : c₀.base ⟶ a.base) (θ₀ : bundleDiagramTorsors P c₀ ⟶ bundleValues P a),
      ∀ v, (θ₀.app v).base = (tensor (CommAlgCat.{u} k)).map
        ((χ₀, 𝟙 ((P.bundleDiagram ⋙ ReductionPoint.forget X).obj v)) :
          (c₀.base, _) ⟶ (a.base, _)) := by
  obtain ⟨T, η, hη⟩ := exists_bundleTorsors_iso P a.base (bundleValues P a)
    (bundleValues_forget P a)
  have e := h.trans (π₀_mk_fibreFamilyPoint_eq P hfX hfP a T η hη).symm
  have e' : SSet.π₀.mk (SSet.yonedaEquiv (fibrePointOfObj (ChartFamily.algebra H P.C) hb)) =
      SSet.π₀.mk (SSet.yonedaEquiv (fibrePointOfObj (ChartFamily.algebra H P.C)
        (y₀ := (⟨a.base, T⟩ : ChartFamily H P.C)) rfl)) := by
    refine (hwX a.base).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    exact ((congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp _ _)).symm.trans e).trans
      (congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp _ _))
  obtain ⟨g, -⟩ := exists_hom_of_fibrePointOfObj_eq
    (chartFamilies H P.C).leftFibrations_pointsProjection hb rfl e'
  refine ⟨(u₀ ≫ g).base, (Functor.curry.obj (bundleTorsors H P)).map (u₀ ≫ g) ≫ η.hom,
    fun v ↦ ?_⟩
  change (((Functor.curry.obj (bundleTorsors H P)).map (u₀ ≫ g)).app v).base ≫
    (η.hom.app v).base = _
  rw [hη v]
  exact (Category.comp_id _).trans (congrArg (tensor (CommAlgCat.{u} k)).map
    (Prod.ext rfl ((P.bundleDiagram ⋙ ReductionPoint.forget X).map_id v)))

end PoleChart

end LanglandsSpectral

end
