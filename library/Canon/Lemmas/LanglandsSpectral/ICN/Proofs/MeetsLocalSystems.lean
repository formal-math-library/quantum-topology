import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.BundleDiscretePoints
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPresentation
import Canon.Lemmas.LanglandsSpectral.ICN.RestrictionModel
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence

/-!
# Local systems lie over the bundles met by a chart

A chart of bundles on two charts to which every bundle with connection over a field maps has an
edge to the bundle of every local system over a field, so it meets the bundle of every local
system.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.PoleChart.nonempty_edge_restrictToDiagram_of_chart`
* `LanglandsSpectral.PoleChart.meetsLocalSystems_of_chart`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

namespace LanglandsSpectral

section

variable {k : Type u} [CommRing k] {P Y : SSet.{u + 1}} {q : Y ⟶ animatedAlgebras k} {r : P ⟶ Y}
  {ι : Type (u + 1)} {u₀ : ι → Y _⦋0⦌}

/-- Points land in a covered locus when those over fields do. -/
theorem mem_coveredLocus_of_fields (hq : SSet.leftFibrations q)
    (hp : SSet.leftFibrations (r ≫ q))
    (h : ∀ w : DiscretePoint (r ≫ q), IsField w.R →
      r.app _ w.pt ∈ coveredLocus (animatedAlgebras.piZero k) q u₀) (t : P _⦋0⦌) :
    r.app _ t ∈ coveredLocus (animatedAlgebras.piZero k) q u₀ := by
  refine (mem_coveredLocus_iff_fields hq).2 fun z hz e => ?_
  obtain ⟨w, hw, d, hd⟩ := exists_edge_discretePoint hp t
    (pointMap (animatedAlgebras.piZero k) q e ≫ z.ringIso.hom)
  obtain ⟨c⟩ := nonempty_edge_discretePoint hq (z := ⟨r.app _ w, z.R, hw⟩) (z' := z) (d.map r) e
    (𝟙 _) ((congrArg (_ ≫ ·) (Category.comp_id _)).trans hd)
  exact (mem_coveredLocus_iff_fields hq).1
    (coveredLocus_forward hq c (h ⟨w, z.R, hw⟩ hz)) z hz (SSet.Edge.id _)

end

namespace PoleChart

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {F : C.toTwoChartCurve.CoordinateFields} {h : C.toTwoChartCurve.A₀}
  {dvd : ∀ a, h ∣ F.D₀ a} {BG : DerivedGeometry.Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}

attribute [local instance] TwoChartCurve.finiteType₀ TwoChartCurve.finiteType₁
  TwoChartCurve.finiteType

/-- **The chart maps to the bundles of local systems over fields.** -/
theorem nonempty_edge_restrictToDiagram_of_chart
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {R : Type u} [CommRing R] [Algebra k R] {TR : TwoChartTorsor H C.toTwoChartCurve R}
    (M : Model TR)
    (hM : ∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra →
        Nonempty ((⟨(Spec (.of A.toBunPoint.algebra)).asOver (Spec (.of k)),
          A.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ M.obj))
    (f : Over.mk (nerveMap (ChartFamily.algebra H C.toTwoChartCurve) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶
      (diagramStack (⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩ :
        PoleChart X).bundleDiagram BG).obj)
    (hf : IsDiagramFamily _ _ ψ (bundleTorsors H
      (⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩ : PoleChart X)) f)
    (w : DiscretePoint ((restrictToDiagram (⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁,
      C.isPullback_ι.w⟩ : PoleChart X).bundleDiagram BG).left ≫
      ((⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩ : PoleChart X).bundleStack
        BG).proj))
    (hw : IsField w.R) :
    Nonempty (SSet.Edge (f.left.app _ (nerveEquiv.symm
        (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve)))
      ((restrictToDiagram (⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩ :
        PoleChart X).bundleDiagram BG).left.app _ w.pt)) := by
  let P : PoleChart X := ⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩
  let W := P.bundleStack BG
  let r := restrictToDiagram P.bundleDiagram BG
  obtain ⟨ρ, hρ, hρc⟩ := exists_transport (schemeDeRham X).property
  obtain ⟨g, hg, hgR⟩ := exists_classifyingFamily_connectionTorsors (fieldBundles X H) ψ hψ ρ hρ hρc
  -- the point is the restriction of a bundle with connection
  have hw₀ : (localSystems X BG).proj.app _ w.pt = discreteVertex w.R :=
    (congrArg (fun q => q.app (op ⦋0⦌) w.pt) (Over.w r).symm).trans w.over
  let c₀ := discreteVertex w.R
  have hvc : (SSet.const w.pt : Δ[0] ⟶ (localSystems X BG).points) ≫ (localSystems X BG).proj =
      𝟙 _ ≫ SSet.const c₀ :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const hw₀).trans (Category.id_comp _).symm)
  let v : (pullback (localSystems X BG).proj (SSet.const (X := Δ[0]) c₀) :
      SSet.{u + 1}) _⦋0⦌ := SSet.yonedaEquiv (pullback.lift _ _ hvc)
  obtain ⟨c, hc⟩ := (hgR w.R fun A hA => by
    change IsField A.toBunPoint.algebra
    rw [hA]
    exact hw).bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective c
  replace hc := (SSet.mapπ₀_mk _ _).symm.trans hc
  have : SSet.KanComplex (pullback (mappingFibration (schemeDeRham X).obj BG.obj).hom
      (SSet.const (X := Δ[0]) c₀)) :=
    InfinityCat.kanComplex_fibre_of_leftFibration (localSystems X BG).property c₀
  obtain ⟨d⟩ := SSet.exists_edge_of_π₀_eq hc
  have hd : ((pullback.fst (localSystems X BG).proj (SSet.const (X := Δ[0]) c₀)).app (op ⦋0⦌) v) =
      w.pt := by
    refine (SSet.yonedaEquiv_comp (pullback.lift _ _ hvc)
      (pullback.fst (localSystems X BG).proj (SSet.const (X := Δ[0]) c₀))).symm.trans ?_
    exact (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ hvc)).trans (SSet.yonedaEquiv_const _)
  let A : (fieldBundles X H).FullSubcategory := (Functor.Fiber.fiberInclusion).obj a
  obtain ⟨eA⟩ : Nonempty (SSet.Edge (g.left.app _ (nerveEquiv.symm A)) w.pt) :=
    ⟨(d.map (pullback.fst (mappingFibration (schemeDeRham X).obj BG.obj).hom
        (SSet.const (X := Δ[0]) c₀))).ofEq
      (((congrArg (fun m : nerve ((propertyAlgebras (fieldBundles X H)).Fiber w.R) ⟶
          (localSystems X BG).points => m.app (op ⦋0⦌) (nerveEquiv.symm a))
            (pullback.lift_fst _ _ _))).trans
        (congrArg (g.left.app _) (ComposableArrows.ext₀ rfl))) hd⟩
  -- the torsors of the bundle along the diagram are those of a family on the charts
  let S : IsBundleVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H :=
    P.bundleDiagram ⋙ (Functor.curry.obj (propertyTorsors (fieldBundles X H))).obj A
  let B := A.obj.toBunPoint.algebra
  have hS : S ⋙ LocallyTrivialTorsor.forget k H =
      valuesAt (P.bundleDiagram ⋙ ReductionPoint.forget X) B :=
    rfl
  obtain ⟨T, η, hη⟩ := exists_bundleTorsors_iso P B S hS
  let b : ChartFamily H C.toTwoChartCurve := ⟨B, T⟩
  -- the classifying maps agree on the bundle
  let J₁ := ULift.{u + 1} (Discrete PUnit.{u + 1})
  let _ : Category.{u} J₁ := uliftCategory _
  let xA : J₁ ⥤ (fieldBundles X H).FullSubcategory := (Functor.const J₁).obj A
  let xT : J₁ ⥤ ChartFamily H C.toTwoChartCurve := (Functor.const J₁).obj b
  have hg' := isClassifyingFamily_comp_index (r := propertyAlgebras (fieldBundles X H))
    (congrArg (((𝟭 _).prod P.bundleDiagram) ⋙ ·) (propertyTorsors_forget (fieldBundles X H)))
    xA (r' := xA ⋙ propertyAlgebras (fieldBundles X H)) rfl
    (isDiagramFamily_restrictToDiagram P.bundleDiagram
      (propertyTorsors_forget (fieldBundles X H)) hρc hg)
  have hf' := isClassifyingFamily_comp_index (r := ChartFamily.algebra H C.toTwoChartCurve)
    (bundleTorsors_forget (H := H) P) xT (r' := xA ⋙ propertyAlgebras (fieldBundles X H)) rfl hf
  let α : xT.prod (𝟭 _) ⋙ bundleTorsors H P ⟶
      xA.prod (𝟭 _) ⋙ (𝟭 _).prod P.bundleDiagram ⋙ propertyTorsors (fieldBundles X H) :=
    { app := fun x => η.hom.app x.2
      naturality := fun _ _ m => η.hom.naturality m.2 }
  obtain ⟨K, hK₀, hK₁, -⟩ := exists_homotopy_of_isDiagramFamily
    (F := P.bundleDiagram) rfl rfl
    (π₀_mk_torsorPoints_eq_of_natTrans rfl rfl α fun x => hη x.2) hf' hg'
  let pt₁ : (nerve J₁ : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm ⟨⟨PUnit.unit⟩⟩
  obtain ⟨eT⟩ : Nonempty (SSet.Edge (f.left.app _ (nerveEquiv.symm b))
      (r.left.app _ (g.left.app _ (nerveEquiv.symm A)))) :=
    ⟨(InfinityCat.homotopyEdge K pt₁).ofEq
      ((congrArg (fun m => m.app (op ⦋0⦌) pt₁) hK₀).trans
        (congrArg (f.left.app _) (ComposableArrows.ext₀ rfl)))
      ((congrArg (fun m => m.app (op ⦋0⦌) pt₁) hK₁).trans
        (congrArg (fun y => r.left.app _ (g.left.app _ y)) (ComposableArrows.ext₀ rfl)))⟩
  -- that family realises the bundle, so the chart maps to it
  let N : spanVertices ⋙ S ⟶
      (Functor.curry.obj (Functor.uncurry.obj (spanTorsors H C.toTwoChartCurve))).obj b :=
    Functor.whiskerLeft spanVertices η.inv ≫ ((Functor.curry.mapIso (spanBundleIso H P)).app b).inv
  have hN : ∀ z, (N.app z).base = eqToHom (Functor.congr_obj hS (spanVertices.obj z)) ≫
      (spanAlgebras (H := H) P).hom.app (b, z) := fun z => by
    have h₁ := congrArg LocallyTrivialTorsor.Hom.base (η.hom_inv_id_app (spanVertices.obj z))
    have h₂ := congrArg LocallyTrivialTorsor.Hom.base ((spanBundleIso H P).hom_inv_id_app (b, z))
    change (η.hom.app (spanVertices.obj z)).base ≫ (η.inv.app (spanVertices.obj z)).base = 𝟙 _ at h₁
    change ((spanBundleIso H P).hom.app (b, z)).base ≫
      ((spanBundleIso H P).inv.app (b, z)).base = 𝟙 _ at h₂
    rw [hη] at h₁
    rw [spanBundleIso_base] at h₂
    replace h₁ := ((eqToHom_comp_iff _ _ _).1 h₁).trans (Category.comp_id _)
    exact congrArg₂ (· ≫ ·) h₁ ((cancel_epi ((spanAlgebras (H := H) P).inv.app (b, z))).1
      (h₂.trans ((spanAlgebras (H := H) P).inv_hom_id_app (b, z)).symm))
  have hres : ∀ {z z' : WalkingCospan} (m : z ⟶ z'),
      N.app z ≫ ((spanTorsors H C.toTwoChartCurve).obj b).map m =
        S.map (spanVertices.map m) ≫ N.app z' := fun {z z'} m => by
    refine Eq.trans ?_ (N.naturality m).symm
    exact congrArg (N.app z ≫ ·) ((congrArg (· ≫ _)
      (congr_app ((spanTorsors H C.toTwoChartCurve).map_id b) z)).trans (Category.id_comp _)).symm
  obtain ⟨MT, hMT⟩ := exists_model_of_restrictions A.obj T
    (P.bundleDiagram.map (spanVertices.map WalkingCospan.Hom.inl))
    (P.bundleDiagram.map (spanVertices.map WalkingCospan.Hom.inr)) rfl rfl
    (N.app .left) (N.app .right) (N.app .one) ((hN .left).trans (Category.id_comp _))
    ((hN .right).trans (Category.id_comp _))
    (hres WalkingCospan.Hom.inl) (hres WalkingCospan.Hom.inr)
  obtain ⟨m⟩ := hM A.obj A.property
  let e : MT.obj = (⟨(Spec (.of A.obj.toBunPoint.algebra)).asOver (Spec (.of k)),
      A.obj.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) :=
    congrArg (fun E => (⟨_, E⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k))))) hMT
  obtain ⟨a', φ, -⟩ := M.exists_map MT (eqToHom e ≫ m)
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations W.property
  obtain ⟨c₁, -⟩ := InfinityCat.exists_compStruct
    ((nerve.edgeMk (C := ChartFamily H C.toTwoChartCurve)
      (⟨CommAlgCat.ofHom a', φ⟩ :
        (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve) ⟶ b)).map f.left) eT
  obtain ⟨c₂, -⟩ := InfinityCat.exists_compStruct c₁ (eA.map r.left)
  exact ⟨c₂⟩

/-- **A chart met by the bundles with connection over fields meets local systems.** -/
theorem meetsLocalSystems_of_chart
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {R : Type u} [CommRing R] [Algebra k R] {TR : TwoChartTorsor H C.toTwoChartCurve R}
    (M : Model TR)
    (hM : ∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra →
        Nonempty ((⟨(Spec (.of A.toBunPoint.algebra)).asOver (Spec (.of k)),
          A.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ M.obj))
    (f : Over.mk (nerveMap (ChartFamily.algebra H C.toTwoChartCurve) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶
      (diagramStack (⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩ :
        PoleChart X).bundleDiagram BG).obj)
    (hf : IsDiagramFamily _ _ ψ (bundleTorsors H
      (⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩ : PoleChart X)) f) :
    (⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩ : PoleChart X).MeetsLocalSystems
      BG (fun _ : PUnit.{u + 2} => f.left.app _ (nerveEquiv.symm
        (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve))) := by
  let P : PoleChart X := ⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩
  intro t
  refine mem_coveredLocus_of_fields (r := (restrictToDiagram P.bundleDiagram BG).left)
    (P.bundleStack BG).property
    ((Over.w (restrictToDiagram P.bundleDiagram BG)).symm ▸ (localSystems X BG).property)
    (fun w hw => ?_) t
  obtain ⟨d⟩ := nonempty_edge_restrictToDiagram_of_chart hψ M hM f hf w hw
  exact coveredLocus_forward (P.bundleStack BG).property d
    (apply_mem_coveredLocus (P.bundleStack BG).property PUnit.unit)

end PoleChart

end LanglandsSpectral

end
