import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.ChartFamily
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.GenerationObjects
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.PairLevels
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentQuasiSmooth

/-!
# Generation at the charts of a product, kernel-light

Charts obtained from a finite product of Koszul charts and its levels cover one smooth affine,
and supported coherent values generate the supported coherent modules at each of them.
These are kernel-light forms of the lemmas of
`Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ChartsGenerate`:
the same statements, reached through imports whose proofs the kernel replays quickly.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `LanglandsTheory.KoszulCharts.exists_chartsGenerate`: the cover with generation.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open CommDGAlgCat InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (Index SmallIndex singleton)
open DerivedGeometry.DGModule (homClass homCycleOfHom homId)

noncomputable section

namespace LanglandsTheory.KoszulCharts

open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.Prestack.ProductDatum

open SupportConditions SupportConditions.NerveModule

variable {k : Type u} [Field k] [CharZero k] {X V U : Prestack k} {f : V ⟶ X} {s : X ⟶ V}
  {g : U ⟶ V} {h : X.points ⊗ Δ[1] ⟶ X.points} {h₀ : ι₀ ≫ h = Hom.points (s ≫ f)}
  {h₁ : ι₁ ≫ h = 𝟙 X.points} {m : ℕ} {K : Fin m → KoszulChart f s g}
  {FA FB FC : SmallIndex.{u} ⥤ CommAlgCat.{u} k} {σ : FA ⟶ FB} {ε : FB ⟶ FA} (γ : FB ⟶ FC)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **The charts of the product generate.**  With the levels of an affine over the product read
by the strict levels, descending once the affine is an atlas, the charts cover the affine and at
each of them every class of modules closed under cofibres and retracts that holds the values of
the supported coherent sheaves holds
the coherent modules with singular support in the support condition. -/
theorem exists_chartsGenerate (D : ProductDatum h₀ h₁ K) {r : ℕ}
    (wr : Fin r → DiscretePoint U.proj)
    (hrest : ∀ j (d : (pointFibreProduct (Hom.points s) ((Hom.points g).app _ (wr j).pt) :
      SSet.{u + 1}) _⦋0⦌), Subsingleton (pointRing (animatedAlgebras.piZero k) X.proj d.1.1))
    (hatlas : IsJointlySurjective (animatedAlgebras.piZero k) U.proj
      fun i : ULift.{u + 1} (Fin m ⊕ Fin r) ↦
        Sum.elim (fun i ↦ (K i).w) (fun j ↦ (wr j).pt) i.down)
    (hA : IsQuasiSmoothStack (fibreProduct s g)) {N : SupportCondition (fibreProduct s g)}
    (hN : IsConicalSupportCondition (fibreProduct s g) N)
    (Φ : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hΦ₀ : ι₀ ≫ Φ = discretePoints k)
    (hΦ₁ : ι₁ ≫ Φ = nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (hΦ : IsInvertibleTransformation Φ)
    (hσε : ∀ a, (ε.app singleton).hom ((σ.app singleton).hom a) = a)
    (hW : IsCartesian (conormalBundle ε γ))
    [Module.Finite ((fibreNerve ε γ).obj FintypeCat.point)
      ((eval (fibreNerve ε γ) FintypeCat.point).obj (conormalBundle ε γ))]
    [Module.Projective ((fibreNerve ε γ).obj FintypeCat.point)
      ((eval (fibreNerve ε γ) FintypeCat.point).obj (conormalBundle ε γ))]
    (iA : D.A ≅ FA.obj singleton) (iB : D.B ≅ FB.obj singleton) (iC : D.C ≅ FC.obj singleton)
    (hiσ : D.sigma ≫ iB.hom = iA.hom ≫ σ.app singleton)
    (hiε : D.eps ≫ iA.hom = iB.hom ≫ ε.app singleton)
    (hiγ : D.gamma ≫ iC.hom = iB.hom ≫ γ.app singleton)
    {x₁ x' : X.points _⦋0⦌} {v₁ v' : V.points _⦋0⦌} {w₁ w' : U.points _⦋0⦌}
    (jX : Edge D.x x₁) (hjX : X.proj.app _ jX.edge = (discreteEdge iA.hom).edge)
    (jV : Edge D.v v₁) (hjV : V.proj.app _ jV.edge = (discreteEdge iB.hom).edge)
    (jW : Edge D.w w₁) (hjW : U.proj.app _ jW.edge = (discreteEdge iC.hom).edge)
    (mx : Edge x₁ x') (hmx : X.proj.app _ mx.edge = SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp (FA.obj singleton)))) (𝟙 Δ[1]) ≫ Φ))
    (mv : Edge v₁ v') (hmv : V.proj.app _ mv.edge = SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp (FB.obj singleton)))) (𝟙 Δ[1]) ≫ Φ))
    (mw : Edge w₁ w') (hmw : U.proj.app _ mw.edge = SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp (FC.obj singleton)))) (𝟙 Δ[1]) ≫ Φ))
    {yd : (dgPoints (fibreProduct s g) : SSet.{u + 1}) _⦋0⦌}
    (hyA : (dgPoints.algebra _).app _ yd = algebraVertex
      ⟨semifreeResolution ((levelDiagram ε γ).obj singleton), isSemifree_semifreeResolution _⟩)
    {b : Edge w' ((Hom.points (fibreProduct.snd s g)).app _
      ((dgPoints.point (fibreProduct s g)).app _ yd))}
    (hy : IsSquarePoint s.hom g.hom (modelPoints k)
      ((modelFunctor k).map (toChartCorner (σ.app singleton).hom (ε.app singleton).hom
        (γ.app singleton).hom hσε))
      ((modelFunctor k).map (fibreFst _ _))
      ((modelFunctor k).map (chartCornerEnd (σ.app singleton).hom (ε.app singleton).hom
        (γ.app singleton).hom))
      ((modelFunctor k).map (ofAlgebraMap (γ.app singleton).hom))
      ((modelFunctor k).map (fromTarget (ε.app singleton).hom (γ.app singleton).hom))
      (x := x') (w := w') v'
      (pathFibreProduct.vertexPath s.hom g.hom
        ((dgPoints.point (fibreProduct s g)).app _ yd)) b)
    -- the levels
    (Lv : nerve SmallIndex.{u} ⟶ (dgPoints (fibreProduct s g) : SSet.{u + 1}))
    (hd : IsSmoothAtlas (fibreProduct s g) (fun _ : PUnit.{u + 2} ↦
        (dgPoints.point (fibreProduct s g)).app _
          (Lv.app (op ⦋0⦌) (nerveEquiv.symm singleton))) →
      MarkedPair.Descends (moduleFamilyProj k)
        (MarkedPair.baseAt (dgPoints.algebra (fibreProduct s g) ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1)) Lv)
    (hLv : ∀ j : SmallIndex.{u}, IsSmoothPoint (fibreProduct s g)
      ((dgPoints.point (fibreProduct s g)).app _ (Lv.app (op ⦋0⦌) (nerveEquiv.symm j))))
    (hUflat : ∀ {a b : SmallIndex.{u}} (θ : a ⟶ b), a = singleton →
      ((fibreNerve ε γ).map (AsSmall.down.map θ).hom).hom.Flat)
    (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ DGAlgebra k)
    (hH₀ : ι₀ ≫ H = Lv ≫ dgPoints.algebra (fibreProduct s g))
    (hH₁ : ι₁ ≫ H = CoherentNerve.nerveToCoherent
      ((levelDiagram ε γ ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k))
    (hflat : ∀ {a b : SmallIndex.{u}} (θ : a ⟶ b), a = singleton → ∀ (i : Fin 2)
      {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1),
      (algebraEdge φ).edge =
        (lift (𝟙 (nerve SmallIndex.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          H).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) → IsFlatMap φ)
    (hzero : ∀ (j : (nerve SmallIndex.{u}) _⦋0⦌)
      {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      (φ : R.1 ⟶ S.1), (algebraEdge φ).edge =
        SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ H) →
          Function.Bijective (zeroHomologyMap φ))
    {d' : ℕ} (hU : IsAdmissible (fibreNerve ε γ) d')
    (hsm : ((fibreNerve ε γ).map
      (FintypeCat.vertex (1 : FintypeCat.of (Fin 2)))).hom.Smooth)
    -- the level of one point
    {R₀ : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ₀ : R₀.1 ⟶ semifreeResolution ((levelDiagram ε γ).obj singleton))
    (hφ₀ : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm singleton)) (𝟙 Δ[1]) ≫ H) =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution _⟩) φ₀).edge)
    {bd : Edge D.w ((Hom.points (fibreProduct.snd s g)).app _
      ((dgPoints.point (fibreProduct s g)).app _
        (Lv.app (op ⦋0⦌) (nerveEquiv.symm singleton))))}
    (hbd : IsStronglyInitial
      (underObjects.ofEdge (G := Hom.points (fibreProduct.snd s g)) bd))
    (a₁ : Edge (Lv.app (op ⦋0⦌) (nerveEquiv.symm singleton)) yd)
    (ha₁ : (dgPoints.algebra _).app _ a₁.edge =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution _⟩) φ₀).edge)
    (ha : homMk bd.toTruncated ≫
        homMk ((a₁.map (dgPoints.point (fibreProduct s g))).map
          (Hom.points (fibreProduct.snd s g))).toTruncated =
      homMk (V := (truncation 2).obj U.points) jW.toTruncated ≫ homMk mw.toTruncated ≫
        homMk b.toTruncated) :
    ∃ (u₀ : (smoothPoints (fibreProduct s g) : SSet.{u + 1}) _⦋0⦌)
      (yc : ULift.{u + 1} (Fin m) → (smoothPoints (fibreProduct s g) : SSet.{u + 1}) _⦋0⦌)
      (fc : ∀ c, Edge u₀ (yc c))
      (φ : ∀ c, (algebraOf ((smoothPoints.algebra (fibreProduct s g)).app _ u₀)).1 ⟶
        (algebraOf ((smoothPoints.algebra (fibreProduct s g)).app _ (yc c))).1),
      u₀.1 = Lv.app (op ⦋0⦌) (nerveEquiv.symm singleton) ∧
      IsSmoothAtlas (fibreProduct s g)
        (fun _ : PUnit.{u + 2} ↦ (dgPoints.point (fibreProduct s g)).app _ u₀.1) ∧
      (∀ c, (algebraEdge (φ c)).edge =
        (smoothPoints.algebra (fibreProduct s g)).app _ (fc c).edge) ∧
      (∀ p, ∃ c,
        p ∈ Set.range (PrimeSpectrum.comap (zeroHomologyMap (φ c)).toRingHom)) ∧
      ∀ c, ∀ Q : SemifreeModule
          (algebraOf ((smoothPoints.algebra (fibreProduct s g)).app _ (yc c))).1.obj → Prop,
        SemifreeModule.IsCofibreClosed Q →
        (∀ {L L' : SemifreeModule
            (algebraOf ((smoothPoints.algebra (fibreProduct s g)).app _ (yc c))).1.obj}
          (a : L.toDGModule ⟶ L'.toDGModule) (b : L'.toDGModule ⟶ L.toDGModule),
          homClass (homCycleOfHom (a ≫ b)) = homId L.toDGModule → Q L' → Q L) →
        (∀ G : (QCoh (fibreProduct s g) : SSet.{u + 1}) _⦋0⦌,
          G ∈ (supportedCoherent (fibreProduct s g) N).obj (op ⦋0⦌) → ∀ M,
            sectionValue (fibreProduct s g) G (yc c).1 = tupleVertex (oneTuple _ M) → Q M) →
        ∀ M : SemifreeModule
            (algebraOf ((smoothPoints.algebra (fibreProduct s g)).app _ (yc c))).1.obj,
          M.toDGModule.IsCoherent → DG.mapSupport M ⊆ N (yc c) → Q M := by
  obtain ⟨hd₀, u, E, φ, e₀, ψ, gC, e, β, w, hw, idem, ρ', eC, ξ', Pth, -, hφ, hcover, hsurj,
    hsmatlas, hψ, hψflat, he, hpair, hwbase, hidem, hgidem, hgsurj, hgzero, hρ', hξ', hspan, hP₀,
    hP₁⟩ := exists_chartFamily γ D wr hrest hatlas Φ hΦ₀ hΦ₁ hΦ hσε hW iA iB iC hiσ hiε hiγ jX
      hjX jV hjV jW hjW mx hmx mv hmv mw hmw hyA hy hbd φ₀ a₁ ha₁ ha
  refine ⟨⟨_, hd₀⟩, u, E, φ, rfl, hsmatlas, hφ, hcover, fun c Q hQ hret hval M hM hMS ↦ ?_⟩
  let G : SmallIndex.{u} ⥤ FintypeCat.{0} := AsSmall.down ⋙ ObjectProperty.ι _
  let j₁ : SmallIndex.{u} := AsSmall.up.obj ⟨arrowSet, ⟨Sum.inl PUnit.unit⟩⟩
  let fl : singleton.{u} ⟶ j₁ :=
    AsSmall.up.map (ObjectProperty.homMk (FintypeCat.point.inlHom FintypeCat.point))
  let fr : singleton.{u} ⟶ j₁ :=
    AsSmall.up.map (ObjectProperty.homMk (FintypeCat.point.inrHom FintypeCat.point))
  have hbij : ∀ S : FintypeCat.{0}, Function.Bijective ((fibreNerve ε γ).map (𝟙 S)) := fun S ↦ by
    rw [(fibreNerve ε γ).map_id]
    exact Function.bijective_id
  have hcoh := noetherian_isCoherent_smoothPoints hA
  have hft := finiteType_zeroHomology_smoothPoints hA.2.1
  have hT := isEquivalence_toAnimated k
  refine prop_of_supportedCoherent_values_chart (G := G) (E := dualBundle (conormalBundle ε γ) hW)
    hT hN hft hA.isQuasiSmoothAlgebra (fun y ↦ (hcoh y).2.2) (fibreNerve_map_algebraMap ε γ) hW
    (isCartesian_dualBundle _ hW) (dualPairing _ hW) (fun j ↦ (AsSmall.down.obj j).2)
    (levelComparison ε γ) (fun θ ↦ levelComparison_naturality ε γ θ)
    (levelDiagram_deg_eq_zero ε γ) (isHomologyBijective_levelComparison ε γ) Lv (hd hsmatlas)
    (fun a ↦ a = singleton) (fun j ↦ ?_) hUflat H hH₀ hH₁ hflat hzero singleton
    (𝟙 FintypeCat.point) (RingHom.Flat.of_bijective (hbij _)) φ₀ hφ₀ u hsurj e₀ ψ hψ hψflat gC e
    he β (fun i ↦ Module.Dual.eval (chartFibre K i) (chartConormal K i)) w hw hpair ρ' eC hρ' ξ'
    hξ' hspan Pth hP₀ hP₁ hU hsm idem hidem hgidem hgsurj hgzero
    (exists_pow_smul_eq_zero_of_levelPair (G := G) hT hN hft hA.isQuasiSmoothAlgebra
      (fibreNerve_map_algebraMap ε γ) (isCartesian_dualBundle _ hW) hU hsm (dualPairing _ hW)
      (levelComparison ε γ) (fun θ ↦ levelComparison_naturality ε γ θ)
      (levelDiagram_deg_eq_zero ε γ) (isHomologyBijective_levelComparison ε γ) Lv
      (fun a ↦ a = singleton) H hH₀ hH₁ hflat hzero singleton rfl (𝟙 FintypeCat.point) (hbij _)
      φ₀ hφ₀ j₁ (hLv j₁) (𝟙 arrowSet) (hbij _) fl fr rfl rfl u e₀ ψ hψ hψflat gC e he β
      (fun i ↦ Module.Dual.eval (chartFibre K i) (chartConormal K i)) w hw hwbase hpair ρ' eC hρ'
      ξ' hξ' hspan Pth hP₀ hP₁ idem hidem hgidem hgsurj hgzero)
    c hQ hret hval M hM hMS
  obtain ⟨t⟩ := (AsSmall.down.obj j).2
  exact ⟨singleton, rfl, ⟨AsSmall.up.map (ObjectProperty.homMk (FintypeCat.vertex t))⟩⟩

end LanglandsTheory.KoszulCharts

end
