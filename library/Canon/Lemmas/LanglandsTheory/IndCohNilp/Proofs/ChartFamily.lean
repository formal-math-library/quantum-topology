import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.AtlasPackage
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartBundle
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.KoszulStageChart
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowModels

/-!
# The family of charts over a product datum, kernel-light

One point over the product of the charts yields all charts simultaneously, together with the
data that generation at each chart needs.
These are kernel-light forms of the lemmas of
`Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ChartFamily`:
the same statements, reached through imports whose proofs the kernel replays quickly.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `LanglandsTheory.KoszulCharts.exists_levelEdge`: edges from the levels to the charts.
* `LanglandsTheory.KoszulCharts.exists_chartFamily`: the charts with their data.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open CommDGAlgCat InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex singleton)
open DerivedGeometry.DGModule (homClass)

noncomputable section

namespace LanglandsTheory.KoszulCharts

open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.Prestack.ProductDatum

open SupportConditions SupportConditions.NerveModule

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- An edge to a chart passes along an edge over an isomorphism, over the composite. -/
theorem exists_levelEdge {W : Prestack k} [Quasicategory W.points] {p p' q : W.points _⦋0⦌}
    {P P' Q : CommAlgCat.{u} k} (hp : W.proj.app _ p = discreteVertex P)
    (hq : W.proj.app _ q = discreteVertex Q) (i : P ≅ P') (j : Edge p p')
    (hj : W.proj.app _ j.edge = (discreteEdge i.hom).edge) {φ : P ⟶ Q} (e : Edge p q)
    (he : W.proj.app _ e.edge = (discreteEdge φ).edge) :
    ∃ e' : Edge p' q, W.proj.app _ e'.edge = (discreteEdge (i.inv ≫ φ)).edge ∧
      homMk (V := (truncation 2).obj W.points) j.toTruncated ≫ homMk e'.toTruncated =
        homMk e.toTruncated := by
  have hp' : W.proj.app _ p' = discreteVertex P' :=
    (j.map W.proj).tgt_eq.symm.trans ((congrArg _ hj).trans (discreteEdge i.hom).tgt_eq)
  obtain ⟨w, hw, ⟨t⟩⟩ := DiscretePoint.exists_factor (p := W.proj) W.2
    (x := ⟨p, P, hp⟩) (y := ⟨p', P', hp'⟩) (z := ⟨q, Q, hq⟩) j e (φ := i.inv ≫ φ)
    (by rw [DiscretePoint.hom_eq_of_edge (φ := i.hom) hj, Iso.hom_inv_id_assoc,
      DiscretePoint.hom_eq_of_edge (φ := φ) he])
  exact ⟨w, hw, (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩⟩

variable {X V U : Prestack k} {f : V ⟶ X} {s : X ⟶ V} {g : U ⟶ V}
  {h : X.points ⊗ Δ[1] ⟶ X.points} {h₀ : ι₀ ≫ h = Hom.points (s ≫ f)}
  {h₁ : ι₁ ≫ h = 𝟙 X.points} {m : ℕ} {K : Fin m → KoszulChart f s g}

/-- The classical fibre of a chart. -/
abbrev chartFibre (K : Fin m → KoszulChart f s g) (i : ULift.{u + 1} (Fin m)) : Type u :=
  ClassicalFibre (K i.down).eps.hom (K i.down).gamma.hom

/-- The conormal module of a chart. -/
abbrev chartConormal (K : Fin m → KoszulChart f s g) (i : ULift.{u + 1} (Fin m)) : Type u :=
  Conormal (K i.down).eps.hom (K i.down).gamma.hom

variable {FA FB FC : SmallIndex.{u} ⥤ CommAlgCat.{u} k} {σ : FA ⟶ FB} {ε : FB ⟶ FA} (γ : FB ⟶ FC)

set_option maxHeartbeats 800000 in
/-- **The charts of the product and their data.**  Points over the level of the one point set,
invertibly under those of the product, and a dg point with an edge to the level give the chart
atlas and, at every chart, the data of generation at the charts. -/
theorem exists_chartFamily (D : ProductDatum h₀ h₁ K) {r : ℕ}
    (wr : Fin r → DiscretePoint U.proj)
    (hrest : ∀ j (d : (pointFibreProduct (Hom.points s) ((Hom.points g).app _ (wr j).pt) :
      SSet.{u + 1}) _⦋0⦌), Subsingleton (pointRing (animatedAlgebras.piZero k) X.proj d.1.1))
    (hatlas : IsJointlySurjective (animatedAlgebras.piZero k) U.proj
      fun i : ULift.{u + 1} (Fin m ⊕ Fin r) ↦
        Sum.elim (fun i ↦ (K i).w) (fun j ↦ (wr j).pt) i.down)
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
    {d : (dgPoints (fibreProduct s g) : SSet.{u + 1}) _⦋0⦌}
    {bd : Edge D.w ((Hom.points (fibreProduct.snd s g)).app _
      ((dgPoints.point (fibreProduct s g)).app _ d))}
    (hbd : IsStronglyInitial
      (underObjects.ofEdge (G := Hom.points (fibreProduct.snd s g)) bd))
    {R₀ : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ₀ : R₀.1 ⟶ semifreeResolution ((levelDiagram ε γ).obj singleton)) (a₁ : Edge d yd)
    (ha₁ : (dgPoints.algebra _).app _ a₁.edge =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution _⟩) φ₀).edge)
    (ha : homMk bd.toTruncated ≫
        homMk ((a₁.map (dgPoints.point (fibreProduct s g))).map
          (Hom.points (fibreProduct.snd s g))).toTruncated =
      homMk (V := (truncation 2).obj U.points) jW.toTruncated ≫ homMk mw.toTruncated ≫
        homMk b.toTruncated) :
    ∃ (hd : d ∈ (smoothPoints (fibreProduct s g)).obj (op ⦋0⦌))
      (u : ULift.{u + 1} (Fin m) → (smoothPoints (fibreProduct s g) : SSet.{u + 1}) _⦋0⦌)
      (E : ∀ i, Edge (X := (smoothPoints (fibreProduct s g) : SSet.{u + 1})) ⟨d, hd⟩ (u i))
      (φ : ∀ i, (algebraOf ((smoothPoints.algebra (fibreProduct s g)).app _ ⟨d, hd⟩)).1 ⟶
        (algebraOf ((smoothPoints.algebra (fibreProduct s g)).app _ (u i))).1)
      (e₀ : ∀ i, Edge d (u i).1)
      (ψ : ∀ i, R₀.1 ⟶ (algebraOf ((smoothPoints.algebra _).app _ (u i))).1)
      (gC : ∀ i, (fibreNerve ε γ).obj FintypeCat.point →ₐ[k] chartFibre K i)
      (e : ∀ i, (eval (fibreNerve ε γ) FintypeCat.point).obj
          (dualBundle (conormalBundle ε γ) hW) →ₛₗ[(gC i).toRingHom]
            Module.Dual (chartFibre K i) (chartConormal K i))
      (β : ∀ i, Module.Basis (Fin (K i.down).retraction.n) (chartFibre K i)
        (Module.Dual (chartFibre K i) (chartConormal K i)))
      (w : ∀ i, (eval (fibreNerve ε γ) FintypeCat.point).obj (conormalBundle ε γ) →+
        chartConormal K i)
      (hw : ∀ i c x, w i (c • x) = gC i c • w i x)
      (idem : ULift.{u + 1} (Fin m) → (fibreNerve ε γ).obj FintypeCat.point)
      (ρ' : ∀ i, (algebraOf ((smoothPoints.algebra _).app _ (u i))).1 ⟶
        exteriorDG k (chartFibre K i) (Fin (K i.down).retraction.n → chartFibre K i))
      (eC : ∀ i, CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra _).app _ (u i))).1
        ≃ₐ[k] chartFibre K i)
      (ξ' : ∀ i, Fin (K i.down).retraction.n → DGModule.homCycles
        (DG.differentials (algebraOf ((smoothPoints.algebra _).app _ (u i))).1)
        (DGModule.self (algebraOf ((smoothPoints.algebra _).app _ (u i))).1.obj) (-1))
      (Pth : ∀ i, R₀.1 ⟶ PathForms.obj
        (exteriorDG k (chartFibre K i) (Fin (K i.down).retraction.n → chartFibre K i))),
      (∀ i, (E i).edge.1 = (e₀ i).edge) ∧
      (∀ i, (algebraEdge (φ i)).edge =
        (smoothPoints.algebra (fibreProduct s g)).app _ (E i).edge) ∧
      (∀ p, ∃ i,
        p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (φ i)).toRingHom)) ∧
      IsJointlySurjective (animatedAlgebras.piZero k) (fibreProduct s g).proj
        (fun i ↦ (dgPoints.point (fibreProduct s g)).app _ (u i).1) ∧
      IsSmoothAtlas (fibreProduct s g)
        (fun _ : PUnit.{u + 2} ↦ (dgPoints.point (fibreProduct s g)).app _ d) ∧
      (∀ i, (dgPoints.algebra _).app _ (e₀ i).edge = (algebraEdge (ψ i)).edge) ∧
      (∀ i, IsFlatMap (ψ i)) ∧
      (∀ i, (gC i).toRingHom.IsBaseChangeMap (e i).toAddMonoidHom) ∧
      (∀ i z x, Module.Dual.eval (chartFibre K i) (chartConormal K i) (w i z) (e i x) =
        gC i ((dualPairing (conormalBundle ε γ) hW).app FintypeCat.point ⟨PUnit.unit⟩ z x)) ∧
      (∀ i, (gC i).toRingHom.IsBaseChangeMap ((GradedAction.coordinates (β i)
        (Module.Dual.eval (chartFibre K i) (chartConormal K i))).toAddMonoidHom.comp (w i))) ∧
      (∀ i, IsIdempotentElem (idem i)) ∧ (∀ i, gC i (idem i) = 1) ∧
      (∀ i, Function.Surjective (gC i)) ∧ (∀ i a, gC i a = 0 → idem i * a = 0) ∧
      (∀ i (a : CommDGAlgCat.zeroCycles (algebraOf ((smoothPoints.algebra _).app _ (u i))).1),
        (ρ' i).hom.toAlgHom a.1 = algebraMap (chartFibre K i)
          (ExteriorAlgebra (chartFibre K i) (Fin (K i.down).retraction.n → chartFibre K i))
          (eC i (CommDGAlgCat.toZeroHomology _ a))) ∧
      (∀ i l a, (ρ' i).hom.toAlgHom ((DG.derivationOfCycle (ξ' i l)).1 a) =
        (contractionDerivation k
          (LinearMap.proj l : (Fin (K i.down).retraction.n → chartFibre K i) →ₗ[chartFibre K i]
            chartFibre K i)).1 ((ρ' i).hom.toAlgHom a)) ∧
      (∀ i, Submodule.span
        (algebraOf ((smoothPoints.algebra _).app _ (u i))).1.zeroHomology
        (Set.range fun l => homClass (ξ' i l)) = ⊤) ∧
      (∀ i, Pth i ≫ PathForms.eval _ 0 =
        φ₀ ≫ resolutionProj ((levelDiagram ε γ).obj singleton) ≫ levelComparison ε γ singleton ≫
          exteriorTransition (fibreNerve_map_algebraMap ε γ) (conormalBundle ε γ)
            (𝟙 FintypeCat.point) ≫
          (letI : Module k ((eval (fibreNerve ε γ) FintypeCat.point).obj (conormalBundle ε γ)) :=
            Module.compHom _ (algebraMap k ((fibreNerve ε γ).obj FintypeCat.point))
          haveI : IsScalarTower k ((fibreNerve ε γ).obj FintypeCat.point)
              ((eval (fibreNerve ε γ) FintypeCat.point).obj (conormalBundle ε γ)) :=
            IsScalarTower.of_algebraMap_smul fun _ _ => rfl
          exteriorMap (gC i) (w i) (hw i)) ≫
            exteriorMap (AlgHom.id k (chartFibre K i))
              (GradedAction.coordinates (β i)
                (Module.Dual.eval (chartFibre K i) (chartConormal K i))).toAddMonoidHom
              (GradedAction.coordinates_smul (β i)
                (Module.Dual.eval (chartFibre K i) (chartConormal K i)))) ∧
      (∀ i, Pth i ≫ PathForms.eval _ 1 = ψ i ≫ ρ' i) := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (U.2 : leftFibrations U.proj)
  have := quasicategory_of_leftFibrations (V.2 : leftFibrations V.proj)
  have := quasicategory_of_leftFibrations (X.2 : leftFibrations X.proj)
  have := quasicategory_of_leftFibrations ((fibreProduct s g).2 :
    leftFibrations (fibreProduct s g).proj)
  -- the projection of the product is smooth, its inverse moves the arrow of `d`
  have hjWinv : InfinityCat.IsInvertibleEdge jW := by
    let y : DiscretePoint U.proj := ⟨w₁, FC.obj singleton,
      (jW.map U.proj).tgt_eq.symm.trans ((congrArg _ hjW).trans (discreteEdge iC.hom).tgt_eq)⟩
    have : IsIso (DiscretePoint.hom (x := (⟨D.w, D.C, D.w_proj⟩ : DiscretePoint U.proj))
        (y := y) jW) := by
      rw [DiscretePoint.hom_eq_of_edge (φ := iC.hom) hjW]
      infer_instance
    exact DiscretePoint.isInvertibleEdge (p := U.proj) U.2
      (x := (⟨D.w, D.C, D.w_proj⟩ : DiscretePoint U.proj)) (y := y) jW
  have hws : IsSmoothPoint U w₁ := IsSmoothPoint.of_isSmooth_edge hT D.smooth_w jW
    (animatedAlgebras.isSmooth_of_isInvertibleEdge _ (hjWinv.map U.proj) :)
  have := (CoreKan.isInvertibleEdge_iff_isIso jW).1 hjWinv
  obtain ⟨bd', hbd'⟩ := TwoCells.exists_homMk_eq (E := U.points)
    (inv (homMk (V := (truncation 2).obj U.points) jW.toTruncated) ≫ homMk bd.toTruncated)
  obtain ⟨I⟩ := hjWinv.nonempty_invStruct
  have hI : homMk (V := (truncation 2).obj U.points) I.inv.toTruncated =
      inv (homMk (V := (truncation 2).obj U.points) jW.toTruncated) :=
    IsIso.eq_inv_of_hom_inv_id (((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I.homInvId⟩).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _))
  have : IsIso (homMk (V := (truncation 2).obj U.points) I.inv.toTruncated) := hI ▸ inferInstance
  have hbd₁ : IsStronglyInitial
      (underObjects.ofEdge (G := Hom.points (fibreProduct.snd s g)) bd') :=
    underObjects.isStronglyInitial_of_isUniversalArrow
      ((underObjects.isUniversalArrow_of_isStronglyInitial hbd).precomp_of_isIso I.inv
        (by rw [hI, ← hbd']))
  have ha' : homMk bd'.toTruncated ≫
      homMk ((a₁.map (dgPoints.point (fibreProduct s g))).map
        (Hom.points (fibreProduct.snd s g))).toTruncated =
      homMk (V := (truncation 2).obj U.points) mw.toTruncated ≫ homMk b.toTruncated := by
    rw [hbd', Category.assoc, IsIso.inv_comp_eq]
    exact ha
  -- the maps to the charts
  choose ex hex hjex using fun i ↦
    exists_levelEdge D.x_proj (K i).x_proj iA jX hjX (D.edgeX i) (D.edgeX_over i)
  choose ev hev hjev using fun i ↦
    exists_levelEdge D.v_proj (K i).v_proj iB jV hjV (D.edgeV i) (D.edgeV_over i)
  choose ew hew hjew using fun i ↦
    exists_levelEdge D.w_proj (K i).w_proj iC jW hjW (D.edgeW i) (D.edgeW_over i)
  have hC : ∀ i, (D.projC i).hom.toRingHom.Smooth := fun i ↦
    RingHom.smooth_of_bijective_pi (S := fun i ↦ ((K i).C : Type u))
      (fun i ↦ (D.projC i).hom.toRingHom) D.bijective_C i
  have bij : ∀ {P P' : CommAlgCat.{u} k} {Q : Fin m → CommAlgCat.{u} k} (i : P ≅ P')
      (π : ∀ l, P ⟶ Q l), (Function.Bijective fun a l ↦ (π l).hom a) →
      Function.Bijective fun a l ↦ (i.inv ≫ π l).hom a := fun {P P'} _ i π hπ ↦
    hπ.comp (Function.bijective_iff_has_inverse.2 ⟨i.hom.hom,
      fun a ↦ congrArg (fun q : P' ⟶ P' ↦ q.hom a) i.inv_hom_id,
      fun a ↦ congrArg (fun q : P ⟶ P ↦ q.hom a) i.hom_inv_id⟩)
  have hews : ∀ i, animatedAlgebras.IsSmooth (U.proj.app _ (ew i).edge) := fun i ↦ by
    rw [hew]
    exact isSmooth_discreteEdge (RingHom.smooth_of_bijective_pi
      (S := fun i ↦ ((K i).C : Type u)) (fun i ↦ (iC.inv ≫ D.projC i).hom.toRingHom)
      (bij iC D.projC D.bijective_C) i)
  have sq : ∀ {P₀ Q₀ P₁ Q₁ P₂ Q₂ : CommAlgCat.{u} k} (iP : P₀ ≅ P₁) (iQ : Q₀ ≅ Q₁)
      {a₀ : P₀ ⟶ Q₀} {a₁ : P₁ ⟶ Q₁} {a₂ : P₂ ⟶ Q₂} {πP : P₀ ⟶ P₂} {πQ : Q₀ ⟶ Q₂},
      a₀ ≫ iQ.hom = iP.hom ≫ a₁ → a₀ ≫ πQ = πP ≫ a₂ →
      ∀ z, a₂.hom ((iP.inv ≫ πP).hom z) = (iQ.inv ≫ πQ).hom (a₁.hom z) := by
    intro P₀ Q₀ P₁ Q₁ P₂ Q₂ iP iQ a₀ a₁ a₂ πP πQ h h' z
    have e : (iP.inv ≫ πP) ≫ a₂ = a₁ ≫ iQ.inv ≫ πQ := by
      rw [Category.assoc, ← h', ← Category.assoc, ← Category.assoc a₁]
      congr 1
      rw [Iso.eq_comp_inv, Category.assoc, h, Iso.inv_hom_id_assoc]
    exact congrArg (fun q : P₁ ⟶ Q₂ ↦ q.hom z) e
  have hε' := fun i ↦ sq iB iA hiε (D.eps_proj i)
  have hγ' := fun i ↦ sq iB iC hiγ (D.gamma_proj i)
  have hσ' := fun i ↦ sq iA iB hiσ (D.sigma_proj i)
  -- the bundle and the chart of the stage
  have hB : ∀ i, ∃ Dv : Fin (K i).retraction.n → (K i).B →+ (K i).B,
      (∀ l x y, Dv l (x * y) = x * Dv l y + y * Dv l x) ∧
        ∀ l j, Dv l ((K i).retraction.b j) = if l = j then 1 else 0 := fun i ↦ by
    let _ := (K i).sigma.hom.toRingHom.toAlgebra
    obtain ⟨Dv, hDv⟩ := (K i).retraction.dual
    exact ⟨fun l ↦ (Dv l).toLinearMap.toAddMonoidHom, fun l p q ↦ (Dv l).leibniz p q, hDv⟩
  choose Dv hDv hdual using hB
  choose gC e β w hw he hpair hwbase hproj hκ using fun i : Fin m ↦
    exists_chartBundle ε γ (σ₀ := (σ.app singleton).hom) (σ := (K i).sigma.hom)
      (hε' i) (hγ' i) (K i).retraction.ker_eps (hDv i) (hdual i) hσε (hσ' i)
      (RingHom.isIdempotentProjection_of_bijective (S := fun i ↦ ((K i).A : Type u))
        (fun i ↦ (iA.inv ≫ D.projA i).hom.toRingHom) (bij iA D.projA D.bijective_A) i)
      (RingHom.isIdempotentProjection_of_bijective (S := fun i ↦ ((K i).B : Type u))
        (fun i ↦ (iB.inv ≫ D.projB i).hom.toRingHom) (bij iB D.projB D.bijective_B) i)
      (RingHom.isIdempotentProjection_of_bijective (S := fun i ↦ ((K i).C : Type u))
        (fun i ↦ (iC.inv ≫ D.projC i).hom.toRingHom) (bij iC D.projC D.bijective_C) i) hW
  choose hgs idem hidem hgidem hgzero using hproj
  choose u e₀ ψ ρ' eC ξ' Pth wc mwc c bR he₀ hψ hρ' hξ' hspan hP₀ hP₁ hmwc hc hcu hbR heq using
    fun i : Fin m ↦ exists_koszulStageChart hT Φ hΦ₀ hΦ₁ hΦ (K i) (σ.app singleton)
      (ε.app singleton) (γ.app singleton) hσε (iA.inv ≫ D.projA i) (iB.inv ≫ D.projB i)
      (iC.inv ≫ D.projC i) (hε' i) (hγ' i) (hσ' i) (ex i) (hex i) (ev i) (hev i) (ew i) (hew i)
      hws (hews i) mx hmx mv hmv mw hmw hyA hy hbd₁ a₁ ha₁ ha' (hκ i)
  have hb : ∀ i, IsStronglyInitial
      (underObjects.ofEdge (G := Hom.points (fibreProduct.snd s g)) (bR i)) := fun i ↦ by
    have key : ∀ {z z' : (fibreProduct s g).points _⦋0⦌} (_ : z = z')
        (p : Edge (wc i) ((Hom.points (fibreProduct.snd s g)).app _ z))
        (p' : Edge (wc i) ((Hom.points (fibreProduct.snd s g)).app _ z')), p.edge = p'.edge →
        IsStronglyInitial (underObjects.ofEdge (G := Hom.points (fibreProduct.snd s g)) p') →
        IsStronglyInitial (underObjects.ofEdge (G := Hom.points (fibreProduct.snd s g)) p) := by
      rintro z z' rfl p p' h hi
      rwa [Edge.ext h]
    exact key (hcu i) (bR i) ((slicePointEdge (c i).1.2).ofEq rfl (c i).2.symm) (hbR i)
      (isStronglyInitial_ofEdge_slicePointEdge (Hom.points (fibreProduct.snd s g)) (hc i))
  obtain ⟨hd, hx, E, φ, hE, hφ, hcov, hsurj, hat⟩ := exists_chartAtlasPackage D wr hrest hatlas
    mwc hmwc (x := fun i ↦ (u i).1) hbd (b := bR) hb e₀ (fun i ↦ by
      rw [← hjew i, Category.assoc, ← heq i, hbd', Category.assoc, IsIso.hom_inv_id_assoc])
  exact ⟨hd, fun i ↦ u i.down, E, φ, fun i ↦ e₀ i.down, fun i ↦ ψ i.down, fun i ↦ gC i.down,
    fun i ↦ e i.down, fun i ↦ β i.down, fun i ↦ w i.down, fun i ↦ hw i.down,
    fun i ↦ idem i.down, fun i ↦ ρ' i.down, fun i ↦ eC i.down, fun i ↦ ξ' i.down,
    fun i ↦ Pth i.down, hE, hφ, hcov, hsurj, hat, fun i ↦ he₀ i.down, fun i ↦ hψ i.down,
    fun i ↦ he i.down, fun i ↦ hpair i.down, fun i ↦ hwbase i.down, fun i ↦ hidem i.down,
    fun i ↦ hgidem i.down,
    fun i ↦ hgs i.down, fun i ↦ hgzero i.down, fun i ↦ hρ' i.down, fun i ↦ hξ' i.down,
    fun i ↦ hspan i.down, fun i ↦ hP₀ i.down, fun i ↦ hP₁ i.down⟩

end LanglandsTheory.KoszulCharts

end
