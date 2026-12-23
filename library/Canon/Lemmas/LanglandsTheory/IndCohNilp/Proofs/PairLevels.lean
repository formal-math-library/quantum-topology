import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ChartKillObjects
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.StageObjects
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.LocalisationSmooth
import Canon.Lemmas.DerivedGeometry.SupportConditions.IdempotentPaths
import Canon.Lemmas.DerivedGeometry.SupportConditions.PairArrows
import Canon.Lemmas.InfinityCat.RelativeNerveArrowsFibre

/-!
# Common points of two charts, kernel-light

Two idempotents over the level of arrows cut out a smooth point under both charts, so a stage
pushed from one is killed at the other by powers of forms vanishing on the support.
These are kernel-light forms of the lemmas of
`Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.PairLevels`:
the same statements, reached through imports whose proofs the kernel replays quickly.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `LanglandsTheory.KoszulCharts.exists_smoothPoint_localisation`: points cut out by idempotents.
* `LanglandsTheory.KoszulCharts.exists_edge_of_levelEnd`: edges of the charts to the common point.
* `LanglandsTheory.KoszulCharts.exists_pow_smul_eq_zero_of_levelPair`: the killing statement.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace LanglandsTheory.KoszulCharts

open DerivedGeometry DerivedGeometry.Prestack

open SupportConditions SupportConditions.NerveModule

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **Smooth points cut out by idempotents.**  An idempotent class of functions of degree zero at
a smooth point cuts out a smooth point, by a localisation. -/
theorem exists_smoothPoint_localisation (hT : InfinityCat.IsEquivalence (toAnimated k))
    {x₁ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hx₁ : IsSmoothPoint Y ((dgPoints.point Y).app _ x₁))
    {R₁ : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR₁ : (dgPoints.algebra Y).app _ x₁ = algebraVertex R₁) (a : R₁.1.zeroCycles)
    (ha : IsIdempotentElem (CommDGAlgCat.toZeroHomology R₁.1 a)) :
    ∃ (y₁ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (l : SSet.Edge x₁ y₁.1)
      (η : R₁.1 ⟶ (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1),
      (dgPoints.algebra Y).app _ l.edge = (algebraEdge η).edge ∧ CommDGAlgCat.IsFlatMap η ∧
      CommDGAlgCat.zeroHomologyMap η (CommDGAlgCat.toZeroHomology _ a) = 1 ∧
      Function.Surjective (CommDGAlgCat.zeroHomologyMap η) ∧
      (∀ x, CommDGAlgCat.zeroHomologyMap η x = 0 → CommDGAlgCat.toZeroHomology _ a * x = 0) ∧
      ∀ {B : CommDGAlgCat.{u} k} (f : R₁.1 ⟶ B),
        CommDGAlgCat.zeroHomologyMap f (CommDGAlgCat.toZeroHomology _ a) = 1 →
          ∃ g, η ≫ g = f := by
  let A : (semifreeAlgebras k).Obj := Localisation.obj R₁ a
  let inc : R₁.1 ⟶ A.1 := Localisation.incl a
  have hleft : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  obtain ⟨y, l, hy, hl⟩ := hleft.exists_edge_lift x₁
    ((algebraEdge (S := A) inc).ofEq hR₁.symm rfl)
  have hys : IsSmoothPoint Y ((dgPoints.point Y).app _ y) :=
    IsSmoothPoint.of_isSmooth_edge hT hx₁ (l.map (dgPoints.point Y))
      ((l.edge.2 : _ = _).symm ▸ (congrArg (fun e => animatedAlgebras.IsSmooth
        ((toAnimated k).app _ e)) hl).mpr (isSmooth_toAnimated_incl R₁ a))
  let := (Localisation.zeroMap a).toRingHom.toAlgebra
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R₁.2
  have hloc := Localisation.isLocalization_zeroMap a G
  have he : ∀ x, Localisation.zeroMap a x = CommDGAlgCat.zeroHomologyMap inc x := fun x =>
    DFunLike.congr_fun (DerivedGeometry.mapZeroHomology_eq_zeroHomologyMap inc) x
  have hone : algebraMap R₁.1.zeroHomology (Localisation.algebra a).zeroHomology
      (CommDGAlgCat.toZeroHomology _ a) = 1 :=
    (IsIdempotentElem.iff_eq_one_of_isUnit (IsLocalization.Away.algebraMap_isUnit _)).1 (ha.map _)
  have hinc₁ : CommDGAlgCat.zeroHomologyMap inc (CommDGAlgCat.toZeroHomology _ a) = 1 :=
    (he _).symm.trans hone
  have hsurj : Function.Surjective (CommDGAlgCat.zeroHomologyMap inc) := fun z => by
    obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj (CommDGAlgCat.toZeroHomology R₁.1 a) z
    exact ⟨x, (he x).symm.trans (hx.symm.trans (by rw [hone, one_pow, mul_one]))⟩
  have hker : ∀ x, CommDGAlgCat.zeroHomologyMap inc x = 0 →
      CommDGAlgCat.toZeroHomology _ a * x = 0 := fun x hx => by
    obtain ⟨⟨-, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (CommDGAlgCat.toZeroHomology R₁.1 a))
      (Localisation.algebra a).zeroHomology x).1 ((he x).trans hx)
    rcases m with - | m
    · rw [show x = 0 by simpa using hm, mul_zero]
    · simpa [ha.pow_succ_eq] using hm
  have hdesc : ∀ {B : CommDGAlgCat.{u} k} (f : R₁.1 ⟶ B),
      CommDGAlgCat.zeroHomologyMap f (CommDGAlgCat.toZeroHomology _ a) = 1 →
        ∃ g, inc ≫ g = f := fun f hf =>
    Localisation.exists_desc_of_eq_one f (by
      rw [← CommDGAlgCat.zeroClassEquiv_toZeroHomology,
        ← CommDGAlgCat.zeroClassEquiv_zeroHomologyMap, hf, map_one])
  let y₁ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨y, mem_smoothPoints_of_isSmoothPoint hys⟩
  obtain ⟨S, η, hS, h₁, h₂, h₃, h₄, h₅, h₆⟩ : ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (η : R₁.1 ⟶ S.1), (smoothPoints.algebra Y).app _ y₁ = algebraVertex S ∧
      (dgPoints.algebra Y).app _ l.edge = (algebraEdge η).edge ∧ CommDGAlgCat.IsFlatMap η ∧
      CommDGAlgCat.zeroHomologyMap η (CommDGAlgCat.toZeroHomology _ a) = 1 ∧
      Function.Surjective (CommDGAlgCat.zeroHomologyMap η) ∧
      (∀ x, CommDGAlgCat.zeroHomologyMap η x = 0 → CommDGAlgCat.toZeroHomology _ a * x = 0) ∧
      ∀ {B : CommDGAlgCat.{u} k} (f : R₁.1 ⟶ B),
        CommDGAlgCat.zeroHomologyMap f (CommDGAlgCat.toZeroHomology _ a) = 1 →
          ∃ g, η ≫ g = f :=
    ⟨A, inc, hy, hl, Localisation.isFlatMap_incl a, hinc₁, hsurj, hker, hdesc⟩
  obtain rfl : S = algebraOf ((smoothPoints.algebra Y).app _ y₁) := (congrArg algebraOf hS).symm
  exact ⟨y₁, l, η, h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- **The naturality square of the levels up to a path.**  The maps from the algebras of the levels
to the models intertwine the maps along an arrow up to a path. -/
theorem exists_levelEdge_path {J : Type (u + 1)} [SmallCategory J] {T : J ⥤ CommDGAlgCat.{u} k}
    (Lv : nerve J ⟶ (dgPoints Y : SSet.{u + 1}))
    (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k) (h₀ : ι₀ ≫ H = Lv ≫ dgPoints.algebra Y)
    (h₁ : ι₁ ≫ H = CoherentNerve.nerveToCoherent
      ((T ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k))
    {a b : J} (f : a ⟶ b) {Ra Rb : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φa : Ra.1 ⟶ semifreeResolution (T.obj a))
    (hφa : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫ H) =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution (T.obj a)⟩) φa).edge)
    (φb : Rb.1 ⟶ semifreeResolution (T.obj b))
    (hφb : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm b)) (𝟙 Δ[1]) ≫ H) =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution (T.obj b)⟩) φb).edge) :
    ∃ (F₀ : Ra.1 ⟶ Rb.1) (P : Ra.1 ⟶ PathForms.obj (semifreeResolution (T.obj b))),
      (algebraEdge F₀).edge = (dgPoints.algebra Y).app _ ((nerve.edgeMk f).map Lv).edge ∧
      P ≫ PathForms.eval _ 0 = φa ≫ resolutionMap (T.map f) ∧
      P ≫ PathForms.eval _ 1 = F₀ ≫ φb := by
  have := quasicategory_dgAlgebra k
  let Ta : (semifreeAlgebras k).Obj := ⟨_, isSemifree_semifreeResolution (T.obj a)⟩
  let Tb : (semifreeAlgebras k).Obj := ⟨_, isSemifree_semifreeResolution (T.obj b)⟩
  let ca := MapEdge.component H h₀ h₁ (nerveEquiv.symm a)
  let cb := MapEdge.component H h₀ h₁ (nerveEquiv.symm b)
  have hRa : (Lv ≫ dgPoints.algebra Y).app (op ⦋0⦌) (nerveEquiv.symm a) = algebraVertex Ra :=
    ca.src_eq.symm.trans ((congrArg ((DGAlgebra k).δ 1) hφa).trans (algebraEdge _).src_eq)
  have hRb : (Lv ≫ dgPoints.algebra Y).app (op ⦋0⦌) (nerveEquiv.symm b) = algebraVertex Rb :=
    cb.src_eq.symm.trans ((congrArg ((DGAlgebra k).δ 1) hφb).trans (algebraEdge _).src_eq)
  obtain ⟨F₀, hF₀⟩ := exists_algebraEdge_eq
    (((nerve.edgeMk f).map (Lv ≫ dgPoints.algebra Y)).ofEq hRa hRb)
  have hsq := homMk_comp_eq_of_edge_eq (homMk_component_square H h₀ h₁ (nerve.edgeMk f))
    (a₁ := algebraEdge (S := Ta) φa)
    (b₁ := algebraEdge (R := Ta) (S := Tb) (resolutionMap (T.map f)))
    (c₁ := algebraEdge F₀) (d₁ := algebraEdge (S := Tb) φb)
    hφa.symm (algebraEdge_nerveToCoherent (T ⋙ semifreeResolutionMaps k) f).symm hF₀ hφb.symm
  have hcl : classOfHom (homOfMap (X := Ra) (Y := Tb) (φa ≫ resolutionMap (T.map f))) =
      classOfHom (homOfMap (X := Ra) (Y := Tb) (F₀ ≫ φb)) :=
    (homMk_algebraEdge_comp (S := Ta) (T := Tb) φa (resolutionMap (T.map f))).symm.trans
      (hsq.trans (homMk_algebraEdge_comp (T := Tb) F₀ φb))
  obtain ⟨P, hP₀, hP₁⟩ := exists_path_of_classOfHom_eq (X := Ra) (Z := Tb) hcl
  exact ⟨F₀, P, hF₀, hP₀, hP₁⟩

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} [∀ S, Algebra k (U.obj S)] {W : NerveModule U}
  {J : Type (u + 1)} [SmallCategory J] {G : J ⥤ FintypeCat.{0}}

set_option synthInstance.maxHeartbeats 100000 in
/-- **The map of a chart to the common point.**  A chart cut out of a level by an idempotent maps
to a smooth point cut out of a level over it where the idempotent is one, reading the map of
functions and forms up to a path. -/
theorem exists_edge_of_levelEnd
    (hk : ∀ {S T : FintypeCat.{0}} (f : S ⟶ T) (r : k),
      U.map f (algebraMap k (U.obj S) r) = algebraMap k (U.obj T) r)
    {T : J ⥤ CommDGAlgCat.{u} k} (θ : ∀ j, T.obj j ⟶ exterior k W (G.obj j))
    (hθ : ∀ {a b : J} (f : a ⟶ b), T.map f ≫ θ b = θ a ≫ exteriorTransition hk W (G.map f))
    (Lv : nerve J ⟶ (dgPoints Y : SSet.{u + 1}))
    (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k) (h₀ : ι₀ ≫ H = Lv ≫ dgPoints.algebra Y)
    (h₁ : ι₁ ≫ H = CoherentNerve.nerveToCoherent
      ((T ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k))
    {j₀ j₁ : J} (f : j₀ ⟶ j₁) (r : G.obj j₀ ⟶ FintypeCat.point) (r₁ : G.obj j₁ ⟶ arrowSet)
    (fS : FintypeCat.point ⟶ arrowSet) (hr : G.map f ≫ r₁ = r ≫ fS)
    {R₀ : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ₀ : R₀.1 ⟶ semifreeResolution (T.obj j₀))
    (hφ₀ : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j₀)) (𝟙 Δ[1]) ≫ H) =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution (T.obj j₀)⟩) φ₀).edge)
    (hρ₀ : Function.Bijective (CommDGAlgCat.zeroHomologyMap
      (φ₀ ≫ resolutionProj (T.obj j₀) ≫ θ j₀ ≫ exteriorTransition hk W r)))
    {R₁ : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ₁ : R₁.1 ⟶ semifreeResolution (T.obj j₁))
    (hφ₁ : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j₁)) (𝟙 Δ[1]) ≫ H) =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution (T.obj j₁)⟩) φ₁).edge)
    (hflat : ∀ φ : R₀.1 ⟶ R₁.1, (algebraEdge φ).edge =
      (dgPoints.algebra Y).app _ ((nerve.edgeMk f).map Lv).edge → CommDGAlgCat.IsFlatMap φ)
    -- the common point
    {y₁ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    (l : SSet.Edge (Lv.app (op ⦋0⦌) (nerveEquiv.symm j₁)) y₁.1)
    (η : R₁.1 ⟶ (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1)
    (hl : (dgPoints.algebra Y).app _ l.edge = (algebraEdge η).edge)
    (hη : CommDGAlgCat.IsFlatMap η)
    {C₁ : Type u} [CommRing C₁] [Algebra k C₁] {W₁ : Type u} [AddCommGroup W₁] [Module C₁ W₁]
    [Module k W₁] [IsScalarTower k C₁ W₁]
    (ρ : U.obj arrowSet →ₐ[k] C₁) {τ : (eval U arrowSet).obj W →+ W₁}
    (hτ : ∀ c x, τ (c • x) = ρ c • τ x)
    (ρR₁ : (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1 ⟶ exteriorDG k C₁ W₁)
    {e₁ : CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1 ≃ₐ[k] C₁}
    (hρR₁ : ∀ a : CommDGAlgCat.zeroCycles (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1,
      ρR₁.hom.toAlgHom a.1 = algebraMap C₁ (ExteriorAlgebra C₁ W₁)
        (e₁ (CommDGAlgCat.toZeroHomology _ a)))
    (hdesc : η ≫ ρR₁ = φ₁ ≫ resolutionProj (T.obj j₁) ≫ θ j₁ ≫ exteriorTransition hk W r₁ ≫
      (letI : Module k ((eval U arrowSet).obj W) :=
        Module.compHom _ (algebraMap k (U.obj arrowSet))
       haveI : IsScalarTower k (U.obj arrowSet) ((eval U arrowSet).obj W) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
       exteriorMap ρ τ hτ))
    -- the chart
    {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e₀ : SSet.Edge (Lv.app (op ⦋0⦌) (nerveEquiv.symm j₀)) y.1)
    (ψ : R₀.1 ⟶ (algebraOf ((smoothPoints.algebra Y).app _ y)).1)
    (hψ : (dgPoints.algebra Y).app _ e₀.edge = (algebraEdge ψ).edge)
    (hψflat : CommDGAlgCat.IsFlatMap ψ)
    {C : Type u} [CommRing C] [Algebra k C] (g : U.obj FintypeCat.point →ₐ[k] C)
    (ε : U.obj FintypeCat.point) (hgε : g ε = 1) (hgsurj : Function.Surjective g)
    (hgzero : ∀ a, g a = 0 → ε * a = 0)
    {V : Type u} [AddCommGroup V] [Module C V] [Module k V] [IsScalarTower k C V]
    {ρR : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶ exteriorDG k C V}
    {eC : CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ≃ₐ[k] C}
    (hρR : ∀ a : CommDGAlgCat.zeroCycles (algebraOf ((smoothPoints.algebra Y).app _ y)).1,
      ρR.hom.toAlgHom a.1 = algebraMap C (ExteriorAlgebra C V)
        (eC (CommDGAlgCat.toZeroHomology _ a)))
    {wc : (eval U FintypeCat.point).obj W →+ V} (hwc : ∀ c x, wc (c • x) = g c • wc x)
    (Pth : R₀.1 ⟶ PathForms.obj (exteriorDG k C V))
    (hP₀ : Pth ≫ PathForms.eval _ 0 = φ₀ ≫ resolutionProj (T.obj j₀) ≫ θ j₀ ≫
      exteriorTransition hk W r ≫
        (letI : Module k ((eval U FintypeCat.point).obj W) :=
          Module.compHom _ (algebraMap k (U.obj FintypeCat.point))
         haveI : IsScalarTower k (U.obj FintypeCat.point) ((eval U FintypeCat.point).obj W) :=
          IsScalarTower.of_algebraMap_smul fun _ _ => rfl
         exteriorMap g wc hwc))
    (hP₁ : Pth ≫ PathForms.eval _ 1 = ψ ≫ ρR)
    -- the map of functions and forms
    (g' : C →ₐ[k] C₁) (hg' : ∀ a, g' (g a) = ρ (U.map fS a)) (hgs : g'.toRingHom.Smooth)
    (w : V →+ W₁) (hw : ∀ c x, w (c • x) = g' c • w x)
    (hwx : ∀ x, w (wc x) = τ (transition W fS x)) :
    ∃ (d : SSet.Edge y y₁) (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1)
      (P : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        PathForms.obj (exteriorDG k C₁ W₁)),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ d.edge ∧
      P ≫ PathForms.eval _ 0 = φ ≫ ρR₁ ∧
      P ≫ PathForms.eval _ 1 = ρR ≫ exteriorMap g' w hw := by
  have := quasicategory_dgAlgebra k
  let (S : FintypeCat.{0}) : Module k ((eval U S).obj W) :=
    Module.compHom _ (algebraMap k (U.obj S))
  have (S : FintypeCat.{0}) : IsScalarTower k (U.obj S) ((eval U S).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hΛ : ∀ m : ℤ, m < 0 → ∀ x ∈ (exteriorDG k C₁ W₁).obj.deg m, x = 0 := fun m hm x hx =>
    eq_zero_of_mem_exteriorDeg k C₁ W₁ hm hx
  let y' := algebraOf ((smoothPoints.algebra Y).app _ y)
  let y₁' := algebraOf ((smoothPoints.algebra Y).app _ y₁)
  -- the composites read on the point
  let gg : U.obj (G.obj j₀) →ₐ[k] C₁ := (g'.comp g).comp (EquivariantGraded.ringMap hk r)
  let ww : (eval U (G.obj j₀)).obj W →+ W₁ := (w.comp wc).comp (transition W r)
  have hgw : ∀ c x, w (wc (c • x)) = (g'.comp g) c • w (wc x) := fun c x => by
    rw [hwc, hw]
    rfl
  have hww : ∀ c x, ww (c • x) = gg c • ww x := fun c x =>
    (congrArg (w.comp wc) ((transitionMap W r).map_smulₛₗ c x)).trans (hgw _ _)
  have hend : exteriorTransition hk W (G.map f) ≫ exteriorTransition hk W r₁ ≫
      exteriorMap ρ τ hτ =
        exteriorTransition hk W r ≫ exteriorMap g wc hwc ≫ exteriorMap g' w hw := by
    have h₂ := exteriorMap_comp (hw := hwc) g' w hw (g'.comp g) (w.comp wc) hgw (fun _ => rfl)
      fun _ => rfl
    have hR : exteriorTransition hk W r ≫ exteriorMap (g'.comp g) (w.comp wc) hgw =
        exteriorMap gg ww hww :=
      exteriorMap_comp _ _ _ _ gg ww hww (fun _ => rfl) fun _ => rfl
    have hτ₁ : ∀ c x, (τ.comp (transition W r₁)) (c • x) =
        (ρ.comp (EquivariantGraded.ringMap hk r₁)) c • (τ.comp (transition W r₁)) x := fun c x =>
      (congrArg τ ((transitionMap W r₁).map_smulₛₗ c x)).trans (hτ _ _)
    have hL : exteriorTransition hk W r₁ ≫ exteriorMap ρ τ hτ =
        exteriorMap _ (τ.comp (transition W r₁)) hτ₁ :=
      exteriorMap_comp _ _ _ _ _ _ hτ₁ (fun _ => rfl) fun _ => rfl
    refine (congrArg (exteriorTransition hk W (G.map f) ≫ ·) hL).trans (Eq.trans ?_
      ((congrArg (exteriorTransition hk W r ≫ ·) h₂).trans hR).symm)
    refine exteriorMap_comp _ _ _ _ gg ww hww (fun c => ?_) fun x => ?_
    · show g' (g (U.map r c)) = ρ (U.map r₁ (U.map (G.map f) c))
      rw [hg', ← ConcreteCategory.comp_apply (U.map r), ← U.map_comp, ← hr, U.map_comp]
      rfl
    · show w (wc (transition W r x)) = τ (transition W r₁ (transition W (G.map f) x))
      rw [hwx, ← transition_comp_apply, ← transition_comp_apply, hr]
  -- the path of the levels, read on the arrows
  obtain ⟨F₀, Pn, hF₀, hn₀, hn₁⟩ :=
    exists_levelEdge_path Lv H h₀ h₁ f φ₀ hφ₀ φ₁ hφ₁
  let ρ₀ : R₀.1 ⟶ exterior k W FintypeCat.point :=
    φ₀ ≫ resolutionProj (T.obj j₀) ≫ θ j₀ ≫ exteriorTransition hk W r
  have hmap : ∀ {X : CommDGAlgCat.{u} k} {B D : CommDGAlgCat.{u} k} (P : X ⟶ PathForms.obj B)
      (q : B ⟶ D) (i : Fin 2), (P ≫ PathForms.map q) ≫ PathForms.eval D i =
        (P ≫ PathForms.eval B i) ≫ q := fun P q i => by
    rw [Category.assoc, Category.assoc]
    exact congrArg (P ≫ ·) (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext
      (AlgHom.ext fun x => PathForms.eval_map q i x)))
  let P₁ := Pth ≫ PathForms.map (exteriorMap g' w hw)
  let P₂ := Pn ≫ PathForms.map (resolutionProj (T.obj j₁) ≫ θ j₁ ≫
    exteriorTransition hk W r₁ ≫ exteriorMap ρ τ hτ)
  have hP₁₀ : P₁ ≫ PathForms.eval _ 0 =
      ρ₀ ≫ exteriorMap g wc hwc ≫ exteriorMap g' w hw := by
    simp only [P₁, hmap, hP₀, ρ₀, Category.assoc]
  have hP₁₁ : P₁ ≫ PathForms.eval _ 1 = ψ ≫ ρR ≫ exteriorMap g' w hw := by
    simp only [P₁, hmap, hP₁, Category.assoc]
  have hP₂₀ : P₂ ≫ PathForms.eval _ 0 =
      ρ₀ ≫ exteriorMap g wc hwc ≫ exteriorMap g' w hw := by
    simp only [P₂, hmap, hn₀, ρ₀, Category.assoc]
    rw [← Category.assoc (resolutionMap (T.map f)), resolutionMap_proj, Category.assoc,
      ← Category.assoc (T.map f), hθ, Category.assoc, hend]
  have hP₂₁ : P₂ ≫ PathForms.eval _ 1 = (F₀ ≫ η) ≫ ρR₁ := by
    simp only [P₂, hmap, hn₁, Category.assoc, hdesc]
  -- the functions of degree zero
  obtain ⟨e₀', he₀'⟩ := exists_zeroHomologyEquiv ρ₀ hρ₀
  have hzψ : ∀ x, eC (CommDGAlgCat.zeroHomologyMap ψ x) = g (e₀' x) :=
    zeroHomologyMap_of_path he₀' hρR hP₁ (v' := 0) (hw := hwc)
      (by simp only [hP₀, ρ₀, Category.assoc])
  have hzη : ∀ x, e₁ (CommDGAlgCat.zeroHomologyMap (F₀ ≫ η) x) = g' (g (e₀' x)) :=
    zeroHomologyMap_of_path (g := g'.comp g) (w := w.comp wc) (hw := hgw) he₀' hρR₁ hP₂₁
      (hP₂₀.trans (congrArg (ρ₀ ≫ ·)
        (exteriorMap_comp _ g' w hw (g'.comp g) (w.comp wc) hgw (fun _ => rfl) fun _ => rfl)))
  obtain ⟨a, ha⟩ := DG.toZeroHomology_surjective (e₀'.symm ε)
  have hψa : CommDGAlgCat.zeroHomologyMap ψ (CommDGAlgCat.toZeroHomology R₀.1 a) = 1 :=
    eC.injective (by rw [hzψ, ha, e₀'.apply_symm_apply, hgε, map_one])
  have hψsurj : Function.Surjective (CommDGAlgCat.zeroHomologyMap ψ) := fun z => by
    obtain ⟨c, hc⟩ := hgsurj (eC z)
    exact ⟨e₀'.symm c, eC.injective (by rw [hzψ, e₀'.apply_symm_apply, hc])⟩
  have hψker : ∀ x, CommDGAlgCat.zeroHomologyMap ψ x = 0 →
      CommDGAlgCat.toZeroHomology R₀.1 a * x = 0 := fun x hx => e₀'.injective (by
    rw [map_mul, ha, e₀'.apply_symm_apply, map_zero,
      hgzero _ (by rw [← hzψ, hx, map_zero])])
  -- the composite edge of the level and the factorisation
  have hleft : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  have := hleft.innerFibration
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (dgPoints.algebra Y)
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (dgPoints Y : SSet.{u + 1}))
      ((nerve.edgeMk f).map Lv).toTruncated ≫ homMk l.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ c).2 hc.symm
  have hR₀ : (dgPoints.algebra Y).app (op ⦋0⦌) (Lv.app (op ⦋0⦌) (nerveEquiv.symm j₀)) =
      algebraVertex R₀ :=
    (e₀.map (dgPoints.algebra Y)).src_eq.symm.trans
      ((congrArg ((DGAlgebra k).δ 1) hψ).trans (algebraEdge ψ).src_eq)
  have hy₁ : (dgPoints.algebra Y).app (op ⦋0⦌) y₁.1 = algebraVertex y₁' :=
    (algebraVertex_algebraOf _).symm
  obtain ⟨χ, hχ⟩ := exists_algebraEdge_eq ((c.map (dgPoints.algebra Y)).ofEq hR₀ hy₁)
  have hclass : classOfHom (homOfMap (X := R₀) (Y := y₁') χ) =
      classOfHom (homOfMap (X := R₀) (Y := y₁') (F₀ ≫ η)) := by
    refine Eq.trans ?_ (homMk_algebraEdge_comp F₀ η)
    obtain ⟨t'⟩ : Nonempty (SSet.Edge.CompStruct (algebraEdge F₀) (algebraEdge η)
        (algebraEdge χ)) :=
      ⟨SSet.Edge.CompStruct.mk (t.map (dgPoints.algebra Y)).simplex
        ((t.map (dgPoints.algebra Y)).d₂.trans hF₀.symm)
        ((t.map (dgPoints.algebra Y)).d₀.trans hl) ((t.map (dgPoints.algebra Y)).d₁.trans hχ.symm)⟩
    exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t'⟩).symm
  have hzero : ∀ {p q : R₀.1 ⟶ y₁'.1},
      classOfHom (homOfMap (X := R₀) (Y := y₁') q) = classOfHom (homOfMap (X := R₀) (Y := y₁') p) →
        CommDGAlgCat.homologyZeroMap p = CommDGAlgCat.homologyZeroMap q := fun h =>
    RingHom.ext fun x => Subtype.ext
      (congrArg Subtype.val (homologyModuleMap_eq_of_classOfHom_eq h 0 ⟨x.1, x.2⟩) :)
  have hz : ∀ {p q : R₀.1 ⟶ y₁'.1},
      classOfHom (homOfMap (X := R₀) (Y := y₁') q) = classOfHom (homOfMap (X := R₀) (Y := y₁') p) →
        ∀ x, CommDGAlgCat.zeroHomologyMap p x = CommDGAlgCat.zeroHomologyMap q x := fun h x =>
    (CommDGAlgCat.zeroClassEquiv _).injective (by
      rw [CommDGAlgCat.zeroClassEquiv_zeroHomologyMap, CommDGAlgCat.zeroClassEquiv_zeroHomologyMap,
        hzero h])
  obtain ⟨φ, ⟨s⟩⟩ := exists_compStruct_of_idempotent (A := y₁') hψflat hψa hψsurj hψker χ
    (e₁.injective (by rw [hz hclass.symm, hzη, ha, e₀'.apply_symm_apply, hgε, map_one, map_one]))
  have hφclass : classOfHom (homOfMap (X := R₀) (Y := y₁') (ψ ≫ φ)) =
      classOfHom (homOfMap (X := R₀) (Y := y₁') (F₀ ≫ η)) :=
    ((homMk_algebraEdge_comp ψ φ).symm.trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩)).trans hclass
  -- smoothness of the factorisation
  have hφz : ∀ z, e₁ (CommDGAlgCat.zeroHomologyMap φ z) = g' (eC z) := fun z => by
    obtain ⟨x, rfl⟩ := hψsurj z
    rw [hzψ, ← hzη, ← hz hφclass.symm x, CommDGAlgCat.zeroHomologyMap_comp]
    rfl
  have hφsm : (CommDGAlgCat.zeroHomologyMap φ).toRingHom.Smooth := by
    rw [show (CommDGAlgCat.zeroHomologyMap φ).toRingHom =
        (e₁.symm.toRingEquiv.toRingHom.comp g'.toRingHom).comp eC.toRingEquiv.toRingHom from
      RingHom.ext fun z => (e₁.eq_symm_apply.2 (hφz z) :)]
    exact RingHom.Smooth.respectsIso.2 _ eC.toRingEquiv
      (RingHom.Smooth.respectsIso.1 _ e₁.symm.toRingEquiv hgs)
  have hφflat : CommDGAlgCat.IsFlatMap φ := by
    refine ⟨?_, hψflat.2.of_comp fun m => ?_⟩
    · have h := hφsm
      rw [← DerivedGeometry.mapZeroHomology_eq_zeroHomologyMap,
        ← CommDGAlgCat.smooth_homologyZeroMap_iff] at h
      exact h.flat
    · exact (((hflat F₀ hF₀).comp hη).2 m).congr (hzero hφclass.symm).symm fun x =>
        (homologyModuleMap_eq_of_classOfHom_eq hφclass.symm m x).symm
  -- the edge
  obtain ⟨τ', hτ₂, hτ₁, hτq⟩ := hleft.exists_triangle e₀.edge c.edge s.simplex
    (e₀.src_eq.trans c.src_eq.symm) (s.d₂.trans hψ.symm) (s.d₁.trans hχ)
  let d' : SSet.Edge y.1 y₁.1 := SSet.Edge.mk ((dgPoints Y : SSet.{u + 1}).δ 0 τ')
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ').symm.trans
      ((congrArg ((dgPoints Y : SSet.{u + 1}).δ 0) hτ₂).trans e₀.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ').symm.trans
      ((congrArg ((dgPoints Y : SSet.{u + 1}).δ 0) hτ₁).trans c.tgt_eq))
  have hd' : (dgPoints.algebra Y).app _ d'.edge = (algebraEdge φ).edge :=
    (δ_naturality_apply _ 0 τ').trans ((congrArg _ hτq).trans s.d₀)
  obtain ⟨d, hd⟩ := exists_smoothPoints_edge (y := y) (z := y₁) d'
    ((d'.edge.2 : _ = _).symm ▸ (congrArg (fun e => animatedAlgebras.IsSmooth
      ((toAnimated k).app _ e)) hd').mpr ((isSmooth_toAnimated_iff (algebraEdge φ).edge).2 (by
        rw [simplexMap_algebraEdge φ]
        exact ⟨hφflat, (CommDGAlgCat.smooth_homologyZeroMap_iff φ).2
          ((DerivedGeometry.mapZeroHomology_eq_zeroHomologyMap φ).symm ▸ hφsm)⟩)))
  -- the path
  obtain ⟨T₁, hT₁₀, hT₁₁⟩ := exists_path_trans (R := R₀) hΛ P₂ P₁ hP₂₁ hP₂₀ hP₁₀ hP₁₁
  obtain ⟨P₃, hP₃₀, hP₃₁⟩ := exists_path_of_classOfHom_eq (X := R₀) (Z := y₁') hφclass
  obtain ⟨T₂, hT₂₀, hT₂₁⟩ := exists_path_trans (R := R₀) hΛ (P₃ ≫ PathForms.map ρR₁) T₁
    (v := 0) (v' := 1) ((hmap _ _ _).trans ((congrArg (· ≫ ρR₁) hP₃₀).trans (Category.assoc _ _ _)))
    ((hmap _ _ _).trans (congrArg (· ≫ ρR₁) hP₃₁)) hT₁₀ hT₁₁
  obtain ⟨P, hPe₀, hPe₁⟩ := exists_path_of_comp_path (S := y') hψflat hψa hψsurj hψker hΛ T₂
    hT₂₀ hT₂₁
  refine ⟨d, φ, P, ?_, hPe₀, hPe₁⟩
  exact hd'.symm.trans (congrArg ((dgPoints.algebra Y).app _) hd.symm)

omit [CharZero k] in
/-- The transition along a bijective map of rings is bijective on homology of degree zero. -/
theorem bijective_zeroHomologyMap_exteriorTransition
    (hk : ∀ {S T : FintypeCat.{0}} (f : S ⟶ T) (r : k),
      U.map f (algebraMap k (U.obj S) r) = algebraMap k (U.obj T) r)
    {S T : FintypeCat.{0}} (f : S ⟶ T) (hf : Function.Bijective (U.map f)) :
    Function.Bijective (CommDGAlgCat.zeroHomologyMap (exteriorTransition hk W f)) := by
  let (S : FintypeCat.{0}) : Module k ((eval U S).obj W) :=
    Module.compHom _ (algebraMap k (U.obj S))
  have (S : FintypeCat.{0}) : IsScalarTower k (U.obj S) ((eval U S).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let e := exteriorZeroHomology k (U.obj S) ((eval U S).obj W)
  let e' := exteriorZeroHomology k (U.obj T) ((eval U T).obj W)
  have h : ⇑(CommDGAlgCat.zeroHomologyMap (exteriorTransition hk W f)) ∘ e = e' ∘ U.map f :=
    funext fun c => zeroHomologyMap_exteriorMap _ _ _ c
  have hb : Function.Bijective (⇑(CommDGAlgCat.zeroHomologyMap (exteriorTransition hk W f)) ∘ e) :=
    h ▸ e'.bijective.comp hf
  exact (Function.Bijective.of_comp_iff _ e.bijective).1 hb

variable {E : NerveModule U} {N : SupportCondition Y}

set_option synthInstance.maxHeartbeats 100000 in
/-- **Stages are killed at every chart.**  For charts cut out of the point of an admissible nerve
with its levels over the prestack, any two charts have a common smooth point over the level of
the arrows: stages of pushed modules at one chart killed by forms with zeros in the support
condition are killed at each chart by powers of the forms vanishing on it. -/
theorem exists_pow_smul_eq_zero_of_levelPair
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hN : IsConicalSupportCondition Y N)
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
    (hk : ∀ {S T : FintypeCat.{0}} (f : S ⟶ T) (r : k),
      U.map f (algebraMap k (U.obj S) r) = algebraMap k (U.obj T) r)
    (hE : IsCartesian E) {d : ℕ} (hU : IsAdmissible U d)
    (hsm : (U.map (FintypeCat.vertex (1 : FintypeCat.of (Fin 2)))).hom.Smooth)
    (pW : Pairing W E)
    {T : J ⥤ CommDGAlgCat.{u} k} (θ : ∀ j, T.obj j ⟶ exterior k W (G.obj j))
    (hθ : ∀ {a b : J} (f : a ⟶ b), T.map f ≫ θ b = θ a ≫ exteriorTransition hk W (G.map f))
    (hneg : ∀ j, ∀ m : ℤ, m < 0 → ∀ a ∈ (T.obj j).obj.deg m, a = 0)
    (hqi : ∀ j, IsHomologyBijective (θ j))
    (Lv : nerve J ⟶ (dgPoints Y : SSet.{u + 1})) (P : J → Prop)
    (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k) (h₀ : ι₀ ≫ H = Lv ≫ dgPoints.algebra Y)
    (h₁ : ι₁ ≫ H = CoherentNerve.nerveToCoherent
      ((T ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k))
    (hflat : ∀ {a b : J} (f : a ⟶ b), P a → ∀ (i : Fin 2)
      {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1),
      (algebraEdge φ).edge = (lift (𝟙 (nerve J)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        H).app (op ⦋1⦌) (ComposableArrows.mk₁ f) → CommDGAlgCat.IsFlatMap φ)
    (hzero : ∀ (j : (nerve J) _⦋0⦌) {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      (φ : R.1 ⟶ S.1), (algebraEdge φ).edge =
        SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ H) →
          Function.Bijective (CommDGAlgCat.zeroHomologyMap φ))
    (j₀ : J) (hj₀ : P j₀) (r : G.obj j₀ ⟶ FintypeCat.point) (hr : Function.Bijective (U.map r))
    {R₀ : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ₀ : R₀.1 ⟶ semifreeResolution (T.obj j₀))
    (hφ₀ : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j₀)) (𝟙 Δ[1]) ≫ H) =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution (T.obj j₀)⟩) φ₀).edge)
    -- the level of the arrows
    (j₁ : J) (hj₁ : IsSmoothPoint Y
      ((dgPoints.point Y).app _ (Lv.app (op ⦋0⦌) (nerveEquiv.symm j₁))))
    (r₁ : G.obj j₁ ⟶ arrowSet) (hr₁ : Function.Bijective (U.map r₁)) (fl fr : j₀ ⟶ j₁)
    (hfl : G.map fl ≫ r₁ = r ≫ FintypeCat.point.inlHom FintypeCat.point)
    (hfr : G.map fr ≫ r₁ = r ≫ FintypeCat.point.inrHom FintypeCat.point)
    -- the charts
    {ι : Type (u + 1)} (u : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (e₀ : ∀ i, SSet.Edge (Lv.app (op ⦋0⦌) (nerveEquiv.symm j₀)) (u i).1)
    (ψ : ∀ i, R₀.1 ⟶ (algebraOf ((smoothPoints.algebra Y).app _ (u i))).1)
    (hψ : ∀ i, (dgPoints.algebra Y).app _ (e₀ i).edge = (algebraEdge (ψ i)).edge)
    (hψflat : ∀ i, CommDGAlgCat.IsFlatMap (ψ i))
    {C : ι → Type u} [∀ i, CommRing (C i)] [∀ i, Algebra k (C i)]
    (g : ∀ i, U.obj FintypeCat.point →ₐ[k] C i)
    {E' : ι → Type u} [∀ i, AddCommGroup (E' i)] [∀ i, Module (C i) (E' i)]
    (e : ∀ i, (eval U FintypeCat.point).obj E →ₛₗ[(g i).toRingHom] E' i)
    (he : ∀ i, (g i).toRingHom.IsBaseChangeMap (e i).toAddMonoidHom)
    {n : ι → ℕ} (b : ∀ i, Module.Basis (Fin (n i)) (C i) (E' i))
    {W' : ι → Type u} [∀ i, AddCommGroup (W' i)] [∀ i, Module (C i) (W' i)]
    [∀ i, Module k (W' i)] [∀ i, IsScalarTower k (C i) (W' i)]
    (pair : ∀ i, W' i →ₗ[C i] Module.Dual (C i) (E' i))
    (w : ∀ i, (eval U FintypeCat.point).obj W →+ W' i)
    (hw : ∀ i c x, w i (c • x) = g i c • w i x)
    (hwbase : ∀ i, (g i).toRingHom.IsBaseChangeMap
      ((GradedAction.coordinates (b i) (pair i)).toAddMonoidHom.comp (w i)))
    (hpair : ∀ i z x, pair i (w i z) (e i x) = g i (pW.app FintypeCat.point ⟨PUnit.unit⟩ z x))
    (ρ' : ∀ i, (algebraOf ((smoothPoints.algebra Y).app _ (u i))).1 ⟶
      exteriorDG k (C i) (Fin (n i) → C i))
    (eC : ∀ i, CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ (u i))).1
      ≃ₐ[k] C i)
    (hρ' : ∀ i (a : CommDGAlgCat.zeroCycles (algebraOf ((smoothPoints.algebra Y).app _ (u i))).1),
      (ρ' i).hom.toAlgHom a.1 = algebraMap (C i) (ExteriorAlgebra (C i) (Fin (n i) → C i))
        (eC i (CommDGAlgCat.toZeroHomology _ a)))
    (ξ' : ∀ i, Fin (n i) → DGModule.homCycles
      (DG.differentials (algebraOf ((smoothPoints.algebra Y).app _ (u i))).1)
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ (u i))).1.obj) (-1))
    (hξ' : ∀ i l a, (ρ' i).hom.toAlgHom ((DG.derivationOfCycle (ξ' i l)).1 a) =
      (contractionDerivation k
        (LinearMap.proj l : (Fin (n i) → C i) →ₗ[C i] C i)).1 ((ρ' i).hom.toAlgHom a))
    (hspan : ∀ i, Submodule.span
      (algebraOf ((smoothPoints.algebra Y).app _ (u i))).1.zeroHomology
      (Set.range fun l => DGModule.homClass (ξ' i l)) = ⊤)
    (Pth : ∀ i, R₀.1 ⟶ PathForms.obj (exteriorDG k (C i) (Fin (n i) → C i)))
    (hP₀ : ∀ i, Pth i ≫ PathForms.eval _ 0 = φ₀ ≫ resolutionProj (T.obj j₀) ≫ θ j₀ ≫
      exteriorTransition hk W r ≫
        (letI : Module k ((eval U FintypeCat.point).obj W) :=
          Module.compHom _ (algebraMap k (U.obj FintypeCat.point))
        haveI : IsScalarTower k (U.obj FintypeCat.point) ((eval U FintypeCat.point).obj W) :=
          IsScalarTower.of_algebraMap_smul fun _ _ => rfl
        exteriorMap (g i) (w i) (hw i)) ≫
          exteriorMap (AlgHom.id k (C i)) (GradedAction.coordinates (b i) (pair i)).toAddMonoidHom
            (GradedAction.coordinates_smul (b i) (pair i)))
    (hP₁ : ∀ i, Pth i ≫ PathForms.eval _ 1 = ψ i ≫ ρ' i)
    (ε : ι → U.obj FintypeCat.point) (hidem : ∀ i, IsIdempotentElem (ε i))
    (hε : ∀ i, g i (ε i) = 1) (hgsurj : ∀ i, Function.Surjective (g i))
    (hgzero : ∀ i a, g i a = 0 → ε i * a = 0)
    (c : ι) (ξ : Fin (n c) → (eval U FintypeCat.point).obj E →ₗ[U.obj FintypeCat.point]
      U.obj FintypeCat.point)
    (hξ : ∀ l x, g c (ξ l x) = (b c).repr (e c x) l) :
    letI : Algebra (U.obj FintypeCat.point) (C c) := (g c).toRingHom.toAlgebra
    ∀ (Z : Set (MvPolynomial (Fin (n c)) (C c))),
      (∀ Q : Ideal (MvPolynomial (Fin (n c)) (C c)), Q.IsPrime → Z ⊆ Q →
        ∃ p ∈ N (u c), p.asIdeal.comap (chartForm (eC c) (ξ' c)) = Q) →
    ∀ (V : Type u) [AddCommGroup V] [Module (C c) V] [Module (U.obj FintypeCat.point) V]
      [IsScalarTower (U.obj FintypeCat.point) (C c) V]
      [Module (MvPolynomial (Fin (n c)) (C c)) V]
      [IsScalarTower (C c) (MvPolynomial (Fin (n c)) (C c)) V]
      [Module.Finite (MvPolynomial (Fin (n c)) (C c)) V] (Gr : PolyGrading (C c) (n c) V),
      (∀ f ∈ Z, ∀ v : V, f • v = 0) →
    ∀ (L : EquivariantGraded E) (ι' : ∀ m, L.piece m ⟶ (pushPoly hE hU.nerve ξ Gr).piece m),
      (∀ m, Mono (ι' m)) →
      (∀ m (S : FintypeCat.{0}) (hS : Nonempty S) x v, (eval U S).map (ι' (m - 2))
        (L.act m S hS x v) =
          (pushPoly hE hU.nerve ξ Gr).act m S hS x ((eval U S).map (ι' m) v)) →
    ∀ i (F : GradedAction (C i) (E' i)) (f : GradedAction.Hom
        (L.gradedAction (S := FintypeCat.point) ⟨PUnit.unit⟩) F (g i).toRingHom (e i)),
      (∀ m, (g i).toRingHom.IsBaseChangeMap (f.app m).toAddMonoidHom) →
      ∀ (p : ℕ) (h : MvPolynomial (Fin (n i)) (C i)), h.IsHomogeneous p →
        chartForm (eC i) (ξ' i) h ∈ PrimeSpectrum.vanishingIdeal (N (u i)) →
          ∀ v : (F.toFamily (b i)).Total, ∃ m : ℕ, h ^ m • v = 0 := by
  let : Algebra (U.obj FintypeCat.point) (C c) := (g c).toRingHom.toAlgebra
  intro Z hZ V _ _ _ _ _ _ _ Gr hVZ L ι' hmono hact i F f hf p h _ hh v
  let (S : FintypeCat.{0}) : Module k ((eval U S).obj W) :=
    Module.compHom _ (algebraMap k (U.obj S))
  have (S : FintypeCat.{0}) : IsScalarTower k (U.obj S) ((eval U S).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let wc := fun i => (GradedAction.coordinates (b i) (pair i)).toAddMonoidHom.comp (w i)
  have hwc : ∀ i a x, wc i (a • x) = g i a • wc i x := fun i => (hwbase i).map_smul
  have hP₀' : ∀ i, Pth i ≫ PathForms.eval _ 0 = φ₀ ≫ resolutionProj (T.obj j₀) ≫ θ j₀ ≫
      exteriorTransition hk W r ≫ exteriorMap (g i) (wc i) (hwc i) := fun i =>
    (hP₀ i).trans (congrArg (fun q => φ₀ ≫ resolutionProj (T.obj j₀) ≫ θ j₀ ≫
      exteriorTransition hk W r ≫ q)
      (exteriorMap_comp _ _ _ _ (g i) (wc i) (hwc i) (fun _ => rfl) fun _ => rfl))
  have hpair' : ∀ i x z, ∑ j, (b i).repr (e i z) j * wc i x j =
      g i (pW.app FintypeCat.point ⟨PUnit.unit⟩ x z) := fun i x z => by
    rw [← hpair i x z]
    conv_rhs => rw [← (b i).sum_repr (e i z)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  -- the levels read on the point and on the arrows
  have hbij : ∀ (j : J) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      (φ : R.1 ⟶ semifreeResolution (T.obj j)),
      SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ H) =
        (algebraEdge (S := ⟨_, isSemifree_semifreeResolution (T.obj j)⟩) φ).edge →
      ∀ {S : FintypeCat.{0}} (q : G.obj j ⟶ S), Function.Bijective (U.map q) →
        Function.Bijective (CommDGAlgCat.zeroHomologyMap
          (φ ≫ resolutionProj (T.obj j) ≫ θ j ≫ exteriorTransition hk W q)) :=
    fun j R φ hφ S q hq => by
      rw [← Category.assoc (resolutionProj (T.obj j)), CommDGAlgCat.zeroHomologyMap_comp,
        CommDGAlgCat.zeroHomologyMap_comp, AlgHom.coe_comp, AlgHom.coe_comp]
      exact ((bijective_zeroHomologyMap_exteriorTransition hk q hq).comp
        (CommDGAlgCat.bijective_zeroHomologyMap_of_isHomologyBijective
          (isHomologyBijective_resolutionProj_comparison θ hneg hqi j))).comp
        (hzero _ (S := ⟨_, isSemifree_semifreeResolution (T.obj j)⟩) φ hφ.symm)
  obtain ⟨R₁, φ₁, hφ₁⟩ : ∃ (R₁ : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (φ₁ : R₁.1 ⟶ semifreeResolution (T.obj j₁)),
      SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j₁)) (𝟙 Δ[1]) ≫ H) =
        (algebraEdge (S := ⟨_, isSemifree_semifreeResolution (T.obj j₁)⟩) φ₁).edge := by
    let ca := MapEdge.component H h₀ h₁ (nerveEquiv.symm j₁)
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq
      (R := algebraOf ((Lv ≫ dgPoints.algebra Y).app (op ⦋0⦌) (nerveEquiv.symm j₁)))
      (S := ⟨_, isSemifree_semifreeResolution (T.obj j₁)⟩)
      (ca.ofEq (algebraVertex_algebraOf _).symm
        (CoherentNerve.nerveToCoherent_objVertex _ j₁))
    exact ⟨_, φ, hφ.symm⟩
  have hR₁ : (dgPoints.algebra Y).app _ (Lv.app (op ⦋0⦌) (nerveEquiv.symm j₁)) =
      algebraVertex R₁ :=
    (MapEdge.component H h₀ h₁ (nerveEquiv.symm j₁)).src_eq.symm.trans
      ((congrArg ((DGAlgebra k).δ 1) hφ₁).trans (algebraEdge _).src_eq)
  let ρU := φ₁ ≫ resolutionProj (T.obj j₁) ≫ θ j₁ ≫ exteriorTransition hk W r₁
  obtain ⟨eU, heU⟩ := exists_zeroHomologyEquiv ρU (hbij j₁ φ₁ hφ₁ r₁ hr₁)
  -- the arrows
  obtain ⟨C₁, _, _, W₁, _, _, _, _, ρ, τ, l, hρ, hker, hρl, hρr, hτ, hlτ⟩ :=
    exists_pairArrows (k := k) pW (hidem c) (hidem i)
  let a₁ : U.obj arrowSet := U.map (FintypeCat.point.inlHom FintypeCat.point) (ε i) *
    U.map (FintypeCat.point.inrHom FintypeCat.point) (ε c)
  have ha₁ : IsIdempotentElem a₁ :=
    ((hidem i).map (U.map (FintypeCat.point.inlHom FintypeCat.point)).hom).mul
      ((hidem c).map (U.map (FintypeCat.point.inrHom FintypeCat.point)).hom)
  obtain ⟨a, ha⟩ := DG.toZeroHomology_surjective (eU.symm a₁)
  obtain ⟨y₁, ly, η, hly, hη, hη₁, hηs, hηk, hηd⟩ := exists_smoothPoint_localisation hT hj₁ hR₁ a
    (by rw [ha]; exact ha₁.map eU.symm)
  let ρA := ρU ≫ exteriorMap ρ τ hτ
  have hρA : ∀ x, CommDGAlgCat.zeroHomologyMap ρA x =
      exteriorZeroHomology k C₁ W₁ (ρ (eU x)) := fun x => by
    obtain ⟨z, rfl⟩ := DG.toZeroHomology_surjective x
    rw [CommDGAlgCat.zeroHomologyMap_toZeroHomology, exteriorZeroHomology_apply]
    exact congrArg _ (Subtype.ext ((congrArg (exteriorAlgHom ρ τ hτ) (heU z)).trans
      (exteriorAlgHom_algebraMap ρ τ hτ _)))
  obtain ⟨ρR₁, hdesc⟩ := hηd ρA (by
    rw [hρA, ha, eU.apply_symm_apply, map_mul, hρl, hρr, one_mul, map_one])
  have hcomp : ∀ x, CommDGAlgCat.zeroHomologyMap ρR₁ (CommDGAlgCat.zeroHomologyMap η x) =
      exteriorZeroHomology k C₁ W₁ (ρ (eU x)) := fun x => by
    rw [← hρA, ← hdesc, CommDGAlgCat.zeroHomologyMap_comp]
    rfl
  obtain ⟨e₁, he₁⟩ := exists_zeroHomologyEquiv ρR₁ (by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩
    · obtain ⟨x, rfl⟩ := hηs z
      have hx : eU.symm a₁ * x = 0 := eU.injective (by
        rw [map_mul, eU.apply_symm_apply, map_zero, (hker _).1
          ((map_eq_zero_iff _ (exteriorZeroHomology k C₁ W₁).injective).1
            ((hcomp x).symm.trans hz))])
      rw [← one_mul (CommDGAlgCat.zeroHomologyMap η x), ← hη₁, ← map_mul, ha, hx, map_zero]
    · obtain ⟨y, rfl⟩ := (exteriorZeroHomology k C₁ W₁).surjective z
      obtain ⟨y, rfl⟩ := hρ y
      exact ⟨CommDGAlgCat.zeroHomologyMap η (eU.symm y), by rw [hcomp, eU.apply_symm_apply]⟩)
  -- the two ends
  have hdesc' : η ≫ ρR₁ = φ₁ ≫ resolutionProj (T.obj j₁) ≫ θ j₁ ≫
      exteriorTransition hk W r₁ ≫ exteriorMap ρ τ hτ :=
    hdesc.trans (by simp only [ρA, ρU, Category.assoc])
  have hflat' : ∀ (fj : j₀ ⟶ j₁) (φ : R₀.1 ⟶ R₁.1), (algebraEdge φ).edge =
      (dgPoints.algebra Y).app _ ((nerve.edgeMk fj).map Lv).edge → CommDGAlgCat.IsFlatMap φ :=
    fun fj φ hφ => hflat fj hj₀ 0 φ (hφ.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋1⦌)) (ComposableArrows.mk₁ fj)).symm)
  have hρ₀ := hbij j₀ φ₀ hφ₀ r hr
  have hend : ∀ (i' : ι) (fS : FintypeCat.point ⟶ arrowSet) (fj : j₀ ⟶ j₁),
      G.map fj ≫ r₁ = r ≫ fS → (U.map fS).hom.Smooth → ρ (U.map fS (ε i')) = 1 →
      ∃ (g' : C i' →ₐ[k] C₁) (w' : (Fin (n i') → C i') →+ W₁)
        (hw' : ∀ a x, w' (a • x) = g' a • w' x) (d' : SSet.Edge (u i') y₁)
        (φ : (algebraOf ((smoothPoints.algebra Y).app _ (u i'))).1 ⟶
          (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1)
        (P' : (algebraOf ((smoothPoints.algebra Y).app _ (u i'))).1 ⟶
          PathForms.obj (exteriorDG k C₁ W₁)),
        (∀ a, g' (g i' a) = ρ (U.map fS a)) ∧
        (∀ x z, l (w' x) (transition E fS z) = g' (∑ j, (b i').repr (e i' z) j * x j)) ∧
        (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ d'.edge ∧
        P' ≫ PathForms.eval _ 0 = φ ≫ ρR₁ ∧
        P' ≫ PathForms.eval _ 1 = ρ' i' ≫ exteriorMap g' w' hw' := by
    intro i' fS fj hfj hfsm hone
    obtain ⟨g', w', hg', hw', hwx⟩ :=
      exists_endMap hk (g i') (hgsurj i') (hgzero i') (hwbase i') ρ hτ fS hone
    obtain ⟨d', φ, P', hφ, hP'₀, hP'₁⟩ := exists_edge_of_levelEnd hk θ hθ Lv H h₀ h₁ fj r r₁ fS
      hfj φ₀ hφ₀ hρ₀ φ₁ hφ₁ (hflat' fj) ly η hly hη ρ hτ ρR₁ he₁ hdesc' (e₀ i') (ψ i') (hψ i')
      (hψflat i') (g i') (ε i') (hε i') (hgsurj i') (hgzero i') (hρ' i') (hwc i') (Pth i')
      (hP₀' i') (hP₁ i') g' hg' (smooth_endMap (hgsurj i') hfsm ha₁ hρ hker hg') w' hw' hwx
    exact ⟨g', w', hw', d', φ, P', hg',
      pairing_endMap pW (hwbase i') (b i') (hpair' i') hlτ (f := fS) (g' := g'.toRingHom) hg' hw'
        hwx,
      hφ, hP'₀, hP'₁⟩
  obtain ⟨g₁, w₁, hw₁, d₁, φc, P₁, hg₁, hl₁, hφc, hv, hv'⟩ :=
    hend c _ fr hfr (smooth_inrHom hsm) hρr
  obtain ⟨g₂, w₂, hw₂, d₂, φi, P₂, hg₂, hl₂, hφi, hv₂, hv₂'⟩ :=
    hend i _ fl hfl (smooth_inlHom hsm) hρl
  have (m : ℤ) : Mono (ι' m) := hmono m
  let : Algebra (U.obj FintypeCat.point) (C i) := (g i).toRingHom.toAlgebra
  exact exists_pow_smul_eq_zero_of_chartPair hN hft hqs hE hU.nerve (ε c) (hε c) (hgsurj c)
    (hgzero c) (he c) (b c)
    (RingHom.IsBaseChangeMap.surjective (u := (e c).toAddMonoidHom) (hgsurj c) (he c))
    (hρ' c) (hξ' c) (hspan c) ξ hξ Gr hVZ hZ L ι'
    (fun m x v => hact m FintypeCat.point ⟨PUnit.unit⟩ x v) (ε i) (hε i) (hgsurj i) (b i)
    (RingHom.IsBaseChangeMap.surjective (u := (e i).toAddMonoidHom) (hgsurj i) (he i))
    (hρ' i) (hξ' i) f hf d₁ d₂ hφc hφi he₁ g₁ (hw := hw₁) hv hv' g₂ (hw₂ := hw₂) hv₂ hv₂'
    ρ.toRingHom hρ (fun a => (hg₂ a).symm) (fun a => (hg₁ a).symm) hker l hl₁ hl₂ hh v

end LanglandsTheory.KoszulCharts

end
