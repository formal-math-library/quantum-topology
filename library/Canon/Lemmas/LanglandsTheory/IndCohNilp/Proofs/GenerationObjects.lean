import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.StageObjects
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartGroupoidData
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartStages
import Canon.Lemmas.RingTheory.IdempotentBaseChange

/-!
# Supported values generate at the charts, kernel-light

A class of modules stable under cofibres and retracts containing the supported coherent values
contains each coherent module with support in the condition at a chart cut out by an idempotent.
These are kernel-light forms of the lemmas of
`Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ChartGenerationObjects`:
the same statements, reached through imports whose proofs the kernel replays quickly.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `LanglandsTheory.KoszulCharts.prop_of_supportedCoherent_values_chart`: generation at a chart.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

namespace LanglandsTheory.KoszulCharts

open DerivedGeometry DerivedGeometry.Prestack

open SupportConditions SupportConditions.NerveModule

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  {U : FintypeCat.{0} ⥤ CommRingCat.{u}} [∀ S, Algebra k (U.obj S)] {E W : NerveModule U}
  {J : Type (u + 1)} [SmallCategory J] {G : J ⥤ FintypeCat.{0}}

set_option synthInstance.maxHeartbeats 100000 in
/-- **Generation at the charts.**  With the levels of an admissible nerve over the prestack and
charts cut out of its point by idempotents, at which stages of pushed chart modules killed by
forms with zeros in the support condition are killed by powers of the forms vanishing on it,
every class of modules at a chart closed under cofibres and retracts that holds the values of the
supported sheaves holds every coherent module with singular support in the support condition. -/
theorem prop_of_supportedCoherent_values_chart
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hN : IsConicalSupportCondition Y N)
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    (hk : ∀ {S T : FintypeCat.{0}} (f : S ⟶ T) (r : k),
      U.map f (algebraMap k (U.obj S) r) = algebraMap k (U.obj T) r)
    (hW : IsCartesian W) (hE : IsCartesian E) (pW : Pairing W E) (hG : ∀ j, Nonempty (G.obj j))
    {T : J ⥤ CommDGAlgCat.{u} k} (θ : ∀ j, T.obj j ⟶ exterior k W (G.obj j))
    (hθ : ∀ {a b : J} (f : a ⟶ b), T.map f ≫ θ b = θ a ≫ exteriorTransition hk W (G.map f))
    (hneg : ∀ j, ∀ m : ℤ, m < 0 → ∀ a ∈ (T.obj j).obj.deg m, a = 0)
    (hqi : ∀ j, IsHomologyBijective (θ j))
    (Lv : nerve J ⟶ (dgPoints Y : SSet.{u + 1}))
    (hd : MarkedPair.Descends (moduleFamilyProj k)
      (MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) Lv)
    (P : J → Prop) (hP : ∀ b, ∃ a, P a ∧ Nonempty (a ⟶ b))
    (hUflat : ∀ {a b : J} (f : a ⟶ b), P a → (U.map (G.map f)).hom.Flat)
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
    (j₀ : J) (r : G.obj j₀ ⟶ FintypeCat.point) (hr : (U.map r).hom.Flat)
    {R₀ : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ₀ : R₀.1 ⟶ semifreeResolution (T.obj j₀))
    (hφ₀ : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j₀)) (𝟙 Δ[1]) ≫ H) =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution (T.obj j₀)⟩) φ₀).edge)
    {ι : Type (u + 1)} [Finite ι] (u : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hsurj : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj
      fun i => (dgPoints.point Y).app _ (u i).1)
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
    {d : ℕ} (hU : IsAdmissible U d)
    (hsm : (U.map (FintypeCat.vertex (1 : FintypeCat.of (Fin 2)))).hom.Smooth)
    (ε : ι → U.obj FintypeCat.point) (hidem : ∀ i, IsIdempotentElem (ε i))
    (hε : ∀ i, g i (ε i) = 1) (hgsurj : ∀ i, Function.Surjective (g i))
    (hgzero : ∀ i a, g i a = 0 → ε i * a = 0)
    (hkill : ∀ c (ξ : Fin (n c) → (eval U FintypeCat.point).obj E →ₗ[U.obj FintypeCat.point]
        U.obj FintypeCat.point),
      (∀ l x, g c (ξ l x) = (b c).repr (e c x) l) →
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
            ∀ v : (F.toFamily (b i)).Total, ∃ m : ℕ, h ^ m • v = 0)
    (c : ι) {Q : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ (u c))).1.obj → Prop}
    (hQ : SemifreeModule.IsCofibreClosed Q)
    (hret : ∀ {L L' : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ (u c))).1.obj}
      (a : L.toDGModule ⟶ L'.toDGModule) (b : L'.toDGModule ⟶ L.toDGModule),
      DGModule.homClass (DGModule.homCycleOfHom (a ≫ b)) = DGModule.homId L.toDGModule →
        Q L' → Q L)
    (hval : ∀ F : (QCoh Y : SSet.{u + 1}) _⦋0⦌, F ∈ (supportedCoherent Y N).obj (op ⦋0⦌) → ∀ M,
      sectionValue Y F (u c).1 = tupleVertex (oneTuple _ M) → Q M)
    (M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ (u c))).1.obj)
    (hM : M.toDGModule.IsCoherent) (hMS : DG.mapSupport M ⊆ N (u c)) : Q M := by
  let := (g c).toRingHom.toAlgebra
  have hgflat : ∀ i, (g i).toRingHom.Flat := fun i =>
    RingHom.flat_of_surjective_idempotent (hgsurj i) (hidem i) (hε i) (hgzero i)
  have := hU.isNoetherianRing
  obtain ⟨hC, C₁, _, _, σ, ρ, ε₁, hin, hout, hρ, hker, hε₁ρ, hε₁, hε₁σ, hC₁, -, hflat₁, D, hD⟩ :=
    exists_chartGroupoid hU hsm (ε c) (hidem c) (hε c) (hgsurj c) (hgzero c)
  have hesurj : Function.Surjective (e c) :=
    RingHom.IsBaseChangeMap.surjective (u := (e c).toAddMonoidHom) (hgsurj c) (he c)
  obtain ⟨b₀, ξ, hb₀, hξ, hdual, hgen⟩ := exists_chartCoordinates (hε c) (hgsurj c) (hgzero c)
    (e c).toAddMonoidHom (fun a x => (e c).map_smulₛₗ a x) hesurj
    (fun x hx => (he c).smul_eq_zero_of_surjective (hgsurj c) (hgzero c) hx) (b c)
  refine prop_of_chart_stages σ (arrowMatrix hE b₀ ξ ρ) ε₁ hε₁ hε₁σ
    (diag_arrowMatrix hE b₀ ξ ρ ε₁ hε₁ρ hdual) D hD
    (algebraOf ((smoothPoints.algebra Y).app _ (u c))).2.deg_eq_bot
    (hfin (u c)) (ρ' c) (eC c) (hρ' c) (ξ' c) (hξ' c) (hspan c) (hN (u c)) hQ hret
    (fun Z _ hZ V _ _ _ _ Gr _ hVZ s => ?_) M hM hMS
  let : Module (U.obj FintypeCat.point) V :=
    Module.compHom V (algebraMap (U.obj FintypeCat.point) (C c))
  have : IsScalarTower (U.obj FintypeCat.point) (C c) V :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact exists_chart_stage_objects (u c) hE hU.nerve b₀ ξ σ ρ hin hout (ε c) (hε c) (hgsurj c) hρ
    hker (hidem c) hgen (e c) (b c) hb₀ (ρ' c) Gr
    (fun L ι' hmono hact K hKfg hKbdd hKtop =>
      (exists_supportedSheaf_of_stage hT hN hft hqs hfin hk hW hE pW hG θ hθ hneg hqi Lv hd P hP
        hUflat H h₀ h₁ hflat hzero j₀ r hr φ₀ hφ₀ u hsurj e₀ ψ hψ hψflat g hgflat e he b pair w
        hw hpair ρ' eC hρ' ξ' hξ' hspan Pth hP₀ hP₁ L hKfg hKbdd hKtop
        (hkill c ξ hξ Z hZ V Gr hVZ L ι' hmono hact)).imp fun F hF => ⟨hF.1, hF.2 c⟩)
    hQ hret hval s

end LanglandsTheory.KoszulCharts

end
