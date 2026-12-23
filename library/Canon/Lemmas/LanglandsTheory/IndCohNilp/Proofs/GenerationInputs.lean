import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.ChartsGenerate
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.StatementAssembly
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Assembly
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.ChartProduct
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SectionPairs
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelPackage
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ProductLevelsBundle
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ProductLevelsClasses

/-!
# Inputs of generation for the stack of a section, kernel-light

An atlas of the target with a homotopy, the product of its charts and their levels give charts
of the stack of a section at which supported coherent values generate.
These are kernel-light forms of the lemmas of
`Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.GenerationInputs`:
the same statements, reached through imports whose proofs the kernel replays quickly.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `LanglandsTheory.KoszulCharts.exists_sectionChartAtlas`: the atlas with the homotopy.
* `LanglandsTheory.KoszulCharts.exists_chartsGenerate_of_levels`: generation from the levels.
* `LanglandsTheory.KoszulCharts.exists_productLevels_of_section`: the product with its levels.
* `LanglandsTheory.KoszulCharts.exists_generationInputs`: all inputs at once.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex singleton onePoint)
open DerivedGeometry.DGModule (homClass homCycleOfHom homId)

noncomputable section

namespace LanglandsTheory.KoszulCharts

open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X V U : Prestack k} {f : V ⟶ X} {s : X ⟶ V}

omit [CharZero k] in
/-- A homotopy of a section over animated algebras. -/
theorem exists_sectionHomotopy
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points)) :
    ∃ (h : X.points ⊗ Δ[1] ⟶ X.points) (_ : ι₀ ≫ h = Hom.points (s ≫ f))
      (_ : ι₁ ≫ h = 𝟙 X.points), h ≫ X.proj = fst _ _ ≫ X.proj := by
  obtain ⟨-, h, h₀, h₁, hh, -⟩ := hs
  exact ⟨h, h₀, h₁, hh.trans (congrArg (fst _ _ ≫ ·) (Hom.points_proj _))⟩

variable {h : X.points ⊗ Δ[1] ⟶ X.points} {h₀ : ι₀ ≫ h = Hom.points (s ≫ f)}
  {h₁ : ι₁ ≫ h = 𝟙 X.points}

omit [CharZero k] in
/-- A chart with its edge of `s` corrected against the homotopy. -/
theorem exists_correctedChart {g : U ⟶ V} (hh : h ≫ X.proj = fst _ _ ≫ X.proj)
    (K : KoszulChart f s g) :
    ∃ K' : KoszulChart f s g, IsSectionPair s f h₀ h₁ K'.a K'.e ∧ K'.w = K.w := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.2
  have := quasicategory_of_leftFibrations V.2
  obtain ⟨e, he, hq, hpair⟩ := K.exists_sectionPair hh
  exact ⟨{ K with e := e, e_over := he, exists_initial := hq }, hpair, rfl⟩

/-- **An atlas by charts compatible with the section**, and the rest of the atlas has empty base
change to `X`. -/
theorem exists_sectionChartAtlas (hX : IsSmoothStack X) (hU : IsSmoothStack U)
    {uX : PUnit.{u + 2} → X.points _⦋0⦌} (huX : IsSmoothAtlas X uX)
    {uU : PUnit.{u + 2} → U.points _⦋0⦌} (huU : IsSmoothAtlas U uU)
    (hf : IsSmoothSchematic f) (hfsep : IsSeparatedMap f)
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points))
    (hh : h ≫ X.proj = fst _ _ ≫ X.proj) (g : U ⟶ V) :
    ∃ (m : ℕ) (K : Fin m → KoszulChart f s g) (r : ℕ) (w : Fin r → DiscretePoint U.proj),
      (∀ i, IsSectionPair s f h₀ h₁ (K i).a (K i).e) ∧
      (∀ j, IsSmoothPoint U (w j).pt) ∧
      (∀ j (d : (pointFibreProduct (Hom.points s) ((Hom.points g).app _ (w j).pt) :
          SSet.{u + 1}) _⦋0⦌),
        Subsingleton (pointRing (animatedAlgebras.piZero k) X.proj d.1.1)) ∧
      IsSmoothAtlas U fun i : ULift.{u + 1} (Fin m ⊕ Fin r) ↦
        Sum.elim (fun c ↦ (K c).w) (fun j ↦ (w j).pt) i.down := by
  obtain ⟨m, K, r, w, hw, hrest, hat⟩ :=
    exists_chartAtlas (isEquivalence_toAnimated k) hX hU huX huU hf hfsep hs g
  choose K' hpair hKw using fun i ↦ exists_correctedChart (h₀ := h₀) (h₁ := h₁) hh (K i)
  refine ⟨m, K', r, w, hpair, hw, hrest, ?_⟩
  rwa [funext hKw]

section Levels

open DerivedGeometry.Prestack.ProductDatum

open SupportConditions SupportConditions.NerveModule

variable [Quasicategory X.points] [Quasicategory V.points] [Quasicategory U.points]
  {g : U ⟶ V} {m : ℕ} {K : Fin m → KoszulChart f s g}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **Generation from the levels of the product.**  Descending dg points at the levels, with
their comparison to the strict levels, give charts covering the first of them at which the values
of the supported coherent sheaves generate. -/
theorem exists_chartsGenerate_of_levels (D : ProductDatum h₀ h₁ K) {r : ℕ}
    (wr : Fin r → DiscretePoint U.proj)
    (hrest : ∀ j (d : (pointFibreProduct (Hom.points s) ((Hom.points g).app _ (wr j).pt) :
      SSet.{u + 1}) _⦋0⦌), Subsingleton (pointRing (animatedAlgebras.piZero k) X.proj d.1.1))
    (hatlas : IsJointlySurjective (animatedAlgebras.piZero k) U.proj
      fun i : ULift.{u + 1} (Fin m ⊕ Fin r) ↦
        Sum.elim (fun i ↦ (K i).w) (fun j ↦ (wr j).pt) i.down)
    (hA : IsQuasiSmoothStack (fibreProduct s g)) {N : SupportCondition (fibreProduct s g)}
    (hN : IsConicalSupportCondition (fibreProduct s g) N)
    {Φ : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hΦ₀ : ι₀ ≫ Φ = discretePoints k)
    (hΦ₁ : ι₁ ≫ Φ = nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (hΦ : IsInvertibleTransformation Φ) (P : ProductLevels Φ D)
    (Lv : nerve SmallIndex.{u} ⟶ (dgPoints (fibreProduct s g) : SSet.{u + 1}))
    (hd : IsSmoothAtlas (fibreProduct s g) (fun _ : PUnit.{u + 2} ↦
        (dgPoints.point (fibreProduct s g)).app _
          (Lv.app (op ⦋0⦌) (nerveEquiv.symm singleton))) →
      MarkedPair.Descends (moduleFamilyProj k)
        (MarkedPair.baseAt (dgPoints.algebra (fibreProduct s g) ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1)) Lv)
    (hLv : ∀ j : SmallIndex.{u}, IsSmoothPoint (fibreProduct s g)
      ((dgPoints.point (fibreProduct s g)).app _ (Lv.app (op ⦋0⦌) (nerveEquiv.symm j))))
    (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ DGAlgebra k)
    (hH₀ : ι₀ ≫ H = Lv ≫ dgPoints.algebra (fibreProduct s g))
    (hH₁ : ι₁ ≫ H = CoherentNerve.nerveToCoherent
      ((levelDiagram P.eps P.gamma ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k))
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
    {d' : ℕ} (hU : IsAdmissible (fibreNerve P.eps P.gamma) d')
    (hsm : ((fibreNerve P.eps P.gamma).map
      (FintypeCat.vertex (1 : FintypeCat.of (Fin 2)))).hom.Smooth)
    {R₀ : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ₀ : R₀.1 ⟶ semifreeResolution ((levelDiagram P.eps P.gamma).obj singleton))
    (hφ₀ : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm singleton)) (𝟙 Δ[1]) ≫ H) =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution _⟩) φ₀).edge)
    (jW : Edge D.w (P.lU.pts.app (op ⦋0⦌) onePoint))
    (hjW : U.proj.app _ jW.edge = (discreteEdge P.lU.iso.inv).edge)
    {b : Edge (P.lU.modelPts.app (op ⦋0⦌) onePoint) ((Hom.points (fibreProduct.snd s g)).app _
      ((dgPoints.point (fibreProduct s g)).app _
        (P.y.app (op ⦋0⦌) (nerveEquiv.symm singleton))))}
    (hb : IsLevelSquarePoint P.gamma P.section_eps s g singleton
      (x := P.lX.modelPts.app (op ⦋0⦌) onePoint) (P.lV.modelPts.app (op ⦋0⦌) onePoint)
      ((dgPoints.point (fibreProduct s g)).app _
        (P.y.app (op ⦋0⦌) (nerveEquiv.symm singleton))) b)
    {bd : Edge D.w ((Hom.points (fibreProduct.snd s g)).app _
      ((dgPoints.point (fibreProduct s g)).app _
        (Lv.app (op ⦋0⦌) (nerveEquiv.symm singleton))))}
    (hbd : IsStronglyInitial
      (underObjects.ofEdge (G := Hom.points (fibreProduct.snd s g)) bd))
    (a₁ : Edge (Lv.app (op ⦋0⦌) (nerveEquiv.symm singleton))
      (P.y.app (op ⦋0⦌) (nerveEquiv.symm singleton)))
    (ha₁ : (dgPoints.algebra _).app _ a₁.edge =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution _⟩) φ₀).edge)
    (ha : homMk bd.toTruncated ≫
        homMk ((a₁.map (dgPoints.point (fibreProduct s g))).map
          (Hom.points (fibreProduct.snd s g))).toTruncated =
      homMk (V := (truncation 2).obj U.points) jW.toTruncated ≫
        homMk P.lU.modelEdge.toTruncated ≫ homMk b.toTruncated) :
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
  obtain ⟨-, -, -, -, jX, -, -, hjX, -⟩ := P.lX.exists_edge_inv D.x_proj
  obtain ⟨-, -, -, -, jV, -, -, hjV, -⟩ := P.lV.exists_edge_inv D.v_proj
  have inv : ∀ {A B A' B' : CommAlgCat.{u} k} (i : A' ≅ A) (j : B' ≅ B) {a : A ⟶ B}
      {b : A' ⟶ B'}, b ≫ j.hom = i.hom ≫ a → a ≫ j.symm.hom = i.symm.hom ≫ b := by
    intro A B A' B' i j a b h
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  have := P.finite_projective_conormalBundle.1
  have := P.finite_projective_conormalBundle.2
  exact exists_chartsGenerate P.gamma D wr hrest hatlas hA hN Φ hΦ₀ hΦ₁ hΦ
    P.eps_sigma_one_apply P.isCartesian_conormalBundle P.lX.iso.symm P.lV.iso.symm P.lU.iso.symm
    (inv _ _ P.sigma_one) (inv _ _ P.eps_one) (inv _ _ P.gamma_one) jX hjX jV hjV jW hjW
    P.lX.modelEdge P.lX.modelEdge_over P.lV.modelEdge
    P.lV.modelEdge_over P.lU.modelEdge P.lU.modelEdge_over (P.algebra_y singleton) hb Lv hd hLv
    P.flat_fibreNerve_map H hH₀ hH₁ hflat hzero hU hsm φ₀ hφ₀ hbd a₁ ha₁ ha

end Levels

/-- **The product of the charts of an atlas and its levels**: the rest of the atlas has empty base
change to `X`, and the comparison of discrete algebras with their models is fixed along the way. -/
theorem exists_productLevels_of_section [Quasicategory X.points] [Quasicategory V.points]
    [Quasicategory U.points] (hXa : IsArtinStack X) (hVa : IsArtinStack V) (hUa : IsArtinStack U)
    (hX : IsSmoothStack X) (hU : IsSmoothStack U)
    {uX : PUnit.{u + 2} → X.points _⦋0⦌} (huX : IsSmoothAtlas X uX)
    {uU : PUnit.{u + 2} → U.points _⦋0⦌} (huU : IsSmoothAtlas U uU)
    (hf : IsSmoothSchematic f) (hfsep : IsSeparatedMap f)
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points)) (g : U ⟶ V) :
    ∃ (h : X.points ⊗ Δ[1] ⟶ X.points) (h₀ : ι₀ ≫ h = Hom.points (s ≫ f))
      (h₁ : ι₁ ≫ h = 𝟙 X.points) (m : ℕ) (K : Fin m → KoszulChart f s g) (r : ℕ)
      (wr : Fin r → DiscretePoint U.proj) (D : ProductDatum h₀ h₁ K)
      (Φ : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k),
      ι₀ ≫ Φ = SupportConditions.discretePoints k ∧
      ι₁ ≫ Φ = nerveMap (ULiftHom.down ⋙ SupportConditions.discreteModelFunctor k) ≫
        SupportConditions.modelPoints k ∧
      IsInvertibleTransformation Φ ∧
      (∀ j (d : (pointFibreProduct (Hom.points s) ((Hom.points g).app _ (wr j).pt) :
          SSet.{u + 1}) _⦋0⦌),
        Subsingleton (pointRing (animatedAlgebras.piZero k) X.proj d.1.1)) ∧
      IsJointlySurjective (animatedAlgebras.piZero k) U.proj
        (fun i : ULift.{u + 1} (Fin m ⊕ Fin r) ↦
          Sum.elim (fun i ↦ (K i).w) (fun j ↦ (wr j).pt) i.down) ∧
      Nonempty (SupportConditions.ProductLevels Φ D) := by
  obtain ⟨h, h₀, h₁, hh⟩ := exists_sectionHomotopy hs
  obtain ⟨m, K, r, wr, hK, -, hrest, hat⟩ :=
    exists_sectionChartAtlas (h₀ := h₀) (h₁ := h₁) hX hU huX huU hf hfsep hs hh g
  obtain ⟨D⟩ := exists_productDatum (isEquivalence_toAnimated k) hXa hVa hUa K hK
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := SupportConditions.exists_discreteComparison k
  exact ⟨h, h₀, h₁, m, K, r, wr, D, Φ, hΦ₀, hΦ₁, hΦ, hrest, hat.2,
    SupportConditions.exists_productLevels Φ hΦ₀ hΦ₁ hh D⟩

open SupportConditions in
set_option maxHeartbeats 800000 in
/-- **The inputs of generation.**  The stack of the section has an affine atlas, universal over
the product of the charts of an atlas of the target of the second map, with charts covering it at
which the values of the supported coherent sheaves generate. -/
theorem exists_generationInputs {X U V : Prestack k} [Quasicategory X.points]
    [Quasicategory V.points] [Quasicategory U.points]
    (hstacks : ∀ Z : Prestack k, Z = X ∨ Z = U ∨ Z = V → IsArtinStack Z ∧
      IsLocallyAlmostOfFiniteType Z ∧
        ∃ u : PUnit.{u + 2} → Z.points _⦋0⦌, IsSmoothAtlas Z u)
    (hX : IsSmoothStack X) (hU : IsSmoothStack U) {f : V ⟶ X} (hf : IsSmoothSchematic f)
    (hfsep : IsSeparatedMap f) {s : X ⟶ V}
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points))
    (g : U ⟶ V) {N : SupportCondition (fibreProduct s g)}
    (hN : IsConicalSupportCondition (fibreProduct s g) N) :
    ∃ (h : X.points ⊗ Δ[1] ⟶ X.points) (h₀ : ι₀ ≫ h = Hom.points (s ≫ f))
      (h₁ : ι₁ ≫ h = 𝟙 X.points) (m : ℕ) (K : Fin m → KoszulChart f s g)
      (D : ProductDatum h₀ h₁ K)
      (Φ : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k)
      (_ : ProductLevels Φ D)
      (u₀ : (smoothPoints (fibreProduct s g) : SSet.{u + 1}) _⦋0⦌)
      (bd : Edge D.w ((Hom.points (fibreProduct.snd s g)).app _
        ((dgPoints.point (fibreProduct s g)).app _ u₀.1)))
      (yc : ULift.{u + 1} (Fin m) → (smoothPoints (fibreProduct s g) : SSet.{u + 1}) _⦋0⦌)
      (fc : ∀ c, Edge u₀ (yc c))
      (φ : ∀ c, (algebraOf ((smoothPoints.algebra (fibreProduct s g)).app _ u₀)).1 ⟶
        (algebraOf ((smoothPoints.algebra (fibreProduct s g)).app _ (yc c))).1),
      IsStronglyInitial (underObjects.ofEdge (G := Hom.points (fibreProduct.snd s g)) bd) ∧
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
  obtain ⟨hXa, -, uX, huX⟩ := hstacks X (Or.inl rfl)
  obtain ⟨hUa, -, uU, huU⟩ := hstacks U (Or.inr (Or.inl rfl))
  obtain ⟨hVa, -, -⟩ := hstacks V (Or.inr (Or.inr rfl))
  have hA := isQuasiSmoothStack_of_section X U V hstacks hX hU f hf hfsep s hs g
    (fibreProduct s g) rfl
  obtain ⟨h, h₀, h₁, m, K, r, wr, D, Φ, hΦ₀, hΦ₁, hΦ, hrest, hjs, ⟨P⟩⟩ :=
    exists_productLevels_of_section hXa hVa hUa hX hU huX huU hf hfsep hs g
  obtain ⟨Lv, hd, hLv, H, hH₀, hH₁, hflat, hzero, R₀, φ₀, hφ₀, jW, hjW, b, hb, bd, hbd, a₁, ha₁,
    ha⟩ := P.exists_levelPackage (isEquivalence_toAnimated k)
      (hasPushouts_animatedAlgebras (isEquivalence_toAnimated k))
      (fun _ _ _ hφ _ hX hR ↦ (sections_clauses_of_conerve hX hφ hR).2.2.2.1) hΦ₁ hΦ
  obtain ⟨⟨d, hAd⟩, hsm⟩ := P.exists_isAdmissible_fibreNerve
  obtain ⟨u₀, yc, fc, φ, hu₀, hat, hφ, hcover, hgen⟩ :=
    exists_chartsGenerate_of_levels D wr hrest hjs hA hN hΦ₀ hΦ₁ hΦ P Lv hd hLv H hH₀ hH₁ hflat
      hzero hAd hsm φ₀ hφ₀ jW hjW hb hbd a₁ ha₁ ha
  obtain ⟨u₀, hu⟩ := u₀
  subst hu₀
  exact ⟨h, h₀, h₁, m, K, D, Φ, P, ⟨_, hu⟩, bd, yc, fc, φ, hbd, hat, hφ, hcover, hgen⟩

end LanglandsTheory.KoszulCharts

end
