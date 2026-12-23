import Canon.Lemmas.LanglandsTheory.Family.Proofs.LocalUniversalEdges
import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.SliceSeparation
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.ClassifiedClasses
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.DescendedSlice
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceEdges
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceInstance
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceReading
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceValueBounds
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepLeafSigns
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TranslationStrata

/-!
# Classes of the product of two steps at translation sections

For a universal arrow out of the product of the values at two steps, the classes at field points
under the translation chains of cocharacters with sum `ν` inject, jointly, in degree `-⟨2ρ, ν⟩`,
into the classes at the common point under the translation point of `ν`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Lemma 5.3.6; Mirković and Vilonen (2007), Lemma 4.4.

## Main results

* `LanglandsTheory.injective_and_disjoint_of_descended`: the classes of a descended map;
* `LanglandsTheory.UnitAssociative.exists_sections_of_translationPoint`: the sections;
* `LanglandsTheory.UnitAssociative.injective_classes_of_translations`: the joint injectivity.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement CommDGAlgCat LanglandsSpectral
  LanglandsStatement.FactorisationOperation
open DerivedGeometry.Prestack (dgPoints dgPointsMap underlyingPullback qcohFamily sheafPullback
  qcohHo)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj)
open LanglandsTheory.Translations (stepsOperation stepSlice stepSliceParams translationPoint
  translationChain translationHom isHecke_outputPart)
open LanglandsTheory.Hecke (outputPart toOutputPart RootedFibre forgetObj forgetMap sliceForget
  chainBase_exists_lift chainBase_existsUnique_factor)

namespace LanglandsTheory

/-- Points of the de Rham prestack of a functor to sets joined by an edge over an identity of
algebras are equal. -/
theorem eq_of_vertical_edge {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ Type u}
    {x y : (Prestack.dgPoints (ClassicalPrestack.ofFunctor G).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge x y) (he : (Prestack.dgPoints.algebra _).app _ e.edge =
      (DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra _).app _ x)) : x = y := by
  let c := (ClassicalPrestack.classicalPoints (ClassicalPrestack.ofFunctor G)).app _ e.edge
  have hc : c = ComposableArrows.mk₁ (c.map' 0 1) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨h, hθ⟩ := map_eq_eqToHom_of_classical e he hc
  have key : ∀ {a b : G.Elements} (θ : a ⟶ b) (h : a.1 = b.1), θ.1 = eqToHom h → a = b := by
    rintro ⟨A, f⟩ ⟨B, g⟩ θ h hθ
    obtain rfl : A = B := h
    have hg := θ.2
    rw [hθ] at hg
    exact congrArg (Sigma.mk A) ((Functor.map_id_apply G A f).symm.trans hg)
  refine Types.ext_of_isPullback ((ClassicalPrestack.isPullback_classicalPoints _).map
    ((evaluation _ _).obj (op ⦋0⦌))) ?_ ?_
  · refine ComposableArrows.ext₀ ?_
    let s := ClassicalPrestack.classicalPoints (ClassicalPrestack.ofFunctor G)
    have h₁ : (s.app _ x).obj 0 = c.obj 0 := congrArg (fun z => z.obj 0)
      ((congrArg (s.app _) e.src_eq.symm).trans (SSet.δ_naturality_apply s 1 e.edge))
    have h₀ : (s.app _ y).obj 0 = c.obj 1 := congrArg (fun z => z.obj 0)
      ((congrArg (s.app _) e.tgt_eq.symm).trans (SSet.δ_naturality_apply s 0 e.edge))
    exact h₁.trans ((key (c.map' 0 1) h hθ).trans h₀.symm)
  · exact ((congrArg _ e.tgt_eq.symm).trans ((SSet.δ_naturality_apply _ 0 _).trans
      ((congrArg _ he).trans (SSet.δ_comp_σ_self_apply (S := DGAlgebra k) (i := (0 : Fin 1))
        _)))).symm

/-- A morphism over an identity of algebras of a prestack in groupoids is invertible. -/
theorem isIso_of_map_eq_eqToHom {k : Type u} [Field k] {V : ClassicalPrestack k} {a b : V.obj}
    (θ : a ⟶ b) (e : V.p.obj a = V.p.obj b) (hθ : V.p.map θ = eqToHom e) : IsIso θ := by
  obtain ⟨ω, ⟨hω', hω⟩, -⟩ := V.existsUnique_factor θ (𝟙 a) (eqToHom e.symm) (by
    rw [hθ, eqToHom_trans, V.p.map_id, eqToHom_refl])
  exact ⟨ω, hω, (V.existsUnique_factor θ θ (𝟙 _) (Category.comp_id _)).unique
    ⟨by rw [V.p.map_comp, hω', hθ, eqToHom_trans, eqToHom_refl],
      by rw [← Category.assoc, hω, Category.id_comp]⟩ ⟨V.p.map_id _, Category.comp_id _⟩⟩

/-- Under an injective sum of composites each composite is injective and no two meet off zero. -/
theorem injective_and_disjoint_of_injective_sum {ι : Type} [Fintype ι] {A A' : ι → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (A' i)] {B : Type u} [AddCommGroup B]
    (g : ∀ i, A' i →+ B) (f : ∀ i, A i →+ A' i)
    (h : Function.Injective fun x : ∀ i, A i => ∑ i, g i (f i (x i))) :
    (∀ i a a', g i (f i a) = g i (f i a') → a = a') ∧
      ∀ i j, i ≠ j → ∀ a b, g i (f i a) = g j (f j b) → a = 0 := by
  classical
  have hs : ∀ i a, ∑ j, g j (f j (Pi.single i a j)) = g i (f i a) := fun i a => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, map_zero])
      fun hi => absurd (Finset.mem_univ i) hi, Pi.single_eq_same]
  refine ⟨fun i a a' e => Pi.single_injective i (h ((hs i a).trans (e.trans (hs i a').symm))),
    fun i j hij a b e => ?_⟩
  have := congrFun (h ((hs i a).trans (e.trans (hs j b).symm))) i
  rwa [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this

/-- **Descended classes at several points.**  Where the classes of a descended map inject jointly
over the base, those of the map at the points over them are injective and meet only at zero. -/
theorem injective_and_disjoint_of_descended {k : Type u} [Field k] [CharZero k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {U V S₀ S Y B : Prestack k} {F : U ⟶ V}
    {t : S ⟶ U} {sm : S ⟶ S₀} {s : S₀ ⟶ V} {π : S₀ ⟶ B} {φ : S ⟶ Y} {π₀ : Y ⟶ B}
    {M : (Prestack.QCoh U : SSet.{u + 1}) _⦋0⦌} {N : (Prestack.QCoh V : SSet.{u + 1}) _⦋0⦌}
    (d : SSet.Edge M ((underlyingPullback F).app _ N))
    {N' : qcohHo.obj (op B)} {M₀ : qcohHo.obj (op Y)}
    (d₀ : SSet.Edge M₀.as.as ((underlyingPullback π₀).app _ N'.as.as))
    (ei : SSet.Edge ((underlyingPullback s).app _ N) ((underlyingPullback π).app _ N'.as.as))
    (je : SSet.Edge ((underlyingPullback t).app _ M) ((underlyingPullback φ).app _ M₀.as.as))
    (j : (SSet.hoObj ((underlyingPullback t).app _ M) :
        SSet.hoFunctor.obj (Prestack.QCoh S : SSet.{u + 1})) ≅
      SSet.hoObj ((underlyingPullback φ).app _ M₀.as.as))
    (hje : SSet.Truncated.HomotopyCategory.homMk je.toTruncated = j.hom)
    (g₁ : SSet.Edge ((underlyingPullback t).app _ ((underlyingPullback F).app _ N))
      ((underlyingPullback sm).app _ ((underlyingPullback s).app _ N)))
    (hg₁ : g₁.edge = (Prestack.QCoh S : SSet.{u + 1}).σ 0
      ((underlyingPullback t).app _ ((underlyingPullback F).app _ N)))
    (g₂ : SSet.Edge ((underlyingPullback φ).app _ ((underlyingPullback π₀).app _ N'.as.as))
      ((underlyingPullback sm).app _ ((underlyingPullback π).app _ N'.as.as)))
    (hg₂ : g₂.edge = (Prestack.QCoh S : SSet.{u + 1}).σ 0
      ((underlyingPullback φ).app _ ((underlyingPullback π₀).app _ N'.as.as)))
    (heq : SSet.Truncated.HomotopyCategory.homMk (d.map (underlyingPullback t)).toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk g₁.toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk (ei.map (underlyingPullback sm)).toTruncated =
      SSet.Truncated.HomotopyCategory.homMk je.toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk (d₀.map (underlyingPullback φ)).toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk g₂.toTruncated)
    {b : (dgPoints S₀ : SSet.{u + 1}) _⦋0⦌} {yb : (dgPoints V : SSet.{u + 1}) _⦋0⦌}
    {y₀ : (dgPoints B : SSet.{u + 1}) _⦋0⦌}
    (hb : (dgPoints.algebra S₀).app _ b = algebraVertex R)
    (hyb : (dgPoints.algebra V).app _ yb = algebraVertex R)
    (hy₀ : (dgPoints.algebra B).app _ y₀ = algebraVertex R)
    (hsb : (dgPointsMap s).app _ b = yb) (hπb : (dgPointsMap π).app _ b = y₀)
    {ι : Type} [Fintype ι] {v : ι → (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    {z : ι → (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hv : ∀ i, (dgPoints.algebra U).app _ (v i) = algebraVertex R)
    (hz : ∀ i, (dgPoints.algebra Y).app _ (z i) = algebraVertex R)
    {q : ι → (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hq : ∀ i, (dgPoints.algebra S).app _ (q i) = algebraVertex R)
    (c : ∀ i, SSet.Edge ((dgPointsMap sm).app _ (q i)) b)
    (hc : ∀ i, (dgPoints.algebra S₀).app _ (c i).edge = (DGAlgebra k).σ 0 (algebraVertex R))
    (hqv : ∀ i, (dgPointsMap t).app _ (q i) = v i) (hqz : ∀ i, (dgPointsMap φ).app _ (q i) = z i)
    (T : ∀ i, SSet.Edge (valueVertexAt (hv i) ((underlyingPullback F).app _ N))
      (valueVertexAt hyb N))
    (hT : ∀ i, (T i).edge = (qcohFamily V).app _
      ((dgPointsMap s).app _ (c i).edge, (Prestack.QCoh V : SSet.{u + 1}).σ 0 N))
    (T₀ : ∀ i, SSet.Edge (valueVertexAt (hz i) ((underlyingPullback π₀).app _ N'.as.as))
      (valueVertexAt hy₀ N'.as.as))
    (hT₀ : ∀ i, (T₀ i).edge = (qcohFamily B).app _
      ((dgPointsMap π).app _ (c i).edge, (Prestack.QCoh B : SSet.{u + 1}).σ 0 N'.as.as))
    {l : Fin (vertexTuple (valueVertexAt hyb N)).index.card}
    {l₀ : Fin (vertexTuple (valueVertexAt hy₀ N'.as.as)).index.card}
    {p : ∀ i, Fin (vertexTuple (valueVertexAt (hv i) M)).index.card}
    {p₁ : ∀ i, Fin (vertexTuple (valueVertexAt (hv i)
      ((underlyingPullback F).app _ N))).index.card}
    {a₀ : ∀ i, Fin (vertexTuple (valueVertexAt (hz i) M₀.as.as)).index.card}
    {b₀ : ∀ i, Fin (vertexTuple (valueVertexAt (hz i)
      ((underlyingPullback π₀).app _ N'.as.as))).index.card}
    (hd : ∀ i, Koszul.fibre (levelEdgeMap (valueEdgeAt (hv i) d)).indexHom (p₁ i) = {p i})
    (hTl : ∀ i, Koszul.fibre (levelEdgeMap (T i)).indexHom l = {p₁ i})
    (hd₀ : ∀ i, Koszul.fibre (levelEdgeMap (valueEdgeAt (hz i) d₀)).indexHom (b₀ i) = {a₀ i})
    (hTl₀ : ∀ i, Koszul.fibre (levelEdgeMap (T₀ i)).indexHom l₀ = {b₀ i}) {m : ℤ}
    (hsum : Function.Injective fun u : ∀ i,
        ((vertexTuple (valueVertexAt (hz i) M₀.as.as)).obj (a₀ i)).homology m =>
      ∑ i, unaryClass (levelEdgeMap (T₀ i)) l₀ (hTl₀ i) m
        (unaryClass (levelEdgeMap (valueEdgeAt (hz i) d₀)) (b₀ i) (hd₀ i) m (u i))) :
    let Φ := fun (i : ι) (u : ((vertexTuple (valueVertexAt (hv i) M)).obj (p i)).homology m) =>
      unaryClass (levelEdgeMap (T i)) l (hTl i) m
        (unaryClass (levelEdgeMap (valueEdgeAt (hv i) d)) (p₁ i) (hd i) m u)
    (∀ i, Function.Injective (Φ i)) ∧ ∀ i j, i ≠ j → ∀ u u', Φ i u = Φ j u' → u = 0 := by
  intro Φ
  obtain ⟨ε, hε⟩ := exists_classes_of_descended d d₀ ei je j hje g₁ hg₁ g₂ hg₂ heq hb hyb hy₀
    hsb hπb l l₀ m
  choose θ hθ hθε using fun i => hε (hv i) (hz i) (hq i) (c i) (hc i) (hqv i) (hqz i) (T i)
    (hT i) (T₀ i) (hT₀ i) (hd i) (hTl i) (hd₀ i) (hTl₀ i)
  have hΨ := injective_and_disjoint_of_injective_sum _ _ hsum
  exact ⟨fun i u u' h => hθ i (hΨ.1 i _ _
      ((hθε i u).symm.trans ((congrArg ε h).trans (hθε i u')))),
    fun i i' hii u u' h => hθ i ((hΨ.2 i i' hii _ _
      ((hθε i u).symm.trans ((congrArg ε h).trans (hθε i' u')))).trans (map_zero _).symm)⟩

namespace UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ)
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {ϖ : discRing ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple}
  {v : (PuncturedDiscData.functionsFunctor.obj
    ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x) : Type u)ˣ}

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The translation sections of the slice under a point that is a translation point. -/
theorem exists_sections_of_translationPoint
    (hgen : ∀ i,
      pointDiscIdeal ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple i =
      Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).puncturedLabels).hom ϖ)
    {ι : Type} {c : Λ →+ ℤ} (l : ι → Fin 2 → (Λ →+ ℤ)) (hl : ∀ i, ∑ a, l i a = c)
    (hinj : Function.Injective l) (t : Hecke.ChainFibre k H X (outputPart (stepsOperation 1)))
    (ht : t = translationPoint T v c) :
    ∃ G : ι → ((ClassicalPrestack.ofFunctor (coyoneda.obj (op t.1.algebra))).toBasedCategory ⥤ᵇ
        (stepSlice 1 t).toBasedCategory),
      (∀ i, (G i).comp (stepSliceParams 1 t) = BasedFunctor.id _) ∧
      (∀ i j, i ≠ j → ∀ a : (coyoneda.obj (op t.1.algebra)).Elements,
        Nontrivial (a.1 : Type u) → IsEmpty ((G i).obj a ⟶ (G j).obj a)) ∧
      ∀ i (q : (dgPoints (stepSlice 1 t).deRham : SSet.{u + 1}) _⦋0⦌)
        {z : (stepSlice 1 t).obj} (_ : ClassicalPrestack.classicalPointAt q = z)
        (ψ : translationChain T v (l i) ⟶ z.1),
        translationHom T v (l i) (hl i) ≫ eqToHom (congrArg Subtype.val ht).symm ≫ z.2.1 =
          ψ.1 ≫ transportHom (Hecke.chainBase k H X) Hecke.chainBase_exists_lift
            (toOutputPart (stepsOperation 1)) z.1 →
        ∃ e : SSet.Edge q ((dgPointsMap (deRhamMap (G i))).app _
            ((dgPointsMap (deRhamMap (stepSliceParams 1 t))).app _ q)),
          (dgPoints.algebra (stepSlice 1 t).deRham).app _ e.edge =
            (DGAlgebra k).σ 0 ((dgPoints.algebra (stepSlice 1 t).deRham).app _ q) := by
  subst ht
  have hv' : (Translations.stepsUnit (p := 1) v).val = v.val := by
    have e : (Translations.offHom (isHecke_outputPart 1)
        (Translations.isHecke_stepsOperation 1) (𝟙 R)
        (Translations.eq_testHom_id_comp (x := x)) : _ ⟶
          (Translations.offNode (isHecke_outputPart 1)).disc fun _ => x) = 𝟙 _ :=
      PuncturedDiscData.Hom.ext rfl
    exact (congrArg (fun f => (PuncturedDiscData.functionsFunctor.map f).hom v.val) e).trans
      (congrArg (fun f => f.hom v.val) (PuncturedDiscData.functionsFunctor.map_id _))
  exact (Translations.exists_separated_translationSections (p := 1) (P := T) (v := v) hgen
      (hv'.trans hv) l hl hinj).elim
    fun G h => ⟨G, h.1, h.2.2.1, fun i q z hz ψ hψ => h.2.2.2 i q hz ψ
      ((congrArg (translationHom T v (l i) (hl i) ≫ ·) (Category.id_comp z.2.1)).symm.trans hψ)⟩

variable
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hW : SSet.leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))

set_option maxHeartbeats 2000000 in
/-- **The classes at translation sections inject jointly in degree `-⟨2ρ, ν⟩`.** -/
theorem injective_classes_of_translations (hH : HopfAlgebra.IsReductive k H)
    (hFM : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = M)
    (hperverse : IsShiftedPerverse M hM) (hdelta : ∀ x, IsDeltaAtUnit T M hM x)
    (hinert : ∀ (i : Fin 2) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
      ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
          (sectionAt F hF (inertChain.{u} i)))).indexHom j = {c} →
        ((levelEdgeMap ((inertMove i a ha).map
          (sectionAt F hF (inertChain.{u} i)))).maps j).IsQuasiIsoAt c)
    (hhalf : IsHalfTwisted (F.app (op ⦋0⦌) (ComposableArrows.mk₀ (steps.{u + 1} 2))))
    [IsDomain R] [Algebra.FiniteType k R] (hdim : ringKrullDim R ≤ 1)
    (hgen : ∀ i,
      pointDiscIdeal ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple i =
      Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).puncturedLabels).hom ϖ)
    {ν : Λ →+ ℤ} (hν : T.IsDominant ν)
    {ι : Type} [Fintype ι] (l : ι → Fin 2 → (Λ →+ ℤ)) (hl : ∀ i, ∑ a, l i a = ν)
    (hinj : Function.Injective l)
    (w : RootedFibre k H X (outputPart (stepsOperation.{u} 1)))
    (hw : forgetObj w = translationPoint T v ν)
    {m : (Prestack.QCoh (ClassicalPrestack.deRham (operationFibre (RootedChainPoint.toBase k H X)
      hR hR' (stepsOperation.{u} 1))) : SSet.{u + 1}) _⦋0⦌}
    {n : (Prestack.QCoh (ClassicalPrestack.deRham (operationFibre (RootedChainPoint.toBase k H X)
      hR hR' (outputPart (stepsOperation.{u} 1)))) : SSet.{u + 1}) _⦋0⦌}
    (d : SSet.Edge m ((underlyingPullback (deRhamMap (operationTransport
      (RootedChainPoint.toBase k H X) hR hR' (toOutputPart (stepsOperation.{u} 1))))).app _ n))
    (hd : (sheafPullback (deRhamMap (operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation.{u} 1))))).IsUniversalArrowTo
        (N := SSet.Truncated.HomotopyCategory.mk n)
        (SSet.Truncated.HomotopyCategory.homMk d.toTruncated))
    (θ : SSet.Edge (startTuple hR hR' (isPullback_localChains k H X) hW
      (isCorrespondenceSection_sectionAt F hF pairSteps.{u + 1}) (0 : Fin 1)) m.1)
    (hθ : IsCoCartesianEdge (Prestack.qcohProj _) θ.edge)
    (hθp : (Prestack.qcohProj _).app _ θ.edge = ComposableArrows.mk₁
      ((SubOperation.toFinPtd pairSteps.{u + 1}).map
        (pushHom (π := FactorisationOperad.toFinPtd) (σ := pairSteps.{u + 1}) (0 : Fin 1))))
    {B : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hB : IsFieldAlgebra B)
    {yb : (dgPoints (ClassicalPrestack.deRham (operationFibre (RootedChainPoint.toBase k H X)
      hR hR' (outputPart (stepsOperation.{u} 1)))) : SSet.{u + 1}) _⦋0⦌}
    (hyb : (dgPoints.algebra _).app _ yb = algebraVertex B)
    (gy : w ⟶ ClassicalPrestack.classicalPointAt yb)
    {z : ι → (dgPoints (ClassicalPrestack.deRham (operationFibre (RootedChainPoint.toBase k H X)
      hR hR' (stepsOperation.{u} 1))) : SSet.{u + 1}) _⦋0⦌}
    (hz : ∀ i, (dgPoints.algebra _).app _ (z i) = algebraVertex B)
    (e : ∀ i, SSet.Edge ((dgPointsMap (deRhamMap (operationTransport
      (RootedChainPoint.toBase k H X) hR hR' (toOutputPart (stepsOperation.{u} 1))))).app _ (z i))
        yb)
    (he : ∀ i, (dgPoints.algebra _).app _ (e i).edge = (DGAlgebra k).σ 0 (algebraVertex B))
    (θe : ∀ i, (operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation.{u} 1))).obj (ClassicalPrestack.classicalPointAt (z i)) ⟶
        ClassicalPrestack.classicalPointAt yb)
    (hθe : ∀ i, (ClassicalPrestack.classicalPoints _).app _ (e i).edge =
      ComposableArrows.mk₁ (θe i))
    (ψ : ∀ i, translationChain T v (l i) ⟶ forgetObj (ClassicalPrestack.classicalPointAt (z i)))
    (hψ : ∀ i, translationHom T v (l i) (hl i) ≫ eqToHom (congrArg Subtype.val hw).symm ≫
        (forgetMap gy).1 =
      (ψ i).1 ≫ Hecke.rootedTransportChain hR (toOutputPart (stepsOperation.{u} 1))
          (ClassicalPrestack.classicalPointAt (z i)) ≫ (forgetMap (θe i)).1)
    (Tr : ∀ i, SSet.Edge (valueVertexAt (hz i) ((underlyingPullback (deRhamMap (operationTransport
      (RootedChainPoint.toBase k H X) hR hR' (toOutputPart (stepsOperation.{u} 1))))).app _ n))
        (valueVertexAt hyb n))
    (hTr : ∀ i, (Tr i).edge = (qcohFamily (ClassicalPrestack.deRham (operationFibre
      (RootedChainPoint.toBase k H X) hR hR' (outputPart (stepsOperation.{u} 1))))).app _
        ((e i).edge, (Prestack.QCoh (ClassicalPrestack.deRham (operationFibre
          (RootedChainPoint.toBase k H X) hR hR' (outputPart (stepsOperation.{u} 1)))) :
            SSet.{u + 1}).σ 0 n))
    {p : ∀ i, Fin (vertexTuple (valueVertexAt (hz i) m)).index.card}
    {p₁ : ∀ i, Fin (vertexTuple (valueVertexAt (hz i) ((underlyingPullback (deRhamMap
      (operationTransport (RootedChainPoint.toBase k H X) hR hR'
        (toOutputPart (stepsOperation.{u} 1))))).app _ n))).index.card}
    {o : Fin (vertexTuple (valueVertexAt hyb n)).index.card}
    (hp : ∀ i, Koszul.fibre (levelEdgeMap (valueEdgeAt (hz i) d)).indexHom (p₁ i) = {p i})
    (ho : ∀ i, Koszul.fibre (levelEdgeMap (Tr i)).indexHom o = {p₁ i}) :
    let Φ := fun (i : ι)
        (u : ((vertexTuple (valueVertexAt (hz i) m)).obj (p i)).homology (-(ν T.twoRho))) =>
      unaryClass (levelEdgeMap (Tr i)) o (ho i) (-(ν T.twoRho))
        (unaryClass (levelEdgeMap (valueEdgeAt (hz i) d)) (p₁ i) (hp i) (-(ν T.twoRho)) u)
    (∀ i, Function.Injective (Φ i)) ∧ ∀ i j, i ≠ j → ∀ u u', Φ i u = Φ j u' → u = 0 := by
  intro Φ
  classical
  have hinv := fun P D => invertible_runDet_chainPoint (X := X) hH P D
  have hpush := fun {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E) => exists_runPushMap hH f h
  have hmul := fun (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) => RunMul.exists_bijective_runCompositeMap hH P h
  have hcomp := fun {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃} =>
      @isRunComposite_of_isRunPushed k H _ _ _ _ _ _ _ X _ hH _ _ f _ _ _ _ _ _ h₁ h₂ h₃ h h'
        x₁ x₂ x₃ y₁ y₂ y₃
  have hc := isPullback_localChains k H X
  have hA : w.1.chain.algebra = R := congrArg (fun z => z.1.algebra) hw
  have hdom : IsDomain w.1.chain.algebra := hA ▸ ‹IsDomain R›
  have hft : Algebra.FiniteType k w.1.chain.algebra := hA ▸ ‹Algebra.FiniteType k R›
  have hdim' : ringKrullDim w.1.chain.algebra ≤ 1 := hA ▸ hdim
  have hs := isCorrespondenceSection_sectionAt F hF pairSteps.{u + 1}
  have hx : IsHalfTwisted ((localHeckeSheaves k H X).δ 1
      ⟨pairSteps.{u + 1}, sectionAt F hF pairSteps.{u + 1}, hs⟩) := by
    obtain ⟨σ, hσ⟩ : ∃ σ, ((nerve FactorisationOperad.{u + 1}).δ 1 pairSteps.{u + 1} :
        (nerve FactorisationOperad.{u + 1}) _⦋0⦌) = σ ∧
          σ = ComposableArrows.mk₀ (steps.{u + 1} 2) := ⟨_, rfl, ComposableArrows.ext₀ rfl⟩
    have h : (localHeckeSheaves k H X).δ 1
        ⟨pairSteps.{u + 1}, sectionAt F hF pairSteps.{u + 1}, hs⟩ =
          F.app (op ⦋0⦌) (ComposableArrows.mk₀ (steps.{u + 1} 2)) :=
      (congrArg ((localHeckeSheaves k H X).δ 1)
        (exists_sectionAt F hF pairSteps.{u + 1}).choose_spec).symm.trans
          ((SSet.δ_naturality_apply F 1 _).symm.trans (congrArg _ (hσ.1.trans hσ.2)))
    exact h.symm ▸ hhalf
  -- the arrow descended to the slice of chains
  let W := stepSlice 1 (forgetObj w)
  let Tr' := operationTransport (RootedChainPoint.toBase k H X) hR @hR'
    (toOutputPart (stepsOperation.{u} 1))
  choose N' i₀ M₀ j₀ η₀ hη₀ hE using exists_descended_stepSlice hH hinv hpush hR @hR' hmul hcomp w
    hft (by infer_instance) hd (hoCentre_stepCentre_app_eq_id hR @hR' chainBase_exists_lift
      chainBase_existsUnique_factor hinv hpush hmul hcomp hc hW w hs hx θ hθ hθp)
  let sm := deRhamMap (sliceMap Tr' w)
  let tt := deRhamMap (elementsProj (operationFibre (RootedChainPoint.toBase k H X) hR @hR'
    (stepsOperation.{u} 1)) (Tr'.toFunctor ⋙ coyoneda.obj (op w)))
  let ss := deRhamMap (elementsProj (operationFibre (RootedChainPoint.toBase k H X) hR @hR'
    (outputPart (stepsOperation.{u} 1))) (coyoneda.obj (op w)))
  let S₀ := sliceToPoints (V := operationFibre (RootedChainPoint.toBase k H X) hR @hR'
    (outputPart (stepsOperation.{u} 1))) w
  let π := deRhamMap S₀ ≫
    (functorDeRham k).map (coyonedaIsoSchemePoints w.1.chain.algebra).hom
  let Sf := sliceForget hR @hR' chainBase_exists_lift chainBase_existsUnique_factor
    (toOutputPart (stepsOperation.{u} 1)) w
  let P := stepSliceParams 1 (forgetObj w)
  let π₀ := classifiedProjection P
  have := Prestack.quasicategory_qcoh W.deRham
  choose d₀ hd₀ using InfinityCat.TwoCells.exists_homMk_eq η₀
  have := Prestack.quasicategory_qcoh (sliceTotal Tr' w).deRham
  have := Prestack.quasicategory_qcoh (sliceBase (V := operationFibre
    (RootedChainPoint.toBase k H X) hR @hR' (outputPart (stepsOperation.{u} 1))) w).deRham
  choose ei je g₁ g₂ hje hg₁ hg₂ heq using exists_edges_of_map_eq (underlyingPullback tt)
    (underlyingPullback sm) (underlyingPullback (deRhamMap Sf)) d i₀ j₀ d₀ _ _
    (hd₀.symm ▸ hE)
  -- the sections and the classification of the slice
  choose G hG hne hedge using exists_sections_of_translationPoint T hgen hv l hl hinj
    (forgetObj w) hw
  choose Fc πc cc D κ qq hcc hP hiso hsurj hκ hqq hqκ using
    Translations.exists_stepSlice_classification hH 1 (forgetObj w)
  -- the point of the slice base
  choose bq hbq hgb using exists_dgPoint_lift (elementsProj (operationFibre
    (RootedChainPoint.toBase k H X) hR @hR' (outputPart (stepsOperation.{u} 1)))
      (coyoneda.obj (op w))) yb
    (w := (⟨ClassicalPrestack.classicalPointAt yb, gy⟩ : (coyoneda.obj (op w)).Elements)) rfl
  have hb : (dgPoints.algebra _).app _ bq = algebraVertex B :=
    (algebra_dgPointsMap _ bq).symm.trans ((congrArg _ hbq).trans hyb)
  let y₀ := (dgPointsMap π).app _ bq
  have hy₀ : (dgPoints.algebra _).app _ y₀ = algebraVertex B :=
    (algebra_dgPointsMap π bq).trans hb
  choose q g' hq hqc hg' hqa cq hcqa hcq using fun i => exists_slicePoint_edge Tr' hbq hgb (e i)
    ((he i).trans (congrArg _ (hz i).symm)) (hθe i)
  have hqB : ∀ i, (dgPoints.algebra _).app _ (q i) = algebraVertex B :=
    fun i => (hqa i).trans (hz i)
  let z' := fun i => (dgPointsMap (deRhamMap Sf)).app _ (q i)
  have hz' : ∀ i, (dgPoints.algebra W.deRham).app _ (z' i) = algebraVertex B :=
    fun i => (algebra_dgPointsMap _ (q i)).trans (hqB i)
  have hcB : ∀ i, (dgPoints.algebra _).app _ (cq i).edge = (DGAlgebra k).σ 0 (algebraVertex B) :=
    fun i => (hcqa i).trans (congrArg _ (hz i))
  -- the points of the slice lie at one parameter
  have hSq : ∀ i, (dgPointsMap (deRhamMap S₀)).app _ bq =
      (dgPointsMap (deRhamMap S₀)).app _ ((dgPointsMap sm).app _ (q i)) := fun i => by
    refine (eq_of_vertical_edge ((cq i).map (dgPointsMap (deRhamMap S₀))) ?_).symm
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.dgPointsMap_algebra (deRhamMap S₀)) (op ⦋1⦌)) (cq i).edge).trans
        ((hcB i).trans (congrArg _ ?_))
    exact ((algebra_dgPointsMap _ _).trans ((algebra_dgPointsMap _ _).trans (hqB i))).symm
  have hsq : ∀ i, (dgPointsMap π).app _ ((dgPointsMap sm).app _ (q i)) =
      (dgPointsMap π₀).app _ (z' i) := fun i => by
    have h := congrArg (fun f => (dgPointsMap f).app (op ⦋0⦌) (q i))
      (deRhamMap_sliceMap_comp_pointsDeRham hR @hR' chainBase_exists_lift
        chainBase_existsUnique_factor (toOutputPart (stepsOperation.{u} 1)) w)
    simp only [DerivedGeometry.Prestack.dgPointsMap_comp] at h
    exact h
  have hy₀' : ∀ i, y₀ = (dgPointsMap π₀).app _ (z' i) := fun i => by
    refine Eq.trans ?_ (hsq i)
    refine (congrArg (fun f => f.app (op ⦋0⦌) bq) (Prestack.dgPointsMap_comp _ _)).trans
      (Eq.trans ?_ (congrArg (fun f => f.app (op ⦋0⦌) ((dgPointsMap sm).app _ (q i)))
        (Prestack.dgPointsMap_comp _ _)).symm)
    exact congrArg (fun x => (dgPointsMap ((functorDeRham k).map
      (coyonedaIsoSchemePoints w.1.chain.algebra).hom)).app (op ⦋0⦌) x) (hSq i)
  -- they are joined to the sections
  have hsec : ∀ i, ∃ c' : SSet.Edge (z' i) ((dgPointsMap (classifiedSection (G i))).app _ y₀),
      (dgPoints.algebra W.deRham).app _ c'.edge = (DGAlgebra k).σ 0 (algebraVertex B) := fun i => by
    have hzc : ClassicalPrestack.classicalPointAt (z' i) = Sf.obj
        (⟨ClassicalPrestack.classicalPointAt (z i), g' i⟩ :
          (Tr'.toFunctor ⋙ coyoneda.obj (op w)).Elements) :=
      (classicalPointAt_dgPointsMap Sf (q i)).trans (congrArg Sf.obj (hqc i))
    obtain ⟨h, hθ'⟩ := map_eq_eqToHom_of_classical (e i) ((he i).trans
      (congrArg _ ((algebra_dgPointsMap _ (z i)).trans (hz i)).symm)) (hθe i)
    obtain ⟨inv, hi, hi'⟩ := (isIso_of_map_eq_eqToHom (θe i) h hθ').out
    have : IsIso (forgetMap (θe i)).1 := ⟨(RootedChainPoint.toChain k H X).map inv.1,
      ((RootedChainPoint.toChain k H X).map_comp (θe i).1 inv.1).symm.trans
        ((congrArg (fun f => (RootedChainPoint.toChain k H X).map f.1) hi).trans
          ((RootedChainPoint.toChain k H X).map_id _)),
      ((RootedChainPoint.toChain k H X).map_comp inv.1 (θe i).1).symm.trans
        ((congrArg (fun f => (RootedChainPoint.toChain k H X).map f.1) hi').trans
          ((RootedChainPoint.toChain k H X).map_id _))⟩
    have hgy : (forgetMap gy).1 = (forgetMap (g' i)).1 ≫ (forgetMap (θe i)).1 :=
      (congrArg (fun f => (forgetMap f).1) (hg' i).symm).trans
        ((RootedChainPoint.toChain k H X).map_comp (g' i).1 (θe i).1)
    have hcan : translationHom T v (l i) (hl i) ≫ eqToHom (congrArg Subtype.val hw).symm ≫
        (forgetMap (g' i)).1 = (ψ i).1 ≫ Hecke.rootedTransportChain hR
          (toOutputPart (stepsOperation.{u} 1)) (ClassicalPrestack.classicalPointAt (z i)) := by
      refine (cancel_mono (forgetMap (θe i)).1).1 ?_
      exact ((Category.assoc _ _ _).trans (congrArg (translationHom T v (l i) (hl i) ≫ ·)
        (Category.assoc _ _ _))).trans (((congrArg (fun f => translationHom T v (l i) (hl i) ≫
          eqToHom (congrArg Subtype.val hw).symm ≫ f) hgy).symm.trans (hψ i)).trans
            (Category.assoc _ _ _).symm)
    obtain ⟨c, hc'⟩ := hedge i (z' i) hzc (ψ i) (by
      let ι' := (Hecke.forgetTransportIso hR chainBase_exists_lift chainBase_existsUnique_factor
        (toOutputPart (stepsOperation.{u} 1)) (ClassicalPrestack.classicalPointAt (z i))).hom.1
      refine Eq.trans ?_ (congrArg ((ψ i).1 ≫ ·) (Hecke.transportHom_comp_forgetTransportIso hR
        chainBase_exists_lift chainBase_existsUnique_factor _
          (ClassicalPrestack.classicalPointAt (z i))))
      refine Eq.trans ?_ ((congrArg (· ≫ ι') hcan).trans (Category.assoc _ _ _))
      exact ((Category.assoc _ _ _).trans (congrArg (translationHom T v (l i) (hl i) ≫ ·)
        (Category.assoc _ _ _))).symm)
    have hy : (dgPointsMap (classifiedSection (G i))).app _ y₀ =
        (dgPointsMap (deRhamMap (G i))).app _ ((dgPointsMap (deRhamMap P)).app _ (z' i)) := by
      have hcancel : π₀ ≫ classifiedSection (G i) = deRhamMap P ≫ deRhamMap (G i) :=
        (Category.assoc _ _ _).trans (congrArg (deRhamMap P ≫ ·)
          (((functorDeRham k).mapIso (coyonedaIsoSchemePoints _)).hom_inv_id_assoc _))
      rw [hy₀' i]
      refine (congrArg (fun f => f.app (op ⦋0⦌) (z' i)) (Prestack.dgPointsMap_comp π₀
        (classifiedSection (G i)))).symm.trans ?_
      rw [hcancel, Prestack.dgPointsMap_comp]
      rfl
    exact ⟨SSet.Edge.mk c.edge c.src_eq (c.tgt_eq.trans hy.symm),
      hc'.trans (congrArg _ (hz' i))⟩
  choose c' hc' using hsec
  let f := fun i => SSet.Edge.mk (X := (dgPoints
      ((DerivedGeometry.Prestack.schemeDeRham k).obj ((algSpec (CommRingCat.of k)).obj
        (op w.1.chain.algebra))) : SSet.{u + 1}))
    ((dgPointsMap π).app _ (cq i).edge) (((cq i).map (dgPointsMap π)).src_eq.trans (hsq i))
    ((cq i).map (dgPointsMap π)).tgt_eq
  have hf : ∀ i, (dgPoints.algebra _).app _ (f i).edge = (DGAlgebra k).σ 0 (algebraVertex B) :=
    fun i => (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.dgPointsMap_algebra π) (op ⦋1⦌)) (cq i).edge).trans (hcB i)
  choose L hL _ _ using fun i => exists_imageTransport (hz' i) π₀ hy₀ (f i) (hf i)
  -- strata
  have hfam := exists_strata_of_translation hH T hR @hR' hinv hpush hmul hcomp hgen hv hν w hw
    (M := M₀) (fun z => ∀ i (w' : (ClassicalPrestack.ofFunctor
      (coyoneda.obj (op (forgetObj w).1.algebra))).obj), IsField w'.1 →
        IsEmpty ((G i).obj w' ⟶ z))
    (fun l' hl' z₁ _ K _ _ _ z₂ j' e' hs' _ R' y hy hRf hyz n' hn =>
      forall_homologyVanishes_of_sliceSteps hR @hR' hc hW hH F hF hFM hinert hperverse hdelta w θ
        hθp hθ j₀ hl' j' ((CommAlgCat.algEquivOfIso e').toMulEquiv.isField (Field.toIsField K))
        (fun i => (hs' i).imp fun G' h => ⟨h.1, h.2.1⟩) hRf hy hyz hn)
  -- the classes
  let o₁ := fun i => Classical.choice (nonempty_position (hz' i) M₀.as.as)
  let o₂ := fun i => Classical.choice
    (nonempty_position (hz' i) ((underlyingPullback π₀).app _ N'.as.as))
  let o₀ := Classical.choice (nonempty_position hy₀ N'.as.as)
  have hfd := fun i => fibre_valueEdgeAt (hz' i) d₀ (o₁ i) (o₂ i)
  have hfL := fun i => fibre_levelEdgeMap_qcohFamily (L i N'.as.as) (hL i _) (o₂ i) o₀
  have hsum := injective_sum_classes_of_classified P hcc hP hiso hsurj hft hκ qq hqq hqκ G hG
    (v := M₀.as.as) (n := N'.as.as)
    (fun i j hij r => hne i j hij _ (inferInstanceAs (Nontrivial k))) hdim' d₀ (hd₀.symm ▸ hη₀)
    hfam hy₀ hB hz' c' hc' f hf (fun i => L i N'.as.as) (fun i => hL i _) hfd hfL
  exact injective_and_disjoint_of_descended (R := B) (F := deRhamMap Tr') (t := tt) (sm := sm)
    (s := ss) (π := π) (φ := deRhamMap Sf) (π₀ := π₀) d (N' := N') (M₀ := M₀) d₀ ei je j₀ hje g₁
    hg₁ g₂ hg₂ heq hb hyb hy₀ hbq rfl hz hz' hqB cq hcB hq (fun i => rfl) Tr
    (fun i => (hTr i).trans (congrArg (fun x => (qcohFamily _).app _ (x, _)) (hcq i).symm))
    (fun i => L i N'.as.as) (fun i => hL i _) hp ho hfd hfL hsum

end UnitAssociative

end LanglandsTheory

end
