import Canon.Lemmas.LanglandsTheory.UnitAssociative.SmallMoves
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SlotInjective
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepEndomorphisms
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.MoveValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TranslationClasses

/-!
# Moves of two steps at translation chains

Let a point of the space over the convolution of two steps have a chain under the translation
chain of cocharacters `l` with sum `ν`, compatibly with a point of the output under the translation
point of `ν`.  Then the move to the output is slot injective in degree `-⟨2ρ, ν⟩`, and the moves
at two such points with different cocharacters over one point of the output are jointly injective
there.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Lemma 5.3.6; Mirković and Vilonen (2007), Lemma 4.4.

## Main results

* `LanglandsTheory.UnitAssociative.restrictedMovesJointlyInjective_of_translation`: two points.
* `LanglandsTheory.UnitAssociative.isSlotInjective_move_of_translation`: one point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement CommDGAlgCat LanglandsSpectral
  LanglandsStatement.FactorisationOperation
open DerivedGeometry.Prestack (dgPoints dgPointsMap)
open DerivedGeometry.ClassicalPrestack (deRhamMap classicalPointAt classicalPoints)
open LanglandsTheory.Translations (stepsOperation translationPoint translationChain translationHom
  isHecke_outputPart)
open LanglandsTheory.Hecke (outputPart toOutputPart RootedFibre forgetObj forgetMap)

namespace LanglandsTheory

/-- An edge out of the image of a point has an arrow out of the image of its classical point. -/
theorem exists_edgeArrow {k : Type u} [CommRing k] {Y Z : ClassicalPrestack k}
    (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    {v : (dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints Z.deRham : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge ((dgPointsMap (deRhamMap G)).app _ v) y) :
    ∃ θ : G.obj (classicalPointAt v) ⟶ classicalPointAt y,
      (classicalPoints Z).app _ e.edge = ComposableArrows.mk₁ θ := by
  refine exists_eq_mk₁ _ ?_ ?_
  · refine congrArg (fun F : ComposableArrows Z.obj 0 => F.obj 0)
      ((SSet.δ_naturality_apply (classicalPoints Z) 1 e.edge).symm.trans
        ((congrArg _ e.src_eq).trans (congrArg (fun m => m.app (op ⦋0⦌) v)
          (ClassicalPrestack.dgPointsMap_classicalPoints G))))
  · exact congrArg (fun F : ComposableArrows Z.obj 0 => F.obj 0)
      ((SSet.δ_naturality_apply (classicalPoints Z) 0 e.edge).symm.trans (congrArg _ e.tgt_eq))

/-- Maps of objects over an operation without other endomorphisms lie over its identity. -/
theorem isHomLift_id_of_forall_eq_id {C B : Type*} [Category* C] [Category* B] {p : C ⥤ B}
    {ρ : B} (hρ : ∀ f : ρ ⟶ ρ, f = 𝟙 ρ) {a b : p.Fiber ρ} (φ : a.1 ⟶ b.1) :
    p.IsHomLift (𝟙 ρ) φ := by
  refine IsHomLift.of_fac' _ _ _ a.2 b.2 ?_
  rw [← hρ (eqToHom a.2.symm ≫ p.map φ ≫ eqToHom b.2)]
  simp

namespace UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ)

section Bridge

variable {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {v : (PuncturedDiscData.functionsFunctor.obj
    ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x) : Type u)ˣ}
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The morphism from the translation chain under the morphism of chains of an edge. -/
theorem exists_translationArrow {ν : Λ →+ ℤ} {l : Fin 2 → (Λ →+ ℤ)} (hl : ∑ a, l a = ν)
    {w a : RootedFibre k H X (outputPart (stepsOperation.{u} 1))}
    (hw : forgetObj w = translationPoint T v ν) (gy : w ⟶ a)
    {z : RootedFibre k H X (stepsOperation.{u} 1)}
    (θ : transportObj (RootedChainPoint.toBase k H X) hR (toOutputPart (stepsOperation 1)) z ⟶ a)
    {Yb Yy : RootedChainPoint.{u, u + 1} k H X} (fb : Yb ⟶ Yy) (φy : w.1 ⟶ Yy)
    (φb : (translationChain T v l).1 ⟶ Yb.chain)
    (hφb : translationHom T v l hl ≫
        eqToHom ((congrArg Subtype.val hw).symm) ≫ (RootedChainPoint.Hom.chain φy :) =
      φb ≫ (RootedChainPoint.Hom.chain fb :))
    (hYy : Yy = a.1) (hgy : gy.1 = φy ≫ eqToHom hYy)
    (h : ComposableArrows.mk₁ fb = ComposableArrows.mk₁ (transportHom
      (RootedChainPoint.toBase k H X) hR (toOutputPart (stepsOperation 1)) z ≫ θ.1)) :
    ∃ ψ : translationChain T v l ⟶ forgetObj z,
      translationHom T v l hl ≫ eqToHom (congrArg Subtype.val hw).symm ≫ (forgetMap gy).1 =
        ψ.1 ≫ Hecke.rootedTransportChain hR (toOutputPart (stepsOperation.{u} 1)) z ≫
          (forgetMap θ).1 := by
  subst hYy
  obtain rfl : Yb = z.1 :=
    congrArg (fun F : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1 => F.obj 0) h
  obtain rfl := (eq_of_heq (Functor.hcongr_hom h
    (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)) :)
  refine ⟨⟨φb, isHomLift_id_of_forall_eq_id (a := translationChain T v l) (b := forgetObj z)
    eq_id_stepsOperation φb⟩, ?_⟩
  have hg : gy.1 = φy := hgy.trans (Category.comp_id φy)
  refine Eq.trans ?_ (hφb.trans (congrArg (φb ≫ ·)
    ((RootedChainPoint.toChain k H X).map_comp _ _)))
  exact congrArg (fun m => translationHom T v l hl ≫ eqToHom _ ≫
    (RootedChainPoint.toChain k H X).map m) hg

end Bridge

variable
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

set_option maxHeartbeats 800000 in
/-- **The moves at two translation chains are jointly injective in degree `-⟨2ρ, ν⟩`.** -/
theorem restrictedMovesJointlyInjective_of_translation (hH : HopfAlgebra.IsReductive k H)
    (hFM : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = M)
    (hperverse : IsShiftedPerverse M hM) (hdelta : ∀ x, IsDeltaAtUnit T M hM x)
    (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    (hinert : ∀ (i : Fin 2) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
      ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
          (sectionAt F hF (inertChain.{u} i)))).indexHom j = {c} →
        ((levelEdgeMap ((inertMove i a ha).map
          (sectionAt F hF (inertChain.{u} i)))).maps j).IsQuasiIsoAt c)
    (hu : IsUniversalValue (isCorrespondenceSection_sectionAt F hF pairSteps.{u + 1})
      (pushHom (π := FactorisationOperad.toFinPtd.{u + 1}) (σ := pairSteps.{u + 1}) (0 : Fin 1))
      (𝟙 _))
    (hhalf : IsHalfTwisted (F.app (op ⦋0⦌) (ComposableArrows.mk₀ (steps.{u + 1} 2))))
    {R : CommAlgCat.{u} k} [IsDomain R] [Algebra.FiniteType k R] (hdim : ringKrullDim R ≤ 1)
    {x : testScheme R ⟶ X}
    {ϖ : discRing ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple}
    {v : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x) : Type u)ˣ}
    (hgen : ∀ i,
      pointDiscIdeal ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple i =
        Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).puncturedLabels).hom ϖ)
    {ν : Λ →+ ℤ} (hν : T.IsDominant ν) {l l' : Fin 2 → (Λ →+ ℤ)} (hl : ∑ a, l a = ν)
    (hl' : ∑ a, l' a = ν) (hne : l ≠ l')
    (w : RootedFibre k H X (outputPart (stepsOperation.{u} 1)))
    (hw : forgetObj w = translationPoint T v ν)
    {B : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hB : IsFieldAlgebra B)
    (b b' y : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (wb wb' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌)
    (hwb : algebrasOf wb = (DGAlgebra k).σ 0 (algebraVertex B))
    (hwb' : algebrasOf wb' = (DGAlgebra k).σ 0 (algebraVertex B))
    {Yb Yb' Yy : RootedChainPoint.{u, u + 1} k H X} (fb : Yb ⟶ Yy) (fb' : Yb' ⟶ Yy)
    (hfb : chainsOf wb = ComposableArrows.mk₁ fb) (hfb' : chainsOf wb' = ComposableArrows.mk₁ fb')
    (φy : w.1 ⟶ Yy) (φb : (translationChain T v l).1 ⟶ Yb.chain)
    (φb' : (translationChain T v l').1 ⟶ Yb'.chain)
    (hφb : translationHom T v l hl ≫
        eqToHom ((congrArg Subtype.val hw).symm) ≫ (RootedChainPoint.Hom.chain φy :) =
      φb ≫ (RootedChainPoint.Hom.chain fb :))
    (hφb' : translationHom T v l' hl' ≫
        eqToHom ((congrArg Subtype.val hw).symm) ≫ (RootedChainPoint.Hom.chain φy :) =
      φb' ≫ (RootedChainPoint.Hom.chain fb' :)) :
    RestrictedMovesJointlyInjective F hF pairSteps.{u + 1} (0 : Fin 1) b b' y wb wb'
      (-(ν T.twoRho)) := by
  refine restrictedMovesJointlyInjective_of_values (exists_isHomLift_of_leftFibrations hL)
    (@existsUnique_factor_of_leftFibrations _ _ _ _ _ hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) F hF hu ⟨(0 : Fin 2), rfl⟩ hB b b' y wb wb' hwb hwb' ?_
  intro m n d xT θ hx hθ hθp hd z z' yb e e' hz hz' hyb he he' _ _ _ hchain hchain' Tr Tr' hTr
    hTr' p p₁ o p' p₁' hp ho hp' ho' u u' huu
  subst hx
  obtain ⟨θe, hθe⟩ := exists_edgeArrow _ e
  obtain ⟨θe', hθe'⟩ := exists_edgeArrow _ e'
  have hc := hfb.symm.trans (hchain θe hθe)
  have hc' := hfb'.symm.trans (hchain' θe' hθe')
  have hYy : Yy = (classicalPointAt yb).1 :=
    congrArg (fun F : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1 => F.obj 1) hc
  let gy : w ⟶ classicalPointAt yb := ⟨φy ≫ eqToHom hYy,
    isHomLift_id_of_forall_eq_id eq_id_outputPart _⟩
  obtain ⟨ψ, hψ⟩ := exists_translationArrow T _ hl hw gy θe fb φy φb hφb hYy rfl hc
  obtain ⟨ψ', hψ'⟩ := exists_translationArrow T _ hl' hw gy θe' fb' φy φb' hφb' hYy rfl hc'
  have hinj : Function.Injective fun i => bif i then l' else l := by
    intro i j hij
    cases i <;> cases j
    exacts [rfl, absurd hij hne, absurd hij.symm hne, rfl]
  have key := injective_classes_of_translations T F hF (exists_isHomLift_of_leftFibrations hL)
    (@existsUnique_factor_of_leftFibrations _ _ _ _ _ hL) (leftFibrations_localPoints hL) hH
    hFM hperverse hdelta hinert hhalf hdim hgen hv hν (fun i => bif i then l' else l)
    (fun i => Bool.rec hl hl' i) hinj w hw d hd θ hθ hθp hB hyb gy
    (z := fun i => Bool.rec z z' i) (fun i => Bool.rec hz hz' i) (fun i => Bool.rec e e' i)
    (fun i => Bool.rec he he' i) (fun i => Bool.rec θe θe' i) (fun i => Bool.rec hθe hθe' i)
    (fun i => Bool.rec ψ ψ' i) (fun i => Bool.rec hψ hψ' i) (fun i => Bool.rec Tr Tr' i)
    (fun i => Bool.rec hTr hTr' i) (p := fun i => Bool.rec p p' i)
    (p₁ := fun i => Bool.rec p₁ p₁' i) (o := o) (fun i => Bool.rec hp hp' i)
    (fun i => Bool.rec ho ho' i)
  exact key.2 false true Bool.false_ne_true u u' huu

set_option maxHeartbeats 800000 in
/-- **The move at a translation chain is slot injective in degree `-⟨2ρ, ν⟩`.** -/
theorem isSlotInjective_move_of_translation (hH : HopfAlgebra.IsReductive k H)
    (hFM : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = M)
    (hperverse : IsShiftedPerverse M hM) (hdelta : ∀ x, IsDeltaAtUnit T M hM x)
    (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    (hinert : ∀ (i : Fin 2) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
      ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
          (sectionAt F hF (inertChain.{u} i)))).indexHom j = {c} →
        ((levelEdgeMap ((inertMove i a ha).map
          (sectionAt F hF (inertChain.{u} i)))).maps j).IsQuasiIsoAt c)
    (hu : IsUniversalValue (isCorrespondenceSection_sectionAt F hF pairSteps.{u + 1})
      (pushHom (π := FactorisationOperad.toFinPtd.{u + 1}) (σ := pairSteps.{u + 1}) (0 : Fin 1))
      (𝟙 _))
    (hhalf : IsHalfTwisted (F.app (op ⦋0⦌) (ComposableArrows.mk₀ (steps.{u + 1} 2))))
    {R : CommAlgCat.{u} k} [IsDomain R] [Algebra.FiniteType k R] (hdim : ringKrullDim R ≤ 1)
    {x : testScheme R ⟶ X}
    {ϖ : discRing ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple}
    {v : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x) : Type u)ˣ}
    (hgen : ∀ i,
      pointDiscIdeal ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple i =
        Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).puncturedLabels).hom ϖ)
    {ν : Λ →+ ℤ} (hν : T.IsDominant ν) {l : Fin 2 → (Λ →+ ℤ)} (hl : ∑ a, l a = ν)
    (w : RootedFibre k H X (outputPart (stepsOperation.{u} 1)))
    (hw : forgetObj w = translationPoint T v ν)
    {B : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hB : IsFieldAlgebra B)
    (c z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (hc : (spaceOperations k H X).app _ c = ComposableArrows.mk₀
      ((SubOperation.toOperation pairSteps).obj (partAtLevel FactorisationOperad.toFinPtd _
        (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (wc : SSet.Edge c z) (hwc : algebrasOf wc.edge = (DGAlgebra k).σ 0 (algebraVertex B))
    {C Z : RootedChainPoint.{u, u + 1} k H X} (n : C ⟶ Z)
    (hn : chainsOf wc.edge = ComposableArrows.mk₁ n)
    (hn' : Hecke.IsMapOver (RootedChainPoint.toBase k H X) (toOutputPart (stepsOperation 1)) n)
    (φz : w.1 ⟶ Z) (φc : (translationChain T v l).1 ⟶ C.chain)
    (hφc : translationHom T v l hl ≫
        eqToHom ((congrArg Subtype.val hw).symm) ≫ (RootedChainPoint.Hom.chain φz :) =
      φc ≫ (RootedChainPoint.Hom.chain n :)) :
    ∀ i e, ∑ a, e a = -(ν T.twoRho) →
      IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
        (0 : Fin 1) c hc).map (sectionAt F hF pairSteps.{u + 1}))) i e := by
  intro i e he
  refine isSlotInjective_move_of_values (exists_isHomLift_of_leftFibrations hL)
    (@existsUnique_factor_of_leftFibrations _ _ _ _ _ hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) F hF hu ⟨(0 : Fin 2), rfl⟩ hB c z wc.edge hwc wc.src_eq
    wc.tgt_eq ?_ hc ?_ i e he
  · obtain ⟨hC, hZ, hA, hmap⟩ := hn'
    refine (congrArg (fun m => m.app (op ⦋1⦌)
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ wc.edge))
      (show automorphicPoints.toChains k H X ≫
          smallNerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _) = _ by
        simpa using congrArg (· ≫ CartesianMonoidalCategory.fst _ _)
          (isPullback_localChains k H X).w)).symm.trans ?_
    refine (congrArg (· ⋙ RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _) hn).trans ?_
    exact ComposableArrows.ext₁ hC hZ (congrArg Prod.fst hmap)
  intro m n' d xT θ hx hθ hθp hd zc yb ε hzc hyb hε _ _ hchain Tr hTr p p₁ o hp ho u huu
  subst hx
  obtain ⟨θe, hθe⟩ := exists_edgeArrow _ ε
  have hc' := hn.symm.trans (hchain θe hθe)
  have hZ : Z = (classicalPointAt yb).1 :=
    congrArg (fun F : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1 => F.obj 1) hc'
  let gy : w ⟶ classicalPointAt yb := ⟨φz ≫ eqToHom hZ,
    isHomLift_id_of_forall_eq_id eq_id_outputPart _⟩
  obtain ⟨ψ, hψ⟩ := exists_translationArrow T _ hl hw gy θe n φz φc hφc hZ rfl hc'
  refine (injective_classes_of_translations T F hF (exists_isHomLift_of_leftFibrations hL)
    (@existsUnique_factor_of_leftFibrations _ _ _ _ _ hL) (leftFibrations_localPoints hL) hH hFM
    hperverse hdelta hinert hhalf hdim hgen hv hν (fun _ : Fin 1 => l) (fun _ => hl)
    (fun a b _ => Subsingleton.elim a b) w hw d hd θ hθ hθp hB hyb gy (z := fun _ => zc)
    (fun _ => hzc) (fun _ => ε) (fun _ => hε) (fun _ => θe) (fun _ => hθe) (fun _ => ψ)
    (fun _ => hψ) (fun _ => Tr) (fun _ => hTr) (p := fun _ => p) (p₁ := fun _ => p₁) (o := o)
    (fun _ => hp) (fun _ => ho)).1 (0 : Fin 1) (huu.trans ?_)
  exact ((congrArg _ (map_zero _)).trans (map_zero _)).symm

end UnitAssociative

end LanglandsTheory

end
