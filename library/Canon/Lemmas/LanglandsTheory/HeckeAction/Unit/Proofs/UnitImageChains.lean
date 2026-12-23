import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ColourSupport
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.TrivialRestriction

/-!
# The images of the chains along the projection have trivial modification on the disc

The point of the colour under a chain along the projection is carried from the chain with the
trivial modification along the map to the colour.  So all trivialisations of its chain on the disc
extend over the points.

See more: Gaitsgory, geometric Langlands outline for GL₂, spherical unit.

## Main results

* `LanglandsTheory.exists_unitImageHom`
* `LanglandsTheory.mem_unitLocus_of_unitImage`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands CartesianMonoidalCategory
  LanglandsStatement SSet LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} (n : ℕ)

section Proper

variable [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

omit [CharZero k] in
/-- The chains on the curve that are trivial modifications have trivial modification. -/
theorem hasTrivialModification_modifiedObj {a : ForgetChain χ hχ n}
    {A : RootedGlobalChain.{u, u + 1} L} (h : ForgetChain.modifiedObj a = .left A) :
    UnitLocus.HasTrivialModification A.chain := by
  obtain ⟨a, A₀ | P, e⟩ := a
  · cases h
    refine UnitLocus.cutsAgree_changed A₀.chain _ _ _ ?_ _
    exact (GlobalNode.ext rfl rfl : _ = (ForgetChain.actionReading e).node _).le
  · cases h

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The point of the colour under a chain along the projection. -/
abbrev unitImage :
    (dgPoints (chainPrestack χ hχ hG (droppedOperation.{u} n)).deRham : SSet.{u + 1}) ⟶
      (unitSingle.{u + 1} n).colourPoints (globalOperations χ hχ) :=
  (operationSpaceIso χ hχ hG (droppedOperation.{u} n)).hom ≫
    (unitSingle.{u + 1} n).unitMap (leftFibrations_globalOperations χ hχ hG) (unitPoints χ hχ n)
      (unitPoints_operations χ hχ n) (unitPoints_algebras χ hχ n)

omit [CharZero k] in
/-- **The chain of the image receives a trivial modification over the map to the colour.** -/
theorem exists_unitImageHom
    (y : (dgPoints (chainPrestack χ hχ hG (droppedOperation.{u} n)).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ (a : ForgetChain χ hχ n) (c₁ : HeckeChain χ hχ)
      (m : ForgetChain.modifiedObj a ⟶ c₁),
      ((HeckeChain.toBase χ hχ).obj (ForgetChain.modifiedObj a)).1 = actedOperation.{u} n ∧
      c₁ = (show ComposableArrows (HeckeChain χ hχ) 0 from
        (pullback.snd _ _ ≫ pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) ≫
          globalAutomorphicPoints.toChains χ hχ).app (op ⦋0⦌)
            ((unitImage n χ hχ hG).app _ y)).obj 0 ∧
      HEq ((HeckeChain.toBase χ hχ).map m).1 (toColourOperation.{u} n) := by
  let I := unitSingle.{u + 1} n
  let hW := leftFibrations_globalOperations χ hχ hG
  let carry := I.carry hW (unitPoints χ hχ n) (unitPoints_operations χ hχ n)
    (unitPoints_algebras χ hχ n)
  let K := pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) ≫
    globalAutomorphicPoints.toChains χ hχ
  let q := (operationSpaceIso χ hχ hG (droppedOperation.{u} n)).hom.app _ y
  let S : (I.dropFibre (globalOperations χ hχ) ⊗ (Δ[1] : SSet.{u + 1})) _⦋1⦌ :=
    ((I.dropFibre (globalOperations χ hχ)).σ 0 q, SSet.yonedaEquiv (𝟙 Δ[1]))
  let w := carry.app (op ⦋1⦌) S
  let E : ComposableArrows (HeckeChain χ hχ) 1 := K.app (op ⦋1⦌) w
  let a : ForgetChain χ hχ n := ((forgetChains χ hχ n).app (op ⦋0⦌) (I.dropInclusion.app _ q) :
    ComposableArrows (ForgetChain χ hχ n) 0).obj 0
  have hS₁ : (I.dropFibre (globalOperations χ hχ) ⊗ (Δ[1] : SSet.{u + 1})).δ 1 S =
      ι₀.app (op ⦋0⦌) q := by
    refine Prod.ext (SSet.δ_comp_σ_succ_apply (S := I.dropFibre _) (n := 0) 0 q)
      (SSet.stdSimplex.ext _ _ fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have hS₀ : (I.dropFibre (globalOperations χ hχ) ⊗ (Δ[1] : SSet.{u + 1})).δ 0 S =
      ι₁.app (op ⦋0⦌) q := by
    refine Prod.ext (SSet.δ_comp_σ_self_apply (S := I.dropFibre _) (n := 0) 0 q)
      (SSet.stdSimplex.ext _ _ fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have h₀ : E.obj 0 = ForgetChain.modifiedObj a := by
    refine (congrArg (fun c : ComposableArrows (HeckeChain χ hχ) 0 => c.obj 0)
      ((SSet.δ_naturality_apply (carry ≫ K) 1 S).symm.trans
        (congrArg (fun z => (carry ≫ K).app (op ⦋0⦌) z) hS₁))).trans ?_
    have h : ι₀ ≫ carry ≫ K = I.dropInclusion ≫ forgetChains χ hχ n ≫
        nerveMap (trivialModification χ hχ n) :=
      (congrArg (· ≫ K) (I.ι₀_carry hW (unitPoints χ hχ n) (unitPoints_operations χ hχ n)
        (unitPoints_algebras χ hχ n))).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _))))
    exact congrArg (fun c : ComposableArrows (HeckeChain χ hχ) 0 => c.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) q)
  have h₁ : E.obj 1 = (show ComposableArrows (HeckeChain χ hχ) 0 from
      (pullback.snd _ _ ≫ pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) ≫
        globalAutomorphicPoints.toChains χ hχ).app (op ⦋0⦌)
          ((unitImage n χ hχ hG).app _ y)).obj 0 := by
    refine (congrArg (fun c : ComposableArrows (HeckeChain χ hχ) 0 => c.obj 0)
      ((SSet.δ_naturality_apply (carry ≫ K) 0 S).symm.trans
        (congrArg (fun z => (carry ≫ K).app (op ⦋0⦌) z) hS₀))).trans ?_
    have h : I.unitMap hW (unitPoints χ hχ n) (unitPoints_operations χ hχ n)
        (unitPoints_algebras χ hχ n) ≫ pullback.snd _ _ ≫ K = ι₁ ≫ carry ≫ K :=
      (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)
    exact congrArg (fun c : ComposableArrows (HeckeChain χ hχ) 0 => c.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) q).symm
  have hω : (globalOperations χ hχ).app (op ⦋1⦌) w =
      ComposableArrows.mk₁ ((unitInsertion.{u + 1} n).toBaseOperation.map I.longToInsert) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (I.carry_ω hW (unitPoints χ hχ n)
      (unitPoints_operations χ hχ n) (unitPoints_algebras χ hχ n)) (op ⦋1⦌)) S).trans ?_
    refine (congrArg (fun z => (nerveMap (unitInsertion.{u + 1} n).toBaseOperation).app (op ⦋1⦌) z)
      (show I.insertArrow.app (op ⦋1⦌) S.2 = ComposableArrows.mk₁ I.longToInsert
      from (SSet.yonedaEquiv_comp (𝟙 _) I.insertArrow).symm.trans
        ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans
          (Equiv.apply_symm_apply SSet.yonedaEquiv _)))).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hE : E ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _ =
      (globalOperations χ hχ).app (op ⦋1⦌) w :=
    (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) 1 =>
      z ⋙ CategoryTheory.Prod.fst _ _) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := reducedHeckeChains (k := k))
          (g := nerveMap (HeckeChain.toBase χ hχ))) (op ⦋1⦌))
        ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ w))).symm
  have hm : HEq ((HeckeChain.toBase χ hχ).map (E.map' 0 1)).1 (toColourOperation.{u} n) :=
    (Functor.hcongr_hom (hE.trans hω) (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).trans
      (InsertionData.operationHom_heq rfl rfl _ _ HEq.rfl HEq.rfl)
  refine ⟨a, E.obj 1, eqToHom h₀.symm ≫ E.map' 0 1, ?_, h₁, ?_⟩
  · rw [← h₀]
    exact congrArg (fun c : ComposableArrows (Operation _) 1 => c.obj 0) (hE.trans hω)
  · have key : ∀ {c c' d : HeckeChain χ hχ} (e : c = c') (m : c ⟶ d),
        HEq ((HeckeChain.toBase χ hχ).map (eqToHom e.symm ≫ m)).1
          ((HeckeChain.toBase χ hχ).map m).1 := by
      rintro c _ d rfl m
      rw [eqToHom_refl, Category.id_comp]
    exact (key h₀ _).trans hm

end Proper

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

omit [CharZero k] in
/-- **Frames of the chain of the image have trivial modification.** -/
theorem mem_unitLocus_of_unitImage
    (y : (dgPoints (chainPrestack χ hχ hG (droppedOperation.{u} n)).deRham : SSet.{u + 1}) _⦋0⦌)
    [IsIso (keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (colourIdentity.{u} n))]
    (G : (grassmannianGerbe k H X n).obj)
    (m : colourChainAt n ((inv (keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (colourIdentity.{u} n))).app _
        ((unitImage n χ hχ hG).app _ y)) ⟶ G.obj.point)
    (h : ∃ h : _ = _, (RootedChainPoint.Hom.chain m).operation = eqToHom h) :
    G ∈ UnitLocus.unitLocus k H X n := by
  let κ := keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (colourIdentity.{u} n)
  let w₀ := (inv κ).app _ ((unitImage n χ hχ hG).app _ y)
  have hw : κ.app _ w₀ = (unitImage n χ hχ hG).app _ y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id κ) _) _
  obtain ⟨a, c₁, m₁, hop, hc₁, hm₁⟩ := exists_unitImageHom n χ hχ hG y
  obtain ⟨A, hA, hAop⟩ := exists_eq_left_of_acted χ hχ n hG ⟨_, hop⟩
  obtain ⟨B, hB₁, hB, hP⟩ := exists_keptChain n χ hχ w₀
  obtain ⟨x, hx⟩ := exists_crossChain χ hχ m₁ hA (hc₁.trans ((congrArg
    (fun z => (show ComposableArrows (HeckeChain χ hχ) 0 from
      (pullback.snd _ _ ≫ pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) ≫
        globalAutomorphicPoints.toChains χ hχ).app (op ⦋0⦌) z).obj 0) hw.symm).trans hB₁))
  obtain ⟨e, he⟩ := h
  have key : ∀ {P P' Q : RootedChainPoint.{u, u + 1} k H X} (_ : P = P') (m : P' ⟶ Q)
      (h : P'.chain.operation = Q.chain.operation) (_ : m.chain.operation = eqToHom h),
      ∃ (f : P ⟶ Q) (h' : P.chain.operation = Q.chain.operation),
        f.chain.operation = eqToHom h' := by
    rintro P _ Q rfl m h hm
    exact ⟨m, h, hm⟩
  obtain ⟨f, hf, hfop⟩ := key hP m e he
  have hBh : (FactorisationOperation.colour B.colourChain.chain.operation).isHecke = true :=
    hf ▸ G.obj.isHecke
  obtain ⟨h₀, h₁, h₂⟩ :=
    lift_toColourOperation n x hAop hB (hx.symm.trans hm₁) hBh
  exact UnitLocus.isTrivialModification_of_hasTrivialModification
    (hasTrivialModification_modifiedObj n χ hχ hA) x hBh h₀ h₁ h₂ G.obj f.chain hf hfop

end LanglandsTheory

end
