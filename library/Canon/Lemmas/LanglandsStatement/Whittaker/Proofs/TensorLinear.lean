import Canon.Bridge.Proofs.InfinityCat.FunctorModule.FreeFunctor
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.HalfTwistedPresentable

/-!
# Tensoring a half-twisted crystal with complexes is linear

For a half-twisted crystal `A` the functor `V ↦ π^* V ⊗ A` is, on objects without acting points,
a colimit-preserving linear functor from complexes, as a module over themselves, to half-twisted
crystals: it is the linear functor out of complexes given by `A` in the module of all crystals on
the gerbe, and its values are half-twisted.

See more: Lurie, *Higher algebra*, Corollary 4.2.4.8.

## Main results

* `LanglandsStatement.exists_linear_of_isTensorWith`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}

/-- Half-twisted crystals have the small colimits of all crystals. -/
theorem hasColimitsOfShape_halfTwisted {K : SSet.{u + 1}}
    (hK : HasColimitsOfShape K (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})) :
    HasColimitsOfShape K (halfTwisted L : SSet.{u + 1}) :=
  hasColimitsOfShape_fullSubcomplex hK fun _ x hh hk => (vertex_mem_fullSubcomplex_iff x).1
    (mem_halfTwisted_of_isColimitCocone L hh fun j => (vertex_mem_fullSubcomplex_iff _).2 (hk j))

variable [Quasicategory (DGAlgebra k)]
  (hC : (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
    (squareRootGerbe L).deRham).IsPresentablySymmetricMonoidal.{u})
include hC

/-- **Tensoring a half-twisted crystal with complexes preserves small colimits.** -/
theorem preservesSmallColimits_of_isTensorWith (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
    {Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L}
    (hT : IsTensorWith A.1 (Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L).deRham))
      (Ψ ≫ (halfTwisted L).ι)) : SSet.PreservesSmallColimits.{u} Ψ := by
  let Z := (squareRootGerbe L).deRham
  let C := Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Z
  have := (Prestack.isStableCategory_qcoh Z).quasicategory
  have := (Prestack.isStableCategory_qcoh (Prestack.point k)).quasicategory
  obtain ⟨_, hP⟩ := hC.1
  have hcoc : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)),
      HasColimitsOfShape K (Prestack.QCoh Z : SSet.{u + 1}) := fun K hK p => by
    exact hasColimitsOfShape_of_isCocomplete hP.1 hK p
  refine (preservesSmallColimits_fullSubcomplex_lift_iff hcoc _ (fun K _ h x hh hk =>
    (vertex_mem_fullSubcomplex_iff x).1 (mem_halfTwisted_of_isColimitCocone L hh fun j =>
      (vertex_mem_fullSubcomplex_iff _).2 (hk j))) Ψ).2 ?_
  obtain ⟨T, F', G, hF', hG, hTF⟩ := C.exists_isTensorProduct_of_isPresentable
  have hTc := hC.2 T ⟨F', G, hF', hG, hTF⟩
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, hWF⟩ := hT
  have hZ := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z
  have g₀ := ((hG 0).areNaturallyEquivalent hZ.isCoCartesianFibration rfl hG₀).comp_left W
  have g₁ := ((hG 1).areNaturallyEquivalent hZ.isCoCartesianFibration rfl hG₁).comp_left W
  have e := (hZ.areNaturallyEquivalent_fold_congr hF' hF (hG 0) (hG 1) hG₀ hG₁
    (W := W) (W' := W) g₀ g₁).trans hWF
  refine preservesSmallColimits_of_areNaturallyEquivalent hcoc (PresentableObj.preservesSmallColimits_comp
    (Prestack.preservesSmallColimits_underlyingPullback_field (Prestack.toPoint Z)) (hTc.1 A.1)) ?_
  refine AreNaturallyEquivalent.trans ?_ ((hTF.comp_left W).symm.trans e)
  rw [← Category.assoc W, comp_lift]
  refine AreNaturallyEquivalent.trans ?_ (AreNaturallyEquivalent.comp_right
    (((g₀.trans h₀).symm.lift_left _).trans ((g₁.trans h₁).symm.lift _)) T)
  exact areNaturallyEquivalent_refl _

/-- **Tensoring a half-twisted crystal with complexes underlies a colimit-preserving linear
functor out of complexes.** -/
theorem exists_linear_of_isTensorWith
    {o : (fibre (halfTwistedModule.toBase L) (NMarked.pt.{u + 1} 0) : SSet.{u + 1}) ⟶
      halfTwisted L}
    (ho : IsEquivalence o)
    (hoι : o ≫ (halfTwisted L).ι ≫ (Prestack.QCoh _).ι =
      (fibre (halfTwistedModule.toBase L) (NMarked.pt.{u + 1} 0)).ι ≫
        (halfTwistedModule L).ι ≫ Limits.pullback.fst _ _ ≫ selfModule.arrow _ ≫ arrowEnd _ 0)
    (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
    (Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L)
    (hT : IsTensorWith A.1 (Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L).deRham))
      (Ψ ≫ (halfTwisted L).ι)) :
    ∃ (Φ : selfModule (Prestack.qcohProj (Prestack.point k)) ⟶
        (halfTwistedModule L : SSet.{u + 1}))
      (h : Φ ≫ halfTwistedModule.toBase L = selfModule.toBase _),
      IsCocontinuousModuleFunctor.{u} (selfModule.toBase _) (selfModule.toAlgebra _)
          (halfTwistedModule.toBase L) (halfTwistedModule.toAlgebra L) Φ ∧
        ∀ S : (fibre (selfModule.toBase (Prestack.qcohProj (Prestack.point k)))
            (NMarked.pt.{u + 1} 0) : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
          S ≫ (Prestack.QCoh _).ι =
              (fibre _ (NMarked.pt.{u + 1} 0)).ι ≫ selfModule.arrow _ ≫ arrowEnd _ 0 →
            AreNaturallyEquivalent (fibreMap Φ h (NMarked.pt.{u + 1} 0) ≫ o) (S ≫ Ψ) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let Z := (squareRootGerbe L).deRham
  let qV := Prestack.qcohProj (Prestack.point k)
  let f := Prestack.pullback (Prestack.toPoint Z)
  let M : SSet.{u + 1} := functorModule (Prestack.qcohProj Z) f
  let s : M ⟶ NMarked.{u + 1} Unit := functorModule.toBase (Prestack.qcohProj Z) f
  have hV := Prestack.isSymmetricMonoidal_qcohProj hq (Prestack.point k)
  have hB := Prestack.isSymmetricMonoidal_qcohProj hq Z
  have hf := Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint Z)
  have hs := (isPresentableCommutativeModule_sheafModule hC).1.isCoCartesianFibration
  have hΨ := preservesSmallColimits_of_isTensorWith hC A hT
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, hWF⟩ := hT
  obtain ⟨S₀, hS₀, hS₀ι⟩ := selfModule.exists_isEquivalence_underlying hV
  obtain ⟨S', -, hS'ι⟩ := functorModule.exists_isEquivalence_underlying hV hB hf
  obtain ⟨Φ, hΦ, hΦr, hΦc, hΦS⟩ := functorModule.exists_freeFunctor hV hB hf A.1 hF hG₀ hG₁
    (Subcomplex.lift_ι _ _) h₀ h₁ hS₀ι hS'ι
  have hΦΨ : AreNaturallyEquivalent (fibreMap Φ hΦ (NMarked.pt.{u + 1} 0) ≫ S')
      (S₀ ≫ Ψ ≫ (halfTwisted L).ι) := hΦS.trans (hWF.comp_left S₀)
  have hcs := (TransformationArrows.isCoCartesianFibration_toBase
    (α := MarkedFin.forgetMarked) hV.isCoCartesianFibration : IsCoCartesianFibration
      (selfModule.toBase qV))
  have := (Prestack.isStableCategory_qcoh Z).quasicategory
  have hrange : Subcomplex.range Φ ≤ halfTwistedModule L := by
    refine range_le_fullSubcomplex _ fun w => ?_
    intro n e he hec hsrc y hy
    have hw : (selfModule.toBase qV).app _ w = NMarked.pt n := by
      refine (congrArg (fun φ => φ.app (op ⦋0⦌) w) hΦ).symm.trans ?_
      refine (congrArg (s.app _) hsrc.symm).trans ((δ_naturality_apply s 1 e).trans ?_)
      exact (congrArg (fun g => (NMarked.{u + 1} Unit).δ 1 g) he).trans
        (NMarked.forgetEdge Unit n).src_eq
    obtain ⟨d, hd₁, hd₂, hdc⟩ :=
      hcs.2 w (NMarked.forgetEdge Unit n).edge ((NMarked.forgetEdge Unit n).src_eq.trans hw.symm)
    have hdt : (selfModule.toBase qV).app _ ((selfModule qV).δ 0 d) = NMarked.pt 0 := by
      exact (δ_naturality_apply (selfModule.toBase qV) 0 d).trans
        ((congrArg (fun g => (NMarked.{u + 1} Unit).δ 0 g) hd₂).trans
          (NMarked.forgetEdge Unit n).tgt_eq)
    let d₀ : (fibre (selfModule.toBase qV) (NMarked.pt 0) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨_, (vertex_mem_fibre_iff _ _ _).2 hdt⟩
    obtain ⟨g, hg⟩ := exists_isInvertibleEdge_ends hs (hΦc d hdc) hec
      ((δ_naturality_apply Φ 1 d).symm.trans ((congrArg (Φ.app _) hd₁).trans hsrc.symm))
      ((congrArg (fun φ => φ.app (op ⦋1⦌) d) hΦ).trans (hd₂.trans he.symm))
    let a := (fibreMap Φ hΦ (NMarked.pt.{u + 1} 0)).app _ d₀
    obtain ⟨g', hg'⟩ := exists_isInvertibleEdge_fibre_pt_zero hs (x := a) (y := y)
      (g.ofEq (δ_naturality_apply Φ 0 d).symm hy.symm) (isInvertibleEdge_of_edge_eq (f := g) rfl hg)
    obtain ⟨H, hH₀, hH₁, hH⟩ := hΦΨ
    have hmem : S'.app _ a ∈ (halfTwisted L).obj (op ⦋0⦌) := by
      obtain ⟨J⟩ := (isInvertibleEdge_of_edge_eq (f' := MapEdge.component H hH₀ hH₁ d₀)
        (f := Edge.mk' (yonedaEquiv (lift (SSet.const d₀) (𝟙 Δ[1]) ≫ H))) rfl
          (hH d₀)).nonempty_invStruct
      exact mem_halfTwisted_of_invertibleEdge J.inv ⟨_, _, ⟨J.invHomId⟩, ⟨J.homInvId⟩⟩
        ((Ψ.app _ (S₀.app _ d₀)).2)
    exact (exists_halfTwisted_eq_iff (congrArg (fun φ => φ.app (op ⦋0⦌) y) hS'ι)).2
      (mem_halfTwisted_of_invertibleEdge (g'.map S') (hg'.map S') hmem)
  let Φ' : selfModule qV ⟶ (halfTwistedModule L : SSet.{u + 1}) := Subcomplex.lift Φ hrange
  have hΦ' : Φ' ≫ halfTwistedModule.toBase L = selfModule.toBase qV :=
    (Subcomplex.lift_ι_assoc _ _ _).trans hΦ
  have hS : ∀ S : (fibre (selfModule.toBase qV) (NMarked.pt.{u + 1} 0) : SSet.{u + 1}) ⟶
      Prestack.QCoh (Prestack.point k),
      S ≫ (Prestack.QCoh _).ι =
        (fibre _ (NMarked.pt.{u + 1} 0)).ι ≫ selfModule.arrow _ ≫ arrowEnd _ 0 →
      AreNaturallyEquivalent (fibreMap Φ' hΦ' (NMarked.pt.{u + 1} 0) ≫ o) (S ≫ Ψ) := by
    intro S hS
    obtain rfl : S = S₀ := (cancel_mono _).1 (hS.trans hS₀ι.symm)
    refine areNaturallyEquivalent_of_comp_ι (X := (Prestack.QCoh Z : SSet.{u + 1})) ?_
    refine cast (congrArg₂ AreNaturallyEquivalent (Eq.symm ?_) (Category.assoc S Ψ _).symm) hΦΨ
    refine (cancel_mono (Prestack.QCoh Z).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hoι).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hS'ι)).symm)))
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans
      (Category.assoc _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (Subcomplex.lift_ι _ _ : fibreMap Φ hΦ _ ≫ (fibre s _).ι = _)).trans
        (Category.assoc _ _ _))).symm
    exact congrArg (_ ≫ ·) (Subcomplex.lift_ι_assoc Φ hrange _)
  refine ⟨Φ', hΦ', ⟨(Subcomplex.lift_ι_assoc _ _ _).trans hΦr, hΦ', fun e he =>
    ?_, ?_⟩, hS⟩
  · exact ((isCoCartesianEdge_fullSubcomplex_ι _ _).comp_of_app (hΦc e he))
  · have := (Prestack.isStableCategory_qcoh (Prestack.point k)).quasicategory
    have := ho.1
    have := ho.2.1
    have := hS₀.1
    obtain ⟨_, hP⟩ := hC.1
    have hh := preservesSmallColimits_of_areNaturallyEquivalent
      (fun K hK => hasColimitsOfShape_halfTwisted (L := L)
        (hasColimitsOfShape_of_isCocomplete hP.1 hK))
      (PresentableObj.preservesSmallColimits_comp hS₀.preservesSmallColimits hΨ)
      (hS S₀ hS₀ι).symm
    exact preservesSmallColimits_of_comp_isEquivalence ho hh

end LanglandsStatement

end
