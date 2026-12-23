import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory.OverAlgebra
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Restriction of left modules to their algebras is an inner fibration

For an inner fibration `q : C^⊗ → BM^⊗` the structure map `LMod(C_m)^⊗ → Alg(C₋)^⊗`, restriction
along the algebra letters of `LM^⊗`, is an inner fibration, as restriction along a monomorphism;
so is its base change `LMod_A(C_m)^⊗ → RM^⊗`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

/-- The algebra letters are a retract of `LM^⊗`. -/
instance mono_assToLM : Mono assToLM.{u} :=
  mono_of_mono_fac (show assToLM ≫ SSet.uliftFunctor.{u}.map (nerveMap LM.toAss) = 𝟙 assNerve.{u}
    from rfl)

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u}) [InnerFibration q]

/-- The structure map of `LMod(C_m)^⊗` to `Alg(C₋)^⊗` is an inner fibration. -/
theorem innerFibration_toMinusAlgebras :
    InnerFibration (relativeLeftModuleOperad.toMinusAlgebras q) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨k, h0, hn⟩
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom assToLM.{u} q
  have : InnerFibration sq₁₃.π := innerFibration_pullbackObjObjπ sq₁₃
  have hτ : ((τ ≫ (minusAlgebraOperad q).ι) ≫ pullback.fst _ _) ≫ (ihom assNerve.{u}).map q =
      (((τ ≫ (minusAlgebraOperad q).ι) ≫ pullback.snd _ _) ≫ curry prNerveMap) ≫
        (MonoidalClosed.pre assToLM).app bmNerve := by
    simp only [Category.assoc, pullback.condition]
    rw [curry_pre_app, assToLM_whiskerRight_prNerveMap]
  let b : Δ[_] ⟶ sq₁₃.pt := sq₁₃.isPullback.lift _ _ hτ
  have hw := sq.w
  have h₁ := congrArg (· ≫ (minusAlgebraOperad q).ι ≫ pullback.fst _ _) hw
  have h₂ := congrArg (· ≫ (minusAlgebraOperad q).ι ≫ pullback.snd _ _) hw
  simp only [relativeLeftModuleOperad.toMinusAlgebras, Category.assoc, Subcomplex.lift_ι_assoc,
    pullback.lift_fst, pullback.lift_snd, relativeLeftModuleOperad.proj] at h₁ h₂
  have hsq : (σ₀ ≫ (relativeLeftModuleOperad q).ι ≫ pullback.fst _ _) ≫ sq₁₃.π =
      Λ[_, k].ι ≫ b := by
    apply sq₁₃.isPullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq₁₃.π_fst).trans ?_)
      refine Eq.trans ?_ ((congrArg (Λ[_, k].ι ≫ ·)
        (sq₁₃.isPullback.lift_fst _ _ hτ).symm).trans (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).trans ((congrArg (σ₀ ≫ ·) (Category.assoc _ _ _)).trans
        (h₁.trans ?_))
      simp only [Category.assoc]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq₁₃.π_snd).trans ?_)
      refine Eq.trans ?_ ((congrArg (Λ[_, k].ι ≫ ·)
        (sq₁₃.isPullback.lift_snd _ _ hτ).symm).trans (Category.assoc _ _ _).symm)
      have h₃ := congrArg (· ≫ curry prNerveMap) h₂
      simp only [Category.assoc] at h₃ ⊢
      exact (congrArg (σ₀ ≫ ·) (congrArg ((relativeLeftModuleOperad q).ι ≫ ·)
        pullback.condition)).trans h₃
  have : HasLiftingProperty Λ[_, k].ι sq₁₃.π :=
    mem_innerFibrations sq₁₃.π _ (horn_ι_mem_innerHornInclusions h0 hn)
  obtain ⟨⟨⟨l, hl₁, hl₂⟩⟩⟩ := this.sq_hasLift (CommSq.mk hsq)
  have hlfst : l ≫ (MonoidalClosed.pre assToLM).app C =
      (τ ≫ (minusAlgebraOperad q).ι) ≫ pullback.fst _ _ :=
    (congrArg (l ≫ ·) sq₁₃.π_fst.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.fst) hl₂).trans (sq₁₃.isPullback.lift_fst _ _ hτ)))
  have hlsnd : l ≫ (ihom lmNerve.{u}).map q =
      ((τ ≫ (minusAlgebraOperad q).ι) ≫ pullback.snd _ _) ≫ curry prNerveMap :=
    (congrArg (l ≫ ·) sq₁₃.π_snd.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.snd) hl₂).trans (sq₁₃.isPullback.lift_snd _ _ hτ)))
  set L : Δ[_] ⟶ leftModuleFamily q := pullback.lift l _ hlsnd with hL
  have hhorn : Λ[_, k].ι ≫ L = σ₀ ≫ (relativeLeftModuleOperad q).ι := by
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (Λ[_, k].ι ≫ ·) (pullback.lift_fst _ _ _)).trans
        (hl₁.trans (Category.assoc _ _ _).symm))
    · refine (Category.assoc _ _ _).trans
        ((congrArg (Λ[_, k].ι ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      simp only [Category.assoc]
      exact h₂.symm
  have hle : Subcomplex.range L ≤ relativeLeftModuleOperad q :=
    SSet.OverAlgebra.range_le_largestWith_zero _ fun x => by
      have hx : x ∈ (Λ[_, k] : (Δ[_] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        rw [horn_obj_zero]
        trivial
      have h : L.app _ x = (relativeLeftModuleOperad q).ι.app _ (σ₀.app _ ⟨x, hx⟩) :=
        congrArg (fun φ : (Λ[_, k] : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌) ⟨x, hx⟩) hhorn
      rw [h]
      exact SSet.OverAlgebra.of_mem_largestWith_zero (σ₀.app _ ⟨x, hx⟩).2
  refine ⟨⟨{ l := Subcomplex.lift L hle, fac_left := ?_, fac_right := ?_ }⟩⟩
  · exact (cancel_mono (relativeLeftModuleOperad q).ι).1 (by
      rw [Category.assoc, Subcomplex.lift_ι, hhorn])
  · refine (cancel_mono (minusAlgebraOperad q).ι).1 (pullback.hom_ext ?_ ?_)
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, Category.assoc,
        Subcomplex.lift_ι_assoc, pullback.lift_fst]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (MonoidalClosed.pre assToLM).app C)
        (pullback.lift_fst _ _ _)).trans (hlfst.trans (Category.assoc _ _ _)))
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, relativeLeftModuleOperad.proj,
        Category.assoc, Subcomplex.lift_ι_assoc, pullback.lift_snd]
      exact (pullback.lift_snd _ _ _).trans (Category.assoc _ _ _)

/-- For an inner fibration `q` the map `LMod_A(C_m)^⊗ → RM^⊗` is an inner fibration. -/
theorem innerFibration_leftModuleOperadOver_proj (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌) :
    InnerFibration (leftModuleOperadOver.proj q A) :=
  ⟨MorphismProperty.pullback_snd _ _ (innerFibration_toMinusAlgebras q).mem⟩

end FoundationalLemmas.OverAlgebra

end
