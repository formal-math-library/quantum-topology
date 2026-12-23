import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightMultiplication
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces

/-!
# The entries of an object of the bar construction over `[0]`

Let `A` act on `B` from the right and on `C` from the left, through monoidal functors.  Over `[0]`
the bar construction of `B` and `C` over `A` is equivalent to the product of their underlying
infinity-categories, by the two entries of an object.

## Main results

* `FurtherTheory.exists_isEquivalence_entries`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A B C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {F : A ⟶ B} {G : A ⟶ C}

/-- A pair of inclusions of fibres is a monomorphism. -/
theorem mono_ι_tensorHom_ι (S : B.Subcomplex) (T : C.Subcomplex) : Mono (S.ι ⊗ₘ T.ι) := by
  refine ⟨fun a b h => ?_⟩
  have h₁ := congrArg (· ≫ fst _ _) h
  have h₂ := congrArg (· ≫ snd _ _) h
  simp only [Category.assoc, tensorHom_fst, tensorHom_snd] at h₁ h₂
  simp only [← Category.assoc, cancel_mono] at h₁ h₂
  exact CartesianMonoidalCategory.hom_ext _ _ h₁ h₂

/-- The two entries of an object over `[0]`, read through the ends of the bar construction. -/
theorem entries_eq {R : (tensoredUnderlying p
      (leftModuleOfFunctor.toAlgebra (reversedMonoidal qB) F) : SSet.{u}) ⟶
        (deltaUnderlying 1 qB : SSet.{u})}
    {L : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra qC G) : SSet.{u}) ⟶
        (deltaUnderlying 1 qC : SSet.{u})}
    (hR : R ≫ (deltaUnderlying 1 qB).ι =
      (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source (reversedMonoidal qB) F)
    (hL : L ≫ (deltaUnderlying 1 qC).ι =
      (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source qC G) :
    (barEnds p _ _ ≫ (R ⊗ₘ L)) ≫ ((deltaUnderlying 1 qB).ι ⊗ₘ (deltaUnderlying 1 qC).ι) =
      (fibre _ _).ι ≫ lift
        (pullback.fst _ _ ≫ leftModuleOfFunctor.source (reversedMonoidal qB) F)
        (pullback.snd _ _ ≫ leftModuleOfFunctor.source qC G) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · have h := UnitBar.barEnds_fst_ι p (leftModuleOfFunctor.toAlgebra (reversedMonoidal qB) F)
      (leftModuleOfFunctor.toAlgebra qC G)
    rw [Category.assoc] at h
    rw [Category.assoc, Category.assoc, tensorHom_fst, tensorHom_fst_assoc, hR, Category.assoc,
      lift_fst, reassoc_of% h]
  · have h := UnitBar.barEnds_snd_ι p (leftModuleOfFunctor.toAlgebra (reversedMonoidal qB) F)
      (leftModuleOfFunctor.toAlgebra qC G)
    rw [Category.assoc] at h
    rw [Category.assoc, Category.assoc, tensorHom_snd, tensorHom_snd_assoc, hL, Category.assoc,
      lift_snd, reassoc_of% h]

/-- **The entries over `[0]`** are an equivalence with the product of the two underlying
infinity-categories. -/
theorem exists_isEquivalence_entries (hp : IsDeltaMonoidal 1 p) (hB : IsDeltaMonoidal 1 qB)
    (hC : IsDeltaMonoidal 1 qC) (hF : IsMonoidalFunctor p qB F) (hG : IsMonoidalFunctor p qC G) :
    ∃ e : (fibre (barToBase p (leftModuleOfFunctor.toAlgebra (reversedMonoidal qB) F)
        (leftModuleOfFunctor.toAlgebra qC G)) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
        (deltaUnderlying 1 qB : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u}),
      e ≫ ((deltaUnderlying 1 qB).ι ⊗ₘ (deltaUnderlying 1 qC).ι) =
        (fibre _ _).ι ≫ lift
          (pullback.fst _ _ ≫ leftModuleOfFunctor.source (reversedMonoidal qB) F)
          (pullback.snd _ _ ≫ leftModuleOfFunctor.source qC G) ∧ InfinityCat.IsEquivalence e := by
  obtain ⟨R, hR, hRe⟩ := UnitBar.exists_isEquivalence_rightSource hp hB hF.1
  obtain ⟨L, hL, hLe⟩ := exists_isEquivalence_tensoredUnderlying_source hp hC hG.1
  exact ⟨barEnds p _ _ ≫ (R ⊗ₘ L), entries_eq hR hL,
    (isEquivalence_barEnds_of_isLeftTensored (RightTensored.isCoCartesianFibration
      (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp.reversedMonoidal
        hB.reversedMonoidal (ModuleReversal.isMonoidalFunctor_reversed hF)))
      (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hC hG)).comp
        (LanglandsTheory.isEquivalence_tensorHom hRe hLe)⟩

end FurtherTheory
