import Canon.Lemmas.FurtherTheory.FunctorBar.RightModule
import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightMultiplication

/-!
# The levels of a two-sided bar construction

Let `M` be tensored from the right and `N` from the left over a monoidal infinity-category `A`.
Over `[n]` their two-sided bar construction `M ×_A N` is the product of `M`, of the families of `n`
objects of `A` and of `N`.  For `B` and `C`, tensored over `A` through monoidal functors, it is the
product of `B`, of these families and of `C`.

## Main results

* `FurtherTheory.FunctorBar.exists_isEquivalence_level`: the levels of `M ×_A N`.
* `FurtherTheory.FunctorBar.exists_isEquivalence_functorLevel`: the levels of `B ×_A C`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.FunctorBar

variable {A B C M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1}

/-- **The levels.**  Over `[n]` the bar construction of two tensored infinity-categories is the
product of the two underlying infinity-categories and, between them, of the families of `n`
scalars. -/
theorem exists_isEquivalence_level {r : M ⟶ A} {l : N ⟶ A}
    (hr : IsLeftTensored (reversedMonoidal p) r) (hl : IsLeftTensored p l) (n : ℕ) :
    ∃ w : (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
        ((tensoredUnderlying p r : SSet.{u}) ⊗ (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u})) ⊗
          (tensoredUnderlying p l : SSet.{u}),
      InfinityCat.IsEquivalence w ∧
        w ≫ fst _ _ ≫ snd _ _ ≫ (fibre p (NDelta.pt fun _ => ⦋n⦌)).ι =
          (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋n⦌)).ι ≫ pullback.fst r l ≫ r := by
  obtain ⟨F, -, hF⟩ := RightTensored.segal hr n
  obtain ⟨G, -, hG⟩ := hl.segal n
  have := hl.isDeltaMonoidal.isCoCartesianFibration.1
  have := (RightTensored.isCoCartesianFibration hr).1
  have := hl.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p l : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (l ≫ p) _
  have : Quasicategory (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  have h := IsEquivalence.of_isPullback_lift
    (isIsofibration_fibreMap p l hl.isIsofibration (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) hG
    (isPullback_fibre_bar (p := p) (r := r) (l := l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
  refine ⟨_, h.comp ((hF.iso_comp_iso (Iso.refl _) (β_ _ _)).whiskerRight
    (tensoredUnderlying p l : SSet.{u})), ?_⟩
  simp only [Category.assoc, whiskerRight_fst_assoc, lift_fst_assoc, braiding_hom_snd_assoc,
    Iso.refl_hom, Category.id_comp, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]

variable {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C}

/-- The marked sources of a pullback of a subcomplex of edges that equals the action of the reverse
from the left form the underlying infinity-category. -/
theorem exists_isEquivalence_source_of_eq {S : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex}
    (hS : S = selfTensored (reversedMonoidal qB)) (hp : IsDeltaMonoidal 1 p)
    (hqB : IsDeltaMonoidal 1 qB) (hf : f ≫ qB = p) :
    ∃ R : (tensoredUnderlying p (pullback.fst f (S.ι ≫ arrowEnd B 1)) : SSet.{u}) ⟶
        (deltaUnderlying 1 qB : SSet.{u}), InfinityCat.IsEquivalence R := by
  subst hS
  obtain ⟨R, -, hR⟩ := UnitBar.exists_isEquivalence_rightSource hp hqB hf
  exact ⟨R, hR⟩

/-- **The levels of the bar construction of monoidal functors.**  Over `[n]` it is the product of
`B`, of the families of `n` objects of `A` and of `C`. -/
theorem exists_isEquivalence_functorLevel (hp : IsDeltaMonoidal 1 p)
    (hqB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC) (hf : IsMonoidalFunctor p qB f)
    (hg : IsMonoidalFunctor p qC g) (n : ℕ) :
    ∃ w : (fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
          (leftModuleOfFunctor.toAlgebra qC g)) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
        ((deltaUnderlying 1 qB : SSet.{u}) ⊗ (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u})) ⊗
          (deltaUnderlying 1 qC : SSet.{u}),
      InfinityCat.IsEquivalence w ∧
        w ≫ fst _ _ ≫ snd _ _ ≫ (fibre p (NDelta.pt fun _ => ⦋n⦌)).ι =
          (fibre (barToBase p _ _) (NDelta.pt fun _ => ⦋n⦌)).ι ≫
            pullback.fst _ _ ≫ rightModuleOfFunctor.toAlgebra qB f := by
  obtain ⟨w, hw, h⟩ := exists_isEquivalence_level
    (isLeftTensored_rightModuleOfFunctor hp hqB hf)
    (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hqC hg) n
  obtain ⟨R, hR⟩ : ∃ R : (tensoredUnderlying p (rightModuleOfFunctor.toAlgebra qB f) : SSet.{u}) ⟶
      (deltaUnderlying 1 qB : SSet.{u}), InfinityCat.IsEquivalence R :=
    exists_isEquivalence_source_of_eq (ModuleReversal.rightSelfTensored_eq_selfTensored qB) hp hqB
      hf.1
  obtain ⟨L, -, hL⟩ := exists_isEquivalence_tensoredUnderlying_source hp hqC hg.1
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre p _
  have hRw := hR.whiskerRight (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u})
  obtain ⟨_, _, -⟩ := id hL
  obtain ⟨_, _, -⟩ := id hRw
  refine ⟨_, hw.comp ((hRw.whiskerRight _).comp
    (LanglandsTheory.RankOne.isEquivalence_whiskerLeft hL _)), ?_⟩
  simpa only [Category.assoc, whiskerLeft_fst_assoc, whiskerRight_fst_assoc,
    whiskerRight_snd_assoc] using h

end FurtherTheory.FunctorBar
