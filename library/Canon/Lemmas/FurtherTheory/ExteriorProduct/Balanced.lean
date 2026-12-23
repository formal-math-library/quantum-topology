import Canon.Lemmas.FurtherTheory.RelativeTensor.PointExteriorProduct
import Canon.Lemmas.InfinityCat.MonoidalTensorExists

/-!
# Exterior products as balanced functors

The objects of the bar construction of `B` and `C` over `[0]` are the pairs `(b, c)`, on which the
exterior product of `hB` and `hC` is `hB b ⊗ hC c`.  If all functors and the tensor product preserve
small colimits then so does the exterior product, in each variable.

## Main results

* `FurtherTheory.ExteriorProduct.exists_pairs`
* `FurtherTheory.ExteriorProduct.isBalancedCocontinuous`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.ExteriorProduct

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C}

/-- The objects of the bar construction of `B` and `C` over `[0]` are the pairs of an object of `B`
and one of `C`, and on them every exterior product is the tensor product of the images. -/
theorem exists_pairs (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hqC : IsDeltaMonoidal 1 qC) (hf : IsMonoidalFunctor p qB f) (hg : IsMonoidalFunctor p qC g) :
    ∃ s : (deltaUnderlying 1 qB : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶
        functorBar qB qC f g,
      ∀ {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1} {hB : B ⟶ E} {hC : C ⟶ E} (hhB : hB ≫ qE = qB)
        (hhC : hC ≫ qE = qC)
        {T : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
          (deltaUnderlying 1 qE : SSet.{u})} (_ : IsMonoidalProduct qE T)
        {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
        (_ : IsExteriorProduct qB qC qE f g hB hC p P),
        AreNaturallyEquivalent (s ≫ P)
          ((fibreMap hB hhB (NDelta.corolla 1) ⊗ₘ fibreMap hC hhC (NDelta.corolla 1)) ≫ T) := by
  obtain ⟨hr, R, hR, _, _, R', hR₁, hR₂⟩ := exists_isEquivalence_rightModuleOfFunctor hp hqB hf
  obtain ⟨L, hL, _, _, L', hL₁, hL₂⟩ := exists_isEquivalence_tensoredUnderlying_source hp hqC hg.1
  have hl := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hqC hg
  obtain ⟨_, _, j, hj₁, hj₂⟩ := isEquivalence_barEnds_of_isLeftTensored
    (RightTensored.isCoCartesianFibration hr) hl
  refine ⟨(R' ⊗ₘ L') ≫ j ≫ (fibre _ _).ι, fun {E qE hB hC} hhB hhC {T} hT {P} hP => ?_⟩
  have := quasicategory_nDelta_one.{u}
  have := hT.1.isCoCartesianFibration.1
  have := quasicategory_fibre qE (NDelta.corolla.{u} 1)
  have hι (D : SSet.{u}) (qD : D ⟶ NDelta.{u} 1) (d : D ⟶ E) (hd : d ≫ qE = qD) :
      fibreMap d hd (NDelta.corolla 1) ≫ (deltaUnderlying 1 qE).ι = (deltaUnderlying 1 qD).ι ≫ d :=
    Subcomplex.lift_ι _ _
  have h := (value_barEnds hT hP (b := R ≫ fibreMap hB hhB (NDelta.corolla 1))
    (c := L ≫ fibreMap hC hhC (NDelta.corolla 1))
    (by rw [Category.assoc, hι, reassoc_of% hR]) (by rw [Category.assoc, hι, reassoc_of% hL])).symm
  have h₁ := h.comp_left ((R' ⊗ₘ L') ≫ j)
  have h₂ := ((hj₂.comp_left (R' ⊗ₘ L')).comp_right (R ⊗ₘ L)).comp_right
    ((fibreMap hB hhB (NDelta.corolla 1) ⊗ₘ fibreMap hC hhC (NDelta.corolla 1)) ≫ T)
  have h₃ := (hR₂.tensorHom hL₂).comp_right
    ((fibreMap hB hhB (NDelta.corolla 1) ⊗ₘ fibreMap hC hhC (NDelta.corolla 1)) ≫ T)
  simp only [← tensorHom_comp_tensorHom, Category.assoc, Category.id_comp, id_tensorHom_id]
    at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- An exterior product of functors that preserve small colimits is a balanced functor that
preserves small colimits in each variable, if the tensor product does. -/
theorem isBalancedCocontinuous {qE : E ⟶ NDelta.{u} 1} {hB : B ⟶ E} {hC : C ⟶ E}
    (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC)
    (hqE : IsDeltaMonoidal 1 qE)
    (hqT : ∀ T, IsMonoidalProduct qE T → PreservesColimitsInEachVariable.{w} T)
    (hhB : hB ≫ qE = qB) (hhC : hC ≫ qE = qC)
    (hBc : SSet.PreservesSmallColimits.{w} (fibreMap hB hhB (NDelta.corolla 1)))
    (hCc : SSet.PreservesSmallColimits.{w} (fibreMap hC hhC (NDelta.corolla 1)))
    {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P) :
    IsBalancedCocontinuous.{w} p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g) P := by
  obtain ⟨T, hT⟩ := hqE.exists_isMonoidalProduct
  obtain ⟨-, R, hR, hRe⟩ := exists_isEquivalence_rightModuleOfFunctor hp hqB hP.1
  obtain ⟨L, hL, hLe⟩ := exists_isEquivalence_tensoredUnderlying_source hp hqC hP.2.1.1
  have := quasicategory_nDelta_one.{u}
  have := hqE.isCoCartesianFibration.1
  have := quasicategory_fibre qE (NDelta.corolla.{u} 1)
  have hι (D : SSet.{u}) (qD : D ⟶ NDelta.{u} 1) (d : D ⟶ E) (hd : d ≫ qE = qD) :
      fibreMap d hd (NDelta.corolla 1) ≫ (deltaUnderlying 1 qE).ι = (deltaUnderlying 1 qD).ι ≫ d :=
    Subcomplex.lift_ι _ _
  obtain ⟨_, _, -⟩ := id hRe
  obtain ⟨_, _, -⟩ := id hLe
  refine ⟨fun e he => isInvertibleEdge_app hqE hp.isCoCartesianFibration
    hqB.isCoCartesianFibration hqC.isCoCartesianFibration hP he, _,
    preservesColimitsInEachVariable_tensorHom_comp
      (PresentableObj.preservesSmallColimits_comp hRe.preservesSmallColimits hBc)
      (PresentableObj.preservesSmallColimits_comp hLe.preservesSmallColimits hCc) (hqT T hT),
    (value_barEnds hT hP ?_ ?_).symm⟩
  · rw [Category.assoc, hι, reassoc_of% hR]
  · rw [Category.assoc, hι, reassoc_of% hL]

end FurtherTheory.ExteriorProduct
