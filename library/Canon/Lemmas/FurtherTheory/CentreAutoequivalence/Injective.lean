/-
Bimodule categories with the same functor of Drinfeld centres are equivalent.
-/
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.SmallCentre
import Canon.Lemmas.TensorCat.SurfaceDefects.DualDefect

/-!
# Bimodule categories are determined by their functors of Drinfeld centres

Let `C` and `D` be fusion categories over an algebraically closed field of characteristic zero, and
let `M` and `N` be semisimple bimodule categories whose bimodule endofunctors are the left actions
of the objects of the centre of `C`. If one monoidal functor from the centre of `D` to that of `C`
turns the right action into the left one both on `M` and on `N`, then `M` and `N` are equivalent
(`FurtherTheory.CentreAutoequivalence.isEquivalent_of_turning`): the two categories of bimodule
endofunctors are then equivalent over the centres of `C` and `D`.
-/

noncomputable section

universe w v u

namespace FurtherTheory.CentreAutoequivalence

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open TensorCat.DrinfeldCenter (forget)

variable {k : Type w} [Field k]

/-- The left action of the centre is a braided functor to the centre of the bimodule
endofunctors. -/
instance leftCentreFunctorBraided {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    M.leftCentreFunctor.Braided :=
  { braided := (leftCentreModule M).braided }

variable [IsAlgClosed k] [CharZero k]

/-- Bimodule categories with the same functor of Drinfeld centres are equivalent, when objects and
morphisms live in one universe. -/
theorem isEquivalent_of_turning_small {C D : FinTensorCat.{w, v, v} k} [IsFusion k C.carrier]
    [IsFusion k D.carrier] {M N : FinBimodCat k C D} (hM : IsSemisimple M.carrier)
    (hm : ∃ m : M.carrier, ¬ IsZero m) (hN : IsSemisimple N.carrier)
    (hLM : (M.leftCentreFunctor ⋙ forget M.oppositeEndCat).IsEquivalence)
    (hLN : (N.leftCentreFunctor ⋙ forget N.oppositeEndCat).IsEquivalence)
    (α : DrinfeldCenter D.carrier ⥤ DrinfeldCenter C.carrier) [α.Monoidal]
    (φ : α ⋙ M.leftCentreFunctor ⋙ forget M.oppositeEndCat ≅
      M.rightCentreFunctor ⋙ forget M.oppositeEndCat) [hφ : NatTrans.IsMonoidal φ.hom]
    (ψ : α ⋙ N.leftCentreFunctor ⋙ forget N.oppositeEndCat ≅
      N.rightCentreFunctor ⋙ forget N.oppositeEndCat) [hψ : NatTrans.IsMonoidal ψ.hom] :
    M.IsEquivalent N := by
  have h₁ := isCarriedAlong_of_centralize M.leftCentreFunctor M.rightCentreFunctor
    M.centralize_leftCentre_rightCentre α φ
  have h₂ := isCarriedAlong_of_centralize N.leftCentreFunctor N.rightCentreFunctor
    N.centralize_leftCentre_rightCentre α ψ
  let P := M.leftCentreFunctor ⋙ forget M.oppositeEndCat
  let Q := N.leftCentreFunctor ⋙ forget N.oppositeEndCat
  let ε := P.asEquivalence
  let _ : ε.functor.Monoidal := (inferInstance : P.Monoidal)
  let _ := ε.inverseMonoidal
  have := isMonoidal_inverseMonoidal ε
  have : ε.functor.Additive := inferInstanceAs P.Additive
  have : ε.functor.Linear k := inferInstanceAs (P.Linear k)
  have : ε.inverse.Additive := ε.inverse_additive
  have : ε.inverse.Linear k := ε.inverseLinear k
  have h₃ : IsCarriedAlong _ ε.functor M.oppositeEndCentreFunctor := h₁
  obtain ⟨e, he, hec⟩ := (h₃.inverse ε).trans h₂
  let i : (ε.inverse ⋙ Q).Monoidal := inferInstance
  have hQ : (ε.inverse ⋙ Q).IsEquivalence := inferInstance
  have hT := IsTensorFunctor.of_isEquivalence (k := k) (ε.inverse ⋙ Q)
  exact FinBimodCat.isEquivalent_of_oppositeEndBimodule (IsFusion.isIndecomposable k C.carrier)
    (IsFusion.isIndecomposable k D.carrier) hM hm hN ⟨ε.inverse ⋙ Q, i, hT, hQ, e, he, hec⟩

variable {C D : FinTensorCat.{w, v, u} k}

omit [IsAlgClosed k] [CharZero k] in
/-- The copy of a fusion category is fusion. -/
theorem isFusion_smallTensorCat [IsFusion k C.carrier] : IsFusion k (smallTensorCat C).carrier :=
  IsTensorEquivalent.isFusion
    ⟨smallUp C, inferInstance, IsTensorFunctor.of_isEquivalence (smallUp C), inferInstance⟩

omit [IsAlgClosed k] [CharZero k] in
/-- When the left action of the centre on a bimodule category is an equivalence with the bimodule
endofunctors, so is that on the copy. -/
theorem isEquivalence_left_small {M : FinBimodCat k C D}
    (hM : (M.leftCentreFunctor ⋙ forget M.oppositeEndCat).IsEquivalence) :
    ((smallBimodCat M).leftCentreFunctor ⋙
      forget (smallBimodCat M).oppositeEndCat).IsEquivalence :=
  have := Functor.isEquivalence_of_iso (smallLeftIso M)
  Functor.isEquivalence_of_comp_left (smallCentre C) _

/-- Let `M` and `N` be semisimple bimodule categories over fusion categories on which the left
actions of the centre are equivalences with the bimodule endofunctors. If one monoidal functor
between the centres turns the right action into the left one on both, then `M` and `N` are
equivalent. -/
theorem isEquivalent_of_turning [IsFusion k C.carrier] [IsFusion k D.carrier]
    {M N : FinBimodCat k C D} (hM : IsSemisimple M.carrier) (hm : ∃ m : M.carrier, ¬ IsZero m)
    (hN : IsSemisimple N.carrier)
    (hLM : ((leftCentreModule M).functor ⋙ forget M.oppositeEndCat).IsEquivalence)
    (hLN : ((leftCentreModule N).functor ⋙ forget N.oppositeEndCat).IsEquivalence)
    (α : DrinfeldCenter D.carrier ⥤ DrinfeldCenter C.carrier) [α.Monoidal] (φ : Turning M α)
    [hφ : NatTrans.IsMonoidal φ.hom] (ψ : Turning N α) [hψ : NatTrans.IsMonoidal ψ.hom] :
    M.IsEquivalent N := by
  have := isFusion_smallTensorCat (C := C)
  have := isFusion_smallTensorCat (C := D)
  obtain ⟨φ', hφ'⟩ := (exists_monoidal_small_iff M α).1 ⟨φ, hφ⟩
  obtain ⟨ψ', hψ'⟩ := (exists_monoidal_small_iff N α).1 ⟨ψ, hψ⟩
  obtain ⟨m, hm⟩ := hm
  exact isEquivalent_smallBimodCat_iff.1 (isEquivalent_of_turning_small
    (IsSemisimple.of_isEquivalence (smallBimodUp M))
    ⟨(smallBimodUp M).obj m, fun h => hm (IsZero.of_full_of_faithful_of_isZero _ _ h)⟩
    (IsSemisimple.of_isEquivalence (smallBimodUp N)) (isEquivalence_left_small hLM)
    (isEquivalence_left_small hLN) (smallCentreMap α) φ' (hφ := hφ') ψ' (hψ := hψ'))

end FurtherTheory.CentreAutoequivalence
