/-
Every braided autoequivalence of the centre comes from an invertible bimodule category.
-/
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Injective
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Realisation
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.RealiseLarge
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.Dual.CompositeExistence

/-!
# Invertible bimodule categories and braided autoequivalences of the centre

Let `C` be a fusion category over an algebraically closed field of characteristic zero. If `M`
realises a braided autoequivalence `α` of the centre and `N` its inverse, then the composites of `M`
and `N` realise the identity, as `C` does, so they are `C` and `M` is invertible.

* `FurtherTheory.CentreAutoequivalence.Realises.isEquivalent`: a bimodule category is determined by
  the functor that it realises.
* `FurtherTheory.CentreAutoequivalence.exists_isInvertible_turning`: every braided autoequivalence
  of the centre is realised by an invertible bimodule category.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w

namespace FurtherTheory.CentreAutoequivalence

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [IsFusion k C.carrier]

/-- Bimodule categories that realise the same functor are equivalent. -/
theorem Realises.isEquivalent {M N : FinBimodCat k C C}
    {α : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier} [α.Monoidal] (hM : Realises M α)
    (hN : Realises N α) : M.IsEquivalent N := by
  obtain ⟨φ, hφ⟩ := hM.exists_turning
  obtain ⟨ψ, hψ⟩ := hN.exists_turning
  exact isEquivalent_of_turning hM.isSemisimple hM.exists_not_isZero hN.isSemisimple
    hM.isEquivalence hN.isEquivalence α φ ψ

/-- **Every braided autoequivalence `α` of the centre of a fusion category comes from an invertible
bimodule category** `M`: acting on `M` by `α z` from the left is acting by `z` from the right. -/
theorem exists_isInvertible_turning (α : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier)
    [α.Braided] [α.Additive] [α.Linear k] [α.IsEquivalence] :
    ∃ M : FinBimodCat k C C, M.IsInvertible ∧ ∃ φ : Turning M α, NatTrans.IsMonoidal φ.hom := by
  let E := α.asEquivalence
  let _ : E.functor.Braided := ‹α.Braided›
  let _ : E.inverse.Braided := inverseBraided E
  have hE : E.IsMonoidal := isMonoidal_inverseMonoidal E
  have : E.functor.Additive := ‹α.Additive›
  have : E.functor.Linear k := ‹α.Linear k›
  have : E.inverse.Additive := E.inverse_additive
  have : E.inverse.Linear k := E.inverseLinear (R := k)
  obtain ⟨M, h₁, h₂, h₃, h₄⟩ := exists_realisation E.functor
  have hM : Realises M E.functor := ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨N, h₁, h₂, h₃, h₄⟩ := exists_realisation E.inverse
  have hN : Realises N E.inverse := ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨P, ⟨c⟩⟩ := FinBimodCat.exists_composite M N
  obtain ⟨Q, ⟨d⟩⟩ := FinBimodCat.exists_composite N M
  have : NatTrans.IsMonoidal E.counitIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal E.counitIso.inv)
  have : NatTrans.IsMonoidal E.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal E.unit)
  obtain ⟨F, hF⟩ := ((hM.comp hN c).of_iso E.counitIso.symm).isEquivalent (realises_regular C)
  obtain ⟨G, hG⟩ := ((hN.comp hM d).of_iso E.unitIso).isEquivalent (realises_regular C)
  exact ⟨M, ⟨N, ⟨c.postcomp F hF⟩, ⟨d.postcomp G hG⟩⟩, hM.exists_turning⟩

end FurtherTheory.CentreAutoequivalence
