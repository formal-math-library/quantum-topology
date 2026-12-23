import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.TangleGeneral.Pointed.Proofs.Fibrewise

/-!
# Squares of restrictions, read on the pointed maps

A commuting square of diagrams restricts the coherent maps out of its last corner to the homotopy
fibre product of those out of two others.  If the levels of one corner are contractible, so that the
maps out of it are objects of the target, this is a weak equivalence as soon as it is one on the
pointed maps at each object.

## Main results

* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_lift_of_pointedMapSpace`
-/

universe u

open CategoryTheory Simplicial HigherCat
open CartesianMonoidalCategory (toUnit)

namespace FurtherTheorems.TangleHypothesis

variable {N : ℕ} {A₀ A B₀ B C : NUpleSimplicialSpace.{u} N}

/-- Restriction to the homotopy fibre product is a weak equivalence if it is one on the pointed maps
at each object of the target. -/
theorem isWeakEquivalence_lift_of_pointedMapSpace {j : A₀ ⟶ A} {i : B₀ ⟶ B} {f₀ : B₀ ⟶ A₀}
    {f : B ⟶ A} (w : i ≫ f = f₀ ≫ j) (hC : ∀ d, SSet.KanComplex (C.obj d))
    (hA₀ : ∀ d, IsWeakEquivalence (toUnit (A₀.obj d)))
    (h : ∀ x, IsWeakEquivalence (pointedMapSpace.map f₀ f w C x))
    (w' : coherentNat.precomp f C ≫ coherentNat.precomp i C =
      coherentNat.precomp j C ≫ coherentNat.precomp f₀ C) :
    IsWeakEquivalence (hoPullback.lift w') := by
  have kan : ∀ F : NUpleSimplicialSpace.{u} N, SSet.KanComplex (coherentNat F C) := fun F =>
    coherentNat.kanComplex_of_kanComplex hC
  have := kan A₀
  have := kan A
  have := kan B₀
  have := kan B
  have h₁ := isWeakEquivalence_hoPullback_map_of_fibres w'.symm fun c => by
    obtain ⟨x, hx⟩ := TangleGeneral.Pointed.exists_constAt_component hC hA₀ c
    exact ⟨_, hx.symm, SSet.const _, SSet.const _, _, rfl, h x⟩
  have h₂ := (isWeakEquivalence_hoPullback_lift_id (coherentNat.precomp j C)).comp h₁
  rw [hoPullback.lift_map] at h₂
  exact hoPullback.lift_congr _ (Category.id_comp _) (Category.comp_id _) ▸ h₂

end FurtherTheorems.TangleHypothesis
