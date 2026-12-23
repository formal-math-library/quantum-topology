import Canon.Lemmas.FoundationalLemmas.LocalizationExistence
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.IsofibrationEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange

/-!
# Isofibrations of coCartesian fibrations

A map of coCartesian fibrations that keeps coCartesian edges factors, over the base, as an
equivalence followed by an isofibration that keeps them too.

## Main results

* `InfinityCat.exists_isIsofibration_over`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- A map of coCartesian fibrations that keeps coCartesian edges is equivalent over the base to an
isofibration that does. -/
theorem exists_isIsofibration_over {B M T : SSet.{u}} [Quasicategory B] {s : M ⟶ B} {ρ : T ⟶ B}
    (hs : IsCoCartesianFibration s) (hρ : IsCoCartesianFibration ρ) {R : M ⟶ T} (hR : R ≫ ρ = s)
    (hRc : ∀ e : M _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge ρ (R.app _ e)) :
    ∃ (N : SSet.{u}) (w : M ⟶ N) (S : N ⟶ T), w ≫ S = R ∧ IsEquivalenceOver s (S ≫ ρ) w ∧
      InfinityCat.IsIsofibration S ∧ IsCoCartesianFibration (S ≫ ρ) ∧
      ∀ e : N _⦋1⦌, IsCoCartesianEdge (S ≫ ρ) e → IsCoCartesianEdge ρ (S.app _ e) := by
  have := hs.1
  have := hρ.1
  have := quasicategory_of_innerFibration s
  have := quasicategory_of_innerFibration ρ
  obtain ⟨N, w, S, hwS, hw, hS⟩ := FoundationalLemmas.exists_isofibration_factorization R
  have := hw.2.1
  have hS' := (SSet.isIsofibration_iff_infinityCat _).1 hS
  have hwo : IsEquivalenceOver s (S ≫ ρ) w :=
    hw.isEquivalenceOver_of_isIsofibration (isIsofibration_of_isCoCartesianFibration hs)
      (LanglandsTheory.isIsofibration_comp hS' (isIsofibration_of_isCoCartesianFibration hρ))
      (by rw [reassoc_of% hwS, hR])
  have hN := hwo.isCoCartesianFibration hs
  refine ⟨N, w, S, hwS, hwo, hS', hN, fun e he => ?_⟩
  obtain ⟨-, -, w', hw', hw'c, -, hw'w⟩ := CatTransfer.exists_inverse_preserving hs hN hwo
  have h := CatTransfer.areNaturallyEquivalentOver_comp_right S rfl hw'w
  rw [Category.assoc, hwS, Category.id_comp] at h
  exact (CatTransfer.isCoCartesianEdge_app_iff hρ h e).1 (hRc _ (hw'c e he))

end InfinityCat
