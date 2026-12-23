import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.FurtherProofs.WittPowers.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# Homology of weakly equivalent Kan complexes

## Main results

* `FurtherProofs.WittPowers.homology_map_eq_of_homotopyClass`: homotopic maps agree on homology.
* `FurtherProofs.WittPowers.isIso_homology_map`: a weak equivalence of Kan complexes is an
  isomorphism on homology.
-/

open CategoryTheory HigherCat

namespace FurtherProofs.WittPowers

/-- Maps with the same homotopy class agree on homology. -/
theorem homology_map_eq_of_homotopyClass {K L : SSet.{0}} {φ ψ : K ⟶ L}
    (h : HomotopyClass.mk φ = HomotopyClass.mk ψ) (n : ℕ) :
    (homology n).map φ = (homology n).map ψ :=
  congrArg (Quot.lift (fun f : K ⟶ L ↦ (homology n).map f)
    fun _ _ ⟨H⟩ ↦ H.congr_homologyMap (AddCommGrpCat.of ℤ) n) h

/-- A weak equivalence of Kan complexes is an isomorphism on homology. -/
theorem isIso_homology_map {K L : SSet.{0}} [SSet.KanComplex K] [SSet.KanComplex L]
    {φ : K ⟶ L} (hφ : IsWeakEquivalence φ) (n : ℕ) : IsIso ((homology n).map φ) := by
  obtain ⟨ψ, h, h'⟩ := hφ.exists_homotopyInverse
  refine ⟨(homology n).map ψ, ?_, ?_⟩
  · rw [← Functor.map_comp, homology_map_eq_of_homotopyClass h, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, homology_map_eq_of_homotopyClass h', CategoryTheory.Functor.map_id]

end FurtherProofs.WittPowers
