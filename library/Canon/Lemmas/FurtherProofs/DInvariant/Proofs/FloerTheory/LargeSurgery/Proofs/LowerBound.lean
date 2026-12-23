import Canon.Lemmas.FloerTheory.LargeSurgery.ClassSum
import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.RankBridge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Proofs.EulerDiagram

/-!
# The lower bound for the number of towers

The generators of a diagram of a rational homology sphere fall into as many classes as its first
homology has elements, each with an odd number of generators, and an odd class has folded
homology.  So there are at least as many towers as elements.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.firstHomologyOrder_le_towerCount`: the bound.
-/

open scoped Manifold ContDiff

open Set Module HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.LargeSurgery

open _root_.FloerTheory.LargeSurgery

/-- **At least one tower for each element of the first homology.** -/
theorem firstHomologyOrder_le_towerCount (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (Manifold3.firstHomologyOrder M.carrier : ℤ) ≤ towerCount M := by
  classical
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  obtain ⟨D, hg, -⟩ := RationalGrading.exists_diagram M.orientation hM
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨a, b, u, lab, -, -, hfin, hcard, hlab, hodd⟩ :=
    CrossingRing.exists_label_of_isRationalHomologySphere hM D hg
  obtain ⟨J, hsq, htotal⟩ := exists_path D (holdsForGenericPath_towerCount_eq_folded hM D hg)
  have := Fintype.ofFinite
    ((Fin D.genus → ℤ) ⧸ Submodule.span ℤ (range (CrossingRing.degreeMatrix u b)))
  let E : (Σ η, {y : D.Generator | lab y = η}) ≃ (univ : Set D.Generator) :=
    { toFun := fun p => ⟨p.2.1, mem_univ _⟩
      invFun := fun y => ⟨lab y.1, y.1, rfl⟩
      left_inv := by rintro ⟨η, y, rfl⟩; rfl
      right_inv := fun _ => rfl }
  have h := add_card_le_finrank_ker
    (cc := fun η (x y : {y : D.Generator | lab y = η}) => levelCount SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
    E (fun _ _ _ _ => rfl) (fun η η' x y n hne => ?_) hsq (fun η => ?_)
  · rw [← hcard, Nat.card_eq_fintype_card]
    change (_ : ℤ) ≤ towerCount { carrier := M.carrier, orientation := M.orientation }
    omega
  · exact levelCount_eq_zero_of_label_ne (fun x y h => (hlab x y).1 h) J
      (fun e => hne (x.2.symm.trans (e.trans y.2))) n
  · rw [Nat.card_coe_set_eq]
    exact hodd η

end FurtherProofs.DInvariant.FloerTheory.LargeSurgery

end
