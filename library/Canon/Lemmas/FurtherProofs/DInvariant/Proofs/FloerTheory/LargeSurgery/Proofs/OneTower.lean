import Canon.Lemmas.FloerTheory.LargeSurgery.ClassSum
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.RankBridge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.GeneratorClasses

/-!
# One tower for each `Spin^c` structure

A rational homology sphere has as many classes of generators as its first homology has elements,
each with an odd number of generators.  So when it has as many towers, each class has one, and
`HF^∞` modulo two is the Laurent polynomials for every structure.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.holdsForGenericPath_infinity_equiv_laurent`:
  one tower for each. -/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set Module HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.LargeSurgery

open _root_.FloerTheory.LargeSurgery

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **One tower for each structure** from as many towers as elements of the first homology. -/
theorem holdsForGenericPath_infinity_equiv_laurent
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hcount : towerCount { carrier := Y, orientation := o } = Manifold3.firstHomologyOrder Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus) :
    D.HoldsForGenericPath fun J =>
      (∀ v, levelDifferential (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.infinity.levels
        (levelDifferential (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.infinity.levels v) = 0) ∧
      Nonempty (levelHomology (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹]) := by
  classical
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨a, b, u, lab, -, -, hfin, hcard, hlab, hodd⟩ :=
    CrossingRing.exists_label_of_isRationalHomologySphere hY D hg
  obtain ⟨x₀, hx₀⟩ := SpinClass.spinGenerators_nonempty D hY hg t
  have ht : D.spinGenerators t = {y | lab y = lab x₀} := Set.ext fun y =>
    (SpinClass.mem_spinGenerators_iff_joined D hx₀).trans ((hlab x₀ y).trans eq_comm)
  obtain ⟨U, hUo, hU, S, hS, hSd, hP⟩ := holdsForGenericPath_and D
    (holdsForGenericPath_towerCount_eq_folded hY D hg)
    (holdsForGenericPath_infinity_sq hY D hg {y | lab y = lab x₀}
      fun x y h => by simp only [mem_ofPred_eq, (hlab x y).1 h])
  refine ⟨U, hUo, hU, S, hS, hSd, fun J hJ => ?_⟩
  obtain ⟨⟨hsq, htotal⟩, hsqt⟩ := hP J hJ
  rw [ht]
  refine ⟨hsqt, ?_⟩
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  have H := isGradedBy_levelCount J.1 (hM {y | lab y = lab x₀})
    (RationalGrading.gradingIndeterminacy_eq_zero hY D hg _)
  refine nonempty_infinity_equiv_laurent_of_finrank H
    (foldedDifferential_sq H hsqt) ?_
  -- the labels split the complex of all generators
  have := Fintype.ofFinite
    ((Fin D.genus → ℤ) ⧸ Submodule.span ℤ (range (CrossingRing.degreeMatrix u b)))
  let E : (Σ η, {y : D.Generator | lab y = η}) ≃ (univ : Set D.Generator) :=
    { toFun := fun p => ⟨p.2.1, mem_univ _⟩
      invFun := fun y => ⟨lab y.1, y.1, rfl⟩
      left_inv := by rintro ⟨η, y, rfl⟩; rfl
      right_inv := fun _ => rfl }
  refine finrank_folded_eq_one_of_sum
    (cc := fun η (x y : {y : D.Generator | lab y = η}) => levelCount SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J.1 (x.1 : D.SymProduct) (y.1 : D.SymProduct))
    E (fun _ _ _ _ => rfl) (fun η η' x y n hne => ?_) hsq (fun η => ?_) ?_ (lab x₀)
  · exact levelCount_eq_zero_of_label_ne (fun x y h => (hlab x y).1 h) J.1
      (fun e => hne (x.2.symm.trans (e.trans y.2))) n
  · rw [Nat.card_coe_set_eq]
    exact hodd η
  · rw [hcount, ← hcard, Nat.card_eq_fintype_card] at htotal
    exact_mod_cast (htotal.symm.trans (add_comm _ _))

end FurtherProofs.DInvariant.FloerTheory.LargeSurgery

end
