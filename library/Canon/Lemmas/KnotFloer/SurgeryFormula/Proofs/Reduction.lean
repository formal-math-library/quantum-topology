/-
The surgery formulas from comparisons in one diagram of the knot and one of the surgery.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.ClassPartition
import Canon.Lemmas.KnotFloer.SurgeryFormula.Assembly
import Canon.Lemmas.KnotFloer.SurgeryFormula.FlipTransfer
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereAxes
import Canon.Lemmas.KnotFloer.SurgeryFormula.Transfer

/-!
# Reduction to one pair of diagrams

Suppose that the knot complexes of all diagrams of a knot are equivalent to one complex and carry
sphere classes on both axes, so have one flip up to homotopy.  Then both surgery formulas hold as
soon as, for
one diagram `D₁` of the knot and one admissible diagram `D` of the surgery, the classes are
labelled and, given any property of the knot complexes of the generic paths of `D₁`, a generic
path of `D` has on each class the homology of a cone of such a complex with that property.  The
path of `D` comes first, as families of structures for triangles are chosen after those of the
two diagrams.

## Main results

* `KnotFloer.SurgeryFormula.integerSurgery_of_comparisons`: for the integer formula.
* `KnotFloer.SurgeryFormula.rationalSurgery_of_comparisons`: for the rational formula.
-/

open HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff DirectSum Polynomial

open Metric (sphere)

noncomputable section

namespace KnotFloer.SurgeryFormula

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D₁ : AnalyticDiagram (Manifold.sphereOrientation 3)} {z₁ : D₁.Surface}

/-- For every diagram of the knot the generic knot complexes have one flip up to homotopy and
are equivalent to those of a generic property of the diagram `D₁`. -/
theorem exists_generic_equivalent
    (hinv : ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface), 0 < D.genus →
        IsSecondBasepoint K D z → HoldsForKnotComplex K D z fun C =>
          FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
              (maslovPiece C.maslov) (alexanderLevel id fun x _ => (C.alexander x : ℚ))
              C.differential (maslovPiece M₀) (alexanderLevel id A₀) δ₀ ∧
            HasSphereColumn C ∧ HasSphereRow C)
    (hg₁ : 0 < D₁.genus)
    (hK₁ : IsSecondBasepoint K D₁ z₁) :
    ∃ P : KnotComplex D₁.Generator → Prop, HoldsForKnotComplex K D₁ z₁ P ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → HoldsForKnotComplex K D₀ z₀ fun C => HasFlipEquivalence C ∧
          ∀ C₁, P C₁ → Nonempty (KnotEquivalence C₁ C) := by
  obtain ⟨n, M₀, A₀, δ₀, hall⟩ := hinv
  refine ⟨fun C => FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
    (maslovPiece C.maslov) (alexanderLevel id fun x _ => (C.alexander x : ℚ)) C.differential
    (maslovPiece M₀) (alexanderLevel id A₀) δ₀, ?_, fun D₀ z₀ hg₀ hK₀ => ?_⟩
  · exact holdsForGenericPath_mono (hall D₁ z₁ hg₁ hK₁)
      fun J hJ => ⟨hJ.1, fun C hC => (hJ.2 C hC).1⟩
  refine holdsForGenericPath_mono (hall D₀ z₀ hg₀ hK₀)
    fun J hJ => ⟨hJ.1, fun C hC => ?_⟩
  obtain ⟨hf, hcol, hrow⟩ := hJ.2 C hC
  exact ⟨hasFlipEquivalence hcol hrow, fun C₁ hC₁ => nonempty_knotEquivalence hC₁ hf⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **The integer formula from comparisons on one pair of diagrams.** -/
theorem integerSurgery_of_comparisons
    (hinv : ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface), 0 < D.genus →
        IsSecondBasepoint K D z → HoldsForKnotComplex K D z fun C =>
          FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
              (maslovPiece C.maslov) (alexanderLevel id fun x _ => (C.alexander x : ℚ))
              C.differential (maslovPiece M₀) (alexanderLevel id A₀) δ₀ ∧
            HasSphereColumn C ∧ HasSphereRow C)
    {n : ℤ} (hn : n ≠ 0)
    (hg₁ : 0 < D₁.genus) (hK₁ : IsSecondBasepoint K D₁ z₁)
    (D : AnalyticDiagram o) (hD : D.IsAdmissible)
    (t : ZMod n.natAbs → SmoothEulerStructure (𝓡 3) Y) (hbij : Function.Bijective t)
    (h : ∀ P : KnotComplex D₁.Generator → Prop, HoldsForKnotComplex K D₁ z₁ P →
      D.HoldsForGenericPath fun J =>
        ∀ i : Fin n.natAbs,
          ∃ M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators (t (i : ℕ))) M},
          ∃ (C₁ : KnotComplex D₁.Generator) (hC₁ : HasFlipEquivalence C₁), P C₁ ∧
            HasRelativelyGradedEquiv (R := ZMod 2)
              (coneHomologyDegree C₁ hC₁ (fun k => (i : ℤ) + n * k) 1)
              (D.homologyDegree J .plus (D.spinGenerators (t (i : ℕ))) M)) :
    (∃ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface),
      0 < D₀.genus ∧ IsSecondBasepoint K D₀ z₀) ∧
    ∃ t : ZMod n.natAbs → SmoothEulerStructure (𝓡 3) Y, Function.Bijective t ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → HoldsForKnotComplex K D₀ z₀ fun C =>
          ∃ hC : HasFlipEquivalence C,
            IsTotalPlusHomology o (coneHomology C hC id n) ∧
            ∀ i : ℤ, IsSpinPlusHomology o (t (i : ZMod n.natAbs))
              (coneHomologyDegree C hC (fun k => i + n * k) 1) := by
  obtain ⟨P, hP, hall⟩ := exists_generic_equivalent hinv hg₁ hK₁
  refine ⟨⟨D₁, z₁, hg₁, hK₁⟩, t, hbij, fun D₀ z₀ hg₀ hK₀ =>
    holdsForGenericPath_mono (hall D₀ z₀ hg₀ hK₀) fun J₀ hJ₀ => ⟨hJ₀.1, fun C hC => ?_⟩⟩
  obtain ⟨hflip, hE⟩ := hJ₀.2 C hC
  refine ⟨hflip, integerSurgery_of_pieces C hflip hn D hD t
    (SpinClass.existsUnique_index_mem_spinGenerators D hbij)
    (holdsForGenericPath_mono (h P hP) fun J hJ => ⟨fun i x y m hx hy =>
      SpinClass.levelCount_eq_zero_of_notMem_spinGenerators D hx hy J m, fun i => ?_⟩)⟩
  obtain ⟨M, C₁, hC₁, hPC, hM⟩ := hJ i
  obtain ⟨E⟩ := hE C₁ hPC
  exact ⟨M, hasRelativelyGradedEquiv_trans (E.symm.hasRelativelyGradedEquiv _ hflip hC₁) hM⟩

/-- **The rational formula from comparisons on one pair of diagrams.** -/
theorem rationalSurgery_of_comparisons
    (hinv : ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface), 0 < D.genus →
        IsSecondBasepoint K D z → HoldsForKnotComplex K D z fun C =>
          FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
              (maslovPiece C.maslov) (alexanderLevel id fun x _ => (C.alexander x : ℚ))
              C.differential (maslovPiece M₀) (alexanderLevel id A₀) δ₀ ∧
            HasSphereColumn C ∧ HasSphereRow C)
    (p q : ℤ)
    (hg₁ : 0 < D₁.genus) (hK₁ : IsSecondBasepoint K D₁ z₁)
    (D : AnalyticDiagram o) (hD : D.IsAdmissible)
    (t : Fin p.natAbs → SmoothEulerStructure (𝓡 3) Y) (hbij : Function.Bijective t)
    (h : ∀ P : KnotComplex D₁.Generator → Prop, HoldsForKnotComplex K D₁ z₁ P →
      D.HoldsForGenericPath fun J =>
        ∀ i, ∃ M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators (t i)) M},
          ∃ (C₁ : KnotComplex D₁.Generator) (hC₁ : HasFlipEquivalence C₁), P C₁ ∧
            HasRelativelyGradedEquiv (R := ZMod 2)
              (coneHomologyDegree C₁ hC₁ (fun k => ((i : ℤ) + p * k) / q) 1)
              (D.homologyDegree J .plus (D.spinGenerators (t i)) M)) :
    (∃ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface),
      0 < D₀.genus ∧ IsSecondBasepoint K D₀ z₀) ∧
    ∃ t : Fin p.natAbs → SmoothEulerStructure (𝓡 3) Y, Function.Bijective t ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → HoldsForKnotComplex K D₀ z₀ fun C =>
          ∃ hC : HasFlipEquivalence C,
            IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X]
              (⨁ i : Fin p.natAbs, coneHomology C hC (fun k => ((i : ℤ) + p * k) / q) 1)) ∧
            ∀ i : Fin p.natAbs, IsSpinPlusHomology o (t i)
              (coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1) := by
  obtain ⟨P, hP, hall⟩ := exists_generic_equivalent hinv hg₁ hK₁
  refine ⟨⟨D₁, z₁, hg₁, hK₁⟩, t, hbij, fun D₀ z₀ hg₀ hK₀ =>
    holdsForGenericPath_mono (hall D₀ z₀ hg₀ hK₀) fun J₀ hJ₀ => ⟨hJ₀.1, fun C hC => ?_⟩⟩
  obtain ⟨hflip, hE⟩ := hJ₀.2 C hC
  refine ⟨hflip, rationalSurgery_of_pieces C hflip p q D hD t
    (SpinClass.existsUnique_index_mem_spinGenerators D hbij)
    (holdsForGenericPath_mono (h P hP) fun J hJ => ⟨fun i x y m hx hy =>
      SpinClass.levelCount_eq_zero_of_notMem_spinGenerators D hx hy J m, fun i => ?_⟩)⟩
  obtain ⟨M, C₁, hC₁, hPC, hM⟩ := hJ i
  obtain ⟨E⟩ := hE C₁ hPC
  exact ⟨M, hasRelativelyGradedEquiv_trans (E.symm.hasRelativelyGradedEquiv _ hflip hC₁) hM⟩

end KnotFloer.SurgeryFormula

end
