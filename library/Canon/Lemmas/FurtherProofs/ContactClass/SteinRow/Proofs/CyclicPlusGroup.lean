/-
Lemmas only: the infinite cyclic plus group passes from one diagram to all.
-/
import Canon.HeegaardFloer.Invariance.Proofs
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RealisedPlus
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfClassParity
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.HomogeneousGenerator
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.PlusSquare

/-!
# An infinite cyclic plus group on all diagrams

When the plus group over the integers of one admissible diagram is infinite cyclic in a structure,
the invariance of the homology makes it so for every admissible diagram.  On such a diagram the
relative grading is well defined modulo two, so a homogeneous hat class that goes to a generator
exists and is unique up to sign.

## Main results

* `FurtherProofs.ContactClass.isHomogeneousGenerator_of_equiv`: the generator on one diagram.
* `FurtherProofs.ContactClass.holdsForGenericPath_plusGroup_equiv`: from one diagram to all.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold3 HeegaardFloer FloerAnalysis
open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- The relative grading of the diagram is one for the signed coefficients. -/
theorem isRelativeDegree (hd : 0 < D.genus + 1 - 1) (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) : IsRelativeDegree (signedCoefficients or J G)
      fun x y => (pointed D hd).HasDegreeDifference x.1 y.1 where
  refl x := PointedDiagram.hasDegreeDifference_self _
  symm h := h.symm
  trans h h' := h.trans h'
  even h := FloerTheory.TorsionNonvanishing.even_of_hasDegreeDifference_self h
  of_ne_zero {x y n} h := by
    by_contra hxy
    refine h ?_
    unfold signedCoefficients AnalyticDiagram.integralHomology.count
    split_ifs
    · rfl
    · refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hc => hxy ?_
      exact ⟨φ, 1, fun _ => n, (hc.1 1).2 rfl, fun _ => (hc.2 n).2 rfl, by simp [maslovDifference]⟩

/-- Two generators of one degree in the relative grading. -/
theorem hasDegreeDifference_zero_iff (hd : 0 < D.genus + 1 - 1) (x y : D.Generator) :
    (pointed D hd).HasDegreeDifference x y 0 ↔ AnalyticDiagram.IsHomogeneousGenerator.sameDegree
      (fun (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
          (x.1 : D.SymProduct) y.1) (n : ℤ) =>
        HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
          D.basepoint φ n)
      (HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper)) := by
  constructor
  · rintro ⟨φ, μ, nw, hμ, hn, h⟩
    have h1 : μ = 2 * nw 0 := by
      have h2 : (0 : ℤ) = μ - 2 * ∑ i : Fin 1, nw i := h
      rw [Fin.sum_univ_one] at h2
      omega
    exact ⟨φ, nw 0, hn 0, h1 ▸ hμ⟩
  · rintro ⟨φ, n, hn, hμ⟩
    exact ⟨φ, 2 * n, fun _ => n, hμ, fun _ => hn, by simp [maslovDifference]⟩

/-- **The homogeneous generator on a diagram**: if the plus homology of a set of generators is
infinite cyclic, a homogeneous hat class that goes to a generator exists and is unique up to
sign. -/
theorem isHomogeneousGenerator_of_equiv [CompactSpace Y] (hd : 0 < D.genus + 1 - 1)
    {or : D.Orientations} {J : D.StructurePath} {G : Set D.Generator}
    (hsq : levelDifferential (signedCoefficients or J G) Flavour.plus.levels ∘ₗ
      levelDifferential (signedCoefficients or J G) Flavour.plus.levels = 0)
    (e : D.integralHomology or J Flavour.plus G ≃+ ℤ) :
    (∃ a, D.IsHomogeneousGenerator or J G a) ∧
      ∀ a b, D.IsHomogeneousGenerator or J G a → D.IsHomogeneousGenerator or J G b →
        a = b ∨ a = -b := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have h := isRelativeDegree hd or J G
  have hneg : ∀ x y n, n < 0 → signedCoefficients or J G x y n = 0 := fun x y n hn => if_pos hn
  have hr : (fun x y : G => (pointed D hd).HasDegreeDifference x.1 y.1 0) = _ :=
    funext fun x => funext fun y => propext (hasDegreeDifference_zero_iff hd x.1 y.1)
  have h1 := h.exists_model hneg hsq e
  have h2 := fun a b => h.eq_or_eq_neg_of_model hneg hsq e (a := a) (a' := b)
  rw [hr] at h1
  rw [hr] at h2
  exact ⟨h1, h2⟩

/-- **The infinite cyclic plus group passes to all diagrams.**  If the plus group of one admissible
diagram is infinite cyclic in a structure, at some path with each generic property, so is that of
each other admissible diagram, and there a homogeneous hat class that goes to a generator exists and
is unique up to sign. -/
theorem holdsForGenericPath_plusGroup_equiv [CompactSpace Y] [ConnectedSpace Y]
    {u : ∀ q : Y, TangentSpace (𝓡 3) q} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    {D₁ : AnalyticDiagram o} (hg₁ : 0 < D₁.genus)
    (h₁ : D₁.IsAdmissibleFor Flavour.plus (SmoothEulerStructure.mk u hu))
    (hZ : ∀ P, D₁.HoldsForGenericPath P → ∃ J₁, P J₁ ∧ ∀ or₁ : D₁.Orientations,
      Nonempty (D₁.integralHomology or₁ J₁ Flavour.plus
        (D₁.spinGenerators (SmoothEulerStructure.mk u hu)) ≃+ ℤ))
    (D : AnalyticDiagram o) (hg : 0 < D.genus) :
    D.HoldsForGenericPath fun J => IsAdmissibleDiagram univ D.lower D.upper {D.basepoint} →
      ∀ or : D.Orientations,
        Nonempty (D.integralHomology or J Flavour.plus
          (D.spinGenerators (SmoothEulerStructure.mk u hu)) ≃+ ℤ) ∧
        (∃ a, D.IsHomogeneousGenerator or J
          (D.spinGenerators (SmoothEulerStructure.mk u hu)) a) ∧
        ∀ a b, D.IsHomogeneousGenerator or J (D.spinGenerators (SmoothEulerStructure.mk u hu)) a →
          D.IsHomogeneousGenerator or J (D.spinGenerators (SmoothEulerStructure.mk u hu)) b →
            a = b ∨ a = -b := by
  by_cases hadm : IsAdmissibleDiagram univ D.lower D.upper {D.basepoint}
  swap
  · exact ⟨univ, isOpen_univ, trivial, univ, IsGδ.univ, dense_univ, fun _ _ h => absurd h hadm⟩
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hD : D.IsAdmissibleFor Flavour.plus (SmoothEulerStructure.mk u hu) :=
    FloerTheory.TorsionNonvanishing.isAdmissibleFor_plus (hd := hd)
      ((congrArg (IsAdmissibleDiagram univ D.lower D.upper) range_const).mpr hadm) _
  obtain ⟨-, -, P, hP, -, hD₁⟩ := (exists_linearEquiv_homology_of_diffeomorph_proved Y Y o o
    (Diffeomorph.refl (𝓡 3) Y ∞) (Manifold.Orientation.preserves_diffeomorph_refl o) u hu u hu
    (fun q => by simp [mfderiv_id]; rfl) _ rfl _ rfl Flavour.plus).2 D hg hD
  obtain ⟨m, -, P₁, hP₁, -, hiso⟩ := hD₁ D₁ hg₁ h₁
  obtain ⟨J₁, hJ₁, hZ₁⟩ := hZ P₁ hP₁
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and hP
    (levelDifferential_plus_comp_self (D := D) (SmoothEulerStructure.mk u hu))) fun J hJ _ or => ?_
  obtain ⟨e⟩ := ((hiso J J hJ.1 hJ.1).2 J₁ hJ₁).2 or
  obtain ⟨e'⟩ := hZ₁ (m or)
  exact ⟨⟨e.toAddEquiv.trans e'⟩, isHomogeneousGenerator_of_equiv hd (hJ.2 hadm or)
    (e.toAddEquiv.trans e')⟩

end FurtherProofs.ContactClass
