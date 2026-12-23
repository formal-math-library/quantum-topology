/-
Lemmas only: the complexes of a diagram as quotients of the twisted one.
-/
import Canon.HeegaardFloer.InfinityImage
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfClassParity
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Proofs.Ratio
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Proofs.RegularPath
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.TwistedQuotient

/-!
# Canonical orientations and quotients

When a system of orientations of a diagram is canonical, the complex `CF^∞` of any other system is a
quotient of the totally twisted complex, with signs that are trivial exactly for equivalent systems.

## Main results

* `HeegaardFloer.AnalyticDiagram.IsCanonicalOrientation.exists_untwisting`: this quotient.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The complexes of all systems of orientations are quotients of the twisted complex of a canonical
one. -/
theorem AnalyticDiagram.IsCanonicalOrientation.exists_untwisting {D : AnalyticDiagram o}
    (hg : 0 < D.genus) {or : D.Orientations} {s : Manifold.VectorFieldClass (𝓡 3) M}
    (h : D.IsCanonicalOrientation or s) :
    ∃ (b : ℕ) (κ : (Fin b → ℤ) →+ ℤ), D.HoldsForGenericPath fun J => ∀ or' : D.Orientations,
      (∀ x y, {n | integralCoefficients or' J (D.spinGenerators s) x y n ≠ 0}.Finite) ∧
      ∃ (V : Type) (χ : Multiplicative (Fin b → ℤ) →* ℤˣ) (δ : Module.End ℤ (V →₀ ℤ)) (U : V → V),
        Nonempty (Untwisting χ κ δ U (levelDifferential
          (integralCoefficients or' J (D.spinGenerators s)) Flavour.infinity.levels)
            fun p => (p.1, ⟨p.2 - 1, trivial⟩)) ∧
        (χ = 1 ↔ D.AreEquivalent or or' (D.spinGenerators s)) := by
  obtain ⟨hs, ⟨x₀, hx₀⟩, h⟩ := h
  have hd : 0 < D.genus + 1 - 1 := hg
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  have hz := basepoint_mem_offCurves D
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : CompactSpace D.Surface := (AnalyticBridge.pointed D hd).isOfType.compactSpace
  have hG (x : D.Generator) (hx : x ∈ D.spinGenerators s) (y : D.Generator) :
      y ∈ D.spinGenerators s ↔ Nonempty (Cls D.lower D.upper x y) :=
    SpinClass.mem_spinGenerators_iff_joined D hx
  obtain ⟨b, L, κ, hL, hL', hκ⟩ := exists_lattice_and_power ha hb hab hz
    ((hG x₀ hx₀ x₀).1 hx₀) fun ψ μ hμ => FloerTheory.TorsionNonvanishing.even_maslov_self
      (D := AnalyticBridge.pointed D hd) x₀ hμ
  refine ⟨b, κ, AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and h
    (AnalyticBridge.holdsForGenericPath_isRegular D hd)) fun J ⟨hJ, hr⟩ or' => ?_⟩
  obtain ⟨ρ, hρ, hρ', hw, he⟩ := exists_classRatio hg or or' s
  have hfin (x : D.Generator) (hx : x ∈ D.spinGenerators s) (y : D.Generator)
      (hy : y ∈ D.spinGenerators s) : Finite (Disc D.lower D.upper J x y) :=
    finite_disc_of_isAdmissibleFor hr hs hx hy
  have hnn := classMultiplicity_nonneg hr
  have hc (x y : D.spinGenerators s) (n : ℤ) :
      integralCoefficients or' J (D.spinGenerators s) x y n =
        ∑ᶠ τ : {τ : Disc D.lower D.upper J x.1 y.1 // classMultiplicity τ.1.1 D.basepoint = n},
          CoherentOrientation.diskSign or' (x := x.1) (y := y.1) J τ.1.1.1 τ.1.2.1 := by
    have := hfin x.1 x.2 y.1 y.2
    exact integralCount_eq ha hb hab hz hnn
      (fun _ _ φ O => CoherentOrientation.diskSign or' J φ O) n
  have hsq (x : D.Generator) (hx : x ∈ D.spinGenerators s) (v : D.Generator)
      (g : ℤ × (D.Surface → ℤ)) :
      ∑ᶠ c : {c : Composable D.lower D.upper J x v // classShift D.basepoint (glue c) = g},
        CoherentOrientation.diskSign or (x := x) (y := c.1.1) J c.1.2.1.1.1 c.1.2.1.2.1 *
          CoherentOrientation.diskSign or (x := c.1.1) (y := v) J c.1.2.2.1.1 c.1.2.2.2.1 = 0 := by
    by_cases hv : v ∈ D.spinGenerators s
    · have := fun y : D.spinGenerators s => hfin x hx y.1 y.2
      have := fun y : D.spinGenerators s => hfin y.1 y.2 v hv
      have : Finite (Composable D.lower D.upper J x v) := Finite.of_injective
        (β := Σ y : D.spinGenerators s, Disc D.lower D.upper J x y.1 × Disc D.lower D.upper J y.1 v)
        (fun c => ⟨⟨c.1, (hG x hx _).2 ⟨c.2.1.1.1⟩⟩, c.2⟩) fun ⟨y, τ⟩ ⟨y', τ'⟩ h => by
          simp only [Sigma.mk.injEq, Subtype.mk.injEq] at h
          obtain ⟨rfl, h⟩ := h
          rw [eq_of_heq h]
      exact finsum_composable_shift_eq_zero hr or
    · exact @finsum_of_isEmpty _ _ _ ⟨fun c => hv ((hG x hx v).2 ⟨glue c.1⟩)⟩ _
  obtain ⟨V, χ, δ, U, hU, hχ⟩ := exists_untwisting_of_hasLaurentHomology ha hb hab hz hL hL' hκ hG
    hx₀ hfin hnn hsq (hJ x₀ hx₀) hρ hρ'
    (w' := fun _ _ φ O => CoherentOrientation.diskSign or' J φ O) (fun x y φ O => hw x y φ J O) hc
  exact ⟨finite_of_count (w := fun _ _ φ O => CoherentOrientation.diskSign or' J φ O) hfin hc,
    V, χ, δ, U, hU, hχ.trans (he x₀ hx₀)⟩

end HeegaardFloer

end
