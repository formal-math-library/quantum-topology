import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Canon.Lemmas.FloerAnalysis.SURG.WindingLevels

/-!
# The large surgery theorem for the plus flavour

Let the counts of a winding triple have their formal properties.  On a middle class the selected
triangles give a map over `F₂[U]` to the knot complex whose part onto the hook is triangular,
hence bijective.  So the plus complex of the class, with the counts of discs of each multiplicity
at `w`, is the quotient complex `A⁺ₛ` of the knot complex at the label of the class.

## Main results

*
  `FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame.surgeryLabel_eq_of_minusDifferential_ne_zero`:
  the label is kept by the differential over `F₂[U]`. -/

noncomputable section

open scoped Manifold ContDiff Real

open Set Function HeegaardFloer Manifold3

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery _root_.FloerAnalysis.Surgery.WindingFrame

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {F : WindingFrame S d} {a b : ℕ} {Hb H : Fin d → ℝ → ℝ}

/-- **The label is kept over `F₂[U]`**: every class of discs keeps it. -/
theorem surgeryLabel_eq_of_minusDifferential_ne_zero
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    {Mb : Fin d → ℝ × ℝ → ℝ} {Hw : Fin d → ℝ → ℝ} (hHw : F.IsWindingLifts a b Mb Hw)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)))
    (h : minusDifferential (range ∘ F.lower) (range ∘ F.winding a b) (fun _ : Fin 1 => F.wPoint) J
      (Finsupp.single x 1) y ≠ 0) :
    surgeryLabel (a + b + 1) (F.winding a b) Hw y.1 =
      surgeryLabel (a + b + 1) (F.winding a b) Hw x.1 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ F.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ F.winding a b)) :=
    ((F.tripleW a b).pair 0 1 (by decide)).finite_generator
  obtain ⟨k, hk⟩ : ∃ k : Fin 1 →₀ ℕ, (diskCount SymmetricProductSpace.mk (range ∘ F.lower)
      (range ∘ F.winding a b) J x.1 y.1 fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ F.lower)
          (range ∘ F.winding a b) φ μ → μ = 1) ∧
          ∀ (_ : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower)
            (range ∘ F.winding a b) F.wPoint φ n ↔ n = k 0) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine h ((MinusDifferential.single_apply x y).trans
      (finsum_eq_zero_of_forall_eq_zero fun k => ?_))
    simp only [Fin.forall_fin_one] at hall ⊢
    rw [hall k, map_zero]
  obtain ⟨φ, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hk
  refine surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower (F.isCurveFamily_winding a b)
    hW.apply_one hHw.isLift hHw.add_two_pi (fun j => ?_) φ
  simp only [windingDegree]
  split_ifs
  · rw [Int.cast_neg, neg_eq_zero]
    exact_mod_cast ZMod.natCast_self (a + b + 1)
  · exact Int.cast_zero

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame
