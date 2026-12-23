/-
Good paths of diagrams of knots give gradings.
-/
import Canon.FloerAnalysis.IndexFormula.Proofs
import Canon.Lemmas.FloerAnalysis.Grid.GradingExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.GenericGoodPaths
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.ValidDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.Grid.PresentationExists

/-!
# Gradings at good paths

On a diagram of a knot some good path carries a copy of the hat complex that compares with a grid
diagram of the knot, and so has gradings in the normalised sense; gradings pass to every other good
path because the complexes of two good paths correspond.

## Main results

* `FloerAnalysis.MinusLaws.exists_isKnotGrading_of_isGood`: gradings, given the comparison.
-/

open Set HeegaardFloer GridConcordance
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace MinusLaws

/-- **Gradings at every good path** of a diagram of a knot, given the counts in nice diagrams,
the effect of extra pairs of basepoints, the square of the minus differential up to a multiple of
`U` and the change of good paths. -/
theorem exists_isKnotGrading_of_isGood
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hnice : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
      A.HoldsForGenericPath fun J => ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
          (∀ f, FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
              (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
                IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
            (¬ (D.genus = 2 ∧ D.k = 1) →
              Odd (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                (torus (range ∘ D.upper)) x.1 y.1 φ).ncard) ∧
            Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
                x.1 y.1) (_ : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
              unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
          ((¬ ∃ f, FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
              (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
                IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
            moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 φ = ∅))
    (hBP : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
      ∀ (data : AnalyticData D) (D' : PointedDiagram), D'.k = 1 →
      ∀ z' : Fin D'.k → D'.Surface,
      D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K → D'.IsAdmissible →
      ∀ data' : AnalyticData D',
      ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
        ∀ J J', P J → P' J' →
          (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
          (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
            Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
            ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
          ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
            IsHatComplex D' J' (Set.finite_range z').toFinset C' →
            Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
            ∃ μ a : ℤ,
              C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) μ a) ∧
              (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + μ) (s + a) ≃ₗ[ZMod 2]
                GradedModule.GradedTensor (ZMod 2)
                  (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                  (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                    fun _ => (p.2 : ℚ)) (e, s))) ∧
              ∀ e : ℤ, Nonempty (degreeHomology C (e + μ) ≃ₗ[ZMod 2]
                degreeHomology (vPower (D.k - 1)) e))
    (hminus : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface) (i : Fin D.k), D.k = 1 →
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → ∀ A : AnalyticData D,
        A.HoldsForGenericPath fun J => ∀ x : D.Generator, ∃ a : ZMod 2,
          minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i) J
            (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i) J
              (Finsupp.single x 1)) =
            Finsupp.single x (MvPolynomial.C a * MvPolynomial.X 0))
    {P : DoublyPointed} (hP : IsDoublyPointedDiagramOf P K) {A : AnalyticData P.D}
    (hrefl : ∀ J J', P.IsGood A J → P.IsGood A J' → P.AreCorresponding J P J')
    {J : P.Path} (hJ : P.IsGood A J) : ∃ M L, P.IsKnotGrading J M L := by
  have : Subsingleton (Fin P.D.k) := by rw [P.k_eq_one]; infer_instance
  obtain ⟨n, G₀, hn, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hv := isValid_of_isDoublyPointedDiagramOf hP
  obtain ⟨hG', hcmp⟩ := Grid.exists_gridComparison hG
    existsUnique_isMaslovIndex_and_index_formula_proved hnice hBP
  obtain ⟨J₁, hall⟩ := Grid.exists_of_holdsForGenericPath A.toNearlySymmetricData
    (A.holdsForGenericPath_forall (P := fun (b : Option Bool) (J' : P.Path) =>
      b.elim (P.IsGood A J') fun c => cond c
        (∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
          IsHatComplex P.D J' (Set.finite_range fun _ : Fin P.D.k => P.z).toFinset C ∧
          (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
          (tildeComplex G₀.transpose).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
        (∀ x : P.D.Generator, ∃ a : ZMod 2,
          P.differential J' (P.differential J' (Finsupp.single x 1)) =
            Finsupp.single x (MvPolynomial.C a * MvPolynomial.X 0))) fun b => by
      rcases b with _ | _ | _
      exacts [P.holdsForGenericPath_isGood A,
        hminus P.D (fun _ => P.z) P.m P.k_eq_one hP A,
        hcmp P.D (fun _ => P.z) P.k_eq_one hP hv.isRigid.isAdmissible A])
  obtain ⟨C, μ, κ, hC, hdeg, hequiv⟩ := hall (some true)
  rw [Grid.finite_range_toFinset_eq P.m fun _ : Fin P.D.k => P.z] at hC
  exact (hrefl J₁ J (hall none) hJ).gradings.1 (Grid.exists_isGrading_of_tildeComplex P.m hG' hC
    hv.mem_offCurves hdeg hequiv (hall (some false)))

end MinusLaws

end FurtherProofs.RationalSurgery.FloerAnalysis
