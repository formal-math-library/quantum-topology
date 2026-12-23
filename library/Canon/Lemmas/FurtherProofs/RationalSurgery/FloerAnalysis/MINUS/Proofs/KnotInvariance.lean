/-
The invariance of the minus complex, from the results on single moves.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.StatementOfMoves
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.HS.Proofs.Invariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.LINK.Proofs.TriangleEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Proofs.SlideModels
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Inputs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.ModelInvariance

/-!
# The invariance of the minus complex from single moves

The inputs of the chain of moves give a minus complex at the good paths of every diagram of a
knot and equivalences between those of isotopic knots, so one complex serves them all.  The counts
in nice diagrams are known.  The effect of extra pairs of basepoints and the models of steps and
slides follow from the theorem on triangles, one stabilisation from long necks, and the parity of
systems vanishes as triangles do not bubble, so what remains is that theorem.

## Main results

* `FloerAnalysis.MinusLaws.SingleMoveInputs.exists_minusComplex_invariant`: the invariant.
* `FloerAnalysis.MinusLaws.exists_minusComplex_invariant_of_triangles`: the same from triangles.
-/

open Set HeegaardFloer GridConcordance
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusLaws

open _root_.FloerAnalysis _root_.FloerAnalysis.MinusLaws
open FurtherProofs.RationalSurgery

/-- **The minus complex is an invariant of the isotopy class of the knot**, given the results on
single moves and the effect of extra pairs of basepoints. -/
theorem SingleMoveInputs.exists_minusComplex_invariant (I : SingleMoveInputs)
    (hBP : ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : PointedDiagram) (z : Fin D.k → D.Surface),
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
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M₀)
        (alexanderLevel id A₀) δ₀ ∧
      ∀ K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.IsotopicB K' →
      ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
        Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K' →
        letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
        D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
          (∀ (x y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
            (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
            IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
            (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
              (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 φ).Finite) ∧
          (∀ x : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
            {p : Σ y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
                WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 |
              IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) p.2 1 ∧
                (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
                  (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 p.1.1
                  p.2).Nonempty}.Finite) ∧
          minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J ∘ₗ
            minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J = 0 ∧
          (∃ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A) ∧
          ∀ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A →
            Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J) ∧
            FloerAnalysis.FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i
                (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J)
              (maslovPiece M₀) (alexanderLevel id A₀) δ₀ :=
  have hM := I.moveInputs counts_in_nice_diagrams_polygonDomain hBP
  exists_minusComplex_invariant_of K (IsGoodPath DoublyPointed.IsGood)
    (fun _ D _ _ _ => AnalyticBridge.finite_generator D)
    (fun _ _ _ _ h => hM.holdsForGenericPath_isGoodPath h)
    (fun _ _ _ _ h _ hJ => hM.isMinusComplex h hJ)
    fun _ _ _ h₁ d₁ _ _ _ h₂ d₂ _ hJ₁ _ hJ₂ => hM.areMinusEquivalent h₁ h₂ d₁ d₂ hJ₁ hJ₂

/-- A valid pair with one basepoint has a Maslov rule. -/
private theorem exists_isMaslovRule {M : MultiDiagram 4} {hk : M.k = 1} {m : Fin M.k}
    {q : M.Surface} {i j : Fin 4} {h : i ≠ j}
    (hv : DoublyPointed.IsValid (DoublyPointed.ofPair M m hk q i j h)) :
    ∃ N, Link.IsMaslovRule (M.pair i j h) N := by
  have : Subsingleton (Fin M.k) := Fin.subsingleton_iff_le_one.2 hk.le
  obtain ⟨N, _, hN⟩ := hv.exists_isRelativeGrading
  refine ⟨N, fun x y φ μ nw hμ hn => ?_⟩
  rw [maslovDifference, Fintype.sum_subsingleton _ m]
  exact (hN.sub_two_mul_eq x y φ μ (nw m) hμ (hn m)).symm

/-- The triangles at a top generator count into minus complexes. -/
private theorem hasTriangleEnds {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (M : MultiDiagram 4) (hk : M.k = 1) (m : Fin M.k) (q : M.Surface) (θ : M.Generator 1 2)
    (hadm : M.IsAdmissible)
    (h₁ : DoublyPointed.IsValid (DoublyPointed.ofPair M m hk q 0 1 (by decide)))
    (h₂ : DoublyPointed.IsValid (DoublyPointed.ofPair M m hk q 0 2 (by decide)))
    (hjumps : HS.HasPrescribedJumps M θ) (htop : MinusMoves.IsTopOfDegree M θ)
    (Δ : MultiAnalyticData M) :
    Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
      MinusTriangle.Ends (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
        (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) (fun _ : Fin 1 => M.w m) := by
  obtain ⟨_, hN₁⟩ := exists_isMaslovRule h₁
  obtain ⟨_, hN₂⟩ := exists_isMaslovRule h₂
  have : Subsingleton (Fin M.k) := Fin.subsingleton_iff_le_one.2 hk.le
  have hw : (fun _ : Fin 1 => M.w m) = M.w ∘ finCongr hk.symm :=
    funext fun _ => congrArg M.w (Subsingleton.elim _ _)
  obtain ⟨S, hS, h⟩ :=
    Link.holdsForGenericPaths_triangleEnds hp hp'
      (fun M Δ J hJ i j l hij hjl T _ =>
        have h := hJ i j hij; have h' := hJ j l hjl; have h'' := hJ i l (hij.trans hjl)
        ⟨Δ.hasTriangleFredholm hij.ne hjl.ne (hij.trans hjl).ne h.path h'.path h''.path hp hp' T,
          Δ.hasTriangleFredholmIndex hij.ne hjl.ne (hij.trans hjl).ne h.path h'.path h''.path hp
            hp' T⟩) hadm hjumps htop hN₁ hN₂ Δ
  exact ⟨S, hS, fun J hJ => (h J hJ).imp fun F ⟨hF, h'⟩ =>
    ⟨hF, fun K K' a b => hw ▸ (h' K K' a b).comp _⟩⟩

/-- **The minus complex is an invariant of the isotopy class of the knot**, given the theorem on
triangles. -/
theorem exists_minusComplex_invariant_of_triangles
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M₀)
        (alexanderLevel id A₀) δ₀ ∧
      ∀ K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.IsotopicB K' →
      ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
        Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K' →
        letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
        D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
          (∀ (x y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
            (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
            IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
            (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
              (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 φ).Finite) ∧
          (∀ x : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
            {p : Σ y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
                WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 |
              IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) p.2 1 ∧
                (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
                  (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 p.1.1
                  p.2).Nonempty}.Finite) ∧
          minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J ∘ₗ
            minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J = 0 ∧
          (∃ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A) ∧
          ∀ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A →
            Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J) ∧
            FloerAnalysis.FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i
                (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J)
              (maslovPiece M₀) (alexanderLevel id A₀) δ₀ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hS : MinusParity.SystemInputs := MinusParity.systemInputs
  have hfred := fun (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4)
      (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) =>
    Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' hij hjl hil 1
  have hband := Isotopy.hasBandModels_of_fredholm hp hp' hfred
  have hiso := Isotopy.areEquivalent_of_triangles_and_models htri hband
  refine SingleMoveInputs.exists_minusComplex_invariant
    { systems := hS
      triangles := htri
      bandModels := hband
      minusBandModels := MinusMoves.hasMinusBandModels_isGood
        (fun D z Q G r φ η₀ hr _ hη₀ hφ hz h =>
          Isotopy.eventually_bandComputations_of_fredholm hp hp' hfred D z Q G r φ η₀ hr hη₀ hφ
            hz h) hS (hasTriangleEnds hp hp')
      minusModels := MinusMoves.hasMinusModels_isGood
        (fun D D' z z' e hz _ _ hw hez hl hu =>
          HS.exists_slideQuadrupleModel hp hp' hfred hiso e hz hw hez hl hu) hS
          (hasTriangleEnds hp hp')
      modelInvariance := Stab.hasMinusModelInvariance hS }
    (fun K D z hK _ data D' hk' z' hK' hD' data' =>
      BP.exists_equivalent_tensor_vPower_of_moves hiso
        (HS.areEquivalent_of_triangles hp hp' hfred htri) K D z hK data D' hk' z' hK' hD' data')
    K

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusLaws

end
