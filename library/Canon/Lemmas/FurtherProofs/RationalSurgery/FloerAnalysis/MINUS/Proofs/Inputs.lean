/-
The inputs of the chain of moves, from the results on single moves.
-/
import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.DualRegular
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.IsotopyStep
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Proofs.DiffeomorphismLocal
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Proofs.HatInvariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Proofs.Stabilisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.DataChange
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.KnotComplex
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.MoveCases
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.ParityZero
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Refl
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MovesConnectDiagrams.Proofs

/-!
# The inputs of the chain of moves at good paths

Good paths are generic and valid diagrams have relative gradings.  So the chain of moves for good
paths rests on the results collected in `SingleMoveInputs`, and with the counts in nice diagrams
and the effect of extra pairs of basepoints on `FloerAnalysis.MinusLaws.MoveInputs`.

## Main definitions

* `FloerAnalysis.MinusLaws.SingleMoveInputs`: the results on single moves and paths.

## Main results

* `FloerAnalysis.MinusLaws.SingleMoveInputs.caseInputs`: the single moves.
* `FloerAnalysis.MinusLaws.SingleMoveInputs.moveInputs`: the inputs of the chain.
-/

open Set HeegaardFloer GridConcordance
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusLaws

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- The results from which, with the independence of the complex structure and the moves that
connect diagrams, the invariance under single moves is assembled for good paths. -/
structure SingleMoveInputs : Prop where
  /-- What the vanishing of the degeneration parities takes. -/
  systems : MinusParity.SystemInputs
  /-- The theorem on triangles. -/
  triangles : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
    M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
    (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K
  /-- The models of short steps for the hat complex. -/
  bandModels : Isotopy.HasBandModels
  /-- The models of short steps compare minus complexes. -/
  minusBandModels : MinusMoves.HasMinusBandModels DoublyPointed.IsGood
  /-- The models of slides compare minus complexes. -/
  minusModels : MinusMoves.HasMinusModels DoublyPointed.IsGood
  /-- One stabilisation in the region of the basepoint keeps the minus complex. -/
  modelInvariance : MinusMoves.HasMinusModelInvariance DoublyPointed.IsGood

namespace SingleMoveInputs

variable (I : SingleMoveInputs)

include I

/-- What a short step takes from the theorems on the hat complex. -/
private theorem stepInputs : Isotopy.StepInputs where
  iso :=
    { diffeomorphism := fun E E' e z he hE hz A A' =>
        areEquivalentForGenericPaths_of_offCurves E E' e he hE A A' z hz
      meet := fun _ A _ _ hP hQ => A.toNearlySymmetricData.exists_of_holdsForGenericPath hP hQ }
  nonempty_data M := M.nonempty_multiAnalyticData
  square := MinusMoves.holdsForGenericPath_hatSquare
  triangles := I.triangles
  models := I.bandModels

/-- Good paths of one valid diagram give equivalent minus complexes, for all data. -/
theorem refl (P : DoublyPointed) (hP : DoublyPointed.IsValid P) :
    P.AreEquivalentForGoodPaths DoublyPointed.IsGood P :=
  DoublyPointed.areEquivalentForGoodPaths_self hP fun A _ _ h₀ h₁ =>
    DoublyPointed.IsGood.areRelativelyEquivalent h₀ h₁ hP fun _ hJ =>
      DoublyPointed.parity_eq_zero I.systems hJ

/-- What the isotopies take. -/
theorem isotopyInputs : MinusMoves.IsotopyInputs DoublyPointed.IsGood where
  generic P _ A := P.holdsForGenericPath_isGood A
  gradings _ hP := hP.exists_isRelativeGrading
  biholomorphism := MinusMoves.areEquivalentForGoodPaths_of_biholomorphism I.refl
  dual _ _ _ _ h := h.of_dual
  step := MinusMoves.areEquivalentForGoodPaths_of_step
    (fun P _ A => P.holdsForGenericPath_isGood A) (fun _ hP => hP.exists_isRelativeGrading)
    (MinusMoves.areEquivalentForGoodPaths_of_biholomorphism I.refl) I.stepInputs I.minusBandModels

/-- Isotopies keep the hat complex. -/
theorem hatIsotopy (P Q : DoublyPointed) (hP : DoublyPointed.IsValid P)
    (hQ : DoublyPointed.IsValid Q)
    (h : P.D.IsIsotopic {P.z} Q.D {Q.z}) (A : AnalyticData P.D) (A' : AnalyticData Q.D) :
    AreHatEquivalentForGenericPaths A {P.z} A' {Q.z} :=
  MinusMoves.hatIsotopy_of_triangles I.triangles areEquivalentForGenericPaths_of_offCurves
    I.bandModels P Q hP hQ h A A'

/-- What the reduction of handleslides takes. -/
theorem slideInputs : DoublyPointed.SlideInputs DoublyPointed.IsValid DoublyPointed.IsGood where
  generic := I.isotopyInputs.generic
  gradings := I.isotopyInputs.gradings
  isotopy _ _ hP _ h := MinusMoves.areEquivalentForGoodPaths_of_isIsotopic I.isotopyInputs hP h
  hatIsotopy := I.hatIsotopy
  valid_dual _ hP := DoublyPointed.isValid_dual_iff.2 hP
  dual := I.isotopyInputs.dual
  comparison := MinusMoves.hasSlideComparison_of_triangles I.triangles I.minusModels

/-- **The single moves at good paths.** -/
theorem caseInputs : CaseInputs DoublyPointed.IsGood where
  isotopy := I.isotopyInputs
  hatIsotopy := I.hatIsotopy
  comparison := I.slideInputs.comparison
  diffeomorphism _ _ hP hQ h :=
    MinusMoves.areEquivalentForGoodPaths_of_diffeomorphism
      (fun P _ A => P.holdsForGenericPath_isGood A) I.refl hP hQ h
  stabilisation P Q hP _ h :=
    MinusMoves.areEquivalentForGoodPaths_of_isStabilisation I.isotopyInputs.generic
      I.isotopyInputs.gradings
      (fun _ _ hP hQ h => MinusMoves.areEquivalentForGoodPaths_of_diffeomorphism
        (fun P _ A => P.holdsForGenericPath_isGood A) I.refl hP hQ h)
      (fun _ _ hP hQ h _ _ _ _ hJ hJ' =>
        I.slideInputs.areRelativelyEquivalent_of_isHandleslide hP hQ h hJ hJ')
      I.modelInvariance P Q hP h
  refl := I.refl
  joined K hK :=
    haveI : ConnectedSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Subtype.connectedSpace
        (isConnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 zero_le_one)
    ((moves_connect_pointed_diagrams_proved _).1 K hK).2

/-- **The inputs of the chain of moves**, given the counts in nice diagrams and the effect of
extra pairs of basepoints. -/
theorem moveInputs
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
                degreeHomology (vPower (D.k - 1)) e)) :
    MoveInputs DoublyPointed.IsValid DoublyPointed.IsGood :=
  I.caseInputs.moveInputs (exists_isKnotGrading hnice hBP I.refl)
    (isMinusComplex_of_parity hnice hBP I.refl fun _ _ _ _ hJ =>
      DoublyPointed.parity_eq_zero I.systems hJ)

end SingleMoveInputs

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusLaws
