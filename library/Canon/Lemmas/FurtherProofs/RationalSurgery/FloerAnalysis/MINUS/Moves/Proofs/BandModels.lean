/-
Band models compare minus complexes at good paths.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.IsotopyModels
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Proofs.TriangleEquivalence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Complex
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.ParityZero

/-!
# Band models at good paths

The top of a band model has periodic classes of all jumps, is a cycle at generic paths by the
computations in the bands and has the greatest degree.  So, once the parities vanish and the
triangles count into the minus complexes for generic families, the models of short steps compare
the minus complexes of good paths.

## Main results

* `FloerAnalysis.DoublyPointed.IsGood.differential_comp_self_of_systems`: squares at good paths.
* `FloerAnalysis.MinusMoves.hasMinusBandModels_isGood`: the models at good paths.
-/

open Set Filter Topology HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- **The square of the differential vanishes at every good path** of a valid diagram, as soon as
the systems give the parity its laws. -/
theorem DoublyPointed.IsGood.differential_comp_self_of_systems
    (hS : MinusParity.SystemInputs) (P : DoublyPointed) (A : AnalyticData P.D) (J : P.Path)
    (hP : DoublyPointed.IsValid P) (hJ : P.IsGood A J) :
    P.differential J ∘ₗ P.differential J = 0 :=
  hJ.differential_comp_self hP fun x => DoublyPointed.parity_eq_zero hS hJ x

namespace MinusMoves

open Isotopy

/-- **Band models at good paths**, given the computations in the bands, the laws of the parity
and the triangles that count into the minus complexes for generic families. -/
theorem hasMinusBandModels_isGood
    (H : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
      (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ), 0 < r → r < 1 → 0 < η₀ →
      Real.sin φ ≠ 0 → (∀ p ∈ z, p ∉ circleSet D.lower) →
      ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
          ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
        ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, BandComputations (h η hη))
    (hS : MinusParity.SystemInputs)
    (hends : ∀ (M : MultiDiagram 4) (hk : M.k = 1) (m : Fin M.k) (q : M.Surface)
      (θ : M.Generator 1 2), M.IsAdmissible →
      DoublyPointed.IsValid (DoublyPointed.ofPair M m hk q 0 1 (by decide)) →
      DoublyPointed.IsValid (DoublyPointed.ofPair M m hk q 0 2 (by decide)) →
      HS.HasPrescribedJumps M θ →
      IsTopOfDegree M θ → ∀ Δ : MultiAnalyticData M,
        Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
          MinusTriangle.Ends (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
            (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) (fun _ : Fin 1 => M.w m)) :
    HasMinusBandModels DoublyPointed.IsGood := by
  refine hasMinusBandModels_of_computations H fun P Q G u u' h hq C hv₁ hv₂ Δ => ?_
  have hjumps := h.hasPrescribedJumps (bandTop h 0 1)
  have htop : IsTopOfDegree (bandQuadruple h) (bandTop h 0 1) := fun y =>
    h.exists_class_from_bandTop 0 1 (by decide) y
  exact hasTriangleEquivalence_of_top P.k_eq_one hv₁ hv₂ hq hjumps Δ
    (C.cycle Δ 0 1 (by decide)) htop
    (hends (bandQuadruple h) P.k_eq_one P.m P.z _ (isAdmissible_bandQuadruple h) hv₁ hv₂ hjumps
      htop Δ)
    (DoublyPointed.IsGood.differential_comp_self_of_systems hS)

end MinusMoves

end FurtherProofs.RationalSurgery.FloerAnalysis

end
