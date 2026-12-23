/-
Charts of the small solutions near a regular connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LineTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.CylinderSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# The small solutions near a regular connection

Let the linearised equation at a connection with bounded derivatives be onto, with a kernel of
dimension `k`.  For smooth perturbations the small solutions with gauge fixing are parametrised by a
ball of the Euclidean space of dimension `k`.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsSmoothTerm.exists_isZeroChart`: manifolds with
  bounded geometry.
* `FurtherProofs.InstantonKnot.SliceTerm.IsRegularAt.exists_isZeroChart`: cylinders.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace IsSobolevPiece)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
  {P : Perturbation F} {C : ℝ≥0}

private theorem sliceMap_zero (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) : P.sliceMap hA hb hC 0 = 0 := by
  have h1 : P.jetMap hA hC 0 = 0 := by
    refine Lp.ext ?_
    filter_upwards [P.toForm_jetMap hA hC (J := 0) .zero,
      Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h1 h2
    have h3 : (A + fun y => toForm ((0 : M → ImaginaryForm 4) y)) = A := by
      simp only [Pi.zero_apply, map_zero]
      exact add_zero A
    rw [h3, sub_self] at h1
    rw [h2]
    exact toForm.injective (h1.trans (map_zero _).symm)
  simp only [sliceMap, h1, map_zero, smul_zero, add_zero]

/-- **The small solutions near a regular connection** on a manifold with bounded geometry. -/
theorem IsSmoothTerm.exists_isZeroChart [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    (hP : P.IsSmoothTerm) {τ : M → ℝ} (hτ : IsSecondExhaustion T τ) {R R' : ℝ}
    (hR : F.imaginaryForms.IsCurvatureBound R) (hR' : F.imaginaryForms.forms.IsCurvatureBound R')
    {D : ℝ≥0} (hD : IsSobolevPiece I T.frame univ D) (hA : F.IsConnection A) {K : ℝ≥0}
    (hK : ∀ x, F.forms.orderSize 1 A x ≤ K) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) (h : (P.sliceDeriv hA hb hC 0).IsFredholm)
    (hs : Function.Surjective (P.sliceDeriv hA hb hC 0)) {k : ℕ}
    (hk : finrank ℝ (P.sliceDeriv hA hb hC 0).ker = k) {U : Set F.imaginaryForms.jets}
    (hU : U ∈ 𝓝 0) : ∃ r > 0, ∃ j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets,
      IsZeroChart (fun J => P.sliceMap hA hb hC J = 0) U r j := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := hP.exists_contDiff_sliceMap hA hK hb hC hD
  have h1 := isRegularRestriction hτ hR hR' hA hK hb hC (hΦ.differentiable (by simp) 0) hΦ'
  have := h.finite_ker
  have : FiniteDimensional ℝ (fderiv ℝ Φ 0).ker := h1.kerEquiv.symm.finiteDimensional
  exact InstantonKnot.exists_isZeroChart hΦ F.imaginaryForms.injective_toJet
    (fun J => (map_eq_zero_iff _ F.imaginaryValues.injective_jetValue).symm.trans
      (Eq.congr_left (hΦ' J))) (sliceMap_zero hA hb hC)
    (fun V hV => (eventually_exists_secondJets hA hb hC hΦ hΦ' h1 h hs hV).mono
      fun J hJ hJ0 => (hJ hJ0).imp fun L hL => ⟨hL.1, hL.2.1⟩)
    ((h1.surjective_iff h).2 hs) (h1.kerEquiv.finrank_eq.trans hk) hU

end Perturbation

/-- **The small solutions near a regular connection** over a cylinder. -/
theorem SliceTerm.IsRegularAt.exists_isZeroChart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N]
    [T2Space N] [CompactSpace N] [SecondCountableTopology N] {T : MetricFrame I N 3}
    {F : QuaternionBundle T} {S : SliceTerm F} {k : ℕ} {A : ℝ × N → FormSpace}
    (h : S.IsRegularAt A k) (hS : S.IsSmoothTerm) (hA : F.cylinder.IsConnection A) {K : ℝ≥0}
    (hK : ∀ p, F.cylinder.forms.orderSize 1 A p ≤ K) (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) {C : ℝ≥0}
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) {U : Set F.cylinder.imaginaryForms.jets}
    (hU : U ∈ 𝓝 0) : ∃ r > 0, ∃ j : EuclideanSpace ℝ (Fin k) → F.cylinder.imaginaryForms.jets,
      IsZeroChart (fun J => S.line.sliceMap hA hb hC J = 0) U r j := by
  have hF (c : ℝ) : F.cylinder.imaginaryForms.IsIdentification F.cylinder.imaginaryForms
      (translate N c) := (F.toMetricBundle.isIdentification_translate c).forms.restrict _ _
  obtain ⟨τ, hτ⟩ := T.exists_isEndSystem_cylinder
  obtain ⟨R, hR⟩ := MetricBundle.exists_isCurvatureBound_of_translate hF
  obtain ⟨R', hR'⟩ := MetricBundle.exists_isCurvatureBound_of_translate fun c => (hF c).forms
  obtain ⟨D, hD⟩ := T.exists_isSobolevPiece_cylinder
  obtain ⟨h1, h2, h3⟩ := h hA hb C hC
  have hS' : S.line.IsSmoothTerm := hS.perturbation _ _
  exact hS'.exists_isZeroChart hτ.isSecondExhaustion hR hR' hD hA hK hb hC h1 h2 h3 hU

end FurtherProofs.InstantonKnot
