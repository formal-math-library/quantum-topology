/-
Charts of the small solutions near a regular connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularZeros
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.SliceMap

/-!
# The small solutions near a regular connection

## Main results

* `FurtherProofs.Orbifold.Perturbation.IsSmoothTerm.exists_isZeroChart`: manifolds with
  bounded geometry.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace IsSobolevPiece)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm IsZeroChart)

open FurtherProofs.InstantonKnot (exists_isZeroChart)

open FurtherProofs.InstantonKnot (toForm)

open OrbifoldSpace

namespace Perturbation

open FurtherProofs.InstantonKnot (ImaginaryForm IsZeroChart)

open FurtherProofs.InstantonKnot (exists_isZeroChart)

open FurtherProofs.InstantonKnot (toForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
  {P : Perturbation F} {C : ℝ≥0}

omit [I.Boundaryless] in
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
theorem IsSmoothTerm.exists_isZeroChart [SigmaCompactSpace M] [T2Space M]
    (hP : P.IsSmoothTerm) {τ : M → ℝ} (hτ : IsSecondExhaustion T τ) {R R' : ℝ}
    (hR : F.imaginaryForms.IsCurvatureBound R) (hR' : F.imaginaryForms.forms.IsCurvatureBound R')
    {D : ℝ≥0} (hD : T.IsSobolevPiece univ D) (hA : F.IsConnection A) {K : ℝ≥0}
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

end FurtherProofs.Orbifold
