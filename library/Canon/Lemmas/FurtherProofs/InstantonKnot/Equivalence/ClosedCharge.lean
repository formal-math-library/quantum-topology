/-
The charge of bundles over closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.MetricProblem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Charge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One

/-!
# The charge on closed manifolds

Over a closed four-manifold all connections on a bundle have the same charge.  It is the same for
equivalent bundles, so it does not depend on the metric.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.charge_eq_of_compactSpace`: all connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.charge_eq`: **equivalent bundles**.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A B : M → FormSpace}

/-- **The charge of a bundle over a closed manifold** is that of any connection. -/
theorem charge_eq_of_compactSpace (hA : F.IsConnection A) (hB : F.IsConnection B) :
    F.charge A = F.charge B := by
  have hi {A : M → FormSpace} (hA : F.IsConnection A) : Integrable (F.chargeDensity A) T.volume :=
    (continuous_chargeDensity hA).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := (integral_chargeDensity_sub_eq_zero hB hA (.of_compactSpace _)).2
  rw [integral_sub (hi hA) (hi hB), sub_eq_zero] at h
  rw [charge, charge, h]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N] [T2Space N]
  [CompactSpace N] {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}

omit [T2Space M] in
/-- **The charge of equivalent bundles** over closed manifolds is the same. -/
theorem IsEquivalence.charge_eq (h : F'.IsEquivalence F j U K) {B : N → FormSpace}
    (hB : F'.IsConnection B) (hA : F.IsConnection A) : F'.charge B = F.charge A := by
  set G := (1 : T.Stretch).comap h.contMDiff h.det_derivMatrix_pos
  have hj : (T'.stretch G).IsIsometry (T.stretch 1) j :=
    (h.isImage_comap fun _ : Unit => (1 : T.Stretch)).isIsometry ()
  have hs : univ ⊆ j.source := h.source_eq.ge
  obtain ⟨B', hB', hB'A⟩ := exists_isConnection_curvature (F' := F'.stretch G) (F := F.stretch 1)
    hj h.map_mul h.isCovered ((F.isConnection_components 1).2 hA) isClosed_univ hs
  have h1 (x : N) : (F'.stretch G).chargeDensity B' x =
      (F.stretch 1).chargeDensity ((1 : T.Stretch).components A) (j x) := by
    obtain ⟨R, hR, hRj⟩ := hj.exists_turn x (hs (mem_univ x))
    exact chargeDensity_eq_of_curvature hR (hB'A x (mem_univ x) R hRj)
  have h2 := hj.setIntegral_image hs
    ((F.stretch 1).chargeDensity ((1 : T.Stretch).components A))
  have h3 : j '' univ = univ := eq_univ_of_forall fun y => ⟨_, mem_univ _, h.apply_symm_apply y⟩
  rw [h3, setIntegral_univ, setIntegral_univ] at h2
  rw [← charge_stretch G hB, ← charge_stretch 1 hA,
    charge_eq_of_compactSpace ((F'.isConnection_components G).2 hB) hB', charge, charge, h2]
  simp only [h1]

end FurtherProofs.InstantonKnot.QuaternionBundle
