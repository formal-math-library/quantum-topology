/-
Complex framings and transported signs over the cylinder on the 3-sphere for equivalent pointwise
norms.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Comparison

/-!
# Equivalent norms give the same transported signs

Operators that agree on the smooth sections with compact support have the same complex framings, in
the spaces of two equivalent norms, and transport along two such families has the same sign.

## Main results

* `SingularInstanton.SobolevData.IsEquivalent.isTransportSign_iff`: transported signs agree.
* `SingularInstanton.SobolevData.IsEquivalent.isComplexFraming`: the complex framings agree.
-/

open scoped Quaternion Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton.SobolevData.IsEquivalent

variable {S S' : SobolevData} (h : S.IsEquivalent S')
include h

/-- Transport along operators that agree has the same sign. -/
theorem isTransportSign_iff {D D' : ℝ → ℝ → PairPath → PairPath}
    (hD : ∀ T r, ∀ φ ∈ S.testSections, D T r φ = D' T r φ)
    (h0 : ∀ T r, ∀ φ ∈ S.testSections, ∀ p, toQuaternion p.2 ∉ S.slice p.1 →
      valueAt (D T r φ) p = 0) {b b' : ℝ → Border PairPath PairPath} {s : ℤ} :
    S.IsTransportSign D b b' s ↔ S'.IsTransportSign D' b b' s := by
  simp only [IsTransportSign, h.extend_eq (hD _ _) (h0 _ _), h.domain_eq (hD _ _) (h0 _ _),
    h.values_eq, h.forms_eq]

/-- Operators that agree have the same complex framings, for complex structures that agree on the
sections over the open part. -/
theorem isComplexFraming {D D' J J' K K' : PairPath → PairPath}
    (hD : ∀ φ ∈ S.testSections, D φ = D' φ)
    (h0 : ∀ φ ∈ S.testSections, ∀ p, toQuaternion p.2 ∉ S.slice p.1 → valueAt (D φ) p = 0)
    (hJ : ∀ u, S.IsSupported u → mapClass J u = mapClass J' u)
    (hK : ∀ u, S.IsSupported u → mapClass K u = mapClass K' u) {b : Border PairPath PairPath}
    (hb : S.IsComplexFraming D J K b) : S'.IsComplexFraming D' J' K' b := by
  refine ⟨⟨h.testSections_eq ▸ hb.1.1, h.testForms_eq ▸ hb.1.2⟩, hb.2.mono fun ε h1 => ?_⟩
  obtain ⟨k, l, ψ, Q, M, e, hQ, hF⟩ := h1
  rw [← h.extend_eq hD h0, ← h.domain_eq hD h0, ← h.values_eq, ← h.forms_eq]
  have hψ (i : Fin k) : mapClass K (ψ i) = mapClass K' (ψ i) := by
    have h1 := hF.1
    rw [e] at h1
    let x := finProdFinEquiv (i, (0 : Fin 2))
    obtain ⟨h2, h3⟩ : x.divNat = i ∧ x.modNat = 0 :=
      Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (i, (0 : Fin 2)))
    have h4 : (if (x.modNat : ℕ) = 0 then ψ x.divNat else mapClass K (ψ x.divNat)) ∈ S.values ε :=
      h1 x
    rw [h2, h3] at h4
    exact hK _ (isSupported_of_mem h4)
  refine ⟨k, l, ψ, Q, M, e.trans (congrArg (fun χ : Fin k → SectionClass => (⟨k * 2, l * 2,
    fun j => if (j.modNat : ℕ) = 0 then ψ j.divNat else χ j.divNat, _, _⟩ :
      Border SectionClass SectionClass)) (funext hψ)), fun u hu i => ?_, hF⟩
  obtain ⟨w, hw⟩ := id hu
  rw [← hJ u (isSupported_of_mem hw.1), hQ u hu i]

end SingularInstanton.SobolevData.IsEquivalent
