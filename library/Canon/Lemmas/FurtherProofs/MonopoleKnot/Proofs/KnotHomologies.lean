/-
Instanton and monopole knot homology detect the genus, if both theories obey their laws.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Proofs.KnotData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.TopSummand
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.KnotGenus

/-!
# Instanton and monopole knot homology detect the genus

The theorem for both homologies of a knot, from the laws of instanton and of monopole homology.

## Main result

* `MonopoleKnot.khi_khm_genus_of_laws`
-/

open scoped Manifold ContDiff TensorProduct
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **Instanton and monopole knot homology detect the genus**, if both theories obey their laws. -/
theorem khi_khm_genus_of_laws (L : InstantonKnot.Laws) (L' : Laws)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (Nonempty (KnotData K) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥(D.orientations.suturedHomology D.geometry.closure) ∧
          iSupIndep D.khi ∧
          (⨆ i, D.khi i) = D.orientations.suturedHomology D.geometry.closure ∧
          D.khi (Knot.genus K : ℤ) ≠ ⊥ ∧ ∀ i : ℤ, (Knot.genus K : ℤ) < |i| → D.khi i = ⊥) ∧
      (∃ C : Sutured.KnotClosure K, 2 ≤ C.closure.genus) ∧
      ∀ C : Sutured.KnotClosure K, 2 ≤ C.closure.genus →
        (∀ s ∈ C.closure.spincStructures, ∃! i : ℤ, s ∈ C.summandStructures i) ∧
        ∀ i : ℤ, (∃ V : ModuleCat.{0} ℤ, C.IsMonopoleSummand i V) ∧
          ∀ V : ModuleCat.{0} ℤ, C.IsMonopoleSummand i V →
            (i = (Knot.genus K : ℤ) → Nontrivial (ℂ ⊗[ℤ] V)) ∧
              ((Knot.genus K : ℤ) < |i| → Subsingleton (ℂ ⊗[ℤ] V)) := by
  obtain ⟨h₀, h⟩ := InstantonKnot.khi_genus_of_hasSameSummands L (K := K)
    (InstantonKnot.hasSameSummands_ofKnotData L)
  refine ⟨⟨h₀, fun D => ?_⟩, L'.khm_genus⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h D
  exact ⟨D.knotHomology_eq ▸ h1, h3, h2.trans D.knotHomology_eq, h4,
    fun i hi => h5 i ((lt_abs.1 hi).imp id lt_neg_of_lt_neg)⟩

end FurtherProofs.MonopoleKnot
