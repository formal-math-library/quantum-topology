/-
The Euler number when there are finitely many flat connections up to gauge.
-/
import Canon.Lemmas.Gauge.Holonomy.Existence
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Parameters
import Canon.Lemmas.Gauge.SeifertRigid.Classes
import Canon.Lemmas.Manifold3.SeifertBlocks.EulerNumber

/-!
# The Euler number is not zero

A closed manifold with Seifert blocks and finitely many classes of flat `SU(2)`-connections has
no non-trivial homomorphism of its fundamental group to the integers, so its Euler number is not
zero.

## Main results

* `Manifold3.SeifertBlocks.eulerSum_ne_zero_of_finite_gauge_classes`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- With finitely many flat connections up to gauge the Euler number is not zero. -/
theorem eulerSum_ne_zero_of_finite_gauge_classes (B : SeifertBlocks o α β a b)
    (hβ : ∀ i, 0 < β i)
    (hfin : ∃ T : Finset (Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)),
      ∀ A : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
        ∃ A' ∈ T, Gauge.GaugeEquivalent A A') :
    Gauge.SeifertLeadingTerm.eulerSum (fun i => (β i).toNat) (fun i => -α i) ≠ 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hrep := Gauge.exists_finset_monoidHom_of_finite_gauge_classes
    (by rw [finrank_euclideanSpace_fin]; norm_num) hfin x
  have h := B.sum_slope_ne_zero (fun i => (hβ i).ne') (x := x) fun f =>
    of_not_not fun hf => Gauge.not_finite_representations_of_hom_int hf hrep
  rw [Gauge.SeifertLeadingTerm.eulerSum, ← neg_ne_zero, ← Finset.sum_neg_distrib]
  refine fun h0 => h ((Finset.sum_congr rfl fun i _ => ?_).trans h0)
  have hb : (((β i).toNat : ℕ) : ℚ) = (β i : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (hβ i).le
  rw [hb, Int.cast_neg, neg_div, neg_neg]

end Manifold3.SeifertBlocks
