/-
The parts of the four-manifold of a surgery triangle before and after a neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Joined
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Bordism

/-!
# The parts before and after a neck

The closed four-manifold of a surgery triangle has a time, which is periodic.  The parts before and
after a neck are adjacent there.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.between_inter_between`: where two parts meet.
* `FurtherProofs.InstantonKnot.Circuit.IsNeckAt.areAdjacent`: **adjacent parts**.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

open Join Bordism

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y} {hτ : IsTube τ} {a b c d u : ℝ}

/-- Two parts meet in the times which they have in common. -/
theorem between_inter_between (hac : a ≤ c) (hbd : b ≤ d) (hd : d ≤ a + 3) :
    between hτ a b ∩ between hτ c d ⊆ between hτ c b := by
  rintro x ⟨⟨s, hs, hx⟩, t, ht, hx'⟩
  obtain rfl := eq_of_clock_eq (hx.trans hx'.symm) (by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])
  exact ⟨s, ⟨ht.1, hs.2⟩, hx⟩

/-- **The parts before and after a neck** are adjacent. -/
theorem IsNeckAt.areAdjacent {B : FloerSlice} {T : MetricFrame (𝓡 4) (Circuit hτ) 4}
    {F : QuaternionBundle T} {e : OpenPartialHomeomorph (ℝ × B.Space) (Circuit hτ)}
    (he : IsNeckAt hτ e u) (hB : B.bundle.cylinder.AgreesAlong F.toMetricBundle e)
    (hu : u ∈ Ioo a b) (hb : b ≤ a + 3) :
    AreAdjacent F (K := fun _ : Unit => B) (fun _ => e) (between hτ a u) (between hτ u b)
      (between hτ a b) := by
  obtain ⟨h1, h2⟩ := he.between_cut hu hb
  exact ⟨h1, between_mono le_rfl hu.2.le, between_mono hu.1.le le_rfl, by
    simpa [iUnion_const] using h2, fun _ => he.source_eq, fun _ => hB, Subsingleton.pairwise⟩

end FurtherProofs.InstantonKnot.Circuit
