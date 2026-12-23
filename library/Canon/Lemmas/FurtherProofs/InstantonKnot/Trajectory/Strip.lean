/-
Strips of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume

/-!
# Strips

A strip of a cylinder is the part whose times have at most a given distance from a time.  All strips
of one width are translates of each other.

## Main definition

* `FurtherProofs.InstantonKnot.strip N r s`: the times which are at most `r` away from `s`.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.eLpNorm_strip_add`: norms on translated strips.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {N : Type*} {r r' s s' : ℝ}

variable (N) in
/-- The points of a cylinder whose times are at most `r` away from `s`. -/
def strip (r s : ℝ) : Set (ℝ × N) := Icc (s - r) (s + r) ×ˢ univ

theorem mem_strip {p : ℝ × N} : p ∈ strip N r s ↔ |p.1 - s| ≤ r := by
  rw [strip, mem_prod, and_iff_left (mem_univ _), mem_Icc, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem strip_subset_strip (h : |s - s'| + r ≤ r') : strip N r s ⊆ strip N r' s' := fun p hp => by
  rw [mem_strip] at hp ⊢
  exact (abs_sub_le _ s _).trans (by linarith)

/-- A strip is covered by two of half the width. -/
theorem strip_subset_union (r s : ℝ) :
    strip N (2 * r) s ⊆ strip N r (s - r) ∪ strip N r (s + r) := fun p hp => by
  rw [mem_union, mem_strip, mem_strip]
  rw [mem_strip, abs_le] at hp
  rcases le_total p.1 s with h | h
  · exact .inl (abs_le.2 ⟨by linarith, by linarith⟩)
  · exact .inr (abs_le.2 ⟨by linarith, by linarith⟩)

theorem preimage_strip (r s c : ℝ) :
    (fun q : ℝ × N => (q.1 + c, q.2)) ⁻¹' strip N r (s + c) = strip N r s := by
  ext q
  rw [mem_preimage, mem_strip, mem_strip, add_sub_add_right_eq_sub]

variable [TopologicalSpace N]

theorem isCompact_strip [CompactSpace N] : IsCompact (strip N r s) :=
  isCompact_Icc.prod isCompact_univ

theorem isClosed_strip : IsClosed (strip N r s) := isClosed_Icc.prod isClosed_univ

theorem strip_subset_interior (h : r < r') : strip N r s ⊆ interior (strip N r' s) := by
  rw [strip, strip, interior_prod_eq, interior_univ, interior_Icc]
  exact prod_mono_left fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **Norms on translated strips.** -/
theorem MetricFrame.eLpNorm_strip_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
    [BorelSpace N] [BoundarylessManifold I N] [SecondCountableTopology N] {n : ℕ}
    (T : MetricFrame I N n) {W : Type*} [TopologicalSpace W] [ContinuousENorm W] (f : ℝ × N → W)
    (p : ℝ≥0∞) (r s c : ℝ) :
    eLpNorm (fun q => f (q.1 + c, q.2)) p (T.cylinder.volume.restrict (strip N r s)) =
      eLpNorm f p (T.cylinder.volume.restrict (strip N r (s + c))) := by
  let e : ℝ × N ≃ᵐ ℝ × N :=
    ((Homeomorph.addRight c).prodCongr (Homeomorph.refl N)).toMeasurableEquiv
  have h1 : MeasurePreserving e T.cylinder.volume T.cylinder.volume := by
    rw [T.volume_cylinder]
    exact (measurePreserving_add_right MeasureTheory.volume c).prod (.id T.volume)
  have h2 := h1.restrict_preimage_emb e.measurableEmbedding (strip N r (s + c))
  rw [← h2.map_eq, e.measurableEmbedding.eLpNorm_map_measure]
  exact congrArg (fun S => eLpNorm (fun q : ℝ × N => f (q.1 + c, q.2)) p
    (T.cylinder.volume.restrict S)) (preimage_strip r s c).symm

end FurtherProofs.InstantonKnot
