/-
Monopole trajectories that stay in a region.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace

/-!
# Trajectories in a region

A region is a gauge invariant set of pairs which contains its limits.  So the transforms, the
translates and the limits of trajectories that stay in a region stay in it.

## Main results

* `FurtherProofs.MonopoleKnot.IsFlowIn.gaugeField`: the transforms.
* `FurtherProofs.MonopoleKnot.IsRegion.mem_of_tendsToPath`: the limits.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)} {I I' : Set ℝ} {z : ℝ → MonopoleFloer.Field Y}

/-- Each trajectory stays in the region of all pairs. -/
theorem IsFlowOn.isFlowIn (hz : IsFlowOn he u (fun _ => q) I z) : IsFlowIn he u q univ I z :=
  ⟨hz, fun _ _ => mem_univ _⟩

/-- A trajectory in a region at fewer times. -/
theorem IsFlowIn.mono (hz : IsFlowIn he u q Ω I z) (h : I' ⊆ I) : IsFlowIn he u q Ω I' z :=
  ⟨hz.1.mono h, fun t ht => hz.2 t (h ht)⟩

/-- The translates of a trajectory in a region. -/
theorem IsFlowIn.shift (hz : IsFlowIn he u q Ω I z) (s : ℝ) :
    IsFlowIn he u q Ω ((· + s) ⁻¹' I) fun t => z (t + s) :=
  ⟨hz.1.shift s, fun t ht => hz.2 (t + s) ht⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- All pairs are a region. -/
theorem isRegion_univ : IsRegion he u univ :=
  ⟨fun _ _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩

variable [T2Space Y] [CompactSpace Y] (hΩ : IsRegion he u Ω)
include hΩ

/-- The gauge transforms of a trajectory in a region. -/
theorem IsFlowIn.gaugeField (hz : IsFlowIn he u q Ω I z)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    IsFlowIn he u q Ω I fun t => MonopoleFloer.gaugeField he u g (z t) :=
  ⟨hz.1.gaugeField hu hu0 hg fun _ _ _ hx =>
    apply_gaugeField_of_isTame hq hu0 (contMDiff_direction he u hu hu0) hg hx,
    fun t ht => hΩ.gaugeField_mem g hg _ (hz.2 t ht)⟩

/-- **Limits of paths in a region** are in the region. -/
theorem IsRegion.mem_of_tendsToPath {J : Set ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {w : ℝ → MonopoleFloer.Field Y} (h : TendsToPath e J z w) (hz : ∀ n, IsSmoothFamily (z n))
    (hw : IsSmoothFamily w) {a b t : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a + 1 ≤ b)
    (ht : t ∈ Icc a b) (hm : ∀ᶠ n in atTop, z n t ∈ Ω) : w t ∈ Ω :=
  hΩ.mem_of_near _ (isSmoothField_slice hw t) fun k _ hε =>
    let ⟨_, h1, h2⟩ := ((h.eventually_fieldNorm_le he hz hw ha hb hab k hε).and hm).exists
    ⟨_, h2, isSmoothField_slice (hz _) t, h1 t ht⟩

end FurtherProofs.MonopoleKnot
