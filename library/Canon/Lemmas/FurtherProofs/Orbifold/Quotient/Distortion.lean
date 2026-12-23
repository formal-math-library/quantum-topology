/-
Distances of metrics on lines, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Distortion
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Line
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.OtherEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.NeckSolutions

/-!
# Distances on lines of metrics over orbifolds

On a compact set the metrics on the line from the given metric to another one have bounded distances
from the given one.  The double cover of an orbifold may be a cylinder and the projective plane,
joined along a circle of latitude near a vertex of the plane.  Then this bound is the same for all
circles near the vertex, if the set does not meet the line opposite to the vertex.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.Stretch.exists_distortion_le`: one line.
* `FurtherProofs.Orbifold.OrbifoldSpace.IsInvolution.exists_distortion_le`: the lines to the
  metrics for the circles of latitude.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4}

/-- **The metrics on a line** from the given metric have bounded distances from it on compact
sets. -/
theorem MetricFrame.Stretch.exists_distortion_le {G : T.Stretch}
    (hG : ∀ x, IsStraight (G.toFun x)) {K : Set M} (hK : IsCompact K) :
    ∃ b, ∀ x ∈ K, ∀ a ∈ Icc (0 : ℝ) 1, ∀ G' : T.Stretch,
      G'.toFun x = (1 - a) • 1 + a • G.toFun x → G'.distortion x ≤ b := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace (Cover I M) := ChartedSpace.locallyCompactSpace H _
  refine hK.induction_on (p := fun K => ∃ b, ∀ x ∈ K, ∀ a ∈ Icc (0 : ℝ) 1, ∀ G' : T.Stretch,
    G'.toFun x = (1 - a) • 1 + a • G.toFun x → G'.distortion x ≤ b) ⟨0, fun _ h => h.elim⟩
    (fun s t hst ⟨b, hb⟩ => ⟨b, fun x hx => hb x (hst hx)⟩) ?_ fun x _ => ?_
  · rintro s t ⟨b, hb⟩ ⟨c, hc⟩
    exact ⟨max b c, fun x hx a ha G' h => hx.elim (fun hx => (hb x hx a ha G' h).trans
      (le_max_left _ _)) fun hx => (hc x hx a ha G' h).trans (le_max_right _ _)⟩
  · obtain ⟨C, hC, hC'⟩ := exists_compact_mem_nhds (lift x : Cover I M)
    obtain ⟨b, hb⟩ := G.cover.exists_distortion_le hC fun y _ a ha => (hG (proj y) a ha).ne'
    have h1 := (isOpenQuotientMap_proj I M).isOpenMap.image_mem_nhds hC'
    rw [proj_lift] at h1
    refine ⟨_, mem_nhdsWithin_of_mem_nhds h1, b, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ a ha G' h
    exact hb y hy a ha G'.cover h

variable [MeasurableSpace E] [BorelSpace E] [T2Space M]
  {F : QuaternionBundle T} {s : Finset (Move I M)} {m : Move I M} {N : SliceDatum (𝓡 3)}
  [CompactSpace (Cover (𝓡 3) N.Slice)]
  {W₁ : F.onCover.Cobordism (fun _ : Fin 1 => N.onCover) fun _ : Fin 1 => N.onCover}

/-- **The metrics on the lines to those for the circles of latitude** have bounded distances from
the given one, off the line opposite to a vertex and for all circles near this vertex. -/
theorem OrbifoldSpace.IsInvolution.exists_distortion_le (hs : IsInvolution s m)
    (D : InstantonKnot.LatitudeSum W₁) {j : Fin 3} (hj : j ≠ 2) {K : Set M} (hK : IsCompact K)
    (hKj : Disjoint (proj ⁻¹' K) (D.line j)) :
    ∃ b, ∀ᶠ σ in comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)), ∀ x ∈ K, ∀ a ∈ Icc (0 : ℝ) 1,
      ∀ G G' : T.Stretch, G.cover = D.metric σ → G'.toFun x = (1 - a) • 1 + a • G.toFun x →
        G'.distortion x ≤ b := by
  obtain ⟨b, hb⟩ := D.exists_condition_metric_le hj (hs.isCompact_preimage hK) hKj
  refine ⟨16 * max (24 * InstantonKnot.condition (1 : Matrix (Fin 4) (Fin 4) ℝ) ^ 2)
    (24 * b ^ 2) ^ 3, ?_⟩
  filter_upwards [hb] with σ hσ x hx a ha G G' hG h
  have h1 := (D.isOver 1).posDef σ (lift x)
  rw [D.metric_family] at h1
  have h2 : G'.cover.distortion (lift x) = G'.distortion x :=
    congrArg G'.distortion (proj_lift x)
  refine h2.symm.trans_le (InstantonKnot.MetricFrame.Stretch.distortion_le_of_eq_add
    (G₁ := 1) (G₂ := D.metric σ) ha .one h1
    ((InstantonKnot.MetricFrame.Stretch.distortion_le_condition _ _).trans (le_max_left _ _))
    (((D.metric σ).distortion_le_condition _).trans (le_trans ?_ (le_max_right _ _))) ?_)
  · gcongr
    exacts [InstantonKnot.condition_nonneg _, hσ _ (by rwa [mem_preimage, proj_lift])]
  · rw [← hG]
    show G'.toFun (proj (lift x)) = (1 - a) • 1 + a • G.toFun (proj (lift x))
    rwa [proj_lift]

end FurtherProofs.Orbifold
