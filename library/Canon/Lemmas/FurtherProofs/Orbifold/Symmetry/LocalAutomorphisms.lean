/-
Automorphisms of bundles over orbifolds near a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SliceAutomorphisms

/-!
# Automorphisms near a point

A map of the fibres is an automorphism of a bundle if it is one near each point.  So automorphisms
can be glued, and on a cylinder the time may be changed.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsAutomorphismAt F U x`: near the point `x` the maps
  `U` are an automorphism.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.mem_automorphisms_iff`
* `FurtherProofs.Orbifold.QuaternionBundle.isAutomorphismAt_comp_iff`: identifications of bundles.
* `FurtherProofs.Orbifold.QuaternionBundle.IsAutomorphismAt.comp_time`: changes of the time.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : M}

/-- Near the point `x` the maps `U` are an automorphism of the bundle `F`. -/
def IsAutomorphismAt (F : QuaternionBundle T) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (x : M) : Prop :=
  (∀ p q, U x (p * q) = U x p * U x q) ∧ ∃ (s : Set (Cover I M)) (hs : IsOpen s)
    (W : Cover I M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F.toMetricBundle.IsCoveredLift F.toMetricBundle (.refl M) U x (.ofSet s hs) W

/-- **Automorphisms** are automorphisms near each point. -/
theorem mem_automorphisms_iff [I.Boundaryless] :
    U ∈ F.automorphisms ↔ ∀ x, F.IsAutomorphismAt U x :=
  ⟨fun ⟨_, hb⟩ x => ⟨hb.map_mul x, hb.exists_isCoveredLift x⟩,
    fun h => exists_isBundleMap_one (fun x => (h x).1) fun x => (h x).2⟩

/-- Only the values near the point matter. -/
theorem IsAutomorphismAt.congr_of_eventuallyEq (h : F.IsAutomorphismAt U x) (hV : V =ᶠ[𝓝 x] U) :
    F.IsAutomorphismAt V x := by
  obtain ⟨h1, s, hs, W, h2⟩ := h
  obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 hV
  refine ⟨by rwa [ht x hxt], ?_⟩
  have h3 := (h2.restr (hto.preimage continuous_proj) (by rwa [mem_preimage, proj_lift])).congr
    (g := .refl M) (U' := V) fun y hy => ⟨mem_univ _, rfl, ht _ hy.2⟩
  obtain ⟨s', hs', h4⟩ := h3.exists_ofSet (.of_forall fun _ => rfl)
  exact ⟨s', hs', W, h4⟩

section Identification

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace J L] {T' : MetricFrame J L n} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph L M} {y : L}

private theorem IsAutomorphismAt.comp [J.Boundaryless]
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
    (hy : y ∈ j.source) (hU : F.IsAutomorphismAt U (j y)) : F'.IsAutomorphismAt (U ∘ j) y := by
  obtain ⟨h0, s, hs, W, h1⟩ := hU
  refine ⟨h0, ?_⟩
  obtain ⟨d, R, hd⟩ := hj.isCovered y hy
  have h2 := hd.trans (MetricBundle.IsCoveredLift.trans (i := .refl M) h1 hd.symm)
  have h3 : (d.trans ((OpenPartialHomeomorph.ofSet s hs).trans d.symm)) =ᶠ[𝓝 (lift y)] id := by
    filter_upwards [d.open_source.mem_nhds hd.lift_mem_source] with z hz using d.left_inv hz
  have h4 := h2.congr (g := .refl L) (U' := U ∘ j) fun p hp =>
    ⟨mem_univ _, (j.left_inv (hd.proj_mem_source hp.1)).symm, LinearIsometryEquiv.ext fun _ => rfl⟩
  obtain ⟨s', hs', h5⟩ := h4.exists_ofSet h3
  exact ⟨s', hs', _, h5⟩

/-- **Identifications of bundles.** -/
theorem isAutomorphismAt_comp_iff [I.Boundaryless] [J.Boundaryless]
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) (hy : y ∈ j.source) :
    F'.IsAutomorphismAt (U ∘ j) y ↔ F.IsAutomorphismAt U (j y) := by
  refine ⟨fun h => ?_, IsAutomorphismAt.comp hj hy⟩
  rw [← j.left_inv hy] at h
  refine (IsAutomorphismAt.comp hj.symm (j.map_source hy) h).congr_of_eventuallyEq ?_
  filter_upwards [j.open_target.mem_nhds (j.map_source hy)] with z hz
  exact congrArg U (j.right_inv hz).symm

end Identification

/-- **Changes of the time** on a cylinder. -/
theorem IsAutomorphismAt.comp_time {U : ℝ × M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {t : ℝ} (h : F.cylinder.IsAutomorphismAt U (f t, x)) :
    F.cylinder.IsAutomorphismAt (fun p => U (f p.1, p.2)) (t, x) := by
  obtain ⟨h0, s, hs, W, h1⟩ := h
  let g : Cover (𝓘(ℝ, ℝ).prod I) (ℝ × M) → Cover (𝓘(ℝ, ℝ).prod I) (ℝ × M) := fun z => (f z.1, z.2)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ g :=
    (hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨h0, g ⁻¹' s, hs.preimage hg.continuous, W ∘ g, ⟨contMDiff_id.contMDiffOn,
    contMDiff_id.contMDiffOn, h1.lift_mem_source, rfl, fun _ => mem_univ _, fun _ => rfl,
      fun _ => Iff.rfl⟩, fun k l z hz hk hl => ?_, fun {z} hz hz' => ?_⟩
  · exact (h1.isCovered k l (g z) hz hk hl).comp z hg.contMDiffAt
  · exact h1.apply_eq (y := g z) hz (hz'.imp (fun h => congrArg g h) fun h => ⟨mem_univ _, h.2⟩)

end FurtherProofs.Orbifold.QuaternionBundle
