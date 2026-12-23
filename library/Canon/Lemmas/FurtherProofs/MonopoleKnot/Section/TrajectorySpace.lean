/-
The pairs on trajectories of monopole Floer theory form a compact space.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.LimitPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.AtlasFunctions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Continuity

/-!
# The space of pairs on trajectories

The pairs at time zero of trajectories whose moduli spaces have a bounded dimension form a compact
space.  Functions are continuous on it which are continuous along smooth families and which gauge
transformations multiply by powers of the character of a phase atlas.

## Main results

* `FurtherProofs.MonopoleKnot.exists_compactSpace_of_tendsto`: topologies from functions.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_compactSpace`: the compact space.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **A compact topology from countably many functions.**  If each sequence has a subsequence along
which all functions of a set converge to their values at one point, and countably many of them
determine the others, the set is one of continuous functions for a compact topology. -/
theorem exists_compactSpace_of_tendsto {X κ : Type*} [Countable κ] {𝓕 : Set (X → ℂ)} {E : κ → X → ℂ}
    (hE : ∀ k, E k ∈ 𝓕) (h1 : ∀ x y, (∀ k, E k x = E k y) → ∀ F ∈ 𝓕, F x = F y)
    (h2 : ∀ x : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ y, ∀ F ∈ 𝓕, Tendsto (fun n => F (x (φ n))) atTop (𝓝 (F y))) :
    ∃ t : TopologicalSpace X, @FirstCountableTopology X t ∧ @CompactSpace X t ∧
      ∀ F ∈ 𝓕, @Continuous X ℂ t _ F := by
  let t : TopologicalSpace X := .induced (fun x k => E k x) inferInstance
  have ht : Topology.IsInducing fun x k => E k x := ⟨rfl⟩
  have := ht.pseudoMetrizableSpace
  have h3 {x : ℕ → X} {y : X} :
      Tendsto x atTop (𝓝 y) ↔ ∀ k, Tendsto (fun n => E k (x n)) atTop (𝓝 (E k y)) := by
    rw [← tendsto_pi_nhds]
    exact ht.tendsto_nhds_iff
  refine ⟨t, inferInstance, compactSpace_iff_seqCompactSpace.2 ⟨fun x _ => ?_⟩,
    fun F hF => continuous_iff_seqContinuous.2 fun x y hx => ?_⟩
  · obtain ⟨φ, hφ, y, hy⟩ := h2 x
    exact ⟨y, mem_univ y, φ, hφ, h3.2 fun k => hy _ (hE k)⟩
  · refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
    obtain ⟨φ, hφ, z, hz⟩ := h2 (x ∘ ψ)
    refine ⟨φ, ?_⟩
    rw [h1 y z (fun k => tendsto_nhds_unique ((h3.1 hx k).comp (hψ.comp hφ.tendsto_atTop))
      (hz _ (hE k))) F hF]
    exact hz F hF

/-- The character of a constant. -/
theorem PhaseAtlas.character_const {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y]
    [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [Nonempty Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (P : PhaseAtlas e)
    (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {a : ℂ} (ha : ‖a‖ = 1) :
    P.character (fun _ => a) = a := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨k, hk⟩ := P.exists_weight_ne_zero y
  simpa [frameDeriv_fun_const, P.phase_zero he] using
    (P.hasConstant_character (const_mem_gaugeGroup ha) k y hk).symm

namespace SliceDatum

variable {D : SliceDatum}

/-- Pairs on trajectories are smooth, and their spinors do not vanish. -/
theorem IsOnTrajectory.isSmoothField {m : ℤ} {c : MonopoleFloer.Field D.Slice}
    (hc : D.IsOnTrajectory m c) : IsSmoothField c ∧ c.2 ≠ 0 := by
  obtain ⟨x, y, z, hx, hy, hz, -, rfl⟩ := hc
  exact ⟨isSmoothField_slice hz.smooth 0, hz.spinor_ne_zero D.contMDiff_field D.field_ne_zero
    D.isTame hx.spinor_ne_zero 0⟩

/-- Gauge transforms of pairs on trajectories. -/
theorem IsOnTrajectory.gaugeField {m : ℤ} {c : MonopoleFloer.Field D.Slice}
    (hc : D.IsOnTrajectory m c) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    D.IsOnTrajectory m (gaugeField D.isLocalFrameOn D.field g c) := by
  obtain ⟨x, y, z, hx, hy, hz, hm, rfl⟩ := hc
  exact ⟨_, _, _, hx.gaugeField hg, hy.gaugeField hg,
    hz.gaugeField D.contMDiff_field D.field_ne_zero D.isTame hx.smooth hy.smooth hg,
    (flow_gaugeField_gaugeField hg hx.smooth hy.smooth).trans_le hm, rfl⟩

/-- **Pairs which subconverge up to gauge form a compact space**, on which functions are continuous
if gauge transformations multiply them by a power of the character, and if they are continuous along
smooth families, or along the converging sequences. -/
theorem exists_compactSpace_of_subseq (P : PhaseAtlas D.frame)
    {C : Set (MonopoleFloer.Field D.Slice)} (hC : ∀ c ∈ C, IsSmoothField c ∧ c.2 ≠ 0)
    (hCg : ∀ c ∈ C, ∀ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g c ∈ C)
    {S : Set (MonopoleFloer.Field D.Slice → ℂ)}
    (hl : ∀ c : ℕ → MonopoleFloer.Field D.Slice, (∀ i, c i ∈ C) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ c₀ ∈ C, ∃ g : ℕ → D.Slice → ℂ, (∀ i, g i ∈ gaugeGroup D.Slice) ∧
        (∀ k, Tendsto (fun i => fieldNorm D.frame k
          (gaugeField D.isLocalFrameOn D.field (g i) (c (φ i)) - c₀)) atTop (𝓝 0)) ∧
        ∀ F ∈ S, Tendsto (fun i => F (gaugeField D.isLocalFrameOn D.field (g i) (c (φ i)))) atTop
          (𝓝 (F c₀))) :
    ∃ t : TopologicalSpace C, @FirstCountableTopology _ t ∧ @CompactSpace _ t ∧
      ∀ (n : ℕ) (F : MonopoleFloer.Field D.Slice → ℂ),
        (∀ c ∈ C, ∀ g ∈ gaugeGroup D.Slice,
          F (gaugeField D.isLocalFrameOn D.field g c) = P.character g ^ n * F c) →
        (F ∈ S ∨ ∀ z : ℝ → MonopoleFloer.Field D.Slice, IsSmoothFamily z → (∀ t, (z t).2 ≠ 0) →
          Continuous fun t => F (z t)) → @Continuous _ _ t _ fun c : C => F c := by
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, D.field x⟩ : TangentBundle (𝓡 3) D.Slice)) ∧ ∀ x, D.field x ≠ 0 :=
    ⟨D.contMDiff_field, D.field_ne_zero⟩
  obtain ⟨V⟩ := nonempty_denseCurve D.Slice P.Test
  have hV (n : ℕ) : Continuous fun y => (V.seq n y).2.1 := by
    have := (V.contMDiff_seq n).continuous
    fun_prop
  refine (exists_compactSpace_of_tendsto (X := C)
    (𝓕 := {F' | ∃ (n : ℕ) (F : MonopoleFloer.Field D.Slice → ℂ), (F' = fun c => F c.1) ∧
      (∀ c ∈ C, ∀ g ∈ gaugeGroup D.Slice,
        F (gaugeField D.isLocalFrameOn D.field g c) = P.character g ^ n * F c) ∧
      (F ∈ S ∨ ∀ z : ℝ → MonopoleFloer.Field D.Slice, IsSmoothFamily z → (∀ t, (z t).2 ≠ 0) →
        Continuous fun t => F (z t))})
    (E := fun (k : ℕ ⊕ ℕ) c => k.elim
      (fun k => P.spinors D.isLocalFrameOn D.field (fun y => (V.seq k y).2.1) c.1)
      fun k => (P.total D.isLocalFrameOn D.field (V.seq k) 0 c.1 : ℂ)) ?_ ?_ ?_).imp fun t h =>
        ⟨h.1, h.2.1, fun n F h1 h2 => h.2.2 _ ⟨n, F, rfl, h1, h2⟩⟩
  · rintro (k | k)
    · have h := isEquivariantFunction_spinors P ⟨_, hV k⟩
      exact ⟨1, _, rfl, fun c hc g hg => by rw [pow_one]; exact h.apply_gaugeField (hC c hc).1 hg,
        .inr fun z hz _ => h.continuous hz⟩
    · have h := isEquivariantFunction_total P (V.contMDiff_seq k)
      exact ⟨0, fun x => P.total D.isLocalFrameOn D.field (V.seq k) 0 x, rfl,
        fun c hc g hg => by rw [pow_zero]; exact h.apply_gaugeField (hC c hc).1 hg,
        .inr fun z hz _ => h.continuous hz⟩
  · rintro ⟨c, hcC⟩ ⟨c', hcC'⟩ hE _ ⟨n, F, rfl, hF, -⟩
    have hc := hC c hcC
    have hc' := hC c' hcC'
    obtain ⟨⟨g, hg, hgc⟩, -⟩ := P.exists_eq_gaugeField_of_seq D.isLocalFrameOn hu V hc.1 hc'.1
      norm_one fun k => by
        have hVk := (V.contMDiff_seq k).continuous
        have h1 := hE (.inl k)
        have h2 := Complex.ofReal_injective (hE (.inr k))
        rw [P.total_eq hu hVk 1 hc.1, P.total_eq hu hVk 1 hc'.1]
        exact congrArg₂ (fun a b => a + (conj 1 * b).re) h2.symm h1.symm
    obtain ⟨k, hk⟩ := P.exists_spinors_ne_zero (he := D.isLocalFrameOn) hu V hc.1 hc.2
    have h1 := hE (.inl k)
    have h2 := P.spinors_gaugeField (he := D.isLocalFrameOn) hu (hV k) hc.1 hg
    rw [← hgc] at h2
    have h3 : P.character g = 1 :=
      mul_right_cancel₀ hk (h2.symm.trans (h1.symm.trans (one_mul _).symm))
    change F c = F c'
    rw [hgc, hF _ hcC g hg, h3, one_pow, one_mul]
  · intro c
    obtain ⟨φ, hφ, c₀, hc₀, g, hg, hlim, hS⟩ := hl (fun i => c i) fun i => (c i).2
    obtain ⟨ζ, hζ, ψ, hψ, hζψ⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
      (x := fun n => P.character (g n)) fun n =>
        mem_sphere_zero_iff_norm.2 (P.norm_character (hg n))
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ1.trans_ne one_ne_zero)
    have hg' : (fun _ : D.Slice => ζ⁻¹) ∈ gaugeGroup D.Slice :=
      const_mem_gaugeGroup (by rw [norm_inv, hζ1, inv_one])
    refine ⟨φ ∘ ψ, hφ.comp hψ, ⟨_, hCg c₀ hc₀ _ hg'⟩, ?_⟩
    rintro _ ⟨n, F, rfl, hF, hF'⟩
    have h1 : Tendsto (fun i => F (gaugeField D.isLocalFrameOn D.field (g i) (c (φ i)).1)) atTop
        (𝓝 (F c₀)) := hF'.elim (hS F) fun h => tendsto_of_continuous_comp D.isLocalFrameOn h
      (fun i => (hC _ (hCg _ (c (φ i)).2 _ (hg i))).1) (hC c₀ hc₀).1 (hC c₀ hc₀).2 hlim
    have h2 := ((hζψ.inv₀ hζ0).pow n).mul (h1.comp hψ.tendsto_atTop)
    have h3 : (ζ⁻¹) ^ n * F c₀ = F (gaugeField D.isLocalFrameOn D.field (fun _ => ζ⁻¹) c₀) := by
      rw [hF _ hc₀ _ hg', P.character_const D.isLocalFrameOn (by simp [hζ1])]
    rw [h3] at h2
    refine h2.congr fun k => ?_
    have h4 : P.character (g (ψ k)) ≠ 0 :=
      norm_ne_zero_iff.1 ((P.norm_character (hg _)).trans_ne one_ne_zero)
    simp only [Function.comp_apply]
    rw [hF _ (c _).2 _ (hg _), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h4, one_pow, one_mul]

/-- **The pairs on trajectories form a compact space**, on which functions are continuous if gauge
transformations multiply them by a power of the character. -/
theorem IsRegular.exists_compactSpace (hD : D.IsRegular) (P : PhaseAtlas D.frame) (m : ℤ) :
    ∃ t : TopologicalSpace {c // D.IsOnTrajectory m c}, @FirstCountableTopology _ t ∧
      @CompactSpace _ t ∧ ∀ (n : ℕ) (F : MonopoleFloer.Field D.Slice → ℂ),
        (∀ x, IsSmoothField x → ∀ g ∈ gaugeGroup D.Slice,
          F (gaugeField D.isLocalFrameOn D.field g x) = P.character g ^ n * F x) →
        (∀ z : ℝ → MonopoleFloer.Field D.Slice, IsSmoothFamily z → (∀ t, (z t).2 ≠ 0) →
          Continuous fun t => F (z t)) → @Continuous _ _ t _ fun c => F c.1 := by
  refine (exists_compactSpace_of_subseq P (C := {c | D.IsOnTrajectory m c}) (S := ∅)
    (fun _ h => h.isSmoothField) (fun _ h _ hg => h.gaugeField hg) fun c hc => ?_).imp fun t h =>
      ⟨h.1, h.2.1, fun n F h1 h2 => h.2.2 n F (fun c hc => h1 c hc.isSmoothField.1) (.inr h2)⟩
  choose x y z hx hy hz hm hzc using hc
  obtain ⟨φ, hφ, g, hg, x', y', z', hx', hy', hz', hm', hlim⟩ := hD.exists_limitPair hx hy hz hm
  simp only [hzc] at hlim
  exact ⟨φ, hφ, _, ⟨x', y', z', hx', hy', hz', (hm' 0).trans (hm _), rfl⟩, g, hg, hlim,
    fun _ => False.elim⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
