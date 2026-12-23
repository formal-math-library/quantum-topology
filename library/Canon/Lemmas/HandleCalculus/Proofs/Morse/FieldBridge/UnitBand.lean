/-
Bands of levels crossed at unit speed and their clocks.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Flow.Clock
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MorseFilling
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Bands crossed at unit speed

A pseudo-gradient can be scaled so that its function rises at unit speed over a compact set of
regular values, and is unchanged over a closed set of values away from it.  The time since an
orbit crossed the level of a cut is a clock, whose section is the level.

## Main definitions

* `HandleCalculus.cutClock`: the clock of a cut.

## Main results

* `HandleCalculus.exists_unitField`: the scaled pseudo-gradient;
* `HandleCalculus.monotone_height`, `HandleCalculus.height_eq_add`: the height along an orbit.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {g : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

/-- Over a compact set of regular values a pseudo-gradient is scaled to raise its function at unit
speed, keeping it over a closed set of values away from that set. -/
theorem exists_unitField (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g)
    (hX : IsPseudoGradient g X) (hfin : {p | IsCriticalPoint (𝓡 n) g p}.Finite)
    {K : Set ℝ} (hK : IsClosed K) (hKc : ∀ p, IsCriticalPoint (𝓡 n) g p → g p ∉ K)
    {A : Set ℝ} (hA : IsClosed A) (hAK : Disjoint A K) :
    ∃ ρ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, 0 < ρ x) ∧
      IsPseudoGradient g (fun x => ρ x • X x) ∧
      (∀ x, g x ∈ K → differential (𝓡 n) 𝓘(ℝ, ℝ) g x (ρ x • X x) = 1) ∧
      ∀ x, (g x ∈ A ∨ IsCriticalPoint (𝓡 n) g x) → ∀ᶠ y in 𝓝 x, ρ y = 1 := by
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ)
    ((hfin.image g).isClosed.union hA) hK
    (Disjoint.union_left (disjoint_left.2 fun t ⟨x, hx, e⟩ ht => hKc x hx (e ▸ ht) :
      Disjoint (g '' {p | IsCriticalPoint (𝓡 n) g p}) K) hAK)
  set D := fun x => differential (𝓡 n) 𝓘(ℝ, ℝ) g x (X x) with hDdef
  have hD : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ D := contMDiff_differential_apply hg hX.contMDiff_field
  set s := fun x => 1 - χ (g x) + χ (g x) / D x with hsdef
  have hkeep : ∀ x, (g x ∈ A ∨ IsCriticalPoint (𝓡 n) g x) → ∀ᶠ y in 𝓝 x, s y = 1 := fun x hx => by
    have hmem : g x ∈ g '' {p | IsCriticalPoint (𝓡 n) g p} ∪ A :=
      hx.elim Or.inr fun h => Or.inl (mem_image_of_mem g h)
    filter_upwards [hg.continuous.continuousAt.eventually
      (hχ0.filter_mono (nhds_le_nhdsSet hmem))] with y hy
    simp [hsdef, hy]
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s := fun x => by
    by_cases hx : IsCriticalPoint (𝓡 n) g x
    · exact contMDiffAt_const.congr_of_eventuallyEq (hkeep x (.inr hx))
    · have hc : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => χ (g y) := χ.contMDiff.comp hg
      exact (contMDiffAt_const.sub hc.contMDiffAt).add
        (hc.contMDiffAt.div₀ hD.contMDiffAt (hX.pos x hx).ne')
  have hpos : ∀ x, 0 < s x := fun x => by
    by_cases hx : IsCriticalPoint (𝓡 n) g x
    · rw [(hkeep x (.inr hx)).self_of_nhds]
      exact one_pos
    obtain ⟨h0, h1⟩ := hχ (g x)
    rcases h1.lt_or_eq with h1 | h1
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h1) (div_nonneg h0 (hX.pos x hx).le)
    · simp only [hsdef, h1, sub_self, zero_add]
      exact div_pos one_pos (hX.pos x hx)
  refine ⟨s, hs, hpos, ⟨hs.smul_section hX.contMDiff_field, fun p hp => ?_, fun x hx => ?_⟩,
    fun x hx => ?_, hkeep⟩
  · show s p • X p = 0
    rw [hX.eq_zero p hp, smul_zero]
  · rw [map_smul]
    exact mul_pos (hpos x) (hX.pos x hx)
  · have hxc : ¬IsCriticalPoint (𝓡 n) g x := fun hc => hKc x hc hx
    rw [map_smul, smul_eq_mul]
    simp only [hsdef, (hχ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, sub_self, zero_add]
    exact one_div_mul_cancel (hX.pos x hxc).ne'

/-- The height does not fall along the orbits of a pseudo-gradient. -/
theorem monotone_height (hX : IsPseudoGradient g X) (hφ : IsFlowOf φ X)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) (x : M) : Monotone fun t => g (φ t x) := by
  have hd := hφ.hasDerivAt_comp (hg.mdifferentiable (by simp)) x
  refine monotone_of_hasDerivAt_nonneg hd fun t => ?_
  show 0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) g (φ t x) (X (φ t x))
  by_cases hc : IsCriticalPoint (𝓡 n) g (φ t x)
  · rw [hX.eq_zero _ hc, map_zero]
  · exact (hX.pos _ hc).le

/-- Over values at which the height rises at unit speed it is the time along an orbit from the
bottom. -/
theorem height_eq_add (hX : IsPseudoGradient g X) (hφ : IsFlowOf φ X)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) {c c' : ℝ}
    (hunit : ∀ x, g x ∈ Icc c c' → differential (𝓡 n) 𝓘(ℝ, ℝ) g x (X x) = 1) {x : M}
    (hx : g x = c) {s : ℝ} (hs : s ∈ Icc 0 (c' - c)) : g (φ s x) = c + s := by
  have hd := hφ.hasDerivAt_comp (hg.mdifferentiable (by simp)) x
  have hm := monotone_height hX hφ hg x
  have hcont : Continuous fun t => g (φ t x) :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have key : ∀ u, 0 ≤ u → g (φ u x) ≤ c' → g (φ u x) = c + u := fun u hu hle => by
    have hconst := constant_of_derivWithin_zero (f := fun t => g (φ t x) - t)
      (a := 0) (b := u)
        (fun t _ => ((hd t).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hdd : HasDerivAt (fun t => g (φ t x) - t) _ t := (hd t).sub (hasDerivAt_id t)
        rw [hdd.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (ht.1.trans_lt ht.2) t (Ico_subset_Icc_self ht)),
          hunit _ ⟨by simpa [hφ.map_zero, hx] using hm ht.1, (hm ht.2.le).trans hle⟩, sub_self])
      u (right_mem_Icc.2 hu)
    simp only [hφ.map_zero, hx, sub_zero] at hconst
    linarith
  refine key s hs.1 (le_of_not_gt fun hgt => ?_)
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hs.1 hcont.continuousOn
    (show c' ∈ Icc (g (φ 0 x)) (g (φ s x)) from
      ⟨by rw [hφ.map_zero, hx]; linarith [hs.1, hs.2], hgt.le⟩)
  rcases hu.2.lt_or_eq with hlt | rfl
  · linarith [key u hu.1 hu'.le, show g (φ u x) = c' from hu', hs.2]
  · exact absurd (show g (φ u x) = c' from hu') hgt.ne'

end HandleCalculus

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M} {h : M → ℝ}

/-- The clock of a cut: the time since an orbit crossed the level. -/
def cutClock (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) : FlowClock φ X where
  domain := IsFlowCut.crossed φ h
  time := IsFlowCut.crossTime φ h
  isFlow := hφ
  isOpen_domain := isOpen_iff_mem_nhds.2 fun _ hx => (hh.contMDiffAt_crossTime hφ hx).1
  mapsTo _ hx t := (hh.crossTime_flow hφ hx t).1
  contMDiffOn_time _ hx := (hh.contMDiffAt_crossTime hφ hx).2.contMDiffWithinAt
  time_flow _ hx t := (hh.crossTime_flow hφ hx t).2

/-- The points of the section are those of the level. -/
theorem apply_incl_cutClock {hh : IsFlowCut X h} {hφ : IsFlowOf φ X}
    (y : (cutClock hh hφ).Section) : h (FlowClock.incl y) = 0 := by
  have := IsFlowCut.apply_crossTime (φ := φ) y.2.1
  rwa [show IsFlowCut.crossTime φ h y.1 = 0 from y.2.2, neg_zero, hφ.map_zero] at this

/-- Every point of the level is in the section. -/
theorem exists_incl_cutClock_eq (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M} (hx : h x = 0) :
    ∃ y : (cutClock hh hφ).Section, FlowClock.incl y = x :=
  ⟨⟨x, ⟨0, by rw [hφ.map_zero, hx]⟩, hh.crossTime_eq hφ (by rw [neg_zero, hφ.map_zero, hx])⟩, rfl⟩

/-- The section of a cut on a compact manifold is compact. -/
theorem compactSpace_cutClock [CompactSpace M] (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) :
    CompactSpace (cutClock hh hφ).Section :=
  FlowClock.compactSpace_section (K := h ⁻¹' {0})
    (isClosed_singleton.preimage hh.contMDiff.continuous).isCompact
    (fun _ hx => ⟨0, by rw [hφ.map_zero]; exact hx⟩) fun _ ⟨t, ht⟩ => ⟨t, ht⟩

end HandleCalculus

end
