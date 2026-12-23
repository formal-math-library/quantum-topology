/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopManifold.MonotoneSublevel
import Mathlib.Analysis.Convex.Gauge

/-!
# Complements of star-shaped sets of convex pieces

Finitely many convex sets have a common inner point.  Outside their interiors, near a point on the
frontier of one of them, the space is a manifold with boundary: the gauges of the sets about the
common point increase along the ray from there.  A space with a closed subset that has this form
in a chart inherits the half-space chart.

## Main results

* `FurtherTheorems.GraphHQFT.exists_halfSpaceChart_of_convex`: the complement in a vector space.
* `FurtherTheorems.GraphHQFT.exists_halfSpaceChart_compl_interior`: the complement of the interior of
  a subset which in a chart is a union of convex sets with a common inner point.
-/

open Set Filter Topology Module TopManifold

namespace FurtherTheorems.GraphHQFT

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [NeZero n]

/-- **Outside finitely many convex sets with a common inner point** there is a half-space chart at
each point on one of them. -/
theorem exists_halfSpaceChart_of_convex (hn : finrank ℝ V = n) {ι : Type*} [Fintype ι]
    {P : ι → Set V} (hP : ∀ i, Convex ℝ (P i)) {c : V} (hc : ∀ i, c ∈ interior (P i)) {S : Set V}
    {p : S} {U : Set V} (hU : IsOpen U) (hpU : (p : V) ∈ U)
    (hS : ∀ q ∈ U, q ∈ S ↔ ∀ i, q ∉ interior (P i)) {i : ι} (hp : (p : V) ∈ closure (P i)) :
    ∃ Φ : OpenPartialHomeomorph S (EuclideanHalfSpace n), p ∈ Φ.source ∧ (Φ p).1 0 = 0 := by
  have : Nonempty ι := ⟨i⟩
  let T : V ≃ₜ V := Homeomorph.addLeft c
  let s : ι → Set V := fun j => T ⁻¹' P j
  have hs : ∀ j, Convex ℝ (s j) := fun j => (hP j).translate_preimage_right c
  have hs0 : ∀ j, s j ∈ 𝓝 0 := fun j => T.continuous.continuousAt.preimage_mem_nhds
    (by simpa [T] using mem_interior_iff_mem_nhds.1 (hc j))
  have hint : ∀ j q, gauge (s j) (q - c) < 1 ↔ q ∈ interior (P j) := fun j q => by
    rw [gauge_lt_one_iff_mem_interior (hs j) (hs0 j), ← T.preimage_interior]
    simp [T]
  have hcl : ∀ j q, gauge (s j) (q - c) ≤ 1 ↔ q ∈ closure (P j) := fun j q => by
    rw [gauge_le_one_iff_mem_closure (hs j) (hs0 j), ← T.preimage_closure]
    simp [T]
  have hcont : ∀ j, Continuous (gauge (s j)) := fun j => continuous_gauge (hs j) (hs0 j)
  have hpn : ∀ j, 1 ≤ gauge (s j) (p - c) := fun j =>
    not_lt.1 fun h => (hS p hpU).1 p.2 j ((hint j p).1 h)
  refine exists_halfSpaceChart_of_forall_le hn (v := (p : V) - c)
    (f := fun j q => gauge (s j) (q - c) - 1)
    (fun h => (hpn i).not_gt (by rw [h, gauge_zero]; exact one_pos))
    (fun j => ((hcont j).comp (continuous_id.sub continuous_const)).sub continuous_const)
    (U := U ∩ {q | ∀ j, gauge (s j) (q - p) < gauge (s j) (q - c)}) ?_ ⟨hpU, fun j => ?_⟩
    (fun j q hq t ht _ => ?_) (fun q hq => ?_) (i := i) ?_
  · refine hU.inter ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt
      ((hcont j).comp (continuous_id.sub continuous_const))
      ((hcont j).comp (continuous_id.sub continuous_const))
  · rw [sub_self, gauge_zero]
    exact one_pos.trans_le (hpn j)
  · have hle := gauge_add_le (hs j) (absorbent_nhds_zero (hs0 j))
      (q + t • ((p : V) - c) - c) (t • (q - p))
    rw [show q + t • ((p : V) - c) - c + t • (q - p) = (1 + t) • (q - c) by
      module, gauge_smul_of_nonneg ht.le, gauge_smul_of_nonneg (by linarith), smul_eq_mul,
      smul_eq_mul] at hle
    have := mul_lt_mul_of_pos_left (hq.2 j) ht
    linarith
  · rw [hS q hq.1]
    exact forall_congr' fun j => by rw [sub_nonneg, ← hint, not_lt]
  · exact sub_eq_zero.2 (le_antisymm ((hcl i p).2 hp) (hpn i))

/-- **The complement of the interior of a set that is a union of convex sets in a chart**: if the
chart is onto the complement of the interiors of further convex sets, and all have a common inner
point, the points on the frontier have half-space charts. -/
theorem exists_halfSpaceChart_compl_interior (hn : finrank ℝ V = n) {X : Type*}
    [TopologicalSpace X] {A : Set X} {e : V → X} {g : X → V} {N K : Set V} (hN : IsOpen N)
    (he : ContinuousOn e (N ∩ K)) (hO : IsOpen (e '' (N ∩ K)))
    (hg : ContinuousOn g (e '' (N ∩ K))) (hge : ∀ y ∈ N ∩ K, g (e y) = y)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {P : ι → Set V} {Q : κ → Set V}
    (hP : ∀ i, Convex ℝ (P i)) (hQ : ∀ j, Convex ℝ (Q j)) {c : V} (hcP : ∀ i, c ∈ interior (P i))
    (hcQ : ∀ j, c ∈ interior (Q j)) (hK : ∀ y ∈ N, y ∈ K ↔ ∀ j, y ∉ interior (Q j))
    (hA : ∀ y ∈ N ∩ K, e y ∈ A ↔ ∃ i, y ∈ P i) {y₀ : V} (hy₀ : y₀ ∈ N ∩ K) (hyA : e y₀ ∈ A)
    (hyi : e y₀ ∈ (interior A)ᶜ) :
    ∃ Φ : OpenPartialHomeomorph ↥(interior A)ᶜ (EuclideanHalfSpace n),
      (⟨e y₀, hyi⟩ : ↥(interior A)ᶜ) ∈ Φ.source ∧ (Φ ⟨e y₀, hyi⟩).1 0 = 0 := by
  let S : Set V := {y | y ∈ K ∧ e y ∉ interior A}
  have hS : ∀ y ∈ N, y ∈ S ↔ ∀ i : ι ⊕ κ, y ∉ interior (Sum.elim P Q i) := by
    intro y hy
    rw [Sum.forall]
    constructor
    · rintro ⟨hyK, hyA⟩
      refine ⟨fun i hi => hyA ?_, (hK y hy).1 hyK⟩
      have hopen : IsOpen (e '' (N ∩ interior (P i) ∩ K)) := by
        have : e '' (N ∩ interior (P i) ∩ K) = e '' (N ∩ K) ∩ g ⁻¹' interior (P i) := by
          ext x
          constructor
          · rintro ⟨z, ⟨⟨hz, hzi⟩, hzK⟩, rfl⟩
            exact ⟨⟨z, ⟨hz, hzK⟩, rfl⟩, by rwa [mem_preimage, hge z ⟨hz, hzK⟩]⟩
          · rintro ⟨⟨z, hz, rfl⟩, hzi⟩
            rw [mem_preimage, hge z hz] at hzi
            exact ⟨z, ⟨⟨hz.1, hzi⟩, hz.2⟩, rfl⟩
        rw [this]
        exact hg.isOpen_inter_preimage hO isOpen_interior
      refine interior_maximal ?_ hopen ⟨y, ⟨⟨hy, hi⟩, hyK⟩, rfl⟩
      rintro _ ⟨z, ⟨⟨hz, hzi⟩, hzK⟩, rfl⟩
      exact (hA z ⟨hz, hzK⟩).2 ⟨i, interior_subset hzi⟩
    · rintro ⟨h₁, h₂⟩
      have hyK := (hK y hy).2 h₂
      refine ⟨hyK, fun hyA => ?_⟩
      -- a point a little further from the common inner point
      have hseg : ∀ t : ℝ, 0 < t → y ∈ openSegment ℝ c (y + t • (y - c)) := fun t ht =>
        ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, by field_simp; ring, by
          rw [show y + t • (y - c) = (1 + t) • y - t • c by module, smul_sub, smul_smul, smul_smul,
            one_div, inv_mul_cancel₀ (by linarith), one_smul, div_eq_inv_mul]
          abel⟩
      have hlim : Tendsto (fun t : ℝ => y + t • (y - c)) (𝓝[>] 0) (𝓝 y) :=
        ((by fun_prop : Continuous fun t : ℝ => y + t • (y - c)).tendsto' 0 y
          (by simp)).mono_left nhdsWithin_le_nhds
      have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • (y - c) ∈ N ∩ K := by
        filter_upwards [hlim (hN.mem_nhds hy), self_mem_nhdsWithin] with t ht ht0
        exact ⟨ht, (hK _ ht).2 fun j hj => h₂ j
          ((hQ j).openSegment_interior_self_subset_interior (hcQ j) (interior_subset hj)
            (hseg t ht0))⟩
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, e (y + t • (y - c)) ∈ interior A :=
        (he y ⟨hy, hyK⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hmem⟩)
          (isOpen_interior.mem_nhds hyA)
      obtain ⟨t, ⟨ht, htA⟩, ht0⟩ := ((hmem.and hev).and self_mem_nhdsWithin).exists
      obtain ⟨i, hi⟩ := (hA _ ht).1 (interior_subset htA)
      exact h₁ i ((hP i).openSegment_interior_self_subset_interior (hcP i) hi (hseg t ht0))
  have hy₀S : y₀ ∈ S := ⟨hy₀.2, hyi⟩
  obtain ⟨i, hi⟩ := (hA y₀ hy₀).1 hyA
  obtain ⟨Φ, hΦ, h0⟩ := exists_halfSpaceChart_of_convex hn (P := Sum.elim P Q)
    (Sum.forall.2 ⟨hP, hQ⟩) (Sum.forall.2 ⟨hcP, hcQ⟩) (p := (⟨y₀, hy₀S⟩ : S)) hN hy₀.1 hS
    (i := Sum.inl i) (subset_closure hi)
  let Ψ := subtypeChart (p := fun x => x ∈ (interior A)ᶜ) (q := fun y => y ∈ S) g e
    (e '' (N ∩ K)) N ⟨e y₀, hyi⟩ ⟨y₀, hy₀S⟩ hO hN
    (by
      rintro _ hx ⟨y, hy, rfl⟩
      rw [hge y hy]
      exact ⟨⟨hy.2, hx⟩, hy.1⟩)
    (fun y hy hyN => ⟨hy.2, y, ⟨hyN, hy.1⟩, rfl⟩)
    (by rintro _ - ⟨y, hy, rfl⟩; rw [hge y hy])
    (fun y hy hyN => hge y ⟨hyN, hy.1⟩) (hg.mono inter_subset_right)
    (he.mono fun y hy => ⟨hy.2, hy.1.1⟩)
  have hmem : (⟨e y₀, hyi⟩ : ↥(interior A)ᶜ) ∈ Ψ.source := ⟨y₀, hy₀, rfl⟩
  have happly : Ψ ⟨e y₀, hyi⟩ = ⟨y₀, hy₀S⟩ := Subtype.ext
    ((subtypeChart_apply hmem).trans (hge y₀ hy₀))
  refine ⟨Ψ.trans Φ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hmem, by rw [mem_preimage, happly]; exact hΦ⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, happly]
    exact h0

end FurtherTheorems.GraphHQFT
