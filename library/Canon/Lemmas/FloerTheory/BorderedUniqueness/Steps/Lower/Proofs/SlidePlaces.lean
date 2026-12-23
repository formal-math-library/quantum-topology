/-
Lemmas only: the places of the two halves of a band slide.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.PairDiscs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.GeneratorSplit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MapData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MiddleAdmissible

/-!
# The places of a band slide

The two band cores of an arc are compact and disjoint when their widths are small, and miss the
basepoint, so they have disjoint open neighbourhoods that miss it as well.  Two families of a half
meet in zeros of the bands, and those of the selected members are zeros of an α-circle of the piece
or of the arc itself, so these neighbourhoods are places of both halves.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_slidePlaces`: the places.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave)
open FarFloer.Based hiding MultiDiagram
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}

/-- The basepoint is in no band core of width below one. -/
private theorem gluedBasepoint_notMem_bandCores (hG : IsNeckBands L H Q G) (i : Fin 2) {ρ κ : ℝ}
    (hκ : κ < 1) :
    gluedBasepoint L H ∉ leftBandCore L H G i ρ κ ∪ rightBandCore L H G i ρ κ := by
  obtain ⟨hl, hr⟩ := gluedBasepoint_notMem_parts L H
  obtain ⟨hcl, hcr⟩ := cores_subset_parts L H
  rintro ((h | ⟨p, ⟨-, hp⟩, he⟩) | (h | ⟨p, ⟨-, hp⟩, he⟩))
  · exact hl (hcl h)
  · exact hG.bands.notMem _ p ((abs_le.2 hp).trans_lt hκ) (.inl he)
  · exact hr (hcr h)
  · exact hG.bands.notMem _ p ((abs_le.2 hp).trans_lt hκ) (.inl he)

/-- The zeros of the band of a selected member are in the right band core. -/
private theorem zero_mem_rightBandCore (hG : IsNeckBands L H Q G) (i : Fin 2) {ρ κ : ℝ}
    (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (m : Fin H.genus) {x : GluedSurface L H}
    (hx : x = G (pieceLower L H i (.inr m)) (0, 0) ∨ x = G (pieceLower L H i (.inr m)) (π, 0)) :
    x ∈ rightBandCore L H G i ρ κ := by
  have hk : lowerIndex L H (pieceLower L H i (.inr m)) = cappedIndex L H i m :=
    (lowerIndex L H).apply_symm_apply _
  set k := pieceLower L H i (.inr m)
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective m
  rcases a with a | a
  · have harc : k = arcPlace L H i :=
      (lowerIndex L H).eq_symm_apply.2 (hk.trans (by simp [cappedIndex]))
    rw [harc] at hx
    have hκ' : (0 : ℝ) ∈ Icc (-κ) κ := ⟨by linarith, hκ⟩
    refine .inr ?_
    rcases hx with rfl | rfl
    · rw [← (hG.bands.isBand _).periodic 0 0, zero_add]
      exact ⟨_, ⟨⟨by linarith [Real.pi_pos], by linarith⟩, hκ'⟩, rfl⟩
    · exact ⟨_, ⟨⟨by linarith, by linarith [Real.pi_pos]⟩, hκ'⟩, rfl⟩
  · have hin : range (fun t => G k (t, 0)) ⊆ rightCore L H := by
      rw [hG.core k, hk]
      simpa [cappedIndex] using range_lowerCircle_subset_core.1 a
    rcases hx with rfl | rfl <;> exact .inl (hin ⟨_, rfl⟩)

variable {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- **Places of a band slide**: band cores of small widths lie in disjoint open places, and these
are places of both halves. -/
theorem exists_slidePlaces (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) :
    ∃ ρ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ U V : Fin 2 → Set (GluedSurface L H),
      (∀ i, IsOpen (U i) ∧ IsOpen (V i) ∧ Disjoint (U i) (V i) ∧
        gluedBasepoint L H ∉ U i ∪ V i ∧ leftBandCore L H G i ρ κ ⊆ U i ∧
        rightBandCore L H G i ρ κ ⊆ V i) ∧
      EventuallyHalved L H Q G s j ψ u₀ w₀ fun A hx τ =>
        (∀ h₁ : IsLowerTriple (bandCurve G (τ, 0)) (slidLower A hx),
          IsLowerPlaces h₁ U V (fun i => leftBandCore L H G i ρ κ)
            fun i => rightBandCore L H G i ρ κ) ∧
        ∀ h₂ : IsLowerTriple (gluedBased L H).lower (bandCurve G (τ, 0)),
          IsLowerPlaces h₂ U V (fun i => leftBandCore L H G i ρ κ)
            fun i => rightBandCore L H G i ρ κ := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have hG := hS.bands
  choose r hr hdis using hG.exists_disjoint_bandCores
  obtain ⟨ρ, hρ, hρr, hρ1⟩ : ∃ ρ > (0 : ℝ), (∀ i, ρ ≤ r i) ∧ ρ < 1 :=
    ⟨min (min (r 0) (r 1)) (1 / 2), lt_min (lt_min (hr 0) (hr 1)) (by norm_num), fun i =>
      (min_le_left _ _).trans (by fin_cases i <;> simp), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hsep : ∀ i, ∃ U V : Set (GluedSurface L H), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      gluedBasepoint L H ∉ U ∪ V ∧ leftBandCore L H G i ρ ρ ⊆ U ∧
      rightBandCore L H G i ρ ρ ⊆ V := fun i => by
    obtain ⟨U, V, hU, hV, hUs, hVs, hd⟩ := SeparatedNhds.of_isCompact_isCompact
      (hG.isCompact_leftBandCore i ρ ρ) (hG.isCompact_rightBandCore i ρ ρ)
      (hdis i ρ ρ (hρr i) (hρr i)).symm
    have hb := gluedBasepoint_notMem_bandCores hG i (ρ := ρ) hρ1
    exact ⟨U \ {gluedBasepoint L H}, V \ {gluedBasepoint L H}, hU.sdiff isClosed_singleton,
      hV.sdiff isClosed_singleton, hd.mono sdiff_subset sdiff_subset,
      fun h => h.elim (fun h => h.2 rfl) fun h => h.2 rfl,
      fun x hx => ⟨hUs hx, fun h => hb (.inl (mem_singleton_iff.1 h ▸ hx))⟩,
      fun x hx => ⟨hVs hx, fun h => hb (.inr (mem_singleton_iff.1 h ▸ hx))⟩⟩
  choose U V hU hV hUV hb hKU hKV using hsep
  refine ⟨ρ, hρ, ρ, hρ, U, V, fun i => ⟨hU i, hV i, hUV i, hb i, hKU i, hKV i⟩, ?_⟩
  have hsplit := eventually_lowerGenerators_split hS (add_comm _ _) hρ hρ
  have hψ := hS.path
  have hupper : circleSet (gluedBased L H).upper = circleSet (upperCircle L H) :=
    circleSet_comp _ (upperIndex L H)
  have hplaces : ∀ {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
      (h : IsLowerTriple b b'),
      (∀ i, circleSet b ∩ circleSet b' ⊆ leftBandCore L H G i ρ ρ ∪ rightBandCore L H G i ρ ρ) →
      (∀ k l x, x ∈ range (b k) → x ∈ range (b' l) →
        ∃ m, (m = k ∨ m = l) ∧ (x = G m (0, 0) ∨ x = G m (π, 0))) →
      IsLowerPlaces h U V (fun i => leftBandCore L H G i ρ ρ)
        fun i => rightBandCore L H G i ρ ρ := by
    intro b b' h hin hzero
    exact
    { isOpen_left := hU
      isOpen_right := hV
      disjoint := hUV
      basepoint := hb
      isClosed_left := fun i => (hG.isCompact_leftBandCore i ρ ρ).isClosed
      isClosed_right := fun i => (hG.isCompact_rightBandCore i ρ ρ).isClosed
      left_subset := hKU
      right_subset := hKV
      leftCore_subset := fun i => subset_union_left
      rightCore_subset := fun i => subset_union_left
      upper_subset := fun i => hupper.trans_subset
        ((IsNeckBands.upper_subset_interior (G := G) i ρ ρ).trans
          (interior_mono (union_comm _ _).subset))
      inter_subset := hin
      capped_inter := fun i x ⟨hx₁, hx₂⟩ => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hx₁
        obtain ⟨l, hl⟩ := mem_iUnion.1 hx₂
        obtain ⟨m, rfl | rfl, hm⟩ := hzero _ _ x hk hl
        exacts [zero_mem_rightBandCore hG i hρ.le hρ.le k hm,
          zero_mem_rightBandCore hG i hρ.le hρ.le l hm] }
  have hGD : IsBandFamily (range (gluedBased L H).w) G :=
    ⟨hG.bands.isBand, hG.bands.eq_of_apply_eq, fun k p hp h =>
      hG.bands.notMem k p hp (range_subset_iff.2 (fun _ => mem_insert (gluedBasepoint L H) Q) h)⟩
  filter_upwards [hsplit, Ioo_mem_nhdsGT hψ.pos] with ε hε hεI
  filter_upwards [hε, Ioo_mem_nhdsGT hψ.pos] with η hη hηI
  intro A hx hsum hw
  filter_upwards [hη A hx hsum hw, Ioo_mem_nhdsGT hηI.1] with τ hτs hτ
  refine ⟨fun h₁ => hplaces h₁ (fun i => (hτs.1 i).1) fun k l x hk hl => ?_,
    fun h₂ => hplaces h₂ (fun i => (hτs.1 i).2) fun k l x hk hl => ?_⟩
  · obtain ⟨-, he⟩ := eq_zeros_of_mem_middle (D := gluedBased L H) hGD hψ hsum hεI.2 hηI.2 hτ.1
      hτ.2 h₁.snd hk hl
    exact ⟨k, .inl rfl, he⟩
  · obtain ⟨t, rfl⟩ := (range_bandCurve_wave (D := gluedBased L H) hGD l).subset hl
    obtain ⟨u, hu⟩ := (hG.core k).symm.subset hk
    have hu' : G k (u, 0) = G l (t, τ * Real.sin t) := hu
    have hδ := hψ.lt
    have habs : |τ * Real.sin t| < 1 := by
      rw [abs_mul, abs_of_pos hτ.1]
      nlinarith [hτ.1, hτ.2, hηI.2, Real.abs_sin_le_one t]
    obtain rfl := hG.bands.eq_of_apply_eq k l (u, 0) (t, τ * Real.sin t) (by simp) habs hu'
    have hsin : Real.sin t = 0 := (mul_eq_zero.1 ((hG.bands.isBand k).injective (u, 0)
      (t, τ * Real.sin t) (by simp) habs hu').1.symm).resolve_left hτ.1.ne'
    refine ⟨k, .inl rfl, ?_⟩
    simp only [hsin, mul_zero]
    obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 hsin
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · exact .inl (by rw [show ((2 * m : ℤ) : ℝ) * π = 0 + m * (2 * π) by push_cast; ring,
        (hG.bands.isBand k).periodic_int])
    · exact .inr (by rw [show ((2 * m + 1 : ℤ) : ℝ) * π = π + m * (2 * π) by push_cast; ring,
        (hG.bands.isBand k).periodic_int])

end FloerTheory.BorderedUniqueness.Lower

end
