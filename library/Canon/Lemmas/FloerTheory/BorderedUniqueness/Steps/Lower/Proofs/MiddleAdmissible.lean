/-
Lemmas only: the waves and a band sum make an admissible diagram with few generators.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MiddleCorners
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners

/-!
# The waves and a band sum

A small wave of the bands meets the band sum only at its zeros on the cores, one circle each.  A
periodic domain of the two systems is a combination of the lenses of the bands, those below `s`
completed to the region that goes round, and has no jump at the crossings: so one with no negative
multiplicity is zero on the two regions of `s` and then on all others.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eq_zeros_of_mem_middle`, `natCard_generator_middle_le`: the
  intersections and the generators.
* `FloerTheory.BorderedUniqueness.Lower.isAdmissible_middle`: admissibility.
-/

open Set Function Filter Topology Manifold HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {D : BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface} {B : Set D.Surface} {s j : Fin D.d}
  {ψ : ℝ × ℝ → D.Surface} {u₀ w₀ δ ε η τ : ℝ} {c : Fin D.d → Circle → D.Surface}

/-- The points of a small wave of the band `k`. -/
theorem range_bandCurve_wave (hG : IsBandFamily (range D.w) G) (k : Fin D.d) :
    range (bandCurve G (τ, 0) k) = range fun t => G k (t, τ * Real.sin t) := by
  simp [hG.range_bandCurve, Isotopy.wave]

/-- A small wave meets the band sum on the cores at the zeros, one circle each. -/
theorem eq_zeros_of_mem_middle (hG : IsBandFamily (range D.w) G)
    (hψ : IsBandPath G B s j ψ u₀ w₀ δ) (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ)
    (hη : η < δ) (hτ0 : 0 < τ) (hτ : τ < η) (hcf : IsDiagramFamily D c) {k l : Fin D.d}
    {x : D.Surface} (hx₁ : x ∈ range (bandCurve G (τ, 0) k)) (hx₂ : x ∈ range (c l)) :
    l = k ∧ x ∈ ({G k (0, 0), G k (π, 0)} : Set D.Surface) := by
  rw [range_bandCurve_wave hG k] at hx₁
  obtain ⟨t, rfl⟩ := hx₁
  have hsin := bandSum_mem_graph hG hψ hc hε hη hτ0 hτ (mem_iUnion.2 ⟨l, hx₂⟩)
  simp only [hsin, mul_zero] at hx₂ ⊢
  refine ⟨?_, ?_⟩
  · by_contra hlk
    rcases eq_or_ne l s with rfl | hl
    · exact (hcf.disjoint hlk).le_bot
        ⟨hx₂, (hc.range_other k (Ne.symm hlk)).superset ⟨t, rfl⟩⟩
    · obtain ⟨u, e⟩ := (hc.range_other l hl).subset hx₂
      exact hlk (hG.eq_of_apply_eq l k (u, 0) (t, 0) (by simp) (by simp) e)
  obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 hsin
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · refine .inl ?_
    rw [show ((2 * m : ℤ) : ℝ) * π = 0 + m * (2 * π) by push_cast; ring,
      (hG.isBand k).periodic_int]
  · refine .inr ?_
    rw [show ((2 * m + 1 : ℤ) : ℝ) * π = π + m * (2 * π) by push_cast; ring,
      (hG.isBand k).periodic_int]
    rfl

/-- **Few generators**: a small wave meets the band sum in the zeros on the cores only. -/
theorem natCard_generator_middle_le (hG : IsBandFamily (range D.w) G)
    (hψ : IsBandPath G B s j ψ u₀ w₀ δ) (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ)
    (hη : η < δ) (hτ0 : 0 < τ) (hτ : τ < η) (hM : IsDiagramFamily D (bandCurve G (τ, 0)))
    (hcf : IsDiagramFamily D c) (hx : CurveFamily.Crosses (bandCurve G (τ, 0)) c) :
    Nat.card (withCircles hM hcf hx).Generator ≤ 2 ^ D.d := by
  set W : Fin D.d → Set D.Surface := fun k => range (bandCurve G (τ, 0) k) ∩ range (c k) with hW
  have hsub : ∀ k, W k ⊆ {G k (0, 0), G k (π, 0)} := fun k x h =>
    (eq_zeros_of_mem_middle hG hψ hc hε hη hτ0 hτ hcf h.1 h.2).2
  have : ∀ k, Finite (W k) := fun k => ((toFinite _).subset (hsub k)).to_subtype
  let F : (∀ k, W k) → (withCircles hM hcf hx).Generator := fun f =>
    ⟨SymmetricProductSpace.mk fun i => (f i : D.Surface),
      ⟨fun i => (f i : D.Surface), fun i => (f i).2.1, rfl⟩,
      ⟨fun i => (f i : D.Surface), fun i => (f i).2.2, rfl⟩⟩
  have hF : Surjective F := by
    rintro ⟨_, ⟨Q, hQ, rfl⟩, Q', hQ', hQQ⟩
    obtain ⟨π', hπ'⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hQQ
    have hmem : ∀ i, Q i ∈ W i := fun i => by
      have hi : Q' (π' i) = Q i := (congrFun hπ' i).symm
      have hl : Q i ∈ range (c (π' i)) := hi ▸ hQ' (π' i)
      refine ⟨hQ i, ?_⟩
      rwa [(eq_zeros_of_mem_middle hG hψ hc hε hη hτ0 hτ hcf (hQ i) hl).1] at hl
    exact ⟨fun i => ⟨Q i, hmem i⟩, rfl⟩
  refine (Nat.card_le_card_of_surjective F hF).trans ?_
  rw [Nat.card_pi]
  refine (Finset.prod_le_pow_card _ _ 2 fun i _ => ?_).trans (by simp)
  rw [Nat.card_coe_set_eq]
  exact (ncard_le_ncard (hsub i) (toFinite _)).trans ((ncard_insert_le _ _).trans (by simp))

/-- **The waves and a band sum are admissible.** -/
theorem isAdmissible_middle (hG : IsBandFamily (range D.w) G)
    (hψ : IsBandPath G B s j ψ u₀ w₀ δ) (hψw : Disjoint (pathRect ψ δ 1) (range D.w))
    (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ) (hη : η < δ) (hτ0 : 0 < τ) (hτ : τ < η)
    (hM : IsDiagramFamily D (bandCurve G (τ, 0))) (hcf : IsDiagramFamily D c)
    (hx : CurveFamily.Crosses (bandCurve G (τ, 0)) c) :
    (withCircles hM hcf hx).IsAdmissible := by
  classical
  obtain ⟨g, hgc, hg0, hg1, hgb, -, hslid⟩ := hc.range_slid
  have hg : IsStrandWidth g ε η := ⟨hgc, hg0, hg1, hgb⟩
  intro φ hφ hpos y hy
  have hφc : ∀ p ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)) p,
        φ q = φ p := fun p hp q hq =>
    hφ.1 p ⟨mem_univ _, hp⟩ q (by rw [← compl_eq_univ_sdiff]; exact hq)
  have hφw : ∀ m, φ (D.w m) = 0 := fun m => hφ.2.1 _ (mem_range_self m)
  set v : Fin D.d × Bool → ℤ := fun c' => φ (G c'.1 (middleSample τ c'))
  have hv : ∀ c', 0 ≤ v c' := fun c' =>
    hpos _ ⟨mem_univ _, RegionTable.mem_offCurves
      (middleRegion_mem_regions hG hψ hc hε hη hg hslid hτ0 hτ c').1
      ((sample_mem_iff hG hψ hc hε hη hg hτ0 hτ).2 rfl)⟩
  have hjump : ∀ k, (v (k, true) : ℝ) + v (k, false) = if k = j then (v (s, false) : ℝ) else 0 := by
    intro k
    obtain ⟨-, Ψ, hΨ, hax, -⟩ := middleRegion_measures hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx k
      (θ := 0) (.inl rfl) (k, true)
    have h := alternatingSum_middle_eq hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx hψw hφc hφw k
      (.inl rfl) hΨ hax
    rw [DomainBoundary.alternatingSum_eq_zero hφ
      (zero_mem_inter hG hψ hc hε hτ0 hM hcf hx hη hτ k (.inl rfl))
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)] at h
    simp only [Int.cast_zero, Real.cos_zero, neg_one_mul, one_mul] at h
    linarith
  have hv' : ∀ c', (0 : ℝ) ≤ v c' := fun c' => Int.cast_nonneg (hv c')
  have hs : (v (s, false) : ℝ) = 0 := by
    have h := hjump s
    rw [if_neg hψ.ne] at h
    linarith [hv' (s, true), hv' (s, false)]
  have hzero : ∀ c', v c' = 0 := by
    rintro ⟨k, b⟩
    have h := hjump k
    rw [hs, ite_self] at h
    have : (v (k, b) : ℝ) = 0 := by
      cases b <;> linarith [hv' (k, true), hv' (k, false)]
    exact_mod_cast this
  rw [eq_sum_middleRegion hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx hψw hφc hφw hy.2]
  exact Finset.sum_eq_zero fun c' _ => mul_eq_zero_of_left (hzero c') _

end FloerTheory.BorderedUniqueness.Lower

end
