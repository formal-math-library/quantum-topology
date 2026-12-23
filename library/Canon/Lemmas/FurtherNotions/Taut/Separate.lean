/-
Making closed curves injective by separating their pieces.
-/
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Removing the double points of a closed curve

A closed curve that is injective on short intervals becomes injective when its distant pieces are
made disjoint, one pair after another, by small changes.

## Main results

* `FurtherNotions.exists_injOn_of_separate`
-/

open Set Filter Metric
open scoped Topology

namespace FurtherNotions

/-- Let `Q` be a property of periodic curves with two consequences: the curves are injective on the
intervals that they spend in one of the sets `O i`, and two distant pieces, one of them in such a
set, become disjoint by a small change that keeps `Q`.  If a curve with the property `Q` runs in the
union of the sets, then some curve with this property is injective on a period. -/
theorem exists_injOn_of_separate {M ι : Type*} [TopologicalSpace M] [T2Space M]
    {Q : C(ℝ, M) → Prop} (hper : ∀ ρ, Q ρ → Function.Periodic ρ 1) {O : ι → Set M}
    (hO : ∀ i, IsOpen (O i))
    (hinj : ∀ ρ, Q ρ → ∀ i a b, MapsTo ρ (uIcc a b) (O i) → ρ a = ρ b → a = b)
    (hsep : ∀ ρ, Q ρ → ∀ i s₀ t₀ r, 0 < r → 2 * r < 1 / 2 → MapsTo ρ (closedBall t₀ (2 * r)) (O i) →
      (∀ s ∈ closedBall s₀ r, ∀ k : ℤ, 2 * r < |s - t₀ - k|) → ∀ 𝒰 ∈ 𝓝 ρ, ∃ ρ' ∈ 𝒰, Q ρ' ∧
        Disjoint (ρ' '' closedBall s₀ r) (ρ' '' closedBall t₀ r))
    {γ : C(ℝ, M)} (hγ : Q γ) (hcov : ∀ t, ∃ i, γ t ∈ O i) :
    ∃ ρ, Q ρ ∧ InjOn ρ (Ico 0 1) := by
  classical
  obtain ⟨δ, hδ, hδγ⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (fun i => (hO i).preimage γ.continuous) fun t _ => mem_iUnion.2 (hcov t)
  obtain ⟨r, hr, hrδ, hr'⟩ : ∃ r > 0, 6 * r < δ ∧ 2 * r < 1 / 2 :=
    ⟨min (δ / 12) (1 / 8), by positivity, by linarith [min_le_left (δ / 12) (1 / 8)],
      by linarith [min_le_right (δ / 12) (1 / 8)]⟩
  obtain ⟨T, hT, hTf, hnet⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).finite_cover_balls hr
  have : Nonempty ι := ⟨(hcov 0).choose⟩
  choose! φ hφ using hδγ
  -- make the distant pieces disjoint, one pair after another
  have key : ∀ P : Finset (ℝ × ℝ), (∀ p ∈ P, p.2 ∈ T ∧
      ∀ s ∈ closedBall p.1 r, ∀ k : ℤ, 2 * r < |s - p.2 - k|) →
      ∃ ρ, Q ρ ∧ (∀ c ∈ T, MapsTo ρ (closedBall c (6 * r)) (O (φ c))) ∧
        ∀ p ∈ P, Disjoint (ρ '' closedBall p.1 r) (ρ '' closedBall p.2 r) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨γ, hγ, fun c hc t ht => hφ c (hT hc) (closedBall_subset_ball hrδ ht),
        by simp⟩
    | insert p P hp ih =>
      intro hP
      obtain ⟨ρ, hρ, hρT, hρP⟩ := ih fun q hq => hP q (Finset.mem_insert_of_mem hq)
      obtain ⟨hpT, hpsep⟩ := hP p (Finset.mem_insert_self p P)
      have h𝒰 : ∀ᶠ f : C(ℝ, M) in 𝓝 ρ, (∀ c ∈ T, MapsTo f (closedBall c (6 * r)) (O (φ c))) ∧
          ∀ q ∈ P, Disjoint (f '' closedBall q.1 r) (f '' closedBall q.2 r) := by
        refine ((eventually_all_finite hTf).2 fun c hc => ContinuousMap.eventually_mapsTo
          (isCompact_closedBall _ _) (hO _) (hρT c hc)).and
            ((Filter.eventually_all_finset P).2 fun q hq => ?_)
        obtain ⟨U, W, hU, hW, h1, h2, hUW⟩ := SeparatedNhds.of_isCompact_isCompact
          ((isCompact_closedBall q.1 r).image ρ.continuous)
          ((isCompact_closedBall q.2 r).image ρ.continuous) (hρP q hq)
        filter_upwards [ContinuousMap.eventually_mapsTo (isCompact_closedBall _ _) hU
          (mapsTo_iff_image_subset.2 h1), ContinuousMap.eventually_mapsTo
          (isCompact_closedBall _ _) hW (mapsTo_iff_image_subset.2 h2)] with f hf hf'
        exact hUW.mono hf.image_subset hf'.image_subset
      obtain ⟨ρ', hρ', h', hd'⟩ := hsep ρ hρ (φ p.2) p.1 p.2 r hr hr'
        ((hρT p.2 hpT).mono_left (closedBall_subset_closedBall (by linarith))) hpsep _ h𝒰
      exact ⟨ρ', h', hρ'.1, fun q hq => (Finset.mem_insert.1 hq).elim (fun h => h ▸ hd') (hρ'.2 q)⟩
  obtain ⟨ρ, hρ, hρT, hρP⟩ := key ((hTf.toFinset ×ˢ hTf.toFinset).filter fun p =>
    ∀ s ∈ closedBall p.1 r, ∀ k : ℤ, 2 * r < |s - p.2 - k|) fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_product, Finite.mem_toFinset] at hp
      exact ⟨hp.1.2, hp.2⟩
  refine ⟨ρ, hρ, fun s hs t ht he => ?_⟩
  have hnear : ∀ s ∈ Icc (0 : ℝ) 1, ∃ c ∈ T, |s - c| < r := fun s hs => by
    simpa [Real.dist_eq] using hnet hs
  obtain ⟨a, ha, hsa⟩ := hnear s ⟨hs.1, hs.2.le⟩
  by_cases hk : ∃ k : ℤ, |s - t - k| < 5 * r
  -- near parameters
  · obtain ⟨k, hk⟩ := hk
    have h1 : s = t + k := hinj ρ hρ (φ a) s (t + k) (fun u hu => hρT a ha (by
      have h1 := abs_sub_left_of_mem_uIcc hu
      rw [abs_sub_comm (t + k), ← sub_sub] at h1
      rw [mem_closedBall, Real.dist_eq]
      calc |u - a| ≤ |u - s| + |s - a| := abs_sub_le _ _ _
        _ ≤ 6 * r := by linarith)) (by
      rw [he]; simpa using (((hper ρ hρ).int_mul k) t).symm)
    have h2 : k = 0 := by
      have h3 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
      have h4 : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
      have h3' : k < 1 := by exact_mod_cast h3
      have h4' : -1 < k := by exact_mod_cast h4
      omega
    simpa [h2] using h1
  -- distant parameters
  · push Not at hk
    obtain ⟨b, hb, htb⟩ := hnear t ⟨ht.1, ht.2.le⟩
    have hab : Disjoint (ρ '' closedBall a r) (ρ '' closedBall b r) := by
      refine hρP (a, b) ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finite.mem_toFinset]
      refine ⟨⟨ha, hb⟩, fun u hu k => ?_⟩
      rw [mem_closedBall, Real.dist_eq] at hu
      have h1 := hk k
      have h2 : |s - t - k| ≤ |u - b - k| + |s - a| + |u - a| + |t - b| := by
        rw [show s - t - k = (u - b - k) + (s - a) - (u - a) - (t - b) by ring]
        exact (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans
          (add_le_add_left (abs_add_le _ _) _)) _)
      linarith
    exact absurd ⟨t, by simpa [Real.dist_eq] using htb.le, he.symm⟩
      (Set.disjoint_left.1 hab ⟨s, by simpa [Real.dist_eq] using hsa.le, rfl⟩)

end FurtherNotions
