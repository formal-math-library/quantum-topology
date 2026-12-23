/-
Invariant separated nets and their number modulo the group.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Hyperbolic.Manifold
import Mathlib.Order.Zorn

/-!
# Invariant nets

A maximal invariant separated set is a net: every point of the domain is near one of its points.
In a quotient of finite volume it has only finitely many orbits, as many as disjoint balls fit in,
and near every point only a universally bounded number of points.

## Main results

* `Hyperbolic.ThickTriangulation.exists_net`: the net.
* `Hyperbolic.ThickTriangulation.exists_orbit_representatives`: finitely many orbits, in proportion
  to the volume.
* `Hyperbolic.ThickTriangulation.exists_card_le_near`: few points near a point.
-/

noncomputable section

open Metric Set MeasureTheory
open scoped ENNReal

namespace Hyperbolic.ThickTriangulation

/-- A maximal invariant separated subset of an invariant domain in which no element other than
the identity moves a point by less than the separation is a net of it. -/
theorem exists_net {α : Type*} [MetricSpace α] (G : Subgroup (α ≃ᵢ α)) {D : Set α} {δ : ℝ}
    (hδ : 0 < δ) (hD : ∀ g ∈ G, ∀ p ∈ D, g p ∈ D)
    (hfar : ∀ p ∈ D, ∀ g ∈ G, g ≠ 1 → δ ≤ dist p (g p)) :
    ∃ N ⊆ D, (∀ g ∈ G, ∀ p ∈ N, g p ∈ N) ∧ N.Pairwise (fun p q => δ ≤ dist p q) ∧
      ∀ p ∈ D, ∃ q ∈ N, dist p q < δ := by
  set F := {N : Set α | N ⊆ D ∧ (∀ g ∈ G, ∀ p ∈ N, g p ∈ N) ∧
    N.Pairwise fun p q => δ ≤ dist p q}
  obtain ⟨N, hN⟩ := zorn_subset F fun c hc hchain => ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1,
    fun g hg p ⟨s, hs, hp⟩ => ⟨s, hs, (hc hs).2.1 g hg p hp⟩,
    (pairwise_sUnion hchain.directedOn).2 fun s hs => (hc hs).2.2⟩,
    fun s hs => subset_sUnion_of_mem hs⟩
  obtain ⟨hsub, hinv, hsep⟩ := hN.prop
  refine ⟨N, hsub, hinv, hsep, fun p hp => ?_⟩
  by_contra! hfarN
  set O := {q | ∃ g ∈ G, g p = q}
  have hmem : N ∪ O ∈ F := by
    refine ⟨union_subset hsub ?_, fun g hg q hq => hq.imp (hinv g hg q) ?_, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact hD g hg p hp
    · rintro ⟨h, hh, rfl⟩
      exact ⟨g * h, G.mul_mem hg hh, rfl⟩
    have hback : ∀ g : α ≃ᵢ α, ∀ q, dist (g p) q = dist p (g⁻¹ q) := fun g q => by
      rw [← g.dist_eq p (g⁻¹ q), IsometryEquiv.apply_inv_self]
    rintro q (hq | ⟨g, hg, rfl⟩) r (hr | ⟨h, hh, rfl⟩) hne
    · exact hsep hq hr hne
    · rw [dist_comm, hback]
      exact hfarN _ (hinv _ (G.inv_mem hh) q hq)
    · rw [hback]
      exact hfarN _ (hinv _ (G.inv_mem hg) r hr)
    · rw [hback]
      exact hfar p hp _ (G.mul_mem (G.inv_mem hg) hh) fun h1 => hne (by
        rw [inv_mul_eq_one] at h1
        rw [h1])
  have hle : N ∪ O ⊆ N := hN.le_of_ge hmem subset_union_left
  exact hδ.not_ge (by simpa using hfarN p (hle (.inr ⟨1, G.one_mem, rfl⟩)))

/-- The volume of a ball of a radius. -/
def ballVolume (r : ℝ) : ℝ≥0∞ := volume (ball (UpperHalfSpace.mk 0 1 one_pos) r)

/-- All balls of one radius have that volume. -/
theorem volume_ball_eq_ballVolume (p : UpperHalfSpace) (r : ℝ) :
    volume (ball p r) = ballVolume r :=
  UpperHalfSpace.volume_ball_eq _ _ _

/-- A ball of positive radius has positive volume. -/
theorem ballVolume_pos {r : ℝ} (hr : 0 < r) : 0 < ballVolume r :=
  isOpen_ball.measure_pos volume (nonempty_ball.2 hr)

/-- A ball has finite volume. -/
theorem ballVolume_lt_top (r : ℝ) : ballVolume r < ⊤ := measure_ball_lt_top

/-- Balls of half the separation about separated points are disjoint. -/
theorem pairwiseDisjoint_ball {N : Set UpperHalfSpace} {δ : ℝ}
    (hN : N.Pairwise fun p q => δ ≤ dist p q) :
    N.PairwiseDisjoint fun p => ball p (δ / 2) :=
  fun p hp q hq hne => ball_disjoint_ball (by linarith [hN hp hq hne])

/-- **Few points near a point.** -/
theorem exists_card_le_near {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ K : ℕ, ∀ N : Set UpperHalfSpace, (N.Pairwise fun p q => δ ≤ dist p q) → ∀ c,
      (N ∩ closedBall c R).Finite ∧ (N ∩ closedBall c R).ncard ≤ K := by
  have hpos := ballVolume_pos (half_pos hδ)
  refine ⟨⌊(ballVolume (R + δ / 2) / ballVolume (δ / 2)).toReal⌋₊, fun N hN c => ?_⟩
  have hfin : ∀ F : Finset UpperHalfSpace, (F : Set UpperHalfSpace) ⊆ N ∩ closedBall c R →
      F.card ≤ ⌊(ballVolume (R + δ / 2) / ballVolume (δ / 2)).toReal⌋₊ := fun F hF => by
    have hsum : (F.card : ℝ≥0∞) * ballVolume (δ / 2) ≤ ballVolume (R + δ / 2) := by
      rw [← volume_ball_eq_ballVolume c (R + δ / 2)]
      calc (F.card : ℝ≥0∞) * ballVolume (δ / 2) = ∑ p ∈ F, volume (ball p (δ / 2)) := by
            simp [volume_ball_eq_ballVolume]
        _ = volume (⋃ p ∈ F, ball p (δ / 2)) := (measure_biUnion_finset
            ((pairwiseDisjoint_ball hN).subset fun p hp => (hF hp).1)
            fun p _ => measurableSet_ball).symm
        _ ≤ _ := measure_mono (iUnion₂_subset fun p hp => ball_subset_ball' (by
            linarith [mem_closedBall.1 (hF hp).2]))
    rw [← ENNReal.le_div_iff_mul_le (.inl hpos.ne') (.inl (ballVolume_lt_top _).ne)] at hsum
    refine Nat.le_floor ?_
    have := ENNReal.toReal_mono (ENNReal.div_lt_top (ballVolume_lt_top _).ne hpos.ne').ne hsum
    simpa using this
  have hf : (N ∩ closedBall c R).Finite := by
    by_contra h
    obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq h
      (⌊(ballVolume (R + δ / 2) / ballVolume (δ / 2)).toReal⌋₊ + 1)
    have := hfin F hF
    omega
  exact ⟨hf, by rw [ncard_eq_toFinset_card _ hf]; exact hfin _ (by simp)⟩

/-- **Orbits in proportion to the volume.** -/
theorem exists_orbit_representatives {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (hS : S.volume < ⊤) {N : Set UpperHalfSpace} {δ : ℝ} (hδ : 0 < δ)
    (hinv : ∀ g ∈ S.Γ, ∀ p ∈ N, g p ∈ N) (hN : N.Pairwise fun p q => δ ≤ dist p q)
    (hfar : ∀ p ∈ N, ∀ g ∈ S.Γ, g ≠ 1 → δ ≤ dist p (g p)) :
    ∃ R : Finset UpperHalfSpace, ↑R ⊆ N ∧ (∀ p ∈ N, ∃ g ∈ S.Γ, g p ∈ R) ∧
      (R.card : ℝ) ≤ S.volume.toReal / (ballVolume (δ / 2)).toReal := by
  classical
  have hpos := ENNReal.toReal_pos (ballVolume_pos (half_pos hδ)).ne' (ballVolume_lt_top _).ne
  have bound : ∀ F : Finset UpperHalfSpace, (F : Set UpperHalfSpace) ⊆ N →
      (∀ p ∈ F, ∀ q ∈ F, ∀ g ∈ S.Γ, g p = q → p = q) →
      (F.card : ℝ) * (ballVolume (δ / 2)).toReal ≤ S.volume.toReal := fun F hF hineq => by
    have hle : (F.card : ℝ≥0∞) * ballVolume (δ / 2) ≤ S.volume := by
      calc (F.card : ℝ≥0∞) * ballVolume (δ / 2) = ∑ p ∈ F, volume (ball p (δ / 2)) := by
            simp [volume_ball_eq_ballVolume]
        _ = volume (⋃ p ∈ F, ball p (δ / 2)) := (measure_biUnion_finset
            ((pairwiseDisjoint_ball hN).subset hF) fun p _ => measurableSet_ball).symm
        _ ≤ S.volume := le_iSup₂ (f := fun B _ => volume B) _
            ⟨F.measurableSet_biUnion fun p _ => measurableSet_ball, fun g hg hg1 => ?_⟩
      simp only [disjoint_left, mem_image, mem_iUnion]
      rintro _ ⟨x, ⟨p, hp, hx⟩, rfl⟩ ⟨q, hq, hxq⟩
      have hne : g p ≠ q := fun h => by
        obtain rfl := hineq p hp q hq g hg h
        have := hfar p (hF hp) g hg hg1
        rw [h, dist_self] at this
        linarith
      have h1 : dist (g p) (g x) < δ / 2 := by rwa [g.dist_eq, dist_comm]
      have := hN (hinv g hg p (hF hp)) (hF hq) hne
      linarith [dist_triangle (g p) (g x) q, mem_ball.1 hxq]
    have := ENNReal.toReal_mono hS.ne hle
    simpa using this
  set 𝒮 := {F : Finset UpperHalfSpace | (F : Set UpperHalfSpace) ⊆ N ∧
    ∀ p ∈ F, ∀ q ∈ F, ∀ g ∈ S.Γ, g p = q → p = q}
  have hb : ∀ F ∈ 𝒮, F.card ≤ ⌊S.volume.toReal / (ballVolume (δ / 2)).toReal⌋₊ := fun F hF =>
    Nat.le_floor ((le_div_iff₀ hpos).2 (bound F hF.1 hF.2))
  obtain ⟨n, hn⟩ := (((finite_le_nat _).subset (image_subset_iff.2 fun F hF => hb F hF)).exists_maximal
    (show (Finset.card '' 𝒮).Nonempty from ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩))
  obtain ⟨⟨R, ⟨hRN, hR⟩, rfl⟩, hmax⟩ := hn
  refine ⟨R, hRN, fun p hp => ?_, (le_div_iff₀ hpos).2 (bound R hRN hR)⟩
  by_contra! hno
  have hpR : p ∉ R := fun h => hno 1 S.Γ.one_mem h
  have hins : insert p R ∈ 𝒮 := by
    refine ⟨by simp [insert_subset_iff, hp, hRN], ?_⟩
    intro a ha b hb g hg hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd (hab ▸ hb) (hno g hg)
    · refine absurd ?_ (hno g⁻¹ (S.Γ.inv_mem hg))
      rwa [← hab, IsometryEquiv.inv_apply_self]
    · exact hR a ha b hb g hg hab
  have hgt : R.card < (insert p R).card := by simp [hpR]
  exact hgt.not_ge (hmax ⟨_, hins, rfl⟩ hgt.le)

end Hyperbolic.ThickTriangulation
