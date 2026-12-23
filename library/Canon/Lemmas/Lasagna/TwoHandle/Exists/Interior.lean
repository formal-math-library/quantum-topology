/-
Compact sets in the interior of a 2-handlebody with a handle chart.
-/
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall

/-!
# Compact sets in the interior

The interior is the increasing union of the open balls `g (r B)` and the parts `‖z‖ < r` of the
charts, so a compact set in it lies in one of these unions.

## Main results

* `Lasagna.HandleChart.exists_radius`.
* `Lasagna.Filling.exists_compact_interior`: the balls and the surface of a filling.
-/

open scoped Manifold ContDiff
open Metric Set Function

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable (H : HandleChart o g η T)

/-- **A compact set in the interior** lies in `g (r B)` and the parts `‖z‖ < r` of the charts, for
some `r < 1`; its points in the chart of a handle are then near the core or over
`2 - r < ‖w‖`. -/
theorem exists_radius (hm : IsHandleMaps o T g η) {K : Set W} (hK : IsCompact K)
    (hKi : ∀ x ∈ K, (𝓡∂ 4).IsInteriorPoint x) {r₀ : ℝ} (hr₀ : r₀ < 1) :
    ∃ r ∈ Ioo (0 : ℝ) 1, r₀ < r ∧
      (∀ x ∈ K, x ∈ g '' ball 0 r ∨ ∃ i, ∃ q ∈ handleDomain, ‖q.2‖ < r ∧ H i q = x) ∧
      ∀ i, ∀ q ∈ handleDomain, H i q ∈ K → ‖q.2‖ < r ∨ 2 - r < ‖q.1‖ := by
  let U : ℕ → Set W := fun n =>
    g '' ball 0 (1 - 1 / ((n : ℝ) + 1)) ∪
      ⋃ i, H i '' (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 1)))
  have hlt : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) < 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hU : ∀ n, IsOpen (U n) := fun n => by
    refine (Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun p hp =>
      hm.isLocalDiffeomorphAt_ball ((mem_ball_zero_iff.1 hp).trans (hlt n))).union
        (isOpen_iUnion fun i => ?_)
    refine Manifold.isOpen_image_of_isLocalDiffeomorphAt (isOpen_ball.prod isOpen_ball)
      fun q hq => H.isLocalDiffeomorphAt' i q ⟨hq.1, ball_subset_ball (hlt n).le hq.2⟩
  have hmono : Monotone U := fun n k hnk => by
    have h : 1 - 1 / ((n : ℝ) + 1) ≤ 1 - 1 / ((k : ℝ) + 1) := by gcongr
    exact union_subset_union (image_mono (ball_subset_ball h))
      (iUnion_mono fun i => image_mono (prod_mono Subset.rfl (ball_subset_ball h)))
  have hev : ∀ s : ℝ, s < 1 → ∃ n : ℕ, s < 1 - 1 / ((n : ℝ) + 1) := fun s hs => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hs)
    exact ⟨n, by linarith⟩
  have hcov : K ⊆ ⋃ n, U n := fun x hx => by
    rcases H.exists_of_isInteriorPoint' x (hKi x hx) with ⟨p, hp, rfl⟩ | ⟨i, q, hq, rfl⟩
    · obtain ⟨n, hn⟩ := hev _ (mem_ball_zero_iff.1 hp)
      exact mem_iUnion.2 ⟨n, Or.inl ⟨p, mem_ball_zero_iff.2 hn, rfl⟩⟩
    · obtain ⟨n, hn⟩ := hev _ (mem_ball_zero_iff.1 hq.2)
      exact mem_iUnion.2 ⟨n, Or.inr (mem_iUnion.2 ⟨i, q, ⟨hq.1, mem_ball_zero_iff.2 hn⟩, rfl⟩)⟩
  obtain ⟨n₁, hn₁⟩ := hK.elim_directed_cover U hU hcov (hmono.directed_le)
  obtain ⟨n₂, hn₂⟩ := hev (max r₀ 0) (max_lt hr₀ one_pos)
  set n := max n₁ n₂
  have hn : 1 - 1 / ((n₂ : ℝ) + 1) ≤ 1 - 1 / ((n : ℝ) + 1) := by
    gcongr
    exact_mod_cast le_max_right n₁ n₂
  have hKn : K ⊆ U n := hn₁.trans (hmono (le_max_left _ _))
  refine ⟨1 - 1 / ((n : ℝ) + 1), ⟨((le_max_right r₀ 0).trans_lt hn₂).trans_le hn, hlt n⟩,
    ((le_max_left r₀ 0).trans_lt hn₂).trans_le hn, fun x hx => ?_, fun i q hq hqK => ?_⟩
  · rcases hKn hx with h | h
    · exact Or.inl h
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
      exact Or.inr ⟨i, q, ⟨hq.1, ball_subset_ball (hlt n).le hq.2⟩,
        mem_ball_zero_iff.1 hq.2, rfl⟩
  · rcases hKn hqK with ⟨p, hp, hpq⟩ | h
    · refine Or.inr ?_
      have hp' := mem_ball_zero_iff.1 hp
      rcases le_or_gt ‖q.1‖ 1 with h | h
      · exact absurd ⟨p, mem_ball_zero_iff.2 (hp'.trans (hlt n)), hpq⟩
          (H.notMem_ball' i q.1 q.2 h (mem_ball_zero_iff.1 hq.2))
      · have h2 := mem_ball_zero_iff.1 hq.1
        rw [show H i q = _ from H.eq_radial' i q.1 q.2 h.le h2 (mem_ball_zero_iff.1 hq.2)] at hpq
        have hn' : ‖(2 - ‖q.1‖) • (T i (Complex.arg q.1, q.2) : EuclideanSpace ℝ (Fin 4))‖ =
            2 - ‖q.1‖ := by
          rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]
        have e := hm.injOn_ball (mem_closedBall_zero_iff.2 (hp'.trans (hlt n)).le)
          (mem_closedBall_zero_iff.2 (by rw [hn']; linarith)) hpq
        rw [e, hn'] at hp'
        linarith
    · obtain ⟨j, q', hq', e⟩ := mem_iUnion.1 h
      obtain ⟨-, rfl⟩ := H.injective' j i q' ⟨hq'.1, ball_subset_ball (hlt n).le hq'.2⟩ q hq e
      exact Or.inl (mem_ball_zero_iff.1 hq'.2)

end HandleChart

variable [T2Space W] {ι : Type} [Finite ι] {Ls : ι → SphereLink}

/-- The balls and the surface of a filling with no boundary link form a compact set of interior
points. -/
theorem Filling.exists_compact_interior (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) :
    ∃ K : Set W, IsCompact K ∧ (∀ x ∈ K, (𝓡∂ 4).IsInteriorPoint x) ∧
      F.surface.carrier ⊆ K ∧ ∀ j, (F.ball j).image ⊆ K := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, -, -, -, -, -, hc, -, -, -⟩ :=
    F.surface.exists_parametrization'
  refine ⟨F.surface.carrier ∪ ⋃ j, (F.ball j).image, ?_, ?_, subset_union_left,
    fun j => subset_union_of_subset_right (subset_iUnion (fun j => (F.ball j).image) j) _⟩
  · exact (hc ▸ isCompact_range hi.continuous).union
      (isCompact_iUnion fun j => (F.ball j).isCompact_image)
  · rintro x (hx | hx)
    · by_contra hb
      have hxb : x ∈ F.surface.carrier ∩ (𝓡∂ 4).boundary W :=
        ⟨hx, ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint x).2 hb⟩
      rw [F.inter_boundary', OrientedFramedLink.carrier_empty] at hxb
      exact hxb
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨U, -, hU, -, -, -, hint⟩ := (F.ball j).exists_open'
      exact hint p (hU hp)

end Lasagna

end
