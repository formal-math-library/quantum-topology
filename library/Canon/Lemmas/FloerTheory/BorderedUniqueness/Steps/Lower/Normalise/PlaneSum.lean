/-
The band sum along a bridge, seen on the surface.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.Bridge
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates

/-!
# The band sum along a bridge on the surface

A coordinate carries the band sum along a bridge to a set of the surface.  When the slid curve is
there the middle circle of one band and the level is a circle of another, both read near the
rectangle as the band coordinates, this set with the rest of the middle circle is the two circles
outside their windows and the two strands.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.image_planeSumSet`: the set.
-/

open Set Function
open FloerAnalysis.Isotopy (IsBand)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- A circle of a band less an open window is the closed window of the other angles. -/
theorem range_diff_image_window {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {G : ℝ × ℝ → S} (hG : IsBand G) {t : ℝ} (ht : |t| < 1) (a : ℝ) {ε : ℝ} (hε : ε < π) :
    range (fun u => G (u, t)) \ (fun u => G (u, t)) '' Ioo (a - ε) (a + ε) =
      (fun u => G (u, t)) '' Icc (a + ε) (a + 2 * π - ε) := by
  have hper : Periodic (fun u => G (u, t)) (2 * π) := fun u => hG.periodic u t
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨u, rfl⟩, hu⟩
    obtain ⟨v, hv, huv⟩ := hper.exists_mem_Ico Real.two_pi_pos u (a - ε)
    simp only [huv] at hu ⊢
    rcases lt_or_ge v (a + ε) with hlt | hge
    · rcases hv.1.eq_or_lt with rfl | hgt
      · exact ⟨a - ε + 2 * π, ⟨by linarith, by linarith⟩, hper _⟩
      · exact absurd ⟨v, ⟨hgt, hlt⟩, rfl⟩ hu
    · exact ⟨v, ⟨hge, by linarith [hv.2]⟩, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨mem_range_self u, ?_⟩
    rintro ⟨v, hv, hvu⟩
    obtain ⟨-, n, hn⟩ := hG.injective (u, t) (v, t) ht ht hvu.symm
    have h0 : (0 : ℝ) < n * (2 * π) := by linarith [hu.1, hv.2]
    have h1 : (n : ℝ) * (2 * π) < 2 * π := by linarith [hu.2, hv.1]
    have hn0 : (0 : ℤ) < n := by exact_mod_cast (pos_iff_pos_of_mul_pos h0).2 Real.two_pi_pos
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith [Real.pi_pos]

/-- A coordinate injective on `O` carries a set less a subset of `O` to the difference. -/
theorem image_inter_diff {X S : Type*} {χ : X → S} {O A W : Set X} (hχ : InjOn χ O) (hW : W ⊆ O) :
    χ '' (O ∩ (A \ W)) = χ '' (O ∩ A) \ χ '' W := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, ⟨hzO, hzA, hzW⟩, rfl⟩
    exact ⟨mem_image_of_mem χ ⟨hzO, hzA⟩, fun ⟨w, hw, he⟩ => hzW (hχ (hW hw) hzO he ▸ hw)⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, hn⟩
    exact mem_image_of_mem χ ⟨hz.1, hz.2, fun h => hn (mem_image_of_mem χ h)⟩

/-- **The band sum along a bridge on the surface.** -/
theorem image_planeSumSet {S n : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {G : n → ℝ × ℝ → S} {s j : n} (hs : IsBand (G s)) (hj : IsBand (G j))
    {χ : ℂ → S} {O : Set ℂ} (hχ : InjOn χ O) {a F g : ℝ → ℝ} {c m r κ k u₀ w₀ ε η : ℝ}
    (hcurve : ∀ z ∈ O, χ z ∈ range (fun u => G s (u, 0)) ↔ z.im ^ 2 = a z.re)
    (hlevel : (range fun u => G j (u, η)) = χ '' range fun u => roundLevel m r κ (u, η))
    (hlevelO : ∀ u, roundLevel m r κ (u, η) ∈ O)
    (hεπ : ε < π) (hη : |η| < 1) (hη0 : 0 ≤ η) (hg : ∀ y ∈ Icc 0 (1 - η), |g y| ≤ ε)
    (hrect : ∀ x y : ℝ, |x| ≤ ε → y ∈ Icc 0 1 → bridge F c m r κ k (x, y) ∈ O)
    (hstart : ∀ x, |x| ≤ ε → χ (bridge F c m r κ k (x, 0)) = G s (u₀ + x, 0))
    (hend : ∀ x, |x| ≤ ε → χ (bridge F c m r κ k (x, 1 - η)) = G j (w₀ - x, η)) :
    (range (fun u => G s (u, 0)) \ χ '' O) ∪
        χ '' (O ∩ planeSumSet a F g c m r κ k ε η) =
      (fun u => G s (u, 0)) '' Icc (u₀ + ε) (u₀ + 2 * π - ε) ∪
        (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) ∪
        ((fun y => χ (bridge F c m r κ k (g y, y))) '' Icc 0 (1 - η) ∪
          (fun y => χ (bridge F c m r κ k (-g y, y))) '' Icc 0 (1 - η)) := by
  set b := bridge F c m r κ k
  have hη1 : η ≤ 1 := (le_abs_self η).trans hη.le
  have hend' : (1 - η) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the windows
  have hW : ∀ y ∈ Icc (0 : ℝ) 1, b '' (Ioo (-ε) ε ×ˢ {y}) ⊆ O := by
    rintro y hy _ ⟨⟨x, v⟩, ⟨hx, hv : v = y⟩, rfl⟩
    subst hv
    exact hrect x v (abs_le.2 ⟨hx.1.le, hx.2.le⟩) hy
  have hw₀ : χ '' (b '' (Ioo (-ε) ε ×ˢ {0})) =
      (fun u => G s (u, 0)) '' Ioo (u₀ - ε) (u₀ + ε) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨x, v⟩, ⟨hx, hv : v = 0⟩, rfl⟩, rfl⟩
      subst hv
      exact ⟨u₀ + x, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        (hstart x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)).symm⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨b (u - u₀, 0), ⟨(u - u₀, 0),
        ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, mem_singleton _⟩, rfl⟩, ?_⟩
      rw [hstart _ (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
      simp only [add_sub_cancel]
  have hw₁ : χ '' (b '' (Ioo (-ε) ε ×ˢ {1 - η})) =
      (fun u => G j (u, η)) '' Ioo (w₀ - ε) (w₀ + ε) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨x, v⟩, ⟨hx, hv : v = 1 - η⟩, rfl⟩, rfl⟩
      subst hv
      exact ⟨w₀ - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        (hend x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)).symm⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨b (w₀ - u, 1 - η), ⟨(w₀ - u, 1 - η),
        ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, mem_singleton _⟩, rfl⟩, ?_⟩
      rw [hend _ (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)]
      simp only [sub_sub_cancel]
  -- the two curves
  have hc₀ : χ '' (O ∩ {z | z.im ^ 2 = a z.re}) = range (fun u => G s (u, 0)) ∩ χ '' O := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hz, hza⟩, rfl⟩
      exact ⟨(hcurve z hz).2 hza, mem_image_of_mem χ hz⟩
    · rintro _ ⟨hx, z, hz, rfl⟩
      exact mem_image_of_mem χ ⟨hz, (hcurve z hz).1 hx⟩
  have hc₁ : χ '' (O ∩ range fun u => roundLevel m r κ (u, η)) = range fun u => G j (u, η) := by
    rw [inter_eq_right.2 (range_subset_iff.2 hlevelO), hlevel]
  have hstrand : ∀ σ : ℝ, |σ| = 1 →
      χ '' (O ∩ (fun y => b (σ * g y, y)) '' Icc 0 (1 - η)) =
        (fun y => χ (b (σ * g y, y))) '' Icc 0 (1 - η) := fun σ hσ => by
    rw [inter_eq_right.2, image_image]
    rintro _ ⟨y, hy, rfl⟩
    exact hrect _ _ (by rw [abs_mul, hσ, one_mul]; exact hg y hy) ⟨hy.1, hy.2.trans hend'.2⟩
  have hp := hstrand 1 abs_one
  have hm := hstrand (-1) (by simp)
  simp only [one_mul] at hp
  simp only [neg_mul, one_mul] at hm
  set C := range fun u => G s (u, 0)
  set V := (fun u => G s (u, 0)) '' Ioo (u₀ - ε) (u₀ + ε)
  have hVO : V ⊆ χ '' O := hw₀.ge.trans (image_mono (hW 0 ⟨le_rfl, zero_le_one⟩))
  have hC : (C \ χ '' O) ∪ ((C ∩ χ '' O) \ V) = C \ V := by
    refine Subset.antisymm (union_subset (fun x hx => ⟨hx.1, fun h => hx.2 (hVO h)⟩)
      fun x hx => ⟨hx.1.1, hx.2⟩) fun x hx => ?_
    by_cases h : x ∈ χ '' O
    · exact Or.inr ⟨⟨hx.1, h⟩, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  rw [planeSumSet, inter_union_distrib_left, inter_union_distrib_left, inter_union_distrib_left,
    image_union, image_union, image_union, image_inter_diff hχ (hW 0 ⟨le_rfl, zero_le_one⟩),
    image_inter_diff hχ (hW _ hend'), hc₀, hc₁, hw₀, hw₁, hp, hm,
    range_diff_image_window hj hη w₀ hεπ, ← range_diff_image_window hs (by simp) u₀ hεπ]
  simp only [← union_assoc]
  rw [hC]

end FloerTheory.BorderedUniqueness.Lower

end
