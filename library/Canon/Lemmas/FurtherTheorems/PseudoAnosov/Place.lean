/-
The limit of a sequence of maps along a vertical segment.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Crossing

/-!
# Positions between two leaves

Let a sequence of maps compare the horizontal foliation of `D` with that of `D'`, and let two leaves
of `D` pass between the images of close points near the two ends of a vertical segment of `D'`. In
between, the distances of the images from the two leaves converge to affine functions with slopes
`k` and `-k`, whose sum is the distance of the leaves.  So the images converge to the points at this
height of any vertical segment of `D` which joins the leaves.

* `FurtherTheorems.PseudoAnosov.exists_forall_tendsto`: the limits of the distances.
* `FurtherTheorems.PseudoAnosov.tendsto_vdist_vseg`: the point at a given height.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D D' : FlatCover G X} {l m : ℝ → X} {k : ℝ} {B : ℕ → X → X}

namespace Approximates

/-- Along a vertical segment the distances of the images converge to `k` times the length. -/
theorem tendsto_vseg (h : Approximates D D' B k) {s : Set ℝ} {g : ℝ → X} (hs : s.OrdConnected)
    (hg : D'.IsVSeg g s) {t u : ℝ} (ht : t ∈ s) (hu : u ∈ s) :
    Tendsto (fun n => vdist D (B n (g t)) (B n (g u))) atTop (𝓝 (k * |t - u|)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := h.exists_vseg (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm, Real.dist_eq]
  exact (hN n hn s g hs hg t ht u hu).trans_lt (half_lt_self hε)

/-- Along a horizontal segment the distances of the images converge to zero. -/
theorem tendsto_hseg (h : Approximates D D' B k) {s : Set ℝ} {g : ℝ → X} (hs : s.OrdConnected)
    (hg : D'.IsHSeg g s) {t u : ℝ} (ht : t ∈ s) (hu : u ∈ s) :
    Tendsto (fun n => vdist D (B n (g t)) (B n (g u))) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := h.exists_hseg (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (vdist_nonneg _ _ _)]
  exact (hN n hn s g hs hg t ht u hu).trans_lt (half_lt_self hε)

variable [PreconnectedSpace X]

/-- The distances of the images of a point from a given point converge. -/
theorem exists_tendsto (h : Approximates D D' B k) (x y : X) :
    ∃ L, Tendsto (fun n => vdist D (B n x) y) atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := h.cauchy (ε / 2) (half_pos hε)
  refine ⟨N, fun i hi j hj => ?_⟩
  rw [Real.dist_eq, vdist_comm D _ y, vdist_comm D _ y]
  exact (abs_vdist_sub_le D y _ _).trans_lt ((hN i hi j hj x).trans_lt (half_lt_self hε))

end Approximates

section

variable [PreconnectedSpace X]

/-- The distances from a leaf of `D` which passes between the images of two close points of a
vertical segment of `D'`, for the later points of the segment. -/
theorem exists_forall_tendsto_leaf (hV : Approximates D D' B k) {g : ℝ → X} {S : Set ℝ}
    (hS : S.OrdConnected) (hg : D'.IsVSeg g S) {s₀ η ρ : ℝ} (hη : 0 < η) (h1 : s₀ - η ∈ S)
    (h2 : s₀ + η ∈ S) (hρ : 0 < ρ) {n : ℕ}
    (hn : ∀ j ≥ n, ∀ s ∈ S, ∀ t ∈ S, |k * |s - t| - vdist D (B j (g s)) (B j (g t))| ≤ ρ / 8)
    (hn' : ∀ j ≥ n, ∀ x, vdist D (B n x) (B j x) ≤ ρ / 8) {w : ℝ → X} {U W : Set X}
    (hw : D.IsHSeg w univ) (hs : IsSidePair (range w) U W) (hU : B n (g (s₀ + η)) ∈ U)
    (hW : B n (g (s₀ - η)) ∈ W) (hρU : ρ ≤ vdist D (w 0) (B n (g (s₀ + η))))
    (hρW : ρ ≤ vdist D (w 0) (B n (g (s₀ - η)))) :
    ∃ C, Tendsto (fun j => vdist D (B j (g (s₀ - η))) (w 0)) atTop (𝓝 C) ∧
      ∀ t ∈ S, s₀ + η ≤ t →
        Tendsto (fun j => vdist D (B j (g t)) (w 0)) atTop (𝓝 (k * (t - (s₀ - η)) - C)) := by
  obtain ⟨C, hC⟩ := hV.exists_tendsto (g (s₀ - η)) (w 0)
  refine ⟨C, hC, fun t ht hst => ?_⟩
  have h3 := (hV.tendsto_vseg hS hg ht h1).sub hC
  rw [abs_of_nonneg (by linarith)] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop n] with j hj
  have hjU : B j (g (s₀ + η)) ∈ U := mem_side_of_vdist_lt hw hs hU (t := 0) (by
    rw [vdist_comm D _ (w 0)]; linarith [hn' j hj (g (s₀ + η))])
  have hjW : B j (g (s₀ - η)) ∈ W := mem_side_of_vdist_lt hw hs.symm hW (t := 0) (by
    rw [vdist_comm D _ (w 0)]; linarith [hn' j hj (g (s₀ - η))])
  have h4 := vdist_triangle D (w 0) (B j (g (s₀ + η))) (B n (g (s₀ + η)))
  rw [vdist_comm D (B j _) (B n _)] at h4
  have h5 : B j (g t) ∈ U := by
    have := (mem_side_of_line hw hs (p := fun u => B j (g (s₀ + u))) (S := {u | s₀ + u ∈ S})
      (k := k) (ε := ρ / 8) (fun s hs t ht => by simpa using hn j hj _ hs _ ht) hη h2
      (by simpa [← sub_eq_add_neg] using h1) hjU (by simpa [← sub_eq_add_neg] using hjW)
      (by linarith [hn' j hj (g (s₀ + η))]) (t := t - s₀) (by simpa using ht) (by linarith)).1
    simpa using this
  have h6 := vdist_eq_add hw hs h5 hjW 0
  rw [h6, vdist_comm D (w 0)]
  ring

/-- **Distances from two leaves.** Between two leaves of `D` which pass between the images of close
points of a vertical segment of `D'` the distances from them converge to affine functions. -/
theorem exists_forall_tendsto (hV : Approximates D D' B k) {g : ℝ → X} {S : Set ℝ}
    (hS : S.OrdConnected) (hg : D'.IsVSeg g S) {s₁ s₂ η ρ : ℝ} (hη : 0 < η) (h1 : s₁ - η ∈ S)
    (h2 : s₂ + η ∈ S) (h12 : s₁ + η ≤ s₂ - η) (hρ : 0 < ρ) {n : ℕ}
    (hn : ∀ j ≥ n, ∀ s ∈ S, ∀ t ∈ S, |k * |s - t| - vdist D (B j (g s)) (B j (g t))| ≤ ρ / 8)
    (hn' : ∀ j ≥ n, ∀ x, vdist D (B n x) (B j x) ≤ ρ / 8) {w₁ w₂ : ℝ → X} {U₁ W₁ U₂ W₂ : Set X}
    (hw₁ : D.IsHSeg w₁ univ) (hs₁ : IsSidePair (range w₁) U₁ W₁)
    (hU₁ : B n (g (s₁ + η)) ∈ U₁) (hW₁ : B n (g (s₁ - η)) ∈ W₁)
    (hρ₁ : ρ ≤ vdist D (w₁ 0) (B n (g (s₁ + η)))) (hρ₁' : ρ ≤ vdist D (w₁ 0) (B n (g (s₁ - η))))
    (hw₂ : D.IsHSeg w₂ univ) (hs₂ : IsSidePair (range w₂) U₂ W₂)
    (hU₂ : B n (g (s₂ + η)) ∈ U₂) (hW₂ : B n (g (s₂ - η)) ∈ W₂)
    (hρ₂ : ρ ≤ vdist D (w₂ 0) (B n (g (s₂ + η)))) (hρ₂' : ρ ≤ vdist D (w₂ 0) (B n (g (s₂ - η)))) :
    ∃ β, ∀ t ∈ Icc (s₁ + η) (s₂ - η),
      Tendsto (fun j => vdist D (B j (g t)) (w₁ 0)) atTop (𝓝 (k * t + β)) ∧
      Tendsto (fun j => vdist D (B j (g t)) (w₂ 0)) atTop
        (𝓝 (vdist D (w₁ 0) (w₂ 0) - (k * t + β))) := by
  have hmem : ∀ t ∈ Icc (s₁ - η) (s₂ + η), t ∈ S := fun t ht => hS.out h1 h2 ht
  obtain ⟨C₁, hC₁, hlim₁⟩ := exists_forall_tendsto_leaf hV hS hg hη h1
    (hmem _ ⟨by linarith, by linarith⟩) hρ hn hn' hw₁ hs₁ hU₁ hW₁ hρ₁ hρ₁'
  obtain ⟨C₂, hC₂, hlim₂⟩ := exists_forall_tendsto_leaf hV (g := fun t => g (-t))
    (S := Neg.neg ⁻¹' S) (hS.preimage_anti fun a b => neg_le_neg)
    (by simpa using hg.comp_const_sub 0 (s' := Neg.neg ⁻¹' S) fun t ht => by simpa using ht)
    (s₀ := -s₂) hη (by simpa [add_comm] using h2)
    (by simpa [add_comm, ← sub_eq_add_neg] using hmem (s₂ - η) ⟨by linarith, by linarith⟩) hρ
    (n := n) (fun j hj s hs t ht => by
      have := hn j hj _ hs _ ht
      rwa [neg_sub_neg, abs_sub_comm t s] at this) hn' hw₂ hs₂.symm
    (by simpa [add_comm, ← sub_eq_add_neg] using hW₂) (by simpa [add_comm] using hU₂)
    (by simpa [add_comm, ← sub_eq_add_neg] using hρ₂') (by simpa [add_comm] using hρ₂)
  have hC₂' : Tendsto (fun j => vdist D (B j (g (s₂ + η))) (w₂ 0)) atTop (𝓝 C₂) := by
    simpa [add_comm] using hC₂
  have hlim₂' : ∀ t ∈ Icc (s₁ + η) (s₂ - η),
      Tendsto (fun j => vdist D (B j (g t)) (w₂ 0)) atTop (𝓝 (k * (s₂ + η - t) - C₂)) := by
    intro t ht
    have := hlim₂ (-t) (by simpa using hmem t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (by linarith [ht.2])
    simp only [neg_neg] at this
    convert this using 3
    ring
  -- the two limits add up to the distance of the leaves
  have hsum : k * (s₂ + η - (s₁ - η)) - C₁ - C₂ = vdist D (w₁ 0) (w₂ 0) := by
    refine le_antisymm ?_ ?_
    · have h3 := hV.tendsto_vseg hS hg h2 h1
      rw [abs_of_nonneg (by linarith)] at h3
      have h4 := le_of_tendsto_of_tendsto' h3
        ((hC₂'.add (tendsto_const_nhds (x := vdist D (w₁ 0) (w₂ 0)))).add hC₁) fun j => by
          have h5 := vdist_triangle D (B j (g (s₂ + η))) (w₂ 0) (B j (g (s₁ - η)))
          have h6 := vdist_triangle D (w₂ 0) (w₁ 0) (B j (g (s₁ - η)))
          rw [vdist_comm D (w₂ 0) (w₁ 0), vdist_comm D (w₁ 0) (B j _)] at h6
          linarith
      linarith
    · have h3 := ge_of_tendsto' ((hlim₁ _ (hmem _ ⟨by linarith, by linarith⟩) le_rfl).add
        (hlim₂' _ ⟨le_rfl, h12⟩)) (b := vdist D (w₁ 0) (w₂ 0)) fun j => by
          rw [vdist_comm D _ (w₁ 0)]
          exact vdist_triangle D _ _ _
      linarith
  refine ⟨-(k * (s₁ - η)) - C₁, fun t ht => ⟨?_, ?_⟩⟩
  · convert hlim₁ t (hmem t ⟨by linarith [ht.1], by linarith [ht.2]⟩) ht.1 using 2
    ring
  · convert hlim₂' t ht using 2
    rw [← hsum]
    ring

end

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **The point at a given height.** A sequence of points whose distances from the two ends of a
vertical segment converge to those of one of its points converges to this point. -/
theorem tendsto_vdist_vseg (P : D.IsIrreducible) {b τ : ℝ} (hτ : τ ∈ Icc 0 b)
    (hm : D.IsVSeg m (Icc 0 b)) {ξ : ℕ → X}
    (h₀ : Tendsto (fun j => vdist D (ξ j) (m 0)) atTop (𝓝 τ))
    (hb : Tendsto (fun j => vdist D (ξ j) (m b)) atTop (𝓝 (b - τ))) :
    Tendsto (fun j => vdist D (ξ j) (m τ)) atTop (𝓝 0) := by
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · exact h₀
  have hb0 : (0 : ℝ) ≤ b := hτ.1.trans hτ.2
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨σ, hσ, l, hl, hl0⟩ := hm.exists_complete (max_lt hτ0 (sub_lt_self τ (half_pos hε)))
    fun t ht => ⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans hτ.2⟩
  have hσ0 : 0 < σ := (le_max_left _ _).trans_lt hσ.1
  have hσε : τ - ε / 2 < σ := (le_max_right _ _).trans_lt hσ.1
  obtain ⟨hs, hup, hdown⟩ := leaf_sides P hl ordConnected_Icc hm (left_mem_Icc.2 hb0)
    (right_mem_Icc.2 hb0) hσ0 (hσ.2.trans_le hτ.2) ⟨0, hl0⟩
  have hmb := hup b (right_mem_Icc.2 hb0) (hσ.2.trans_le hτ.2)
  have hm0 := hdown 0 (left_mem_Icc.2 hb0) hσ0
  have hσm : σ ∈ Icc 0 b := ⟨hσ0.le, (hσ.2.trans_le hτ.2).le⟩
  have h1 : ∀ᶠ j in atTop, vdist D (ξ j) (m b) < b - σ :=
    hb.eventually_lt_const (by linarith [hσ.2])
  have h2 : ∀ᶠ j in atTop, vdist D (ξ j) (m 0) < σ + ε / 2 := h₀.eventually_lt_const (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨h3, h4⟩ := hN j hj
  have h5 : ξ j ∈ connectedComponentIn (range l)ᶜ (m b) := by
    refine mem_side_of_vdist_lt hl hs hmb (t := 0) ?_
    rw [hl0, vdist_vseg P hm ordConnected_Icc (right_mem_Icc.2 hb0) hσm, vdist_comm,
      abs_of_nonneg (by linarith [hσm.2])]
    exact h3
  have h6 := vdist_eq_add hl hs h5 hm0 0
  have h7 := vdist_triangle D (ξ j) (m σ) (m τ)
  rw [hl0, vdist_vseg P hm ordConnected_Icc hσm (left_mem_Icc.2 hb0), sub_zero,
    abs_of_pos hσ0] at h6
  rw [vdist_vseg P hm ordConnected_Icc hσm hτ, abs_sub_comm, abs_of_pos (sub_pos.2 hσ.2)] at h7
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (vdist_nonneg _ _ _)]
  linarith

end FurtherTheorems.PseudoAnosov
