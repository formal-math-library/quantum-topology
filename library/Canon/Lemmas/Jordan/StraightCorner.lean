/-
Straightening arcs near their common end.
-/
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.StarExchange
import Canon.Lemmas.MarkedSurface.GeneralPosition.TransverseArc

/-!
# Straightening arcs near their common end

Finitely many arcs with a common end begin with straight segments after a homeomorphism of the plane
which fixes all points off a small disc. A radius of this disc may be kept.

## Main results

* `Jordan.exists_homeomorph_legs`
* `Jordan.exists_homeomorph_corner`
-/

open Set Metric Topology

namespace Jordan

/-- The distance of a point of a radius from the centre. -/
theorem exists_of_mem_radius {y q z : ℂ} (hz : z ∈ segment ℝ y q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = y + t • (q - y) ∧ dist z y = t * dist q y := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hz
  exact ⟨t, h0, h1, rfl, by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0, dist_eq_norm]⟩

/-- A radius of a disc lies in the open disc but for its end. -/
theorem radius_subset {y q : ℂ} {r : ℝ} (hr : 0 < r) (hq : dist q y = r) :
    segment ℝ y q ⊆ ball y r ∪ {q} := fun z hz => by
  obtain ⟨t, -, h1, rfl, h2⟩ := exists_of_mem_radius hz
  rcases h1.eq_or_lt with rfl | h1
  · exact Or.inr (by simp)
  · refine Or.inl (mem_ball.2 ?_)
    rw [h2, hq]
    exact mul_lt_of_lt_one_left hr h1

/-- Two radii of a circle meet in the centre only. -/
theorem inter_radius {y p q : ℂ} {r : ℝ} (hr : 0 < r) (hp : dist p y = r) (hq : dist q y = r)
    (hpq : p ≠ q) : segment ℝ y p ∩ segment ℝ y q = {y} := by
  refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2
    ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
  obtain ⟨t, -, -, rfl, h1⟩ := exists_of_mem_radius hz.1
  obtain ⟨u, -, -, h2, h3⟩ := exists_of_mem_radius hz.2
  rw [h1, hp, hq] at h3
  obtain rfl := mul_right_cancel₀ hr.ne' h3
  by_cases ht : t = 0
  · simp [ht]
  · exact absurd (sub_left_injective (smul_right_injective ℂ ht (add_left_cancel h2))) hpq

/-- Arcs that begin at the centre of a disc and leave it, up to the points where they first meet the
boundary. -/
theorem exists_beginnings {ι : Type*} {y : ℂ} {r : ℝ} (hr : 0 < r) {A : ι → Set ℂ} {x : ι → ℂ}
    (hA : ∀ j, IsArc (A j) y (x j)) (hx : ∀ j, r < dist (x j) y)
    (hd : ∀ i j, i ≠ j → ∀ z ∈ A i, z ∈ A j → dist z y ≤ r → z = y) :
    ∃ (p : ι → ℂ) (A₁ A₂ : ι → Set ℂ), Function.Injective p ∧ (∀ j, dist (p j) y = r) ∧
      (∀ j, IsArc (A₁ j) y (p j)) ∧ (∀ j, A₁ j ⊆ ball y r ∪ {p j}) ∧ (∀ j, A₁ j ∪ A₂ j = A j) ∧
      (∀ i j, i ≠ j → A₁ i ∩ A₁ j = {y}) ∧
      ∀ j, IsCompact (A₂ j) ∧ x j ∈ A₂ j ∧ y ∉ A₂ j := by
  have hyF : y ∉ (ball y r)ᶜ := fun h => h (mem_ball_self hr)
  have hxF : ∀ j, x j ∈ (ball y r)ᶜ := fun j h => (hx j).not_gt (mem_ball.1 h)
  choose p hpF A₁ A₂ hA₁ hA₁F hA₁₂ hA₂c hA₁A₂ hpi using fun j =>
    (hA j).exists_first_mem_union isOpen_ball.isClosed_compl hyF ⟨_, (hA j).right_mem, hxF j⟩
  have hp : ∀ j, dist (p j) y = r := fun j => by
    refine le_antisymm (not_lt.1 fun h => hpi j ?_) (not_lt.1 fun h => hpF j (mem_ball.2 h))
    refine interior_maximal ?_ isClosed_closedBall.isOpen_compl fun h' =>
      h.not_ge (mem_closedBall.1 h')
    exact compl_subset_compl.2 ball_subset_closedBall
  have hpy : ∀ j, p j ≠ y := fun j h => hr.ne (by rw [← hp j, h, dist_self])
  have hA₁A : ∀ j, A₁ j ⊆ A j := fun j => hA₁₂ j ▸ subset_union_left
  have hA₁r : ∀ j, A₁ j ⊆ ball y r ∪ {p j} := fun j z hz => by
    by_cases h : z ∈ ball y r
    · exact Or.inl h
    · exact Or.inr ((hA₁F j).subset ⟨hz, h⟩)
  have hdist : ∀ j, ∀ z ∈ A₁ j, dist z y ≤ r := fun j z hz => by
    rcases hA₁r j hz with h | h
    · exact (mem_ball.1 h).le
    · exact (mem_singleton_iff.1 h ▸ hp j).le
  refine ⟨p, A₁, A₂, fun i j h => ?_, hp, hA₁, hA₁r, hA₁₂, fun i j h => ?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · by_contra hij
    exact hpy i (hd i j hij _ (hA₁A i (hA₁ i).right_mem) (h ▸ hA₁A j (hA₁ j).right_mem) (hp i).le)
  · exact Subset.antisymm (fun z hz => hd i j h z (hA₁A i hz.1) (hA₁A j hz.2) (hdist i z hz.1))
      (singleton_subset_iff.2 ⟨(hA₁ i).left_mem, (hA₁ j).left_mem⟩)
  · exact (hA j).isCompact.of_isClosed_subset (hA₂c j) (hA₁₂ j ▸ subset_union_right)
  · have h1 := (hA j).right_mem
    rw [← hA₁₂ j] at h1
    refine h1.resolve_left fun h2 => (hx j).ne' ?_
    rw [(hA₁F j).subset ⟨h2, hxF j⟩, hp j]
  · exact fun h => hpy j ((hA₁A₂ j).subset ⟨(hA₁ j).left_mem, h⟩).symm

/-- A star in a round disc is carried onto the radii to its feet by a homeomorphism of the plane
that fixes all points off the disc. -/
theorem exists_homeomorph_radii {ι : Type*} [Finite ι] {y : ℂ} {r : ℝ} (hr : 0 < r)
    {A : ι → Set ℂ} {p : ι → ℂ} (hinj : Function.Injective p) (hp : ∀ j, dist (p j) y = r)
    (hA : ∀ j, IsArc (A j) y (p j)) (hAr : ∀ j, A j ⊆ ball y r ∪ {p j})
    (hd : ∀ i j, i ≠ j → A i ∩ A j = {y}) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball y r → H z = z) ∧ H y = y ∧
      ∀ j, H '' A j = segment ℝ y (p j) := by
  have hne : (interior (closedBall y r)).Nonempty := by
    rw [interior_closedBall _ hr.ne']
    exact ⟨y, mem_ball_self hr⟩
  have hin : inside (frontier (closedBall y r)) = ball y r := by
    rw [inside_frontier_of_convex (convex_closedBall y r) (isCompact_closedBall y r) hne,
      interior_closedBall _ hr.ne']
  have h := (isJordanCurve_frontier_of_convex (convex_closedBall y r)
    (isCompact_closedBall y r) hne).exists_homeomorph_star (c := y) (c' := y) (q := p) (a := A)
    (a' := fun j => segment ℝ y (p j))
  rw [hin, frontier_closedBall _ hr.ne'] at h
  exact h hp hinj (mem_ball_self hr) hA hAr hd (mem_ball_self hr)
    (fun j => isArc_segment fun e => hr.ne (by rw [← hp j, ← e, dist_self]))
    (fun j => radius_subset hr (hp j)) fun i j hij => inter_radius hr (hp i) (hp j) (hinj.ne hij)

/-- **Straightening arcs near their common end.** Near the common end the images of the arcs are
radii of a small disc. -/
theorem exists_homeomorph_legs {ι : Type*} [Finite ι] {y : ℂ} {r : ℝ} (hr : 0 < r)
    {A : ι → Set ℂ} {x : ι → ℂ} (hA : ∀ j, IsArc (A j) y (x j)) (hx : ∀ j, r < dist (x j) y)
    (hd : ∀ i j, i ≠ j → ∀ z ∈ A i, z ∈ A j → dist z y ≤ r → z = y) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball y r → H z = z) ∧ H y = y ∧ ∃ v : ι → ℂ, Function.Injective v ∧
      ∀ j, dist (v j) y = r ∧ ∀ᶠ z in 𝓝 y, z ∈ A j ↔ H z ∈ segment ℝ y (v j) := by
  obtain ⟨p, A₁, A₂, hinj, hp, hA₁, hA₁r, hA₁₂, hd₁, hA₂⟩ := exists_beginnings hr hA hx hd
  obtain ⟨H, hH, hHy, hHA⟩ := exists_homeomorph_radii hr hinj hp hA₁ hA₁r hd₁
  refine ⟨H, hH, hHy, p, hinj, fun j => ⟨hp j, ?_⟩⟩
  filter_upwards [(hA₂ j).1.isClosed.isOpen_compl.mem_nhds (hA₂ j).2.2] with z hz
  rw [← hHA j, H.injective.mem_set_image, ← hA₁₂ j]
  exact or_iff_left hz

/-- **Straightening arcs near their common end**, where a radius is kept. -/
theorem exists_homeomorph_corner {ι : Type*} [Finite ι] {y u : ℂ} {r : ℝ} (hr : 0 < r)
    {A : ι → Set ℂ} {x : ι → ℂ} (hA : ∀ j, IsArc (A j) y (x j)) (hx : ∀ j, r < dist (x j) y)
    (hd : ∀ i j, i ≠ j → ∀ z ∈ A i, z ∈ A j → dist z y ≤ r → z = y) (hu : dist u y = r)
    (hAu : ∀ j, ∀ z ∈ A j, z ∈ segment ℝ y u → z = y) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball y r → H z = z) ∧ H y = y ∧ H '' segment ℝ y u = segment ℝ y u ∧
      ∃ (v : ι → ℂ) (L : ι → Set ℂ), Function.Injective v ∧ ∀ j, dist (v j) y = r ∧ v j ≠ u ∧
        IsCompact (L j) ∧ H '' A j = segment ℝ y (v j) ∪ L j ∧ x j ∈ L j ∧ y ∉ L j := by
  obtain ⟨p, A₁, A₂, hinj, hp, hA₁, hA₁r, hA₁₂, hd₁, hA₂⟩ := exists_beginnings hr hA hx hd
  have hA₁A : ∀ j, A₁ j ⊆ A j := fun j => hA₁₂ j ▸ subset_union_left
  have hpy : ∀ j, p j ≠ y := fun j h => hr.ne (by rw [← hp j, h, dist_self])
  have hpu : ∀ j, p j ≠ u := fun j h =>
    hpy j (hAu j _ (hA₁A j (hA₁ j).right_mem) (h ▸ right_mem_segment ℝ _ _))
  have h1 : ∀ j, segment ℝ y u ∩ A₁ j = {y} := fun j => Subset.antisymm
    (fun z hz => hAu j z (hA₁A j hz.2) hz.1)
    (singleton_subset_iff.2 ⟨left_mem_segment ℝ _ _, (hA₁ j).left_mem⟩)
  obtain ⟨H, hH, hHy, hHA⟩ := exists_homeomorph_radii (ι := Option ι) hr
    (A := fun o => o.elim (segment ℝ y u) A₁) (p := fun o => o.elim u p)
    (by
      rintro (- | i) (- | j) h
      exacts [rfl, absurd h.symm (hpu j), absurd h (hpu i), congrArg some (hinj h)])
    (by
      rintro (- | j)
      exacts [hu, hp j])
    (by
      rintro (- | j)
      exacts [isArc_segment fun h => hr.ne (by rw [← hu, ← h, dist_self]), hA₁ j])
    (by
      rintro (- | j)
      exacts [radius_subset hr hu, hA₁r j])
    (by
      rintro (- | i) (- | j) h
      · exact absurd rfl h
      · exact h1 j
      · exact (inter_comm _ _).trans (h1 i)
      · exact hd₁ i j fun e => h (congrArg some e))
  refine ⟨H, hH, hHy, hHA none, p, fun j => H '' A₂ j, hinj, fun j =>
    ⟨hp j, hpu j, (hA₂ j).1.image H.continuous, ?_, ?_, ?_⟩⟩
  · rw [← hA₁₂ j, image_union]
    exact congrArg (· ∪ _) (hHA (some j))
  · exact ⟨x j, (hA₂ j).2.1, hH _ fun h => (hx j).not_gt (mem_ball.1 h)⟩
  · rintro ⟨w, hw, hwy⟩
    exact (hA₂ j).2.2 (H.injective (hwy.trans hHy.symm) ▸ hw)

end Jordan
