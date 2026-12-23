/-
Necks between the same balls.
-/
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Oriented
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Uniqueness.Foot

/-!
# Necks between the same balls

An oriented three-manifold with a link is completed by necks.  The result is determined by the balls
of the necks near their centres, and the two balls of each neck can be exchanged.

## Main results

* `FurtherNotions.KnotFloer.IsOrientedNecks.exists_carriesPair`: necks between the same balls give the
  same result.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer.IsOrientedNecks

variable {M N N' : Type*} [TopologicalSpace M] [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V3 N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace N'] [ChartedSpace V3 N'] [IsManifold (𝓡 3) ∞ N'] {l l₁ l₂ : ℕ} {ι : Type*}
  {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M l}
  {o₁ : Manifold.Orientation (𝓡 3) N} {L₁ : Knot.Link (𝓡 3) N l₁} {i : N → M}
  {G : ι → ℝ × S2 → N} {b : ι → Bool → V3 → M}

omit [ChartedSpace V3 N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N] in
private theorem middles_swap (G : ι → ℝ × S2 → N) :
    (middles fun j q => G j (-q.1, Manifold.sphereEquiv (flip 0) q.2)) = middles G := by
  refine iUnion_congr fun j => ?_
  ext x
  constructor
  · rintro ⟨⟨t, v⟩, ⟨rfl, -⟩, rfl⟩
    exact ⟨(0, Manifold.sphereEquiv (flip 0) v), ⟨rfl, mem_univ _⟩, by simp⟩
  · rintro ⟨⟨t, v⟩, ⟨rfl, -⟩, rfl⟩
    exact ⟨(0, (Manifold.sphereEquiv (flip 0)).symm v), ⟨rfl, mem_univ _⟩, by simp⟩

/-- The two balls of each pair are exchanged. -/
theorem swap (h : IsOrientedNecks o L o₁ L₁ i G b) :
    IsOrientedNecks o L o₁ L₁ i (fun j q => G j (-q.1, Manifold.sphereEquiv (flip 0) q.2))
      fun j k => b j (!k) ∘ flip 0 := by
  have hm := middles_swap G
  have hball : ∀ {y : V3}, y ∈ ball (0 : V3) 1 → flip 0 y ∈ ball (0 : V3) 1 := fun hy => by
    simpa using hy
  have hs : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → -s ∈ Ioo (-1 : ℝ) 1 := fun hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  let R : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 :=
    { toEquiv := Manifold.sphereEquiv (flip 0)
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
  let D : (ℝ × S2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × S2) :=
    (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.prodCongr R
  refine
    { isLocalDiffeomorphAt_neck := fun j q hq => (D.isLocalDiffeomorph q).comp _ _
        (h.isLocalDiffeomorphAt_neck j (D q) (hs hq))
      eq_of_neck_eq := fun j j' q q' hq hq' e => ?_
      isLocalDiffeomorphAt_ball := fun j k y hy =>
        (isLocalDiffeomorph_flip 0 y).comp _ _ (h.isLocalDiffeomorphAt_ball j _ _ (hball hy))
      eq_of_ball_eq := fun j j' k k' y hy y' hy' e => ?_
      isLocalDiffeomorphAt := hm ▸ h.isLocalDiffeomorphAt
      injOn := hm ▸ h.injOn
      image := ?_
      apply_neck := fun j s hs' hs0 v => ?_
      ball_mem_link := fun j k y hy => ?_
      runsAlong_ball := fun j k => ?_
      carrier_eq := hm ▸ h.carrier_eq
      runsAlong := hm ▸ h.runsAlong
      preservesAt := hm ▸ h.preservesAt
      preservesAt_ball := fun j k y hy => ?_ }
  · obtain ⟨rfl, e'⟩ := h.eq_of_neck_eq j j' _ _ (hs hq) (hs hq') e
    exact ⟨rfl, D.injective e'⟩
  · obtain ⟨rfl, hk, e'⟩ := h.eq_of_ball_eq j j' _ _ _ (hball hy) _ (hball hy') e
    exact ⟨rfl, Bool.not_inj hk, (flip 0).injective e'⟩
  · rw [hm, h.image, centres, centres]
    refine congrArg compl ?_
    have hsur : Surjective fun p : ι × Bool => (p.1, !p.2) := fun p => ⟨(p.1, !p.2), by simp⟩
    rw [← hsur.range_comp]
    exact congrArg range (funext fun p => by simp)
  · have hd : decide (0 < -s) = !decide (0 < s) := by
      rcases lt_or_gt_of_ne hs0 with h | h <;> simp [h, h.le]
    rw [h.apply_neck j _ (hs hs') (neg_ne_zero.2 hs0), abs_neg, hd, comp_apply, map_smul]
    rfl
  · rw [comp_apply, h.ball_mem_link j _ _ (hball hy)]
    simp
  · refine (h.runsAlong_ball j (!k)).congr (.of_forall fun s => congrArg (b j (!k)) ?_)
    ext m
    cases k <;> by_cases hm : m = 0 <;> simp [axis, hm]
  · have hd := (h.isLocalDiffeomorphAt_ball j (!k) _ (hball hy)).mdifferentiableAt (by simp)
    have hp := (h.preservesAt_ball j (!k) _ (hball hy)).neg.comp (preservesAt_neg_flip 0 y) hd
      ((isLocalDiffeomorph_flip 0 y).mdifferentiableAt (by simp))
    cases k
    · exact Manifold.Orientation.neg_neg o ▸ hp
    · exact hp

/-- **Necks between the same balls** give the same oriented three-manifold with the same link. -/
theorem exists_carriesPair [Finite ι] [Nonempty N'] {o₂ : Manifold.Orientation (𝓡 3) N'}
    {L₂ : Knot.Link (𝓡 3) N' l₂} {i' : N' → M} {G' : ι → ℝ × S2 → N'}
    (h : IsOrientedNecks o L o₁ L₁ i G b) (h' : IsOrientedNecks o L o₂ L₂ i' G' b) :
    ∃ φ, CarriesPair o₁ L₁ o₂ L₂ φ := by
  let e : ι ⊕ Empty ≃ ι := Equiv.sumEmpty ι Empty
  obtain ⟨i₂, b₂, h₂, -⟩ := (h.reindex e).exists_split h'
  have hm : (middles fun j : Empty => G (e (.inr j))) = ∅ := iUnion_of_empty _
  have hmem : ∀ x, x ∉ middles fun j : Empty => G (e (.inr j)) := fun x => hm ▸ notMem_empty x
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₂ := fun x => h₂.isLocalDiffeomorphAt x (hmem x)
  have hbij : Bijective i₂ := by
    have h3 := h₂.image
    have h4 := h₂.injOn
    rw [hm, compl_empty] at h3 h4
    rw [centres, range_eq_empty, compl_empty, image_univ] at h3
    exact ⟨injOn_univ.1 h4, range_eq_univ.1 h3⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, fun x => h₂.preservesAt x (hmem x), fun x =>
    (h₂.mem_carrier_iff (hmem x)).symm, fun c s => h₂.runsAlong c s (hmem _)⟩

/-- Necks between balls that agree near their centres give the same result. -/
theorem exists_carriesPair_of_eventuallyEq [Finite ι] [Nonempty N']
    {o₂ : Manifold.Orientation (𝓡 3) N'} {L₂ : Knot.Link (𝓡 3) N' l₂} {i' : N' → M}
    {G' : ι → ℝ × S2 → N'} {b' : ι → Bool → V3 → M} (h : IsOrientedNecks o L o₁ L₁ i G b)
    (h' : IsOrientedNecks o L o₂ L₂ i' G' b') (hb : ∀ j k, ∀ᶠ y in 𝓝 0, b j k y = b' j k y) :
    ∃ φ, CarriesPair o₁ L₁ o₂ L₂ φ := by
  obtain ⟨r, hr, hbr⟩ := eventually_nhds_iff_ball.1
    (eventually_all.2 fun j => eventually_all.2 fun k => hb j k)
  have hr' : min r 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hr one_pos, min_le_right r 1⟩
  refine IsOrientedNecks.exists_carriesPair (b := fun j k y => b' j k (min r 1 • y))
    (h.scale hr' fun j k y hy => (hbr _ ?_ j k).symm) (h'.scale hr' fun _ _ _ _ => rfl)
  rw [mem_ball_zero_iff] at hy ⊢
  rw [norm_smul, Real.norm_of_nonneg hr'.1.le]
  nlinarith [norm_nonneg y, hr'.1, min_le_left r 1]

end FurtherNotions.KnotFloer.IsOrientedNecks

end
