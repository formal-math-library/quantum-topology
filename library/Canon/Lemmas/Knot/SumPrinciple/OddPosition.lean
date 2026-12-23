/-
A knot with a framed chart through a surgered sphere is a curve through a surgery.
-/
import Canon.Lemmas.Knot.SumPrinciple.Crossing
import Canon.Lemmas.Knot.SumPrinciple.SumCircle
import Canon.Lemmas.Knot.SumPrinciple.SurgeryPosition

/-!
# A knot through a surgered sphere

A knot `j` has a framed chart at a surface `S` with sides `W_X`, `W_Y`, and passes at the
parameter `ta` of its left half through a disc `D` along which `S` is cut into two presented
spheres.  This file checks the hypotheses of `Knot.IsThroughSurgery` in this situation:

* `Knot.IsFramedChart.eventually_mem_of_sides`: where the knot crosses `S` it changes the side
  of every surface that agrees with `S` near the crossing point;
* `Knot.IsSidePair.exists_right_subset_of_surgery`: sides of a new sphere, named so that the
  second contains the far side of `S`;
* `Knot.IsThroughSurgery.of_isFramedChart`: the knot is a curve through the surgery, once the
  crossings with the new spheres inside the window are known by a height function;
* `Knot.IsThroughSurgery.of_flat_caps`, `Knot.IsThroughSurgery.of_flat_caps_anti`: the same
  when the new spheres are the planes `x = a - t₀`, `x = a + t₀` in an open set that contains
  the arc of the knot through the disc, and the first coordinate increases, or decreases, along
  the arc.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace Knot

variable {S S₁ S₂ T T' P Q N W A D U O WX WY : Set (EuclideanSpace ℝ (Fin 3))}
  {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Before `π / 2` and after it the cosine has opposite signs. -/
theorem eventually_cos_mul_cos_neg_pi_div_two :
    ∀ᶠ t in 𝓝[<] (Real.pi / 2), ∀ᶠ t' in 𝓝[>] (Real.pi / 2), Real.cos t * Real.cos t' < 0 := by
  have hπ := Real.pi_pos
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 2 by linarith)] with t ht
  filter_upwards [Ioo_mem_nhdsGT (show Real.pi / 2 < Real.pi by linarith)] with t' ht'
  exact mul_neg_of_pos_of_neg (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩)
    (Real.cos_neg_of_pi_div_two_lt_of_lt ht'.1 (by linarith [ht'.2]))

/-- After `3π / 2` and before it the cosine has opposite signs. -/
theorem eventually_cos_mul_cos_neg_three_pi_div_two :
    ∀ᶠ t in 𝓝[>] (3 * Real.pi / 2), ∀ᶠ t' in 𝓝[<] (3 * Real.pi / 2),
      Real.cos t * Real.cos t' < 0 := by
  have hπ := Real.pi_pos
  filter_upwards [Ioo_mem_nhdsGT (show 3 * Real.pi / 2 < 2 * Real.pi by linarith)] with t ht
  filter_upwards [Ioo_mem_nhdsLT (show Real.pi < 3 * Real.pi / 2 by linarith)] with t' ht'
  exact mul_neg_of_pos_of_neg
    (IsThroughSurgery.cos_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2]⟩)
    (IsThroughSurgery.cos_neg_of_mem_Ioo ⟨by linarith [ht'.1], ht'.2⟩)

/-- **A crossing of a framed chart changes the side of a surface that agrees with `S` near the
crossing point.**  Let the curve `j` have a framed chart at `S`, let `T` be a surface with sides
`P`, `Q` that agrees with `S` on an open set `O` around the point of `j` at a parameter `t₀` with
`cos t₀ = 0`.  If `j` is in `Q` along a filter `l₁` that converges to `t₀`, then it is in `P`
along every filter `l₂` that converges to `t₀` on which the cosine has the other sign. -/
theorem IsFramedChart.eventually_mem_of_sides {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hτ : IsFramedChart S j τ) (hT : IsSidePair T P Q) (hO : IsOpen O)
    (hTO : ∀ p ∈ O, p ∈ T ↔ p ∈ S) {t₀ : ℝ} (ht₀ : Real.cos t₀ = 0) (hjO : j t₀ ∈ O)
    {l₁ l₂ : Filter ℝ} [l₁.NeBot] (hl₁ : l₁ ≤ 𝓝 t₀) (hl₂ : l₂ ≤ 𝓝 t₀)
    (hopp : ∀ᶠ t in l₁, ∀ᶠ t' in l₂, Real.cos t * Real.cos t' < 0)
    (hQ : ∀ᶠ t in l₁, j t ∈ Q) : ∀ᶠ t in l₂, j t ∈ P := by
  obtain ⟨hτc, -, hτd, hτS, ⟨η, hη, hjτ⟩, -⟩ := hτ
  have hnear : ∀ᶠ t in 𝓝 t₀, j t = τ (unknotCurve t) := by
    have hopen : IsOpen {t : ℝ | |Real.cos t| < η} :=
      isOpen_lt (continuous_abs.comp Real.continuous_cos) continuous_const
    filter_upwards [hopen.mem_nhds (show |Real.cos t₀| < η by rw [ht₀, abs_zero]; exact hη)]
      with t ht
    exact hjτ t ht
  have h0 : j t₀ = τ (unknotCurve t₀) := hnear.self_of_nhds
  have key := hT.eventually_mem_of_chart hτc.continuous
    (SmoothPush.isOpenMap_of_det_ne_zero hτc fun x => (hτd x).ne') hτS hO hTO
    (c := unknotCurve) contDiff_unknotCurve.continuous.continuousAt
    (by rw [unknotCurve_apply_zero, ht₀]) (h0 ▸ hjO) hl₁ hl₂
    (by simpa only [unknotCurve_apply_zero] using hopp)
    (by filter_upwards [hQ, hl₁ hnear] with t h1 h2; rwa [← h2])
  filter_upwards [key, hl₂ hnear] with t h1 h2
  rwa [h2]

/-- **The sides of a new sphere.**  Let `S` have the sides `W_X`, `W_Y`, and let `T` be a
presented sphere whose points off `S` lie in a connected set `U` that misses `S` and reaches
`W_X`.  Then `T` has two sides, of which the second contains `W_Y`. -/
theorem IsSidePair.exists_right_subset_of_surgery (hX : IsSidePair S WX WY)
    (hT : IsPresentedSphere T) (hU : IsPreconnected U) (hUS : Disjoint U S)
    (hUX : (U ∩ WX).Nonempty) (hUT : ∀ p ∈ T, p ∉ S → p ∈ U) :
    ∃ P Q : Set (EuclideanSpace ℝ (Fin 3)), IsSidePair T P Q ∧ WY ⊆ Q := by
  have hsub : U ⊆ WX := hX.subset_left_of_nonempty hU hUS hUX
  have hY : Disjoint WY T := by
    rw [Set.disjoint_left]
    intro p hpY hpT
    exact Set.disjoint_left.1 hX.disjoint
      (hsub (hUT p hpT (Set.disjoint_left.1 hX.disjoint_right hpY))) hpY
  obtain ⟨P', Q', hp'⟩ := hT.exists_isSidePair
  exact hp'.exists_subset_right hX.isPreconnected_right hY

/-- **A knot through a surgered sphere.**  Let the knot `j` have a framed chart at the surface
`S` with sides `W_X`, `W_Y`, running in `W_X` in its left half, and let `S₁`, `S₂` be disjoint
closed connected surfaces that make up `S` off a closed set `N`, with sides `A₁`, `B₁` and `A₂`,
`B₂` such that `W_Y` lies in `B₁` and in `B₂`.  Let `D` be a connected set through `j ta` that
misses the two surfaces and reaches `S`.  If `j` meets `N` in its left half only during the
window `(u, v)`, where a function `h` with `h ta = 0` increases and `j` is on `S₁` exactly at
height `-t₀` and on `S₂` exactly at height `t₀`, then `j` is a curve through the surgery. -/
theorem IsThroughSurgery.of_isFramedChart {j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {A₁ B₁ A₂ B₂ : Set (EuclideanSpace ℝ (Fin 3))} {h : ℝ → ℝ} {u v ta t₀ : ℝ}
    (hX : IsSidePair S WX WY) (hτ : IsFramedChart S (j 0) τ)
    (hjX : ∀ t, Real.cos t < 0 → j 0 t ∈ WX) (hjY : ∀ t, 0 < Real.cos t → j 0 t ∈ WY)
    (hp₁ : IsSidePair S₁ A₁ B₁) (hB₁ : WY ⊆ B₁) (hp₂ : IsSidePair S₂ A₂ B₂) (hB₂ : WY ⊆ B₂)
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) (hc₁ : IsPreconnected S₁)
    (hc₂ : IsPreconnected S₂) (h12 : Disjoint S₁ S₂) (hN : IsClosed N)
    (hNS : ∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S)) (hD : IsPreconnected D)
    (hD12 : Disjoint D (S₁ ∪ S₂)) (hDS : (D ∩ S).Nonempty) (hjD : j 0 ta ∈ D)
    (hu : Real.pi / 2 < u) (hv : v < 3 * Real.pi / 2)
    (hta : ta ∈ Ioo u v) (hwin : ∀ t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), j 0 t ∈ N → t ∈ Ioo u v)
    (hmono : StrictMonoOn h (Ioo u v)) (h0 : h ta = 0) (ht₀ : 0 < t₀)
    (hm₁ : ∀ t ∈ Ioo u v, j 0 t ∈ S₁ ↔ h t = -t₀) (hm₂ : ∀ t ∈ Ioo u v, j 0 t ∈ S₂ ↔ h t = t₀) :
    IsThroughSurgery S S₁ S₂ N D WX WY A₁ B₁ A₂ B₂ (j 0) h u v ta t₀ := by
  have hπ := Real.pi_pos
  have hmem : ∀ t, Real.cos t = 0 → j 0 t ∈ S := fun t ht => (hτ.mem_iff t).2 ht
  -- the crossing points are off `N`
  have hN₁ : j 0 (Real.pi / 2) ∉ N := fun hN' =>
    absurd (hwin _ ⟨le_rfl, by linarith⟩ hN').1 (not_lt.2 hu.le)
  have hN₂ : j 0 (3 * Real.pi / 2) ∉ N := fun hN' =>
    absurd (hwin _ ⟨by linarith, le_rfl⟩ hN').2 (not_lt.2 hv.le)
  -- near a crossing point off the other sphere, a new sphere agrees with `S`
  have hO₁ : IsOpen (Nᶜ ∩ S₂ᶜ) := hN.isOpen_compl.inter hS₂.isOpen_compl
  have hO₂ : IsOpen (Nᶜ ∩ S₁ᶜ) := hN.isOpen_compl.inter hS₁.isOpen_compl
  have hSO₁ : ∀ p ∈ Nᶜ ∩ S₂ᶜ, p ∈ S₁ ↔ p ∈ S := fun p hp =>
    ⟨fun h1 => (hNS p hp.1).1 (Or.inl h1), fun hS' =>
      ((hNS p hp.1).2 hS').resolve_right hp.2⟩
  have hSO₂ : ∀ p ∈ Nᶜ ∩ S₁ᶜ, p ∈ S₂ ↔ p ∈ S := fun p hp =>
    ⟨fun h2 => (hNS p hp.1).1 (Or.inr h2), fun hS' =>
      ((hNS p hp.1).2 hS').resolve_left hp.2⟩
  have hbefore : ∀ᶠ t in 𝓝[<] (Real.pi / 2), j 0 t ∈ WY := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 2 by linarith)] with t ht
    exact hjY t (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩)
  have hafter : ∀ᶠ t in 𝓝[>] (3 * Real.pi / 2), j 0 t ∈ WY := by
    filter_upwards [Ioo_mem_nhdsGT (show 3 * Real.pi / 2 < 2 * Real.pi by linarith)] with t ht
    exact hjY t (IsThroughSurgery.cos_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2]⟩)
  refine ⟨(j.contDiff 0).continuous, j.periodic 0, hX, hp₁, hp₂, hB₁, hB₂, hc₁,
    hc₂, h12, hNS, hD, hD12, hDS, hjX, hjY, hmem, hu, hv, hwin, hmono, hta, h0, hjD, ht₀, hm₁,
    hm₂, fun h1 => ?_, fun h2 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · exact hτ.eventually_mem_of_sides hp₁ hO₁ hSO₁ Real.cos_pi_div_two
      ⟨hN₁, Set.disjoint_left.1 h12 h1⟩ nhdsWithin_le_nhds nhdsWithin_le_nhds
      eventually_cos_mul_cos_neg_pi_div_two (hbefore.mono fun t ht => hB₁ ht)
  · exact hτ.eventually_mem_of_sides hp₂ hO₂ hSO₂ Real.cos_pi_div_two
      ⟨hN₁, Set.disjoint_right.1 h12 h2⟩ nhdsWithin_le_nhds nhdsWithin_le_nhds
      eventually_cos_mul_cos_neg_pi_div_two (hbefore.mono fun t ht => hB₂ ht)
  · exact hτ.eventually_mem_of_sides hp₁ hO₁ hSO₁ IsThroughSurgery.cos_three_pi_div_two
      ⟨hN₂, Set.disjoint_left.1 h12 h1⟩ nhdsWithin_le_nhds nhdsWithin_le_nhds
      eventually_cos_mul_cos_neg_three_pi_div_two (hafter.mono fun t ht => hB₁ ht)
  · exact hτ.eventually_mem_of_sides hp₂ hO₂ hSO₂ IsThroughSurgery.cos_three_pi_div_two
      ⟨hN₂, Set.disjoint_right.1 h12 h2⟩ nhdsWithin_le_nhds nhdsWithin_le_nhds
      eventually_cos_mul_cos_neg_three_pi_div_two (hafter.mono fun t ht => hB₂ ht)

/-- **Flat caps.**  Let `S₁`, `S₂` make up the surface `S` off a set `N` that lies in the slab
`|x - a| < ε`, and let them be the planes `x = a - t₀` and `x = a + t₀` in a set `W` that
contains the points of `A` in the slab, where `0 < t₀ < ε`.  A point of `A` on the side `W_X` of
`S` lies on `S₁` exactly when its first coordinate is `a - t₀`, and on `S₂` exactly when it is
`a + t₀`. -/
theorem mem_iff_of_flat_caps {p : EuclideanSpace ℝ (Fin 3)} {a t₀ ε : ℝ}
    (hX : IsSidePair S WX WY) (hpX : p ∈ WX) (hNS : ∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S))
    (hNε : ∀ p ∈ N, |p 0 - a| < ε) (hpA : p ∈ A) (hAW : ∀ p ∈ A, |p 0 - a| < ε → p ∈ W)
    (hW : ∀ p ∈ W, (p ∈ S₁ ↔ p 0 = a - t₀) ∧ (p ∈ S₂ ↔ p 0 = a + t₀)) (ht₀ : 0 < t₀)
    (ht₀ε : t₀ < ε) : (p ∈ S₁ ↔ p 0 = a - t₀) ∧ (p ∈ S₂ ↔ p 0 = a + t₀) := by
  have hW' : p ∈ S₁ ∪ S₂ → p ∈ W := fun h12 => by
    refine hAW p hpA (hNε p ?_)
    by_contra hN
    exact Set.disjoint_left.1 hX.disjoint_left hpX ((hNS p hN).1 h12)
  refine ⟨⟨fun h1 => (hW p (hW' (Or.inl h1))).1.1 h1, fun h1 => ?_⟩,
    ⟨fun h2 => (hW p (hW' (Or.inr h2))).2.1 h2, fun h2 => ?_⟩⟩
  · refine (hW p (hAW p hpA ?_)).1.2 h1
    rw [h1, show a - t₀ - a = -t₀ by ring, abs_neg, abs_of_pos ht₀]
    exact ht₀ε
  · refine (hW p (hAW p hpA ?_)).2.2 h2
    rw [h2, show a + t₀ - a = t₀ by ring, abs_of_pos ht₀]
    exact ht₀ε

/-- **A knot through a surgery with flat caps, upwards.**  In the situation of
`Knot.IsThroughSurgery.of_isFramedChart`, let the new surfaces be the planes `x = a - t₀` and
`x = a + t₀` in a set `W` that contains the points of the slab `|x - a| < ε` on the arc of the
knot during the window, where `0 < t₀ < ε` and `N` lies in the slab.  If the first coordinate
increases along the knot during the window, the knot is a curve through the surgery which meets
`S₁` first, with height `x - a`. -/
theorem IsThroughSurgery.of_flat_caps {j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {A₁ B₁ A₂ B₂ : Set (EuclideanSpace ℝ (Fin 3))} {u v ta t₀ ε a : ℝ}
    (hX : IsSidePair S WX WY) (hτ : IsFramedChart S (j 0) τ)
    (hjX : ∀ t, Real.cos t < 0 → j 0 t ∈ WX) (hjY : ∀ t, 0 < Real.cos t → j 0 t ∈ WY)
    (hp₁ : IsSidePair S₁ A₁ B₁) (hB₁ : WY ⊆ B₁) (hp₂ : IsSidePair S₂ A₂ B₂) (hB₂ : WY ⊆ B₂)
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) (hc₁ : IsPreconnected S₁)
    (hc₂ : IsPreconnected S₂) (h12 : Disjoint S₁ S₂) (hN : IsClosed N)
    (hNS : ∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S)) (hD : IsPreconnected D)
    (hD12 : Disjoint D (S₁ ∪ S₂)) (hDS : (D ∩ S).Nonempty) (hjD : j 0 ta ∈ D)
    (hu : Real.pi / 2 < u) (hv : v < 3 * Real.pi / 2)
    (hta : ta ∈ Ioo u v) (hwin : ∀ t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), j 0 t ∈ N → t ∈ Ioo u v)
    (hNε : ∀ p ∈ N, |p 0 - a| < ε) (hjA : ∀ t ∈ Ioo u v, j 0 t ∈ A)
    (hAW : ∀ p ∈ A, |p 0 - a| < ε → p ∈ W)
    (hW : ∀ p ∈ W, (p ∈ S₁ ↔ p 0 = a - t₀) ∧ (p ∈ S₂ ↔ p 0 = a + t₀)) (ht₀ : 0 < t₀)
    (ht₀ε : t₀ < ε) (hmono : StrictMonoOn (fun t => j 0 t 0) (Ioo u v)) (hja : j 0 ta 0 = a) :
    IsThroughSurgery S S₁ S₂ N D WX WY A₁ B₁ A₂ B₂ (j 0) (fun t => j 0 t 0 - a) u v ta t₀ := by
  have hflat : ∀ t ∈ Ioo u v, (j 0 t ∈ S₁ ↔ j 0 t 0 = a - t₀) ∧ (j 0 t ∈ S₂ ↔ j 0 t 0 = a + t₀) :=
    fun t ht => mem_iff_of_flat_caps hX
      (hjX t (IsThroughSurgery.cos_neg_of_mem_Ioo ⟨hu.trans ht.1, ht.2.trans hv⟩)) hNS hNε
      (hjA t ht) hAW hW ht₀ ht₀ε
  refine IsThroughSurgery.of_isFramedChart hX hτ hjX hjY hp₁ hB₁ hp₂ hB₂ hS₁ hS₂ hc₁ hc₂ h12 hN
    hNS hD hD12 hDS hjD hu hv hta hwin (fun s hs t ht hst => ?_) (by simp only [hja, sub_self])
    ht₀ (fun t ht => ?_) (fun t ht => ?_)
  · exact sub_lt_sub_right (hmono hs ht hst) a
  · rw [(hflat t ht).1]
    constructor <;> intro h <;> linarith
  · rw [(hflat t ht).2]
    constructor <;> intro h <;> linarith

/-- **A knot through a surgery with flat caps, downwards.**  In the situation of
`Knot.IsThroughSurgery.of_flat_caps`, if the first coordinate decreases along the knot during
the window, the knot is a curve through the surgery which meets `S₂` first, with height
`a - x`. -/
theorem IsThroughSurgery.of_flat_caps_anti {j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {A₁ B₁ A₂ B₂ : Set (EuclideanSpace ℝ (Fin 3))} {u v ta t₀ ε a : ℝ}
    (hX : IsSidePair S WX WY) (hτ : IsFramedChart S (j 0) τ)
    (hjX : ∀ t, Real.cos t < 0 → j 0 t ∈ WX) (hjY : ∀ t, 0 < Real.cos t → j 0 t ∈ WY)
    (hp₁ : IsSidePair S₁ A₁ B₁) (hB₁ : WY ⊆ B₁) (hp₂ : IsSidePair S₂ A₂ B₂) (hB₂ : WY ⊆ B₂)
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) (hc₁ : IsPreconnected S₁)
    (hc₂ : IsPreconnected S₂) (h12 : Disjoint S₁ S₂) (hN : IsClosed N)
    (hNS : ∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S)) (hD : IsPreconnected D)
    (hD12 : Disjoint D (S₁ ∪ S₂)) (hDS : (D ∩ S).Nonempty) (hjD : j 0 ta ∈ D)
    (hu : Real.pi / 2 < u) (hv : v < 3 * Real.pi / 2)
    (hta : ta ∈ Ioo u v) (hwin : ∀ t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), j 0 t ∈ N → t ∈ Ioo u v)
    (hNε : ∀ p ∈ N, |p 0 - a| < ε) (hjA : ∀ t ∈ Ioo u v, j 0 t ∈ A)
    (hAW : ∀ p ∈ A, |p 0 - a| < ε → p ∈ W)
    (hW : ∀ p ∈ W, (p ∈ S₁ ↔ p 0 = a - t₀) ∧ (p ∈ S₂ ↔ p 0 = a + t₀)) (ht₀ : 0 < t₀)
    (ht₀ε : t₀ < ε) (hanti : StrictAntiOn (fun t => j 0 t 0) (Ioo u v)) (hja : j 0 ta 0 = a) :
    IsThroughSurgery S S₂ S₁ N D WX WY A₂ B₂ A₁ B₁ (j 0) (fun t => a - j 0 t 0) u v ta t₀ := by
  have hflat : ∀ t ∈ Ioo u v, (j 0 t ∈ S₁ ↔ j 0 t 0 = a - t₀) ∧ (j 0 t ∈ S₂ ↔ j 0 t 0 = a + t₀) :=
    fun t ht => mem_iff_of_flat_caps hX
      (hjX t (IsThroughSurgery.cos_neg_of_mem_Ioo ⟨hu.trans ht.1, ht.2.trans hv⟩)) hNS hNε
      (hjA t ht) hAW hW ht₀ ht₀ε
  refine IsThroughSurgery.of_isFramedChart hX hτ hjX hjY hp₂ hB₂ hp₁ hB₁ hS₂ hS₁ hc₂ hc₁ h12.symm
    hN (fun p hp => by rw [union_comm]; exact hNS p hp) hD (by rw [union_comm]; exact hD12) hDS
    hjD hu hv hta hwin (fun s hs t ht hst => ?_) (by simp only [hja, sub_self]) ht₀
    (fun t ht => ?_) (fun t ht => ?_)
  · exact sub_lt_sub_left (hanti hs ht hst) a
  · rw [(hflat t ht).2]
    constructor <;> intro h <;> linarith
  · rw [(hflat t ht).1]
    constructor <;> intro h <;> linarith

end Knot
