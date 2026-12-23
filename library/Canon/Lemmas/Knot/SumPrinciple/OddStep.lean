/-
The odd step: a sphere cut along a level disc that the knot threads once.
-/
import Canon.Lemmas.Knot.SumPrinciple.GermUnknotSurgery
import Canon.Lemmas.Knot.SumPrinciple.OddNormal
import Canon.Lemmas.Knot.SumPrinciple.OddRooms
import Canon.Lemmas.Knot.SumPrinciple.OddWindow
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlongExists
import Canon.Lemmas.Knot.SumPrinciple.CrossesAtLocal
import Canon.Lemmas.Knot.SphereSurgery.Inside

/-!
# The odd step

Let `S` be a smooth sphere transverse to the plane `x = 0`, and let `γ` be a curve of the cut
of `S` by the plane whose inside contains no point of `S`.  A knot `j` with a framed chart at
`S` threads the disc of `γ` once, at the parameter `ta` of its left half.  The surgery of `S`
along the disc gives two smooth spheres `S₁`, `S₂` with fewer curves in their cuts, and the knot
crosses each of them twice: it enters through the first, crosses it again at a parameter `s₁`,
passes through the disc, crosses the second at a parameter `s₂` and leaves through it.

* `Knot.IsThroughSurgery.exists_splitsAlong_of_isotopic_unknot`: if a trivial knot runs through
  the same surgery (`Knot.IsThroughSurgery`) and agrees with `j` near the crossings with `S` and
  during the window, then `S₁` and `S₂` cut `j` into knots `C₁`, `R₁` and `C₂`, `R₂`, the left
  closure of `j` along `S` is a connected sum of `C₁` and `C₂`, and `R₁`, `R₂` are connected
  sums of `C₂`, respectively `C₁`, and the right closure of `j` along `S`.
* `Knot.IsSmoothSphere.exists_isThroughSurgery_of_inside`: the surgery can be made so that the
  knot, and a second knot with the same germ at `ta`, are curves through the surgery, with the
  same sides and the same window.
* `Knot.IsSmoothSphere.exists_fewer_of_unknot_through`: the two together, for a trivial knot
  with the germs of `j` at the crossings with `S` and at `ta`.
* `Knot.IsSmoothSphere.exists_unknot_through_of_inside`: such a trivial knot exists; a first
  surgery shows on which side of `γ` in `S` the knot enters and leaves.
* `Knot.SplitsAlong.exists_fewer_of_inside`: **the odd step** for a knot in sum position that a
  smooth sphere cuts into the types `X`, `Y`: two spheres with fewer curves in their cuts, which
  cut the knot into types `C'`, `R'` and `C''`, `R''` with `X = C' # C''`, `R' = C'' # Y`,
  `R'' = C' # Y`, or the same with `X` and `Y` exchanged.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace Knot

variable {S S₁ S₂ N D W WX WY A₁ B₁ A₂ B₂ : Set (EuclideanSpace ℝ (Fin 3))}
  {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A parameter of the open left half of the parameter circle, between `π / 2` and `3π / 2` up
to a multiple of the period. -/
theorem exists_int_sub_mem_Ioo_of_cos_neg {t : ℝ} (ht : Real.cos t < 0) :
    ∃ n : ℤ, t - n * (2 * Real.pi) ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
  obtain ⟨n, hn⟩ := IsThroughSurgery.exists_int_sub_mem_Ico t
  have hcos : Real.cos (t - n * (2 * Real.pi)) < 0 := by
    rwa [Real.cos_sub_int_mul_two_pi]
  refine ⟨n, ?_, ?_⟩
  · rcases hn.1.eq_or_lt with h0 | h0
    · rw [← h0, Real.cos_pi_div_two] at hcos
      exact absurd hcos (lt_irrefl 0)
    · exact h0
  · by_contra h3
    rcases (not_lt.1 h3).eq_or_lt with h0 | h0
    · rw [← h0, IsThroughSurgery.cos_three_pi_div_two] at hcos
      exact absurd hcos (lt_irrefl 0)
    · exact absurd (IsThroughSurgery.cos_pos_of_mem_Ioo ⟨h0, hn.2⟩) (not_lt.2 hcos.le)

/-- **The three rooms of a surgery.**  Let the knot `j` and a trivial knot `j₀` be curves through
the same surgery of the smooth sphere `S` into the smooth spheres `S₁`, `S₂`, with the same
sides, and let them agree near the crossings with `S` and during the window.  Suppose that `j`
crosses the new spheres at its parameters of the window that lie on them.  Then `S₁` cuts `j` at
`π / 2` and a parameter `s₁` into knots `C₁`, `R₁`, `S₂` cuts it at a parameter `s₂` and `3π / 2`
into knots `C₂`, `R₂`, the left closure of `j` along `S` is a connected sum of `C₁` and `C₂`,
and `R₁`, `R₂` are connected sums of `C₂`, respectively `C₁`, and the right closure of `j`
along `S`. -/
theorem IsThroughSurgery.exists_splitsAlong_of_isotopic_unknot
    {j j₀ κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {h h₀ : ℝ → ℝ} {u v ta t₀ : ℝ}
    (hS : IsSmoothSphere S) (hS₁ : IsSmoothSphere S₁) (hS₂ : IsSmoothSphere S₂)
    (hN : IsClosed N)
    (hp : IsThroughSurgery S S₁ S₂ N D WX WY A₁ B₁ A₂ B₂ (j 0) h u v ta t₀)
    (hp₀ : IsThroughSurgery S S₁ S₂ N D WX WY A₁ B₁ A₂ B₂ (j₀ 0) h₀ u v ta t₀)
    (hτ : IsFramedChart S (j 0) τ)
    (hκ₁ : ∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j 0 t else τ (unknotCurve t))
    (hκ₂ : ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then τ (unknotCurve t) else j 0 t)
    (hj₀ : j₀.IsotopicB unknot) (hη : ∃ η > 0, ∀ t, |Real.cos t| < η → j₀ 0 t = j 0 t)
    (hwin : ∀ t ∈ Ioo u v, j₀ 0 t = j 0 t) (hh : ∀ t ∈ Ioo u v, h₀ t = h t)
    (hc₁ : ∀ t ∈ Ioo u v, j 0 t ∈ S₁ → CrossesAt S₁ (j 0) t)
    (hc₂ : ∀ t ∈ Ioo u v, j 0 t ∈ S₂ → CrossesAt S₂ (j 0) t) :
    ∃ (s₁ s₂ : ℝ) (C₁ R₁ C₂ R₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      SplitsAlong S₁ j (Real.pi / 2) s₁ C₁ R₁ ∧ SplitsAlong S₂ j s₂ (3 * Real.pi / 2) C₂ R₂ ∧
      IsConnectedSum C₁ C₂ κ₁ ∧ IsConnectedSum C₂ κ₂ R₁ ∧ IsConnectedSum C₁ κ₂ R₂ := by
  have hπ := Real.pi_pos
  obtain ⟨s₁, s₂, hs₁u, hs₁ta, hs₂ta, hs₂v, hh₁, hh₂, hm₁, hm₂⟩ := hp.exists_crossings
  have hs₁ : s₁ ∈ Ioo u v := ⟨hs₁u, hs₁ta.trans hp.mem_Ioo.2⟩
  have hs₂ : s₂ ∈ Ioo u v := ⟨hp.mem_Ioo.1.trans hs₂ta, hs₂v⟩
  have hh₁' : h₀ s₁ = -t₀ := (hh s₁ hs₁).trans hh₁
  have hh₂' : h₀ s₂ = t₀ := (hh s₂ hs₂).trans hh₂
  have hjs₁ : j 0 s₁ ∈ S₁ := (hp.mem₁_iff s₁ hs₁).2 hh₁
  have hjs₂ : j 0 s₂ ∈ S₂ := (hp.mem₂_iff s₂ hs₂).2 hh₂
  -- the old crossings are crossings of the new spheres
  have hN₁ : j 0 (Real.pi / 2) ∉ N := fun hN' =>
    absurd (hp.mem_window _ ⟨le_rfl, by linarith⟩ hN').1 (not_lt.2 hp.lt_left.le)
  have hN₂ : j 0 (3 * Real.pi / 2) ∉ N := fun hN' =>
    absurd (hp.mem_window _ ⟨by linarith, le_rfl⟩ hN').2 (not_lt.2 hp.lt_right.le)
  have hcr₁ : CrossesAt S₁ (j 0) (Real.pi / 2) := by
    refine hτ.crossesAt.1.of_inter_eq (hN.isOpen_compl.inter hS₂.isClosed.isOpen_compl)
      ⟨hN₁, Set.disjoint_left.1 hp.disjoint hm₁⟩ ?_
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hp.mem_union_iff p h2.1).1 (Or.inl h1), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨((hp.mem_union_iff p h2.1).2 h1).resolve_right h2.2, h2⟩
  have hcr₂ : CrossesAt S₂ (j 0) (3 * Real.pi / 2) := by
    refine hτ.crossesAt.2.of_inter_eq (hN.isOpen_compl.inter hS₁.isClosed.isOpen_compl)
      ⟨hN₂, Set.disjoint_right.1 hp.disjoint hm₂⟩ ?_
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hp.mem_union_iff p h2.1).1 (Or.inr h1), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨((hp.mem_union_iff p h2.1).2 h1).resolve_left h2.2, h2⟩
  -- the two new cuts
  obtain ⟨θ₁, j₁, C₁, R₁, τ₁, hθ₁, hj₁, hτ₁, -, hC₁, hR₁⟩ :=
    exists_witness_of_crossesAt hS₁ isOpen_univ
      (by rw [inter_univ]; exact hS₁.isConnected.isPreconnected)
      (show Real.pi / 2 < s₁ from hp.lt_left.trans hs₁u)
      (show s₁ < Real.pi / 2 + 2 * Real.pi by linarith [hs₁.2, hp.lt_right])
      (fun t ht => hp.exists_int_of_mem₁ hs₁ hh₁ ht) (mem_univ _) (mem_univ _) hcr₁
      (hc₁ s₁ hs₁ hjs₁)
  obtain ⟨θ₂, j₂, C₂, R₂, τ₂, hθ₂, hj₂, hτ₂, -, hC₂, hR₂⟩ :=
    exists_witness_of_crossesAt hS₂ isOpen_univ
      (by rw [inter_univ]; exact hS₂.isConnected.isPreconnected)
      (show s₂ < 3 * Real.pi / 2 from hs₂v.trans hp.lt_right)
      (show 3 * Real.pi / 2 < s₂ + 2 * Real.pi by linarith [hs₂.1, hp.lt_left])
      (fun t ht => hp.exists_int_of_mem₂ hs₂ hh₂ ht) (mem_univ _) (mem_univ _)
      (hc₂ s₂ hs₂ hjs₂) hcr₂
  refine ⟨s₁, s₂, C₁, R₁, C₂, R₂, ⟨θ₁, j₁, C₁, R₁, τ₁, hθ₁, hj₁, hτ₁, hC₁, hR₁, .refl _, .refl _⟩,
    ⟨θ₂, j₂, C₂, R₂, τ₂, hθ₂, hj₂, hτ₂, hC₂, hR₂, .refl _, .refl _⟩, ?_⟩
  -- the changes of parameter
  obtain ⟨ψ₁, hψ₁c, hψ₁d, hψ₁s, hψ₁r, -⟩ := hθ₁.exists_inverse
  obtain ⟨ψ₂, hψ₂c, hψ₂d, hψ₂s, hψ₂r, -⟩ := hθ₂.exists_inverse
  have hPθ₁ : IsParamChange θ₁ := ⟨hθ₁.contDiff, hθ₁.deriv_pos, hθ₁.add_two_pi⟩
  have hPθ₂ : IsParamChange θ₂ := ⟨hθ₂.contDiff, hθ₂.deriv_pos, hθ₂.add_two_pi⟩
  have hPψ₁ : IsParamChange ψ₁ := ⟨hψ₁c, hψ₁d, hψ₁s⟩
  have hPψ₂ : IsParamChange ψ₂ := ⟨hψ₂c, hψ₂d, hψ₂s⟩
  -- the closing circles
  obtain ⟨c, hc, -⟩ := exists_link_comp_unknotCurve hτ.1 hτ.2.1 hτ.2.2.1
  obtain ⟨c₁, hc₁', -⟩ := exists_link_comp_unknotCurve hτ₁.1 hτ₁.2.1 hτ₁.2.2.1
  obtain ⟨c₂, hc₂', -⟩ := exists_link_comp_unknotCurve hτ₂.1 hτ₂.2.1 hτ₂.2.2.1
  -- the trivial knot in the parameters of the rooms
  obtain ⟨j₀₁, hj₀₁, -⟩ := hPθ₁.exists_link j₀
  obtain ⟨j₀₂, hj₀₂, -⟩ := hPθ₂.exists_link j₀
  -- where the two knots agree
  obtain ⟨η, hη0, hηj⟩ := hη
  have hopen : IsOpen ({x : ℝ | |Real.cos x| < η} ∪
      ⋃ n : ℤ, {x : ℝ | x - n * (2 * Real.pi) ∈ Ioo u v}) :=
    (isOpen_lt (continuous_abs.comp Real.continuous_cos) continuous_const).union
      (isOpen_iUnion fun n => isOpen_Ioo.preimage (continuous_id.sub continuous_const))
  have hagree : ∀ x ∈ ({x : ℝ | |Real.cos x| < η} ∪
      ⋃ n : ℤ, {x : ℝ | x - n * (2 * Real.pi) ∈ Ioo u v}), j₀ 0 x = j 0 x := by
    rintro x (hx | hx)
    · exact hηj x hx
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      have e₀ : j₀ 0 (x - n * (2 * Real.pi)) = j₀ 0 x := ((j₀.periodic 0).int_mul n).sub_eq x
      have e : j 0 (x - n * (2 * Real.pi)) = j 0 x := ((j.periodic 0).int_mul n).sub_eq x
      rw [← e₀, ← e]
      exact hwin _ hn
  have hev : ∀ {θ : ℝ → ℝ} {a b : ℝ}, IsCrossingReparam θ a b →
      (|Real.cos a| < η ∨ a ∈ Ioo u v) → (|Real.cos b| < η ∨ b ∈ Ioo u v) →
      ∀ t, Real.cos t = 0 → (fun s => j₀ 0 (θ s)) =ᶠ[𝓝 t] fun s => j 0 (θ s) := by
    intro θ a b hθ ha hb t ht
    obtain ⟨n, hn⟩ := hθ.exists_apply_eq_of_cos_eq_zero ht
    have hmem : θ t ∈ ({x : ℝ | |Real.cos x| < η} ∪
        ⋃ n : ℤ, {x : ℝ | x - n * (2 * Real.pi) ∈ Ioo u v}) := by
      rcases hn with hn | hn
      · rcases ha with ha | ha
        · exact Or.inl (by
            show |Real.cos (θ t)| < η
            rwa [hn, Real.cos_add_int_mul_two_pi])
        · exact Or.inr (mem_iUnion.2 ⟨n, by
            show θ t - n * (2 * Real.pi) ∈ Ioo u v
            rwa [hn, add_sub_cancel_right]⟩)
      · rcases hb with hb | hb
        · exact Or.inl (by
            show |Real.cos (θ t)| < η
            rwa [hn, Real.cos_add_int_mul_two_pi])
        · exact Or.inr (mem_iUnion.2 ⟨n, by
            show θ t - n * (2 * Real.pi) ∈ Ioo u v
            rwa [hn, add_sub_cancel_right]⟩)
    filter_upwards [hθ.contDiff.continuous.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hmem)] with s hs
    exact hagree _ hs
  have hcos₁ : |Real.cos (Real.pi / 2)| < η := by rw [Real.cos_pi_div_two, abs_zero]; exact hη0
  have hcos₂ : |Real.cos (3 * Real.pi / 2)| < η := by
    rw [IsThroughSurgery.cos_three_pi_div_two, abs_zero]; exact hη0
  -- the framed charts of the trivial knot
  have hj₀S : ∀ t, j₀ 0 t ∈ S → Real.cos t = 0 := by
    intro t ht
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact Set.disjoint_left.1 hp.sides.disjoint_left (hp₀.mem_left t h1) ht
    · exact Set.disjoint_left.1 hp.sides.disjoint_right (hp₀.mem_right t h1) ht
  have hτ₀ : IsFramedChart S (j₀ 0) τ := by
    refine hτ.of_eventuallyEq (j.periodic 0) (j₀.periodic 0) (fun t ht => ?_) hj₀S
    filter_upwards [hopen.mem_nhds (Or.inl (show |Real.cos t| < η by
      rw [ht, abs_zero]; exact hη0))] with s hs
    exact hagree _ hs
  have hτ₀₁ : IsFramedChart S₁ (j₀₁ 0) τ₁ := by
    refine hτ₁.of_eventuallyEq (j₁.periodic 0) (j₀₁.periodic 0) (fun t ht => ?_) (fun t ht => ?_)
    · have := hev hθ₁ (Or.inl hcos₁) (Or.inr hs₁) t ht
      filter_upwards [this] with s hs
      rw [hj₀₁, hj₁]
      exact hs
    · rw [hj₀₁] at ht
      obtain ⟨n, hn⟩ := hp₀.exists_int_of_mem₁ hs₁ hh₁' ht
      exact hθ₁.cos_eq_zero_of_apply_eq hn
  have hτ₀₂ : IsFramedChart S₂ (j₀₂ 0) τ₂ := by
    refine hτ₂.of_eventuallyEq (j₂.periodic 0) (j₀₂.periodic 0) (fun t ht => ?_) (fun t ht => ?_)
    · have := hev hθ₂ (Or.inr hs₂) (Or.inl hcos₂) t ht
      filter_upwards [this] with s hs
      rw [hj₀₂, hj₂]
      exact hs
    · rw [hj₀₂] at ht
      obtain ⟨n, hn⟩ := hp₀.exists_int_of_mem₂ hs₂ hh₂' ht
      exact hθ₂.cos_eq_zero_of_apply_eq hn
  -- the two knots in position with respect to the three rooms
  have hP := hp.isThreeRoomPosition hs₁ hh₁ hs₂ hh₂ hτ hc hθ₁ hj₁ hτ₁ hc₁' hθ₂ hj₂ hτ₂ hc₂'
    hψ₁r hψ₂r
  have hP₀ := hp₀.isThreeRoomPosition hs₁ hh₁' hs₂ hh₂' hτ₀ hc hθ₁ hj₀₁ hτ₀₁ hc₁' hθ₂ hj₀₂ hτ₀₂
    hc₂' hψ₁r hψ₂r
  -- the closing circles are sum circles
  have hSP : IsSumCircle WX WY (c 0) :=
    hS.isPresentedSphere.isSumCircle_of_chart hp.sides.disjoint_left hp.sides.disjoint_right
      hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2.1 hc
  have hSP₁ : IsSumCircle A₁ B₁ (c₁ 0) :=
    hS₁.isPresentedSphere.isSumCircle_of_chart hp.sides₁.disjoint_left hp.sides₁.disjoint_right
      hτ₁.1 hτ₁.2.1 hτ₁.2.2.1 hτ₁.2.2.2.1 hc₁'
  have hSP₂ : IsSumCircle A₂ B₂ (c₂ 0) :=
    hS₂.isPresentedSphere.isSumCircle_of_chart hp.sides₂.disjoint_left hp.sides₂.disjoint_right
      hτ₂.1 hτ₂.2.1 hτ₂.2.2.1 hτ₂.2.2.2.1 hc₂'
  -- between the rooms the two knots agree
  have hσ : ∀ t, Real.cos t < 0 → j 0 t ∉ A₁ → j 0 t ∉ A₂ → j₀ 0 t = j 0 t := by
    intro t ht h1 h2
    obtain ⟨n, hn⟩ := exists_int_sub_mem_Ioo_of_cos_neg ht
    have e₀ : j₀ 0 (t - n * (2 * Real.pi)) = j₀ 0 t := ((j₀.periodic 0).int_mul n).sub_eq t
    have e : j 0 (t - n * (2 * Real.pi)) = j 0 t := ((j.periodic 0).int_mul n).sub_eq t
    rw [← e] at h1 h2
    rw [← e₀, ← e]
    refine hwin _ ⟨?_, ?_⟩
    · by_contra hlt
      exact h1 (hp.mem_room₁ hs₁ hh₁ ⟨hn.1, lt_of_le_of_lt (not_lt.1 hlt) hs₁u⟩)
    · by_contra hlt
      exact h2 (hp.mem_room₂ hs₂ hh₂ ⟨lt_of_lt_of_le hs₂v (not_lt.1 hlt), hn.2⟩)
  exact IsThreeRoomPosition.isConnectedSum_of_isotopic_unknot hp.isThreeRooms hP hP₀ hPθ₁
    (hPψ₁.comp hPθ₂) hPψ₂ hSP hSP₁ hSP₂ hj₀ hσ
    (fun t => by rw [hκ₁, leftClosure, hc]) (fun t => by rw [hκ₂, rightClosure, hc])
    (fun t => by rw [hC₁, leftClosure, hc₁']) (fun t => by rw [hR₁, rightClosure, hc₁'])
    (fun t => by rw [hC₂, leftClosure, hc₂']) (fun t => by rw [hR₂, rightClosure, hc₂'])

/-- Inside an open set in which `T` is a plane `x = c`, a curve with nonzero velocity in the
first coordinate crosses `T` at each of its points on `T`. -/
theorem crossesAt_of_flat_cap {T : Set (EuclideanSpace ℝ (Fin 3))}
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} {t c : ℝ} (hW : IsOpen W)
    (hflat : ∀ p ∈ W, p ∈ T ↔ p 0 = c) (hjW : j t ∈ W) (hjT : j t ∈ T)
    (hv : (deriv j t) 0 ≠ 0) : CrossesAt T j t := by
  refine crossesAt_of_flat (c := c) hW hjW ?_ hjT hv
  ext p
  exact ⟨fun hp => ⟨(hflat p hp.2).1 hp.1, hp.2⟩, fun hp => ⟨(hflat p hp.2).2 hp.1, hp.2⟩⟩

/-- **A pair of curves through the surgery along a threaded disc.**  Let `S` be a smooth sphere
transverse to the plane `x = 0`, with sides `W_X`, `W_Y`, and let `γ` be a smooth Jordan curve of
the cut whose inside contains no point of `S`.  Let the knots `j` and `j₀` have framed charts at
`S` and run in `W_X` in their left halves, let each of them meet the closed disc of `γ` in the
plane only at the parameter `ta` of the left half, up to multiples of the period, let `j` pass
there through an inside point transversally to the plane, and let `j₀` agree with `j` near `ta`.

Then `S` can be cut along the disc into smooth spheres `S₁`, `S₂`, with `S₁` below and `S₂`
above the plane near the disc, such that both knots are curves through the surgery, with the
same sides and the same window, in which they agree and in which `j` crosses the new spheres:
through `S₁` first if the first coordinate increases along `j` at `ta`, through `S₂` first if it
decreases.  The spheres are transverse to the plane, meet it only in points of `S`, and have
fewer curves in their cuts; the two sides of the curve in `S` are connected. -/
theorem IsSmoothSphere.exists_isThroughSurgery_of_inside (hS : IsSmoothSphere S)
    (hreg : IsRegularLevel ∅ S 0) {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hγS : ∀ z ∈ range γ, levelPoint 0 z ∈ S) (hcl : IsClosed (levelPoint 0 ⁻¹' S \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint 0 z ∉ S)
    {j j₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {τ₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : IsSidePair S WX WY)
    (hτ : IsFramedChart S (j 0) τ) (hτ₀ : IsFramedChart S (j₀ 0) τ₀)
    (hjX : ∀ t, Real.cos t < 0 → j 0 t ∈ WX) (hjY : ∀ t, 0 < Real.cos t → j 0 t ∈ WY)
    (hj₀X : ∀ t, Real.cos t < 0 → j₀ 0 t ∈ WX) (hj₀Y : ∀ t, 0 < Real.cos t → j₀ 0 t ∈ WY)
    {ta : ℝ} (hta : ta ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2))
    (hja : j 0 ta ∈ levelPoint 0 '' Jordan.inside (range γ))
    (hjD : ∀ t, j 0 t ∈ levelPoint 0 '' Jordan.cell (range γ) →
      ∃ n : ℤ, t = ta + n * (2 * Real.pi))
    (hj₀D : ∀ t, j₀ 0 t ∈ levelPoint 0 '' Jordan.cell (range γ) →
      ∃ n : ℤ, t = ta + n * (2 * Real.pi))
    (hd : deriv (fun t => j 0 t 0) ta ≠ 0) (hgerm : ∀ᶠ t in 𝓝 ta, j₀ 0 t = j 0 t) :
    ∃ (S₁ S₂ N A₁ B₁ A₂ B₂ : Set (EuclideanSpace ℝ (Fin 3))) (u v t₀ : ℝ),
      IsSmoothSphere S₁ ∧ IsSmoothSphere S₂ ∧ IsRegularLevel ∅ S₁ 0 ∧ IsRegularLevel ∅ S₂ 0 ∧
      (∀ p ∈ S₁ ∪ S₂, p 0 = 0 → p ∈ S) ∧
      Nat.card (ConnectedComponents ↥(S₁ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) ∧
      Nat.card (ConnectedComponents ↥(S₂ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) ∧
      Disjoint S₁ S₂ ∧ IsCompact N ∧ (∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S)) ∧
      (∀ p ∈ N, p ∈ S₁ → p 0 < 0) ∧ (∀ p ∈ N, p ∈ S₂ → 0 < p 0) ∧
      IsConnected (S \ (S₂ ∪ N ∩ {p | 0 ≤ p 0})) ∧ IsConnected (S \ (S₁ ∪ N ∩ {p | p 0 ≤ 0})) ∧
      (∃ V : Set (EuclideanSpace ℝ (Fin 3)), IsOpen V ∧ levelPoint 0 '' range γ ⊆ V ∧
        S ∩ V ⊆ N) ∧
      (∀ t ∈ Ioo u v, j₀ 0 t = j 0 t) ∧ (∀ t ∈ Ioo u v, j 0 t ∈ S₁ → CrossesAt S₁ (j 0) t) ∧
      (∀ t ∈ Ioo u v, j 0 t ∈ S₂ → CrossesAt S₂ (j 0) t) ∧
      ((0 < deriv (fun t => j 0 t 0) ta ∧
          IsThroughSurgery S S₁ S₂ N (levelPoint 0 '' Jordan.cell (range γ)) WX WY A₁ B₁ A₂ B₂
            (j 0) (fun t => j 0 t 0 - 0) u v ta t₀ ∧
          IsThroughSurgery S S₁ S₂ N (levelPoint 0 '' Jordan.cell (range γ)) WX WY A₁ B₁ A₂ B₂
            (j₀ 0) (fun t => j₀ 0 t 0 - 0) u v ta t₀) ∨
        (deriv (fun t => j 0 t 0) ta < 0 ∧
          IsThroughSurgery S S₂ S₁ N (levelPoint 0 '' Jordan.cell (range γ)) WX WY A₂ B₂ A₁ B₁
            (j 0) (fun t => 0 - j 0 t 0) u v ta t₀ ∧
          IsThroughSurgery S S₂ S₁ N (levelPoint 0 '' Jordan.cell (range γ)) WX WY A₂ B₂ A₁ B₁
            (j₀ 0) (fun t => 0 - j₀ 0 t 0) u v ta t₀)) := by
  have hπ := Real.pi_pos
  have hjc : Continuous (j 0) := (j.contDiff 0).continuous
  have hj₀c : Continuous (j₀ 0) := (j₀.contDiff 0).continuous
  -- the window
  obtain ⟨u, v, hu, huta, htav, hv, hwin, hder, hmono⟩ :=
    Link.exists_window_of_deriv_ne_zero hd hgerm hta.1 hta.2
  have htaI : ta ∈ Icc u v := ⟨huta.le, htav.le⟩
  have hja0 : j 0 ta 0 = 0 := by
    obtain ⟨z, -, hz⟩ := hja
    rw [← hz]
    rfl
  have hinjOn : Set.InjOn (fun t => j 0 t 0) (Icc u v) := by
    rcases hmono with ⟨-, hm⟩ | ⟨-, hm⟩
    · exact hm.injOn
    · exact hm.injOn
  -- the two curves off the window miss the closed disc
  have hKta : ∀ t, (t ∈ Icc (Real.pi / 2) u ∨ t ∈ Icc v (3 * Real.pi / 2)) → ∀ n : ℤ,
      t ≠ ta + n * (2 * Real.pi) := by
    intro t ht n hn
    have h1 : Real.pi / 2 ≤ t ∧ t ≤ 3 * Real.pi / 2 := by
      rcases ht with ht | ht
      · exact ⟨ht.1, by linarith [ht.2]⟩
      · exact ⟨by linarith [ht.1], ht.2⟩
    have h2 : (n : ℝ) < 1 := by
      by_contra hcon
      nlinarith [not_lt.1 hcon, hta.1, h1.2]
    have h3 : (-1 : ℝ) < n := by
      by_contra hcon
      nlinarith [not_lt.1 hcon, hta.2, h1.1]
    have h2' : n < 1 := by exact_mod_cast h2
    have h3' : -1 < n := by exact_mod_cast h3
    obtain rfl : n = 0 := by omega
    rw [Int.cast_zero, zero_mul, add_zero] at hn
    rcases ht with ht | ht
    · linarith [ht.2]
    · linarith [ht.1]
  have hK : IsCompact (Icc (Real.pi / 2) u ∪ Icc v (3 * Real.pi / 2)) :=
    isCompact_Icc.union isCompact_Icc
  have hZ : IsCompact (j 0 '' (Icc (Real.pi / 2) u ∪ Icc v (3 * Real.pi / 2)) ∪
      j₀ 0 '' (Icc (Real.pi / 2) u ∪ Icc v (3 * Real.pi / 2))) :=
    (hK.image hjc).union (hK.image hj₀c)
  have hcell : levelPoint 0 '' Jordan.cell (range γ) ⊆
      (j 0 '' (Icc (Real.pi / 2) u ∪ Icc v (3 * Real.pi / 2)) ∪
        j₀ 0 '' (Icc (Real.pi / 2) u ∪ Icc v (3 * Real.pi / 2)))ᶜ := by
    rintro p hp (⟨t, htK, rfl⟩ | ⟨t, htK, rfl⟩)
    · obtain ⟨n, hn⟩ := hjD t hp
      exact hKta t htK n hn
    · obtain ⟨n, hn⟩ := hj₀D t hp
      exact hKta t htK n hn
  -- the arc of the knot during the window
  have hA : IsCompact (j 0 '' Icc u v) := isCompact_Icc.image hjc
  have hAin : ∀ p ∈ j 0 '' Icc u v, p 0 = 0 → planeCoord p ∈ Jordan.inside (range γ) := by
    rintro _ ⟨t, ht, rfl⟩ h0
    obtain rfl : t = ta := hinjOn ht htaI (h0.trans hja0.symm)
    obtain ⟨z, hz, hzt⟩ := hja
    rw [← hzt, planeCoord_levelPoint]
    exact hz
  -- the surgery
  obtain ⟨S₁, S₂, N, W, t₀, ε, ht₀, ht₀ε, hS₁, hS₂, h12, hr₁, hr₂, hNc, hNO, hNε, hNS, hN₁, hN₂,
      -, -, hWo, -, -, hAW, hWflat, hcut, -, -, hcard₁, hcard₂, ⟨U, -, hUc, hUS, hUD, -, hU12⟩,
      hconn₁, hconn₂, hV⟩ :=
    hS.exists_surgery_sides_of_inside hreg hγ hinj hsm hγS hcl hin hZ.isClosed.isOpen_compl hcell
      hA hAin
  have hcosta : Real.cos ta < 0 := IsThroughSurgery.cos_neg_of_mem_Ioo hta
  -- the sides of the new spheres
  obtain ⟨A₁, B₁, hp₁, hB₁⟩ := hX.exists_right_subset_of_surgery hS₁.isPresentedSphere hUc hUS
    ⟨j 0 ta, hUD hja, hjX ta hcosta⟩ (fun p hp hpS => hU12 p (Or.inl hp) hpS)
  obtain ⟨A₂, B₂, hp₂, hB₂⟩ := hX.exists_right_subset_of_surgery hS₂.isPresentedSphere hUc hUS
    ⟨j 0 ta, hUD hja, hjX ta hcosta⟩ (fun p hp hpS => hU12 p (Or.inr hp) hpS)
  -- the disc
  have hD : IsPreconnected (levelPoint 0 '' Jordan.cell (range γ)) :=
    isPreconnected_image_cell hγ hinj 0
  have hplane : ∀ p, p 0 = 0 → p ∈ S₁ ∪ S₂ → p ∈ S ∧ planeCoord p ∉ range γ :=
    fun p hp0 hp => (hcut p hp0).1 hp
  have hD12 : Disjoint (levelPoint 0 '' Jordan.cell (range γ)) (S₁ ∪ S₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hz12
    have h := hplane _ (levelPoint_apply_zero 0 z) hz12
    rcases hz with hz | hz
    · exact hin z hz h.1
    · exact h.2 (by rw [planeCoord_levelPoint]; exact hz)
  have hDS : (levelPoint 0 '' Jordan.cell (range γ) ∩ S).Nonempty :=
    ⟨levelPoint 0 (γ 1), ⟨γ 1, Or.inr (mem_range_self 1), rfl⟩, hγS _ (mem_range_self 1)⟩
  have hjD' : j 0 ta ∈ levelPoint 0 '' Jordan.cell (range γ) := by
    obtain ⟨z, hz, hzt⟩ := hja
    exact ⟨z, Or.inl hz, hzt⟩
  -- in the left half the two curves are in `N` only during the window
  have hwinN : ∀ t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), j 0 t ∈ N → t ∈ Ioo u v := by
    intro t ht hN
    by_contra hw
    refine hNO hN (Or.inl ⟨t, ?_, rfl⟩)
    rcases le_or_gt t u with h1 | h1
    · exact Or.inl ⟨ht.1, h1⟩
    · exact Or.inr ⟨not_lt.1 fun h2 => hw ⟨h1, h2⟩, ht.2⟩
  have hwinN₀ : ∀ t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), j₀ 0 t ∈ N → t ∈ Ioo u v := by
    intro t ht hN
    by_contra hw
    refine hNO hN (Or.inr ⟨t, ?_, rfl⟩)
    rcases le_or_gt t u with h1 | h1
    · exact Or.inl ⟨ht.1, h1⟩
    · exact Or.inr ⟨not_lt.1 fun h2 => hw ⟨h1, h2⟩, ht.2⟩
  have hwin' : ∀ t ∈ Ioo u v, j₀ 0 t = j 0 t := fun t ht => hwin t ⟨ht.1.le, ht.2.le⟩
  have hjA : ∀ t ∈ Ioo u v, j 0 t ∈ j 0 '' Icc u v := fun t ht => ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  have hj₀A : ∀ t ∈ Ioo u v, j₀ 0 t ∈ j 0 '' Icc u v := fun t ht => by
    rw [hwin' t ht]
    exact hjA t ht
  have hja₀0 : j₀ 0 ta 0 = 0 := by rw [hwin' ta ⟨huta, htav⟩, hja0]
  have hj₀D' : j₀ 0 ta ∈ levelPoint 0 '' Jordan.cell (range γ) := by
    rw [hwin' ta ⟨huta, htav⟩]
    exact hjD'
  -- during the window the knot meets the new spheres in the flat caps, and crosses them
  have hjW : ∀ t ∈ Ioo u v, j 0 t ∈ S₁ ∪ S₂ → j 0 t ∈ W := by
    intro t ht h12'
    have hX' : j 0 t ∈ WX :=
      hjX t (IsThroughSurgery.cos_neg_of_mem_Ioo ⟨hu.trans ht.1, ht.2.trans hv⟩)
    have hNt : j 0 t ∈ N := by
      by_contra hN
      exact Set.disjoint_left.1 hX.disjoint_left hX' ((hNS _ hN).1 h12')
    exact hAW _ (hjA t ht) (hNε _ hNt)
  have hc₁ : ∀ t ∈ Ioo u v, j 0 t ∈ S₁ → CrossesAt S₁ (j 0) t := fun t ht h1 =>
    crossesAt_of_flat_cap hWo (fun p hp => (hWflat p hp).1) (hjW t ht (Or.inl h1)) h1
      (hder t ⟨ht.1.le, ht.2.le⟩)
  have hc₂ : ∀ t ∈ Ioo u v, j 0 t ∈ S₂ → CrossesAt S₂ (j 0) t := fun t ht h2 =>
    crossesAt_of_flat_cap hWo (fun p hp => (hWflat p hp).2) (hjW t ht (Or.inr h2)) h2
      (hder t ⟨ht.1.le, ht.2.le⟩)
  refine ⟨S₁, S₂, N, A₁, B₁, A₂, B₂, u, v, t₀, hS₁, hS₂, hr₁, hr₂,
    fun p hp hp0 => (hplane p hp0 hp).1, hcard₁, hcard₂, h12, hNc, hNS, hN₁, hN₂, hconn₁, hconn₂,
    hV, hwin', hc₁, hc₂, ?_⟩
  rcases hmono with ⟨hpos, hm⟩ | ⟨hneg, hm⟩
  · -- upwards: the sphere with the lower cap is met first
    have hm' : StrictMonoOn (fun t => j 0 t 0) (Ioo u v) := hm.mono Ioo_subset_Icc_self
    have hm₀ : StrictMonoOn (fun t => j₀ 0 t 0) (Ioo u v) := fun s hs t ht hst => by
      simp only [hwin' s hs, hwin' t ht]
      exact hm' hs ht hst
    exact Or.inl ⟨hpos,
      IsThroughSurgery.of_flat_caps hX hτ hjX hjY hp₁ hB₁ hp₂ hB₂ hS₁.isClosed
        hS₂.isClosed hS₁.isConnected.isPreconnected hS₂.isConnected.isPreconnected h12
        hNc.isClosed hNS hD hD12 hDS hjD' hu hv ⟨huta, htav⟩ hwinN hNε hjA hAW hWflat ht₀ ht₀ε
        hm' hja0,
      IsThroughSurgery.of_flat_caps hX hτ₀ hj₀X hj₀Y hp₁ hB₁ hp₂ hB₂ hS₁.isClosed
        hS₂.isClosed hS₁.isConnected.isPreconnected hS₂.isConnected.isPreconnected h12
        hNc.isClosed hNS hD hD12 hDS hj₀D' hu hv ⟨huta, htav⟩ hwinN₀ hNε hj₀A hAW hWflat ht₀
        ht₀ε hm₀ hja₀0⟩
  · -- downwards: the sphere with the upper cap is met first
    have hm' : StrictAntiOn (fun t => j 0 t 0) (Ioo u v) := hm.mono Ioo_subset_Icc_self
    have hm₀ : StrictAntiOn (fun t => j₀ 0 t 0) (Ioo u v) := fun s hs t ht hst => by
      simp only [hwin' s hs, hwin' t ht]
      exact hm' hs ht hst
    exact Or.inr ⟨hneg,
      IsThroughSurgery.of_flat_caps_anti hX hτ hjX hjY hp₁ hB₁ hp₂ hB₂ hS₁.isClosed
        hS₂.isClosed hS₁.isConnected.isPreconnected hS₂.isConnected.isPreconnected h12
        hNc.isClosed hNS hD hD12 hDS hjD' hu hv ⟨huta, htav⟩ hwinN hNε hjA hAW hWflat ht₀ ht₀ε
        hm' hja0,
      IsThroughSurgery.of_flat_caps_anti hX hτ₀ hj₀X hj₀Y hp₁ hB₁ hp₂ hB₂ hS₁.isClosed
        hS₂.isClosed hS₁.isConnected.isPreconnected hS₂.isConnected.isPreconnected h12
        hNc.isClosed hNS hD hD12 hDS hj₀D' hu hv ⟨huta, htav⟩ hwinN₀ hNε hj₀A hAW hWflat ht₀
        ht₀ε hm₀ hja₀0⟩

/-- **The odd step, with the trivial knot given.**  Let `S` be a smooth sphere transverse to the
plane `x = 0`, and let `γ` be a smooth Jordan curve of the cut whose inside contains no point of
`S`.  Let the knot `j` have a framed chart at `S`, and let it meet the closed disc of `γ` in the
plane only at the parameter `ta` of its left half, up to multiples of the period, at an inside
point and transversally to the plane.  Let `j₀` be a trivial knot that agrees with `j` near the
crossings with `S` and near `ta`, meets `S` only at the crossings, and meets the open disc only
at `ta`, up to multiples of the period.

Then there are smooth spheres `S₁`, `S₂`, transverse to the plane, which meet the plane only in
points of `S` and have fewer curves in their cuts than `S`, such that `S₁` cuts `j` at `π / 2`
and a parameter `s₁` into knots `C₁`, `R₁`, and `S₂` cuts `j` at a parameter `s₂` and `3π / 2`
into knots `C₂`, `R₂`; the left closure of `j` along `S` is a connected sum of `C₁` and `C₂`,
and `R₁`, `R₂` are connected sums of `C₂`, respectively `C₁`, and the right closure of `j` along
`S`. -/
theorem IsSmoothSphere.exists_fewer_of_unknot_through (hS : IsSmoothSphere S)
    (hreg : IsRegularLevel ∅ S 0) {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hγS : ∀ z ∈ range γ, levelPoint 0 z ∈ S) (hcl : IsClosed (levelPoint 0 ⁻¹' S \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint 0 z ∉ S)
    {j j₀ κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hτ : IsFramedChart S (j 0) τ)
    (hκ₁ : ∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j 0 t else τ (unknotCurve t))
    (hκ₂ : ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then τ (unknotCurve t) else j 0 t)
    {ta : ℝ} (hta : ta ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2))
    (hja : j 0 ta ∈ levelPoint 0 '' Jordan.inside (range γ))
    (hjD : ∀ t, j 0 t ∈ levelPoint 0 '' Jordan.cell (range γ) →
      ∃ n : ℤ, t = ta + n * (2 * Real.pi))
    (hd : deriv (fun t => j 0 t 0) ta ≠ 0) (hj₀ : j₀.IsotopicB unknot)
    (hη : ∃ η > 0, ∀ t, |Real.cos t| < η → j₀ 0 t = j 0 t)
    (hgerm : ∀ᶠ t in 𝓝 ta, j₀ 0 t = j 0 t) (hj₀S : ∀ t, j₀ 0 t ∈ S → Real.cos t = 0)
    (hj₀D : ∀ t, j₀ 0 t ∈ levelPoint 0 '' Jordan.inside (range γ) →
      ∃ n : ℤ, t = ta + n * (2 * Real.pi)) :
    ∃ (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))) (s₁ s₂ : ℝ)
      (C₁ R₁ C₂ R₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      (IsSmoothSphere S₁ ∧ IsRegularLevel ∅ S₁ 0 ∧ ∀ p ∈ S₁, p 0 = 0 → p ∈ S) ∧
      (IsSmoothSphere S₂ ∧ IsRegularLevel ∅ S₂ 0 ∧ ∀ p ∈ S₂, p 0 = 0 → p ∈ S) ∧
      Nat.card (ConnectedComponents ↥(S₁ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) ∧
      Nat.card (ConnectedComponents ↥(S₂ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) ∧
      SplitsAlong S₁ j (Real.pi / 2) s₁ C₁ R₁ ∧ SplitsAlong S₂ j s₂ (3 * Real.pi / 2) C₂ R₂ ∧
      IsConnectedSum C₁ C₂ κ₁ ∧ IsConnectedSum C₂ κ₂ R₁ ∧ IsConnectedSum C₁ κ₂ R₂ := by
  have hjc : Continuous (j 0) := (j.contDiff 0).continuous
  have hj₀c : Continuous (j₀ 0) := (j₀.contDiff 0).continuous
  -- the sides of the sphere
  obtain ⟨WX, WY, hX, hτX, hτY, hjX, hjY⟩ :=
    hS.isPresentedSphere.exists_isSidePair_of_isFramedChart hτ hjc
  -- the trivial knot has the same framed chart and runs on the same sides
  obtain ⟨η, hη0, hηj⟩ := hη
  have hτ₀ : IsFramedChart S (j₀ 0) τ := by
    refine hτ.of_eventuallyEq (j.periodic 0) (j₀.periodic 0) (fun t ht => ?_) hj₀S
    have hopen : IsOpen {x : ℝ | |Real.cos x| < η} :=
      isOpen_lt (continuous_abs.comp Real.continuous_cos) continuous_const
    filter_upwards [hopen.mem_nhds (show |Real.cos t| < η by rw [ht, abs_zero]; exact hη0)]
      with s hs
    exact hηj s hs
  obtain ⟨hj₀X, hj₀Y⟩ := hτ₀.forall_mem_of_image_subset hj₀c hX.isOpen_left hX.isOpen_right
    hX.disjoint hX.union_eq hτX hτY
  -- the trivial knot meets the closed disc only at `ta`
  have hj₀D' : ∀ t, j₀ 0 t ∈ levelPoint 0 '' Jordan.cell (range γ) →
      ∃ n : ℤ, t = ta + n * (2 * Real.pi) := by
    rintro t ⟨z, hz, hzt⟩
    rcases hz with hz | hz
    · exact hj₀D t ⟨z, hz, hzt⟩
    · have hcos : Real.cos t = 0 := hj₀S t (hzt ▸ hγS z hz)
      have heq : j₀ 0 t = j 0 t := hηj t (by rw [hcos, abs_zero]; exact hη0)
      exact hjD t ⟨z, Or.inr hz, hzt.trans heq⟩
  obtain ⟨S₁, S₂, N, A₁, B₁, A₂, B₂, u, v, t₀, hS₁, hS₂, hr₁, hr₂, hg, hcard₁, hcard₂, -, hNc, -,
      -, -, -, -, -, hwin, hc₁, hc₂, hcase⟩ :=
    hS.exists_isThroughSurgery_of_inside hreg hγ hinj hsm hγS hcl hin hX hτ hτ₀ hjX hjY hj₀X hj₀Y
      hta hja hjD hj₀D' hd hgerm
  rcases hcase with ⟨-, hp, hp₀⟩ | ⟨-, hp, hp₀⟩
  · obtain ⟨s₁, s₂, C₁, R₁, C₂, R₂, hsp₁, hsp₂, e₁, e₂, e₃⟩ :=
      hp.exists_splitsAlong_of_isotopic_unknot hS hS₁ hS₂ hNc.isClosed hp₀ hτ hκ₁ hκ₂ hj₀
        ⟨η, hη0, hηj⟩ hwin (fun t ht => by simp only [hwin t ht]) hc₁ hc₂
    exact ⟨S₁, S₂, s₁, s₂, C₁, R₁, C₂, R₂, ⟨hS₁, hr₁, fun p hp => hg p (Or.inl hp)⟩,
      ⟨hS₂, hr₂, fun p hp => hg p (Or.inr hp)⟩, hcard₁, hcard₂, hsp₁, hsp₂, e₁, e₂, e₃⟩
  · obtain ⟨s₁, s₂, C₁, R₁, C₂, R₂, hsp₁, hsp₂, e₁, e₂, e₃⟩ :=
      hp.exists_splitsAlong_of_isotopic_unknot hS hS₂ hS₁ hNc.isClosed hp₀ hτ hκ₁ hκ₂ hj₀
        ⟨η, hη0, hηj⟩ hwin (fun t ht => by simp only [hwin t ht]) hc₂ hc₁
    exact ⟨S₂, S₁, s₁, s₂, C₁, R₁, C₂, R₂, ⟨hS₂, hr₂, fun p hp => hg p (Or.inr hp)⟩,
      ⟨hS₁, hr₁, fun p hp => hg p (Or.inl hp)⟩, hcard₂, hcard₁, hsp₁, hsp₂, e₁, e₂, e₃⟩

/-- **The trivial knot through the germs, from a first surgery.**  In the situation of the odd
step, a first surgery along the disc shows on which side of the curve `γ` in `S` the knot enters
and leaves; the sphere then carries a trivial knot through the three germs of the knot at its
crossings with `S` and with the disc. -/
theorem IsSmoothSphere.exists_unknot_through_of_inside (hS : IsSmoothSphere S)
    (hreg : IsRegularLevel ∅ S 0) {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hγS : ∀ z ∈ range γ, levelPoint 0 z ∈ S) (hcl : IsClosed (levelPoint 0 ⁻¹' S \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint 0 z ∉ S)
    {j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hτ : IsFramedChart S (j 0) τ)
    {ta : ℝ} (hta : ta ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2))
    (hja : j 0 ta ∈ levelPoint 0 '' Jordan.inside (range γ))
    (hjD : ∀ t, j 0 t ∈ levelPoint 0 '' Jordan.cell (range γ) →
      ∃ n : ℤ, t = ta + n * (2 * Real.pi))
    (hd : deriv (fun t => j 0 t 0) ta ≠ 0) :
    ∃ j₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, j₀.IsotopicB unknot ∧
      (∃ η > 0, ∀ t, |Real.cos t| < η → j₀ 0 t = j 0 t) ∧ (∀ᶠ t in 𝓝 ta, j₀ 0 t = j 0 t) ∧
      (∀ t, j₀ 0 t ∈ S → Real.cos t = 0) ∧
      ∀ t, j₀ 0 t ∈ levelPoint 0 '' Jordan.inside (range γ) ↔
        ∃ n : ℤ, t = ta + n * (2 * Real.pi) := by
  have hπ := Real.pi_pos
  have hjc : Continuous (j 0) := (j.contDiff 0).continuous
  obtain ⟨WX, WY, hX, -, -, hjX, hjY⟩ :=
    hS.isPresentedSphere.exists_isSidePair_of_isFramedChart hτ hjc
  -- a first surgery
  obtain ⟨S₁, S₂, N, A₁, B₁, A₂, B₂, u, v, t₀, hS₁, hS₂, -, -, -, -, -, h12, hNc, hNS, hN₁, hN₂,
      hconn₁, hconn₂, ⟨V, hV, hγV, hSV⟩, -, -, -, hcase⟩ :=
    hS.exists_isThroughSurgery_of_inside hreg hγ hinj hsm hγS hcl hin hX hτ hτ hjX hjY hjX hjY
      hta hja hjD hjD hd (Eventually.of_forall fun _ => rfl)
  have hcosta : Real.cos ta < 0 := IsThroughSurgery.cos_neg_of_mem_Ioo hta
  -- the position of the two crossing points
  have hpos : j 0 (Real.pi / 2) ∉ N ∧ j 0 (3 * Real.pi / 2) ∉ N ∧
      ((j 0 (Real.pi / 2) ∈ S₁ ∧ j 0 (3 * Real.pi / 2) ∈ S₂ ∧
          deriv (fun t => j 0 t 0) ta * Real.cos ta < 0) ∨
        (j 0 (Real.pi / 2) ∈ S₂ ∧ j 0 (3 * Real.pi / 2) ∈ S₁ ∧
          0 < deriv (fun t => j 0 t 0) ta * Real.cos ta)) := by
    rcases hcase with ⟨hpos, hp, -⟩ | ⟨hneg, hp, -⟩
    · obtain ⟨s₁, s₂, -, -, -, -, -, -, hm₁, hm₂⟩ := hp.exists_crossings
      exact ⟨fun hN' => absurd (hp.mem_window _ ⟨le_rfl, by linarith⟩ hN').1
          (not_lt.2 hp.lt_left.le),
        fun hN' => absurd (hp.mem_window _ ⟨by linarith, le_rfl⟩ hN').2
          (not_lt.2 hp.lt_right.le),
        Or.inl ⟨hm₁, hm₂, mul_neg_of_pos_of_neg hpos hcosta⟩⟩
    · obtain ⟨s₁, s₂, -, -, -, -, -, -, hm₁, hm₂⟩ := hp.exists_crossings
      exact ⟨fun hN' => absurd (hp.mem_window _ ⟨le_rfl, by linarith⟩ hN').1
          (not_lt.2 hp.lt_left.le),
        fun hN' => absurd (hp.mem_window _ ⟨by linarith, le_rfl⟩ hN').2
          (not_lt.2 hp.lt_right.le),
        Or.inr ⟨hm₁, hm₂, mul_pos_of_neg_of_neg hneg hcosta⟩⟩
  -- the knot meets the open disc exactly at `ta`
  have hja' : ∀ t, j 0 t ∈ levelPoint 0 '' Jordan.inside (range γ) ↔
      ∃ n : ℤ, t = ta + n * (2 * Real.pi) := by
    intro t
    constructor
    · rintro ⟨z, hz, hzt⟩
      exact hjD t ⟨z, Or.inl hz, hzt⟩
    · rintro ⟨n, rfl⟩
      rw [(j.periodic 0).int_mul n ta]
      exact hja
  exact hS.exists_unknot_of_surgery hreg hγ hinj hγS hcl hin j hτ hja' hd hS₁.isClosed
    hS₂.isClosed hNc h12 hNS hN₁ hN₂ hconn₁ hconn₂ hV hγV hSV hpos.1 hpos.2.1 hpos.2.2

/-- **The odd step.**  Let the knot `k` be in sum position, and let the smooth sphere `S`,
transverse to the plane `x = 0` and off the two points of `k` on the plane, cut `k` into the
types `X` and `Y`.  Let `γ` be a smooth Jordan curve of the cut of `S` by the plane whose inside
contains no point of `S` and exactly one of the two points of `k` on the plane.  Then there are
two smooth spheres of the same kind with fewer curves in their cuts by the plane, which cut `k`
into types `C'`, `R'` and `C''`, `R''` such that either `X` is a connected sum of `C'` and `C''`
while `R'` and `R''` are connected sums of `C''`, respectively `C'`, and `Y`, or the same holds
with `X` and `Y` exchanged. -/
theorem SplitsAlong.exists_fewer_of_inside
    {k₁ k₂ k X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ}
    (hk : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) (hS : IsSmoothSphere S)
    (hreg : IsRegularLevel ∅ S 0) (h₁ : levelPoint 0 1 ∉ S) (h₂ : levelPoint 0 (-1) ∉ S)
    {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hγS : ∀ z ∈ range γ, levelPoint 0 z ∈ S)
    (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hcl : IsClosed (levelPoint 0 ⁻¹' S \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint 0 z ∉ S)
    (hone : (1 : ℂ) ∈ Jordan.inside (range γ) ∨ (-1 : ℂ) ∈ Jordan.inside (range γ))
    (hnot : ¬((1 : ℂ) ∈ Jordan.inside (range γ) ∧ (-1 : ℂ) ∈ Jordan.inside (range γ)))
    (h : SplitsAlong S k a b X Y) :
    ∃ (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))) (a₁ b₁ a₂ b₂ : ℝ)
      (C' C'' R' R'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      (IsSmoothSphere S₁ ∧ IsRegularLevel ∅ S₁ 0 ∧ levelPoint 0 1 ∉ S₁ ∧
        levelPoint 0 (-1) ∉ S₁) ∧
      (IsSmoothSphere S₂ ∧ IsRegularLevel ∅ S₂ 0 ∧ levelPoint 0 1 ∉ S₂ ∧
        levelPoint 0 (-1) ∉ S₂) ∧
      Nat.card (ConnectedComponents ↥(S₁ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) ∧
      Nat.card (ConnectedComponents ↥(S₂ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) ∧
      SplitsAlong S₁ k a₁ b₁ C' R' ∧ SplitsAlong S₂ k a₂ b₂ C'' R'' ∧
      ((IsConnectedSum C' C'' X ∧ IsConnectedSum C'' Y R' ∧ IsConnectedSum C' Y R'') ∨
        (IsConnectedSum C' C'' Y ∧ IsConnectedSum C'' X R' ∧ IsConnectedSum C' X R'')) := by
  -- the normal form of the cut
  obtain ⟨X', Y', φ, j, κ₁, κ₂, τ, ta, hXY, hφ, hφ', hφs, hj, hτ, hκ₁, hκ₂, hiX, hiY, hta, hja,
      hjD, hd⟩ := h.exists_normalised_of_mem_inside hk h₁ h₂ hγS hone hnot
  -- the trivial knot through the germs
  obtain ⟨j₀, hj₀, hη, hgerm, hj₀S, hj₀D⟩ :=
    hS.exists_unknot_through_of_inside hreg hγ hinj hsm hγS hcl hin hτ hta hja hjD hd
  -- the two new spheres
  obtain ⟨S₁, S₂, s₁, s₂, C₁, R₁, C₂, R₂, ⟨hS₁, hr₁, hg₁⟩, ⟨hS₂, hr₂, hg₂⟩, hcard₁, hcard₂, hsp₁,
      hsp₂, e₁, e₂, e₃⟩ :=
    hS.exists_fewer_of_unknot_through hreg hγ hinj hsm hγS hcl hin hτ hκ₁ hκ₂ hta hja hjD hd hj₀
      hη hgerm hj₀S fun t ht => (hj₀D t).1 ht
  refine ⟨S₁, S₂, φ (Real.pi / 2), φ s₁, φ s₂, φ (3 * Real.pi / 2), C₁, C₂, R₁, R₂,
    ⟨hS₁, hr₁, fun h => h₁ (hg₁ _ h (levelPoint_apply_zero 0 1)),
      fun h => h₂ (hg₁ _ h (levelPoint_apply_zero 0 (-1)))⟩,
    ⟨hS₂, hr₂, fun h => h₁ (hg₂ _ h (levelPoint_apply_zero 0 1)),
      fun h => h₂ (hg₂ _ h (levelPoint_apply_zero 0 (-1)))⟩,
    hcard₁, hcard₂, hsp₁.of_comp hφ hφ' hφs hj, hsp₂.of_comp hφ hφ' hφs hj, ?_⟩
  rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨e₁.congr (.refl _) (.refl _) hiX, e₂.congr (.refl _) hiY (.refl _),
      e₃.congr (.refl _) hiY (.refl _)⟩
  · exact Or.inr ⟨e₁.congr (.refl _) (.refl _) hiX, e₂.congr (.refl _) hiY (.refl _),
      e₃.congr (.refl _) hiY (.refl _)⟩

end Knot
