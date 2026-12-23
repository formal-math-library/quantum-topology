/-
The window of a sum position: near the plane `x = 0` the three curves are the unit circle.
-/
import Canon.Lemmas.Knot.SumPosition
import Canon.Lemmas.Knot.GluedUnknots

/-!
# The window of a sum position

A right-capped closed curve follows the unit circle of the plane `z = 0` not only at the
parameters `t` with `cos t > c` of its definition: by compactness the rest of the curve stays at a
positive distance from the plane `x = 0`, so in a half-space `x > -η` the curve *is* the circle.
Consequently three knots in sum position agree with the unit circle in a slab `|x| < η`, and the
sum is cut into the two summands by every plane `x = c` of the slab.

## Main results

* `Knot.IsRightCapped.exists_window`, `Knot.IsLeftCapped.exists_window`: a capped closed curve
  is on the unit circle wherever the parameter, or the curve itself, is near the plane `x = 0`
  or beyond it.
* `Knot.exists_slab_of_isSumPosition`: the window of three knots in sum position.
-/

open scoped Manifold
open Set

/-- A continuous periodic function that is negative wherever a second continuous function of the
same period is at most `c` is bounded away from zero there. -/
theorem Function.Periodic.exists_pos_forall_le_neg {f g : ℝ → ℝ} {T c : ℝ} (hT : 0 < T)
    (hf : Continuous f) (hg : Continuous g) (hfp : Function.Periodic f T)
    (hgp : Function.Periodic g T) (h : ∀ t, g t ≤ c → f t < 0) :
    ∃ m > 0, ∀ t, g t ≤ c → f t ≤ -m := by
  have hS : IsCompact (Icc 0 T ∩ {t | g t ≤ c}) :=
    isCompact_Icc.inter_right (isClosed_le hg continuous_const)
  have hper : Function.Periodic (fun s => (f s, g s)) T := fun s => by
    simp only [hfp s, hgp s]
  have key : ∀ t, g t ≤ c → ∃ s ∈ Icc 0 T ∩ {t | g t ≤ c}, f t = f s := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico₀ hT t
    have h2 : g t = g s := congrArg Prod.snd hst
    exact ⟨s, ⟨⟨hs.1, hs.2.le⟩, show g s ≤ c from h2 ▸ ht⟩, congrArg Prod.fst hst⟩
  by_cases hne : (Icc 0 T ∩ {t | g t ≤ c}).Nonempty
  · obtain ⟨t₀, ht₀, hmax⟩ := hS.exists_isMaxOn hne hf.continuousOn
    refine ⟨-f t₀, neg_pos.2 (h t₀ ht₀.2), fun t ht => ?_⟩
    obtain ⟨s, hs, hst⟩ := key t ht
    rw [neg_neg, hst]
    exact hmax hs
  · refine ⟨1, one_pos, fun t ht => ?_⟩
    obtain ⟨s, hs, -⟩ := key t ht
    exact absurd ⟨s, hs⟩ hne

namespace Knot

/-- **The window of a right-capped curve.**  A right-capped continuous closed curve is on the
unit circle of the plane `z = 0` at every parameter `t` at which `cos t`, or the first coordinate
of the curve, is larger than `-η`, for some `η > 0`. -/
theorem IsRightCapped.exists_window {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRightCapped k)
    (hk : Continuous k) (hp : Function.Periodic k (2 * Real.pi)) :
    ∃ η > 0, ∀ t, (-η < Real.cos t ∨ -η < (k t) 0) → k t = !₂[Real.cos t, Real.sin t, 0] := by
  obtain ⟨c, hc, hcap, hrest⟩ := h
  have hf : Continuous fun t => (k t) 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hk
  obtain ⟨m, hm, hle⟩ := Function.Periodic.exists_pos_forall_le_neg Real.two_pi_pos hf
    Real.continuous_cos (fun t => by simp only [hp t]) Real.cos_periodic
    (fun t ht => hrest t (lt_of_le_of_lt ht hc))
  refine ⟨min (-c) m, lt_min (neg_pos.2 hc) hm, fun t ht => hcap t ?_⟩
  rcases ht with ht | ht
  · linarith [min_le_left (-c) m]
  · by_contra hct
    have := hle t (not_lt.1 hct)
    linarith [min_le_right (-c) m]

/-- **The window of a left-capped curve.**  A left-capped continuous closed curve is on the unit
circle of the plane `z = 0` at every parameter `t` at which `cos t`, or the first coordinate of
the curve, is smaller than `η`, for some `η > 0`. -/
theorem IsLeftCapped.exists_window {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsLeftCapped k)
    (hk : Continuous k) (hp : Function.Periodic k (2 * Real.pi)) :
    ∃ η > 0, ∀ t, (Real.cos t < η ∨ (k t) 0 < η) → k t = !₂[Real.cos t, Real.sin t, 0] := by
  obtain ⟨c, hc, hcap, hrest⟩ := h
  have hf : Continuous fun t => -(k t) 0 :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp hk).neg
  obtain ⟨m, hm, hle⟩ := Function.Periodic.exists_pos_forall_le_neg (g := fun t => -Real.cos t)
    (c := -c) Real.two_pi_pos hf Real.continuous_cos.neg (fun t => by simp only [hp t])
    (fun t => by simp only [Real.cos_periodic t])
    (fun t ht => neg_lt_zero.2 (hrest t (by linarith)))
  refine ⟨min c m, lt_min hc hm, fun t ht => hcap t ?_⟩
  rcases ht with ht | ht
  · linarith [min_le_left c m]
  · by_contra hct
    have := hle t (neg_le_neg (not_lt.1 hct))
    linarith [min_le_right c m]

/-- **The window of a sum position.**  If three knots of `ℝ³` are in sum position, then for some
`η` with `0 < η < 1` the first summand agrees with the unit circle of the plane `z = 0` in the
half-space `x > -η`, the second in the half-space `x < η`, and for every `c` with `|c| < η` the
plane `x = c` cuts the sum into the part of the first summand on its left and the part of the
second summand on its right. -/
theorem exists_slab_of_isSumPosition
    {k₁ k₂ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      k₁.carrier ∩ {p | -η < p 0} = planeCircle ∩ {p | -η < p 0} ∧
      k₂.carrier ∩ {p | p 0 < η} = planeCircle ∩ {p | p 0 < η} ∧
      ∀ c : ℝ, |c| < η → k.carrier ∩ {p | p 0 ≤ c} = k₁.carrier ∩ {p | p 0 ≤ c} ∧
        k.carrier ∩ {p | c ≤ p 0} = k₂.carrier ∩ {p | c ≤ p 0} := by
  obtain ⟨h₁, h₂, h6, h5⟩ := h
  obtain ⟨η₁, hη₁, w₁⟩ := h₁.exists_window (k₁.contMDiff 0).continuous (k₁.periodic 0)
  obtain ⟨η₂, hη₂, w₂⟩ := h₂.exists_window (k₂.contMDiff 0).continuous (k₂.periodic 0)
  have hcirc : ∀ p ∈ planeCircle, ∃ t, p = !₂[Real.cos t, Real.sin t, 0] := by
    intro p hp
    rw [← range_unknotCurve] at hp
    obtain ⟨t, rfl⟩ := hp
    exact ⟨t, rfl⟩
  have hmem : ∀ t, (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeCircle := by
    intro t
    rw [← range_unknotCurve]
    exact ⟨t, rfl⟩
  have h0 : ∀ t, (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) 0 = Real.cos t :=
    fun t => rfl
  set η := min (min η₁ η₂) (1 / 2) with hη
  have hle₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hpos : 0 < η := lt_min (lt_min hη₁ hη₂) (by norm_num)
  rw [carrier_eq_range_of_knot k₁, carrier_eq_range_of_knot k₂, carrier_eq_range_of_knot k]
  refine ⟨η, hpos, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_, ?_, fun c hc => ⟨?_, ?_⟩⟩
  · ext p
    constructor
    · rintro ⟨⟨t, rfl⟩, hp⟩
      have hp' : -η < (k₁ 0 t) 0 := hp
      rw [w₁ t (Or.inr (by linarith))]
      rw [w₁ t (Or.inr (by linarith))] at hp
      exact ⟨hmem t, hp⟩
    · rintro ⟨hp, hp'⟩
      obtain ⟨t, rfl⟩ := hcirc p hp
      have hp'' : -η < Real.cos t := hp'
      exact ⟨⟨t, w₁ t (Or.inl (by linarith))⟩, hp'⟩
  · ext p
    constructor
    · rintro ⟨⟨t, rfl⟩, hp⟩
      have hp' : (k₂ 0 t) 0 < η := hp
      rw [w₂ t (Or.inr (by linarith))]
      rw [w₂ t (Or.inr (by linarith))] at hp
      exact ⟨hmem t, hp⟩
    · rintro ⟨hp, hp'⟩
      obtain ⟨t, rfl⟩ := hcirc p hp
      have hp'' : Real.cos t < η := hp'
      exact ⟨⟨t, w₂ t (Or.inl (by linarith))⟩, hp'⟩
  · have hc' := abs_lt.1 hc
    ext p
    constructor
    · rintro ⟨⟨t, rfl⟩, hp⟩
      refine ⟨?_, hp⟩
      rcases le_or_gt (Real.cos t) 0 with ht | ht
      · exact ⟨t, (h5 t ht).symm⟩
      · have hp' : (k 0 t) 0 ≤ c := hp
        rw [h6 t ht.le] at hp' ⊢
        refine ⟨t, ?_⟩
        rw [w₁ t (Or.inl (by linarith)), w₂ t (Or.inr (by linarith))]
    · rintro ⟨⟨t, rfl⟩, hp⟩
      refine ⟨?_, hp⟩
      rcases le_or_gt (Real.cos t) 0 with ht | ht
      · exact ⟨t, h5 t ht⟩
      · have hp' : (k₁ 0 t) 0 ≤ c := hp
        have e₁ := w₁ t (Or.inl (by linarith))
        rw [e₁, h0] at hp'
        refine ⟨t, ?_⟩
        rw [h6 t ht.le, e₁, w₂ t (Or.inl (by linarith))]
  · have hc' := abs_lt.1 hc
    ext p
    constructor
    · rintro ⟨⟨t, rfl⟩, hp⟩
      refine ⟨?_, hp⟩
      rcases le_or_gt 0 (Real.cos t) with ht | ht
      · exact ⟨t, (h6 t ht).symm⟩
      · have hp' : c ≤ (k 0 t) 0 := hp
        rw [h5 t ht.le] at hp' ⊢
        refine ⟨t, ?_⟩
        rw [w₂ t (Or.inl (by linarith)), w₁ t (Or.inr (by linarith))]
    · rintro ⟨⟨t, rfl⟩, hp⟩
      refine ⟨?_, hp⟩
      rcases le_or_gt 0 (Real.cos t) with ht | ht
      · exact ⟨t, h6 t ht⟩
      · have hp' : c ≤ (k₂ 0 t) 0 := hp
        have e₂ := w₂ t (Or.inl (by linarith))
        rw [e₂, h0] at hp'
        refine ⟨t, ?_⟩
        rw [h5 t ht.le, e₂, w₁ t (Or.inl (by linarith))]

end Knot
