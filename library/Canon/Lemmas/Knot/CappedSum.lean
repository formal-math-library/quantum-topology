/-
Closed curves with a standard cap, and the connected sums they give.
-/
import Canon.Knot.ConnectedSum
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CapRepresentative
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Knot.StandardCap.Window

/-!
# Capped knots and their connected sums

A knot in `ℝ³` is right-capped (`Knot.IsRightCapped`) when, on the side `x ≥ 0` of the plane
`x = 0` and a little beyond, it is the right half of the round circle of the plane `z = 0`, with
the standard parametrization, and everything else lies in `x < 0`.  Left-capped
(`Knot.IsLeftCapped`) is the mirror notion.  Capped knots are the summands of sum positions:

* a right-capped knot, the round circle and the knot itself are in sum position
  (`Knot.IsRightCapped.isSumPosition`), which gives the unit law for every knot with a right-capped
  representative (`Knot.isConnectedSum_unknot_right_of_isRightCapped`);
* a right-capped knot and a left-capped knot are the summands of a sum position
  (`Knot.exists_isSumPosition_of_capped`), which gives a connected sum of any two knots with
  right-capped representatives (`Knot.exists_isConnectedSum_of_isRightCapped`).
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- The first coordinate of the standard parametrization of the plane circle. -/
theorem unknotCurve_apply_zero (t : ℝ) : unknotCurve t 0 = Real.cos t := rfl

/-- The second coordinate of the standard parametrization of the plane circle. -/
theorem unknotCurve_apply_one (t : ℝ) : unknotCurve t 1 = Real.sin t := rfl

/-- The plane circle itself is left-capped. -/
theorem isLeftCapped_unknotCurve : IsLeftCapped unknotCurve :=
  ⟨1, by norm_num, fun _ _ => rfl, fun _ ht => ht⟩

/-- A periodic curve that agrees with the plane circle on a parameter interval
`(-π/2 - ε, π/2 + ε)` and has negative first coordinate on `(π/2, 3π/2)` is right-capped. -/
theorem isRightCapped_of_forall_abs_lt {k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hper : Function.Periodic k (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε)
    (hcap : ∀ t, |t| < Real.pi / 2 + ε → k t = unknotCurve t)
    (hrest : ∀ t, Real.pi / 2 < t → t < 3 * Real.pi / 2 → (k t) 0 < 0) : IsRightCapped k :=
  exists_rightCap_of_forall_abs_lt hper hε hcap hrest

/-- A right-capped knot and a left-capped knot are the two summands of a sum position: the sum
follows the first knot where `cos t ≤ 0` and the second where `cos t > 0`; the two pieces fit
together smoothly because both knots run along the same circle near the parameters with
`cos t = 0`. -/
theorem exists_isSumPosition_of_capped
    (k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h₁ : IsRightCapped (k₁ 0)) (h₂ : IsLeftCapped (k₂ 0)) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, k 0 t = if Real.cos t ≤ 0 then k₁ 0 t else k₂ 0 t) ∧
        IsSumPosition (k₁ 0) (k₂ 0) (k 0) := by
  obtain ⟨c₁, hc₁, hcap₁', hrest₁⟩ := id h₁
  obtain ⟨c₂, hc₂, hcap₂', hrest₂⟩ := id h₂
  have hcap₁ : ∀ t, c₁ < Real.cos t → k₁ 0 t = unknotCurve t := hcap₁'
  have hcap₂ : ∀ t, Real.cos t < c₂ → k₂ 0 t = unknotCurve t := hcap₂'
  obtain ⟨g, hg⟩ : ∃ g : ℝ → EuclideanSpace ℝ (Fin 3),
      g = fun t => if Real.cos t ≤ 0 then k₁ 0 t else k₂ 0 t := ⟨_, rfl⟩
  have hg1 : ∀ t, Real.cos t ≤ 0 → g t = k₁ 0 t := fun t ht => by rw [hg]; exact if_pos ht
  have hg2 : ∀ t, 0 < Real.cos t → g t = k₂ 0 t := fun t ht => by
    rw [hg]; exact if_neg (not_le.2 ht)
  have hgm : ∀ t, c₁ < Real.cos t → Real.cos t < c₂ → g t = unknotCurve t := by
    intro t h1 h2
    rcases le_or_gt (Real.cos t) 0 with h | h
    · rw [hg1 t h, hcap₁ t h1]
    · rw [hg2 t h, hcap₂ t h2]
  -- local descriptions
  have hA : ∀ t, Real.cos t < 0 → g =ᶠ[𝓝 t] k₁ 0 := by
    intro t ht
    have hopen : IsOpen {s : ℝ | Real.cos s < 0} := isOpen_lt Real.continuous_cos continuous_const
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact hg1 s (le_of_lt hs)
  have hB : ∀ t, 0 < Real.cos t → g =ᶠ[𝓝 t] k₂ 0 := by
    intro t ht
    have hopen : IsOpen {s : ℝ | 0 < Real.cos s} := isOpen_lt continuous_const Real.continuous_cos
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact hg2 s hs
  have hM : ∀ t, Real.cos t = 0 → g =ᶠ[𝓝 t] unknotCurve := by
    intro t ht
    have hopen : IsOpen {s : ℝ | c₁ < Real.cos s ∧ Real.cos s < c₂} :=
      (isOpen_lt continuous_const Real.continuous_cos).inter
        (isOpen_lt Real.continuous_cos continuous_const)
    filter_upwards [hopen.mem_nhds (show c₁ < Real.cos t ∧ Real.cos t < c₂ by
      rw [ht]; exact ⟨hc₁, hc₂⟩)] with s hs
    exact hgm s hs.1 hs.2
  have hsmooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_trichotomy (Real.cos t) 0 with h | h | h
    · exact ((k₁.contDiff 0).contDiffAt).congr_of_eventuallyEq (hA t h)
    · exact (contDiff_unknotCurve.contDiffAt).congr_of_eventuallyEq (hM t h)
    · exact ((k₂.contDiff 0).contDiffAt).congr_of_eventuallyEq (hB t h)
  have hperiodic : Function.Periodic g (2 * Real.pi) := by
    intro t
    rw [hg]
    simp only [Real.cos_add_two_pi, k₁.periodic 0 t, k₂.periodic 0 t]
  have hderiv : ∀ t, deriv g t ≠ 0 := by
    intro t
    rcases lt_trichotomy (Real.cos t) 0 with h | h | h
    · rw [(hA t h).deriv_eq]
      exact k₁.deriv_ne_zero 0 t
    · rw [(hM t h).deriv_eq]
      exact deriv_unknotCurve_ne_zero t
    · rw [(hB t h).deriv_eq]
      exact k₂.deriv_ne_zero 0 t
  -- signs of the first coordinate
  have hx1 : ∀ t, Real.cos t ≤ 0 → (k₁ 0 t) 0 ≤ 0 := by
    intro t ht
    rcases lt_or_eq_of_le ht with h | h
    · exact (hrest₁ t h).le
    · rw [hcap₁ t (by rw [h]; exact hc₁), unknotCurve_apply_zero, h]
  have hinj : ∀ s t, g s = g t → ∃ j : ℤ, s - t = j * (2 * Real.pi) := by
    intro s t hst
    rcases le_or_gt (Real.cos s) 0 with hs | hs <;> rcases le_or_gt (Real.cos t) 0 with ht | ht
    · rw [hg1 s hs, hg1 t ht] at hst
      exact (k₁.injective hst).2
    · rw [hg1 s hs, hg2 t ht] at hst
      have h1 := hx1 s hs
      have h2 := hrest₂ t ht
      rw [hst] at h1
      linarith
    · rw [hg2 s hs, hg1 t ht] at hst
      have h1 := hx1 t ht
      have h2 := hrest₂ s hs
      rw [← hst] at h1
      linarith
    · rw [hg2 s hs, hg2 t ht] at hst
      exact (k₂.injective hst).2
  refine ⟨Link.ofContDiff (fun _ => g) (fun _ => hsmooth) (fun _ => hperiodic) (fun _ => hderiv)
    (fun i j s t h => ⟨Subsingleton.elim i j, hinj s t h⟩), fun t => congrFun hg t, h₁, h₂,
    fun t ht => ?_, fun t ht => hg1 t ht⟩
  show g t = k₂ 0 t
  rcases lt_or_eq_of_le ht with h | h
  · exact hg2 t h
  · rw [hgm t (by rw [← h]; exact hc₁) (by rw [← h]; exact hc₂), hcap₂ t (by rw [← h]; exact hc₂)]

/-- A knot with a right-capped representative also has a left-capped one: turn the knot by half
a turn about the third coordinate axis and shift the parameter by half a period. -/
theorem exists_isotopic_isLeftCapped
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsRightCapped (k 0)) :
    ∃ k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      k'.IsotopicB k ∧ IsLeftCapped (k' 0) := by
  exact ⟨k.swapSides, k.isotopic_swapSides, h.swap⟩

/-- The unit law for a knot with a right-capped representative: the knot is a connected sum of
itself and the trivial knot. -/
theorem isConnectedSum_unknot_right_of_isRightCapped
    {K k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hk : k.IsotopicB K) (h : IsRightCapped (k 0)) : IsConnectedSum K unknot K :=
  ⟨k, unknot, k, hk, Link.IsotopicB.refl unknot, hk, h.isSumPosition⟩

/-- Two knots with right-capped representatives have a connected sum. -/
theorem exists_isConnectedSum_of_isRightCapped
    {K₁ K₂ k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hk₁ : k₁.IsotopicB K₁) (h₁ : IsRightCapped (k₁ 0)) (hk₂ : k₂.IsotopicB K₂)
    (h₂ : IsRightCapped (k₂ 0)) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsConnectedSum K₁ K₂ K := by
  obtain ⟨k₂', hk₂', h₂'⟩ := exists_isotopic_isLeftCapped k₂ h₂
  obtain ⟨k, -, hk⟩ := exists_isSumPosition_of_capped k₁ k₂' h₁ h₂'
  exact ⟨k, k₁, k₂', k, hk₁, hk₂'.trans hk₂, Link.IsotopicB.refl k, hk⟩

end Knot
