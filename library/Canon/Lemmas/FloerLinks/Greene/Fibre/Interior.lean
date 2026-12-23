/-
Loops inside the open handlebody of the exterior of one tunnel.
-/
import Canon.Lemmas.FloerLinks.Greene.Fibre.Curves
import Canon.Lemmas.FloerLinks.Greene.Recognition.LinkingSides

/-!
# Loops inside the open handlebody

The open standard handlebody of genus two is path connected, so two closed curves inside it have
all integer combinations as closed curves inside it.

## Main results

* `FloerLinks.Greene.Fibre.isPathConnected_openSideTwo`: the open second side is connected.
* `FloerLinks.Greene.exists_loop_combination`: combinations of two loops.
-/

open Set Metric Manifold3 Manifold3.TunnelOne Surface.StandardModel
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Greene

/-- Two closed curves of a path connected space have combinations: closed curves on which every
circle map winds the combination of its windings. -/
theorem exists_loop_combination {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (c : Fin 2 → C(ℝ, X)) (hc : ∀ i, c i (2 * π) = c i 0) (n : Fin 2 → ℤ) :
    ∃ δ : C(ℝ, X), δ (2 * π) = δ 0 ∧ ∀ (φ : C(X, Circle)) (a : Fin 2 → ℤ),
      (∀ i, HasWinding (fun t => φ (c i t)) (a i)) →
        HasWinding (fun t => φ (δ t)) (n 0 * a 0 + n 1 * a 1) := by
  set x := c 0 0
  choose g hg using fun i => exists_class (c i) (hc i) x
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath (g 0 ^ n 0 * g 1 ^ n 1))
  refine ⟨⟨fun t => p.extend (t / (2 * π)), by fun_prop⟩, by
    simp [Real.two_pi_pos.ne'], fun φ a ha => ?_⟩
  refine (hasWinding_iff_fundamentalGroupEquiv (by fun_prop) (p.map φ.continuous) (fun s => ?_)
    _).2 ?_
  · show φ (p s) = φ (p.extend (2 * π * s / (2 * π)))
    rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne', Path.extend_extends']
  · show windingHom φ x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = _
    rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g 0 ^ n 0 * g 1 ^ n 1
      from hp, map_mul, map_zpow, map_zpow, (hg 0 φ (a 0)).1 (ha 0), (hg 1 φ (a 1)).1 (ha 1),
      ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, smul_eq_mul, smul_eq_mul]

end FloerLinks.Greene

namespace FloerLinks.Greene.Fibre

/-- A planar point. -/
private def flat (x y : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x, y, 0]

private theorem defect_flat_neg {x y : ℝ} (h : x ^ 2 + y ^ 2 < 1)
    (hl : 1 / 36 < (x + 1 / 2) ^ 2 + y ^ 2) (hr : 1 / 36 < (x - 1 / 2) ^ 2 + y ^ 2) :
    defect 2 (flat x y) < 0 := by
  have : 0 < profile 2 x y := by
    rw [profile_two_apply]
    exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  simpa [defect, flat] using this

/-- A point of a circle near the rim is joined to a fixed point. -/
private theorem joinedIn_rim {ρ x Y : ℝ} (hρ : 9 / 10 ≤ ρ ∧ ρ < 1) (h : x ^ 2 + Y ^ 2 = ρ ^ 2) :
    JoinedIn {p : EuclideanSpace ℝ (Fin 3) | defect 2 p < 0} (flat x Y) (flat 0 (9 / 10)) := by
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ : ℝ, ρ * Real.cos θ = x ∧ ρ * Real.sin θ = Y := by
    refine ⟨(⟨x, Y⟩ : ℂ).arg, ?_⟩
    have hn : ‖(⟨x, Y⟩ : ℂ)‖ = ρ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_sq (by linarith [hρ.1])]
    exact ⟨hn ▸ Complex.norm_mul_cos_arg _, hn ▸ Complex.norm_mul_sin_arg _⟩
  have hρsq : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
  have hsmall : (1 : ℝ) / 36 < (ρ - 1 / 2) ^ 2 := by nlinarith [hρ.1]
  have hcirc : ∀ t : ℝ, defect 2 (flat (ρ * Real.cos t) (ρ * Real.sin t)) < 0 := fun t => by
    have h0 : (ρ * Real.cos t) ^ 2 + (ρ * Real.sin t) ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq t
    have hc : |ρ * Real.cos t| ≤ ρ := by
      rw [abs_mul, abs_of_nonneg (by linarith [hρ.1])]
      exact mul_le_of_le_one_right (by linarith [hρ.1]) (Real.abs_cos_le_one t)
    obtain ⟨hc1, hc2⟩ := abs_le.1 hc
    exact defect_flat_neg (h0.trans_lt hρsq) (by linarith) (by linarith)
  have hcont : Continuous fun t : ℝ => flat (ρ * Real.cos t) (ρ * Real.sin t) := by
    unfold flat
    fun_prop
  refine (((isPathConnected_range hcont).joinedIn _ ⟨θ, by simp only [hθ, hθ']⟩ _
    ⟨π / 2, by simp⟩).mono (range_subset_iff.2 hcirc)).trans
      (y := flat 0 ρ) ?_
  refine JoinedIn.of_segment_subset ?_
  rw [segment_eq_image]
  rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
  have e : (1 - s) • flat 0 ρ + s • flat 0 (9 / 10) = flat 0 ((1 - s) * ρ + s * (9 / 10)) := by
    ext i
    fin_cases i <;> simp [flat]
  set v := (1 - s) * ρ + s * (9 / 10) with hv
  have hv0 : 9 / 10 ≤ v := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hρ.1)]
  have hv1 : v < 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hρ.2.le)]
  show defect 2 ((1 - s) • flat 0 ρ + s • flat 0 (9 / 10)) < 0
  rw [e]
  exact defect_flat_neg (by nlinarith) (by nlinarith) (by nlinarith)

/-- The open standard handlebody of genus two is path connected. -/
theorem isPathConnected_defect_neg :
    IsPathConnected {q : EuclideanSpace ℝ (Fin 3) | defect 2 q < 0} := by
  refine ⟨flat 0 (9 / 10), defect_flat_neg (by norm_num) (by norm_num) (by norm_num),
    fun {q} hq => ?_⟩
  set x := q 0
  set y := q 1
  have hP : q 2 ^ 2 < profile 2 x y := sub_neg.1 hq
  obtain ⟨hu, hholes⟩ := profile_nonneg_iff.1 ((sq_nonneg _).trans hP.le)
  have hP0 : 0 < profile 2 x y := lt_of_le_of_lt (sq_nonneg _) hP
  rw [profile_two_apply] at hP0
  have hu' : x ^ 2 + y ^ 2 < 1 := by
    rcases hu.lt_or_eq with h | h
    · linarith
    · rw [← h, zero_mul] at hP0
      exact absurd hP0 (lt_irrefl 0)
  have hl : 1 / 36 < (x + 1 / 2) ^ 2 + y ^ 2 := by
    have := hholes 0
    norm_num [hole] at this
    rcases this.lt_or_eq with h | h
    · linarith
    · rw [show (x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36 = 0 by linarith] at hP0
      simp at hP0
  have hr : 1 / 36 < (x - 1 / 2) ^ 2 + y ^ 2 := by
    have := hholes 1
    norm_num [hole] at this
    rcases this.lt_or_eq with h | h
    · linarith
    · rw [show (x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36 = 0 by linarith] at hP0
      simp at hP0
  -- down to the plane
  have h1 : JoinedIn {p : EuclideanSpace ℝ (Fin 3) | defect 2 p < 0} q (flat x y) := by
    refine JoinedIn.of_segment_subset ?_
    rw [segment_eq_image]
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have : ((1 - s) * q 2) ^ 2 ≤ q 2 ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    show defect 2 _ < 0
    simp [defect, flat, x, y] at hP ⊢
    convert! lt_of_le_of_lt this hP using 2 <;> ring
  -- up or down to a circle near the rim
  set ρ := max (√(x ^ 2 + y ^ 2)) (9 / 10)
  have hρ9 : 9 / 10 ≤ ρ := le_max_right _ _
  have hρ1 : ρ < 1 := max_lt ((Real.sqrt_lt' one_pos).2 (by linarith)) (by norm_num)
  have hρr : x ^ 2 + y ^ 2 ≤ ρ ^ 2 :=
    (Real.sqrt_le_left (by linarith)).1 (le_max_left _ _)
  set Y := if 0 ≤ y then √(ρ ^ 2 - x ^ 2) else -√(ρ ^ 2 - x ^ 2) with hY
  have hYsq : Y ^ 2 = ρ ^ 2 - x ^ 2 := by
    have : 0 ≤ ρ ^ 2 - x ^ 2 := by nlinarith
    rw [hY]
    split_ifs <;> simp [Real.sq_sqrt this]
  have hyY : 0 ≤ y * Y := by
    rw [hY]
    split_ifs with h
    · positivity
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (neg_nonpos.2 (Real.sqrt_nonneg _))
  have h2 : JoinedIn {p : EuclideanSpace ℝ (Fin 3) | defect 2 p < 0} (flat x y) (flat x Y) := by
    refine JoinedIn.of_segment_subset ?_
    rw [segment_eq_image]
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have e : (1 - s) • flat x y + s • flat x Y = flat x ((1 - s) * y + s * Y) := by
      ext i
      fin_cases i <;> simp [flat]
      ring
    show defect 2 ((1 - s) • flat x y + s • flat x Y) < 0
    rw [e]
    have hYy : y ^ 2 ≤ Y ^ 2 := by linarith
    have hyY' : y ^ 2 ≤ y * Y := by
      nlinarith [sq_nonneg (y * Y - y ^ 2), mul_nonneg (sq_nonneg y) (sub_nonneg.2 hYy)]
    have hup : ((1 - s) * y + s * Y) ^ 2 ≤ Y ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) (sq_nonneg (y - Y))]
    have hlow : y ^ 2 ≤ ((1 - s) * y + s * Y) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) (sub_nonneg.2 hyY'),
        mul_nonneg (mul_nonneg hs0 hs0) (sub_nonneg.2 hYy)]
    exact defect_flat_neg (by nlinarith) (by linarith) (by linarith)
  refine ((h1.trans h2).trans (joinedIn_rim ⟨hρ9, hρ1⟩ (show x ^ 2 + Y ^ 2 = ρ ^ 2 by
    linarith))).symm

/-- The image of the open handlebody: the points of the second side off the first. -/
def openSideTwo : Set Knot.SphereTunnel.S3 :=
  exteriorMap '' {q | defect 2 q < 0}

/-- The open second side is path connected. -/
theorem isPathConnected_openSideTwo : IsPathConnected openSideTwo :=
  isPathConnected_defect_neg.image' fun _ hq =>
    (isLocalDiffeomorphAt_exteriorMap (smoothHandlebody_subset_exteriorDomain
      (by rw [smoothHandlebody_eq]; exact (mem_ofPred_eq ▸ hq).le))).contMDiffAt.continuousAt
      |>.continuousWithinAt

/-- The open second side lies in the second side. -/
theorem openSideTwo_subset : openSideTwo ⊆ sideTwo :=
  (image_mono fun q (hq : defect 2 q < 0) => by
    rw [smoothHandlebody_eq]; exact hq.le).trans exteriorMap_image.subset

/-- The open second side is the second side without the first. -/
theorem mem_openSideTwo_iff {y : Knot.SphereTunnel.S3} :
    y ∈ openSideTwo ↔ y ∈ sideTwo ∧ y ∉ sideOne := by
  have hdom : ∀ {q}, defect 2 q ≤ 0 → q ∈ exteriorDomain := fun h =>
    smoothHandlebody_subset_exteriorDomain (by rw [smoothHandlebody_eq]; exact h)
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨openSideTwo_subset ⟨q, hq, rfl⟩, fun h =>
      ((exteriorMap_mem_sides (hdom (show defect 2 q ≤ 0 from hq.le))).2.1 h).not_gt hq⟩
  · rintro ⟨h2, h1⟩
    rw [← exteriorMap_image] at h2
    obtain ⟨q, hq, rfl⟩ := h2
    refine ⟨q, not_le.1 fun h => h1 ((exteriorMap_mem_sides ?_).2.2 h), rfl⟩
    exact smoothHandlebody_subset_exteriorDomain hq

end FloerLinks.Greene.Fibre

end
