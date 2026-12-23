/-
Two arcs of the open disc with the same ends are isotopic relative to their ends.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.Jordan.ArcAccess
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.Straighten

/-!
# Isotopic arcs

Two arcs of the open unit disc with the same end points are carried onto one another by an
isotopy of the plane which fixes the two end points and every point outside the disc.  Each arc
is prolonged to a crosscut of the disc from `-1` to `1`, so a homeomorphism which fixes the
points outside the disc carries it onto an interval of the real diameter and hence one arc onto
the other.  The Alexander trick about the first end point gives an isotopy, and the winding of
the track of the second end point about the first is undone by twists near the circle.

## Main statements

* `Jordan.IsArc.exists_homeomorph_eq_segment`: an arc of the disc is a segment of the diameter
  up to a homeomorphism fixed outside the disc.
* `Jordan.exists_isotopy_arc`: the isotopy.
-/

open Set Metric Filter
open scoped Topology Real

noncomputable section

namespace Jordan

/-- A point of the unit circle is accessible by an arc from the part of the disc off a closed
set which does not contain it. -/
theorem exists_isArc_radial {K : Set ℂ} (hK : IsClosed K) {q : ℂ} (hq : ‖q‖ = 1)
    (hqK : q ∉ K) :
    ∃ x ∈ ball (0 : ℂ) 1 \ K, ∃ A, IsArc A x q ∧ A ⊆ ball 0 1 \ K ∪ {q} := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl q hqK
  set ε := min (r / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hεr : ε ≤ r / 2 := min_le_left _ _
  set x : ℂ := ((1 - ε : ℝ) : ℂ) * q
  have hxq : x ≠ q := by
    intro h
    have := congrArg (‖·‖) h
    simp only [x, norm_mul, Complex.norm_real, hq, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε)] at this
    linarith
  have hseg : ∀ z ∈ segment ℝ x q, z = q ∨ z ∈ ball (0 : ℂ) 1 \ K := by
    intro z hz
    rw [segment_eq_image] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
    · left; simp
    right
    have he : (1 - θ) • x + θ • q = ((1 - (1 - θ) * ε : ℝ) : ℂ) * q := by
      simp only [x, Complex.real_smul]
      push_cast
      ring
    simp only
    rw [he]
    have h0 : 0 < (1 - θ) * ε := mul_pos (by linarith) hε
    have h1 : (1 - θ) * ε ≤ ε := mul_le_of_le_one_left hε.le (by linarith [hθ.1])
    refine ⟨?_, hball ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hq, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [mem_ball, dist_eq_norm, show ((1 - (1 - θ) * ε : ℝ) : ℂ) * q - q =
        ((-((1 - θ) * ε) : ℝ) : ℂ) * q by push_cast; ring, norm_mul, Complex.norm_real, hq,
        mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos h0]
      linarith
  exact ⟨x, (hseg x (left_mem_segment ℝ x q)).resolve_left hxq, segment ℝ x q,
    isArc_segment hxq, fun z hz => (hseg z hz).elim (fun h => Or.inr h) Or.inl⟩

/-- An arc which meets the closed disc's boundary in at most one point is extended at a start
point inside the disc by a second arc to a point of the circle which it does not contain. -/
theorem IsArc.exists_isArc_to_sphere {α : Set ℂ} {a b q : ℂ} (hα : IsArc α a b)
    (ha : ‖a‖ < 1) (hsub : (α ∩ sphere (0 : ℂ) 1).Subsingleton) (hq : ‖q‖ = 1) (hqα : q ∉ α) :
    ∃ C, IsArc C q a ∧ C ⊆ ball 0 1 \ α ∪ {q, a} ∧ C ∩ α = {a} := by
  have hW : IsOpen (ball (0 : ℂ) 1 \ α) := isOpen_ball.sdiff hα.isClosed
  obtain ⟨x, hx, A, hA, hAsub⟩ := hα.exists_isArc_compl (sub_pos.2 ha)
  have hball : ball a (1 - ‖a‖) ⊆ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' z a]
  have hAW : A ⊆ ball (0 : ℂ) 1 \ α ∪ {a} := fun z hz =>
    (hAsub hz).1.elim (fun h => Or.inl ⟨hball (hAsub hz).2, h⟩) Or.inr
  obtain ⟨C, hC, hCsub⟩ := exists_isArc_subset_union_pair hW (hα.isPreconnected_ball_diff hsub)
    (p := q) (q := a) (fun h => by rw [h] at hq; linarith)
    (fun h => absurd (mem_ball_zero_iff.1 h.1) (by linarith))
    (exists_isArc_radial hα.isClosed hq hqα)
    ⟨x, ⟨hball (hAsub hA.left_mem).2, hx⟩, A, hA, hAW⟩
  refine ⟨C, hC, hCsub, Subset.antisymm (fun z hz => ?_)
    (singleton_subset_iff.2 ⟨hC.right_mem, hα.left_mem⟩)⟩
  rcases hCsub hz.1 with h | rfl | h
  · exact absurd hz.2 h.2
  · exact absurd hz.2 hqα
  · exact h

/-- An arc of the open disc is carried onto a segment of the real diameter, in the direction of
the axis, by a homeomorphism of the plane which moves no point outside the disc. -/
theorem IsArc.exists_homeomorph_eq_segment {α : Set ℂ} {a b : ℂ} (hα : IsArc α a b)
    (hball : α ⊆ ball 0 1) :
    ∃ (g : ℂ ≃ₜ ℂ) (s t : ℝ), -1 < s ∧ s < t ∧ t < 1 ∧ (∀ z, z ∉ ball (0 : ℂ) 1 → g z = z) ∧
      g a = s ∧ g b = t ∧ g '' α = (fun u : ℝ => (u : ℂ)) '' Icc s t := by
  have hsph : ∀ z : ℂ, z ∈ sphere (0 : ℂ) 1 → z ∉ ball (0 : ℂ) 1 := fun z hz hb =>
    (mem_ball.1 hb).ne (mem_sphere.1 hz)
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.1 (hball hα.left_mem)
  have hb : ‖b‖ < 1 := mem_ball_zero_iff.1 (hball hα.right_mem)
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hm1 : ‖(-1 : ℂ)‖ = 1 := by simp
  obtain ⟨C₀, hC₀, hC₀sub, hC₀α⟩ := hα.exists_isArc_to_sphere ha
    (fun z hz => absurd (hball hz.1) (hsph z hz.2)) hm1
    (fun h => hsph _ (mem_sphere_zero_iff_norm.2 hm1) (hball h))
  have hA := hC₀.union hα hC₀α
  have hA1 : ∀ z ∈ C₀ ∪ α, z ∈ sphere (0 : ℂ) 1 → z = -1 := by
    rintro z (hz | hz) hs
    · rcases hC₀sub hz with h | rfl | h
      · exact absurd h.1 (hsph z hs)
      · rfl
      · rw [h] at hs
        exact absurd (mem_sphere_zero_iff_norm.1 hs) ha.ne
    · exact absurd (hball hz) (hsph z hs)
  obtain ⟨C₁, hC₁, hC₁sub, hC₁A⟩ := hA.symm.exists_isArc_to_sphere hb
    (fun z hz w hw => (hA1 z hz.1 hz.2).trans (hA1 w hw.1 hw.2).symm) h1
    (fun h => by
      have := hA1 1 h (mem_sphere_zero_iff_norm.2 h1)
      norm_num [Complex.ext_iff] at this)
  have hL := hA.union hC₁.symm (by rw [inter_comm]; exact hC₁A)
  obtain ⟨g, hg, hgL⟩ := exists_homeomorph_crosscut_of_convex (convex_closedBall (0 : ℂ) 1)
    (isCompact_closedBall _ _) hL
    (show IsArc ((fun u : ℝ => (u : ℂ)) '' Icc (-1) 1) (-1) 1 by
      simpa using isArc_ofReal_Icc one_pos)
    (by simp [frontier_closedBall (0 : ℂ) one_ne_zero])
    (by simp [frontier_closedBall (0 : ℂ) one_ne_zero])
    (by
      rw [interior_closedBall (0 : ℂ) one_ne_zero]
      rintro z ((hz | hz) | hz)
      · rcases hC₀sub hz with h | rfl | h
        · exact Or.inl h.1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (h ▸ mem_ball_zero_iff.2 ha)
      · exact Or.inl (hball hz)
      · rcases hC₁sub hz with h | rfl | h
        · exact Or.inl h.1
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (h ▸ mem_ball_zero_iff.2 hb))
    (by
      rw [interior_closedBall (0 : ℂ) one_ne_zero]
      rintro _ ⟨u, hu, rfl⟩
      rcases eq_or_lt_of_le hu.1 with rfl | h
      · exact Or.inr (Or.inl (by simp))
      rcases eq_or_lt_of_le hu.2 with rfl | h'
      · exact Or.inr (Or.inr (by simp))
      exact Or.inl (mem_ball_zero_iff.2 (by simpa [abs_lt] using ⟨h, h'⟩)))
  rw [interior_closedBall (0 : ℂ) one_ne_zero] at hg
  -- the images of the three arcs in the diameter
  have himg : ∀ {A : Set ℂ} {p q : ℂ}, IsArc A p q → A ⊆ (C₀ ∪ α) ∪ C₁ → ∀ {s t : ℝ}, g p = s →
      g q = t → s ≤ t → g '' A = (fun u : ℝ => (u : ℂ)) '' Icc s t := by
    intro A p q hA hAL s t hs ht hst
    have hseg : IsArc ((fun u : ℝ => (u : ℂ)) '' Icc s t) (s : ℂ) (t : ℂ) :=
      IsArc.of_Icc (lt_of_le_of_ne hst fun e => hA.ne (g.injective (by rw [hs, ht, e])))
        Complex.continuous_ofReal.continuousOn Complex.ofReal_injective.injOn
    have hgA : IsArc (g '' A) (s : ℂ) (t : ℂ) :=
      hs ▸ ht ▸ hA.image g.continuous.continuousOn g.injective.injOn
    refine (hseg.eq_of_subset hgA ?_).symm
    have hsub : g '' A ⊆ (fun u : ℝ => (u : ℂ)) '' Icc (-1) 1 := by
      rw [← hgL]
      exact image_mono hAL
    have hre : (Complex.re '' (g '' A)).OrdConnected :=
      (hgA.isPreconnected.image _ Complex.continuous_re.continuousOn).ordConnected
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, hz, e⟩ := hre.out ⟨_, hgA.left_mem, by simp⟩ ⟨_, hgA.right_mem, by simp⟩ hu
    obtain ⟨v, -, rfl⟩ := hsub hz
    rw [Complex.ofReal_re] at e
    exact e ▸ hz
  obtain ⟨s, hs, hsa⟩ : g a ∈ (fun u : ℝ => (u : ℂ)) '' Icc (-1) 1 :=
    hgL ▸ mem_image_of_mem g (Or.inl (Or.inr hα.left_mem))
  obtain ⟨t, ht, htb⟩ : g b ∈ (fun u : ℝ => (u : ℂ)) '' Icc (-1) 1 :=
    hgL ▸ mem_image_of_mem g (Or.inl (Or.inr hα.right_mem))
  have hgm : g (-1) = ((-1 : ℝ) : ℂ) := by
    rw [hg _ (hsph _ (mem_sphere_zero_iff_norm.2 hm1))]
    simp
  have hgball : ∀ z ∈ ball (0 : ℂ) 1, g z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    by_contra h
    rw [g.injective (hg _ h)] at h
    exact h hz
  have hs' : |s| < 1 := by
    have := hgball a (hball hα.left_mem)
    rw [← hsa] at this
    simpa using this
  have ht' : |t| < 1 := by
    have := hgball b (hball hα.right_mem)
    rw [← htb] at this
    simpa using this
  have hst : s ≠ t := fun e => hα.ne (g.injective (by rw [← hsa, ← htb, e]))
  refine ⟨g, s, t, (abs_lt.1 hs').1, lt_of_le_of_ne (le_of_not_gt fun hts => ?_) hst,
    (abs_lt.1 ht').2, hg, hsa.symm, htb.symm, himg hα
      (fun z hz => Or.inl (Or.inr hz)) hsa.symm htb.symm (le_of_not_gt fun hts => ?_)⟩
  all_goals
    have h0 := himg hC₀ (fun z hz => Or.inl (Or.inl hz)) hgm hsa.symm hs.1
    obtain ⟨z, hz, e⟩ : g b ∈ g '' C₀ := by
      rw [h0, ← htb]
      exact mem_image_of_mem _ ⟨ht.1, hts.le⟩
    have := g.injective e
    subst this
    have hmem : z ∈ C₀ ∩ α := ⟨hz, hα.right_mem⟩
    rw [hC₀α] at hmem
    exact hα.ne hmem.symm

/-- The map which moves the origin to `a` along the radii of the cone over the unit circle. -/
private theorem exists_cone {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ K : ℂ ≃ₜ ℂ, K 0 = a ∧ (∀ z, z ∉ ball (0 : ℂ) 1 → K z = z) ∧
      ∀ z, K z = z + (max (1 - ‖z‖) 0) • a := by
  have hL : LipschitzWith ⟨‖a‖, norm_nonneg a⟩ fun z : ℂ => (max (1 - ‖z‖) 0) • a := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
    calc |max (1 - ‖z‖) 0 - max (1 - ‖w‖) 0| ≤ |(1 - ‖z‖) - (1 - ‖w‖)| :=
          abs_max_sub_max_le_abs _ _ _
      _ ≤ dist z w := by
          rw [show (1 - ‖z‖) - (1 - ‖w‖) = ‖w‖ - ‖z‖ by ring, dist_eq_norm, norm_sub_rev]
          exact abs_norm_sub_norm_le w z
  refine ⟨LipschitzPerturbation.homeomorph _ hL (by exact_mod_cast ha), ?_, fun z hz => ?_,
    fun z => rfl⟩
  · show (0 : ℂ) + max (1 - ‖(0 : ℂ)‖) 0 • a = a
    simp
  · show z + max (1 - ‖z‖) 0 • a = z
    rw [mem_ball_zero_iff, not_lt] at hz
    rw [max_eq_right (by linarith), zero_smul, add_zero]

/-- The map which multiplies the distance from the origin, inside the unit circle, by the
projective change of `[0, 1]` with the ratio `c` at the origin. -/
private def radial (c : ℝ) (z : ℂ) : ℂ :=
  (c / (1 + (c - 1) * min ‖z‖ 1)) • z

private theorem radial_den_pos {c : ℝ} (hc : 0 < c) (z : ℂ) :
    0 < 1 + (c - 1) * min ‖z‖ 1 := by
  have h0 : 0 ≤ min ‖z‖ 1 := le_min (norm_nonneg z) zero_le_one
  have h1 : min ‖z‖ 1 ≤ 1 := min_le_right _ _
  rcases le_or_gt 1 c with h | h
  · nlinarith
  · nlinarith

private theorem radial_of_one_le {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    radial c z = z := by
  simp [radial, min_eq_right hz, hc.ne']

private theorem norm_radial {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖radial c z‖ = c * ‖z‖ / (1 + (c - 1) * ‖z‖) := by
  have h := radial_den_pos hc z
  rw [min_eq_left hz] at h
  simp only [radial, norm_smul, min_eq_left hz, Real.norm_eq_abs, abs_of_pos (div_pos hc h)]
  ring

private theorem radial_inv {c : ℝ} (hc : 0 < c) (z : ℂ) : radial c⁻¹ (radial c z) = z := by
  rcases le_or_gt 1 ‖z‖ with hz | hz
  · rw [radial_of_one_le hc hz, radial_of_one_le (inv_pos.2 hc) hz]
  have h := radial_den_pos hc z
  rw [min_eq_left hz.le] at h
  have hn : ‖radial c z‖ ≤ 1 := by
    rw [norm_radial hc hz.le, div_le_one h]
    nlinarith
  show (c⁻¹ / (1 + (c⁻¹ - 1) * min ‖radial c z‖ 1)) • radial c z = z
  rw [min_eq_left hn, norm_radial hc hz.le]
  simp only [radial, min_eq_left hz.le, smul_smul]
  refine (congrArg (fun r : ℝ => r • z) ?_).trans (one_smul ℝ z)
  have e : 1 + (c⁻¹ - 1) * (c * ‖z‖ / (1 + (c - 1) * ‖z‖)) = (1 + (c - 1) * ‖z‖)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h.ne']
    linear_combination ‖z‖ * inv_mul_cancel₀ hc.ne'
  rw [e, div_inv_eq_mul, mul_assoc, mul_div_cancel₀ _ h.ne', inv_mul_cancel₀ hc.ne']

/-- The homeomorphisms which carry one segment of the diameter onto another. -/
private theorem exists_shift {s t s' t' : ℝ} (hs : -1 < s) (hst : s < t) (ht : t < 1)
    (hs' : -1 < s') (hst' : s' < t') (ht' : t' < 1) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball (0 : ℂ) 1 → g z = z) ∧ g s = s' ∧ g t = t' ∧
      g '' ((fun u : ℝ => (u : ℂ)) '' Icc s t) = (fun u : ℝ => (u : ℂ)) '' Icc s' t' := by
  -- the normal form: `0` and `1 / 2`
  have key : ∀ s t : ℝ, -1 < s → s < t → t < 1 → ∃ N : ℂ ≃ₜ ℂ,
      (∀ z, z ∉ ball (0 : ℂ) 1 → N z = z) ∧ N (0 : ℂ) = s ∧ N ((1 / 2 : ℝ) : ℂ) = t ∧
      (∀ u : ℝ, (N u).im = 0) := by
    intro s t hs hst ht
    have hs1 : ‖(s : ℂ)‖ < 1 := by simpa [abs_lt] using ⟨hs, hst.trans ht⟩
    obtain ⟨K, hK0, hKout, hK⟩ := exists_cone hs1
    have hKre : ∀ u : ℝ, K (u : ℂ) = ((u + max (1 - |u|) 0 * s : ℝ) : ℂ) := fun u => by
      rw [hK, Complex.norm_real, Real.norm_eq_abs]
      simp [Complex.real_smul]
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 1 by norm_num)
      (f := fun u : ℝ => u + max (1 - |u|) 0 * s) (by fun_prop)
      (show t ∈ Ioo _ _ by simpa using And.intro (hs.trans hst) ht)
    simp only at hτe
    have hKτ : K (τ : ℂ) = t := by rw [hKre, hτe]
    have hτ0 : 0 < τ := by
      by_contra h
      push Not at h
      rw [abs_of_nonpos h, max_eq_left (by linarith [hτ.1])] at hτe
      nlinarith [hτ.1]
    set c := τ / (1 - τ)
    have hc : 0 < c := div_pos hτ0 (sub_pos.2 hτ.2)
    let ρ : ℂ ≃ₜ ℂ :=
      { toFun := radial c
        invFun := radial c⁻¹
        left_inv := radial_inv hc
        right_inv := fun z => by simpa using radial_inv (inv_pos.2 hc) z
        continuous_toFun := (continuous_const.div (by fun_prop)
          fun z => (radial_den_pos hc z).ne').smul continuous_id
        continuous_invFun := (continuous_const.div (by fun_prop)
          fun z => (radial_den_pos (inv_pos.2 hc) z).ne').smul continuous_id }
    refine ⟨ρ.trans K, fun z hz => ?_, ?_, ?_, fun u => ?_⟩
    · show K (radial c z) = z
      rw [radial_of_one_le hc (by simpa using hz), hKout z hz]
    · show K (radial c 0) = s
      simpa [radial] using hK0
    · show K (radial c _) = t
      rw [← hKτ]
      congr 1
      simp only [radial, Complex.real_smul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul]
      congr 1
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), min_eq_left (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      have : 1 - τ ≠ 0 := (sub_pos.2 hτ.2).ne'
      simp only [c]
      field_simp
      ring
    · show (K (radial c u)).im = 0
      rw [show radial c (u : ℂ) = ((c / (1 + (c - 1) * min ‖(u : ℂ)‖ 1) * u : ℝ) : ℂ) by
        simp [radial, Complex.real_smul], hKre, Complex.ofReal_im]
  obtain ⟨N, hN, hN0, hN1, hNre⟩ := key s t hs hst ht
  obtain ⟨M, hM, hM0, hM1, hMre⟩ := key s' t' hs' hst' ht'
  have himg : ∀ (N : ℂ ≃ₜ ℂ) (s t : ℝ), -1 < s → t < 1 → (∀ z, z ∉ ball (0 : ℂ) 1 → N z = z) →
      N (0 : ℂ) = s → N ((1 / 2 : ℝ) : ℂ) = t → (∀ u : ℝ, (N u).im = 0) →
      N '' ((fun u : ℝ => (u : ℂ)) '' Icc 0 (1 / 2)) = (fun u : ℝ => (u : ℂ)) '' Icc s t := by
    intro N s t hs ht hN hN0 hN1 hre
    let f : ℝ → ℝ := fun u => (N u).re
    have hf : ∀ u : ℝ, N u = f u := fun u => Complex.ext rfl (by rw [hre u, Complex.ofReal_im])
    have hfc : Continuous f := Complex.continuous_re.comp (N.continuous.comp (by fun_prop))
    have hfi : Function.Injective f := fun u v h =>
      Complex.ofReal_injective (N.injective (by rw [hf u, hf v, h]))
    have h1 : f 1 = 1 := by simp [f, hN 1 (by simp)]
    have hm1 : f (-1) = -1 := by simp [f, hN (-1) (by simp)]
    have hmono : StrictMono f := (hfc.strictMono_of_inj hfi).resolve_right fun ha => by
      have := ha (show (-1 : ℝ) < 1 by norm_num)
      rw [h1, hm1] at this
      norm_num at this
    have hf0 : f 0 = s := by simp [f, hN0]
    have hf2 : f (1 / 2) = t := by simp only [f, hN1, Complex.ofReal_re]
    rw [image_image, image_congr fun u _ => hf u, ← image_image (fun u : ℝ => (u : ℂ)) f]
    congr 1
    rw [← hf0, ← hf2]
    exact Subset.antisymm hmono.monotone.image_Icc_subset
      (intermediate_value_Icc (by norm_num) hfc.continuousOn)
  refine ⟨N.symm.trans M, fun z hz => ?_, ?_, ?_, ?_⟩
  · show M (N.symm z) = z
    rw [show N.symm z = z by rw [N.symm_apply_eq, hN z hz], hM z hz]
  · show M (N.symm s) = s'
    rw [← hN0, N.symm_apply_apply, hM0]
  · show M (N.symm t) = t'
    rw [← hN1, N.symm_apply_apply, hM1]
  · show (fun z => M (N.symm z)) '' _ = _
    rw [← himg N s t hs ht hN hN0 hN1 hNre, image_image, ← himg M s' t' hs' ht' hM hM0 hM1 hMre]
    exact image_congr fun z _ => by simp

/-- An isotopy which starts at the identity, fixes the origin and the points outside the disc
and ends at a given homeomorphism with these properties. -/
private theorem exists_alexander (g : ℂ ≃ₜ ℂ) (hg : ∀ z, z ∉ ball (0 : ℂ) 1 → g z = z)
    (hg0 : g 0 = 0) :
    ∃ F : ℝ → ℂ → ℂ, Continuous (fun p : ℝ × ℂ => F p.1 p.2) ∧
      (∀ t, Function.Injective (F t)) ∧ (∀ z, F 0 z = z) ∧ (∀ z, F 1 z = g z) ∧
      (∀ t, F t 0 = 0) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, z ∉ ball (0 : ℂ) 1 → F t z = z := by
  have hb : ∀ y : ℂ, ‖g y - y‖ ≤ 2 := by
    intro y
    by_cases hy : y ∈ ball (0 : ℂ) 1
    · have hgy : g y ∈ ball (0 : ℂ) 1 := by
        by_contra h
        rw [g.injective (hg _ h)] at h
        exact h hy
      rw [mem_ball_zero_iff] at hy hgy
      linarith [norm_sub_le (g y) y]
    · simp [hg y hy]
  let F : ℝ → ℂ → ℂ := fun t z => z + t • (g (t⁻¹ • z) - t⁻¹ • z)
  have hne : ∀ {t : ℝ}, t ≠ 0 → ∀ z, F t z = t • g (t⁻¹ • z) := by
    intro t ht z
    simp only [F, smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
  refine ⟨F, ?_, fun t => ?_, fun z => by simp [F], fun z => by simp [F], fun t => by
    simp [F, hg0], fun t ht z hz => ?_⟩
  · refine continuous_snd.add ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    rcases eq_or_ne t₀ 0 with rfl | ht
    · rw [ContinuousAt, zero_smul]
      exact Filter.Tendsto.zero_smul_isBoundedUnder_le (continuous_fst.tendsto' _ _ rfl)
        (isBoundedUnder_of ⟨2, fun q => hb _⟩)
    · have hc : ContinuousAt (fun q : ℝ × ℂ => q.1⁻¹ • q.2) (t₀, x₀) :=
        (continuousAt_fst.inv₀ ht).smul continuousAt_snd
      exact continuousAt_fst.smul ((g.continuous.continuousAt.comp hc).sub hc)
  · rcases eq_or_ne t 0 with rfl | ht
    · intro z w h
      simpa [F] using h
    · intro z w h
      simp only [hne ht] at h
      exact smul_right_injective ℂ (inv_ne_zero ht) (g.injective (smul_right_injective ℂ ht h))
  · rcases eq_or_lt_of_le ht.1 with rfl | h0
    · simp [F]
    rw [hne h0.ne', hg, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    rw [mem_ball_zero_iff, not_lt] at hz ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
    have := (one_le_inv₀ h0).2 ht.2
    nlinarith

/-- A family of maps of the plane which fix the origin and the points outside the disc, moves
a path `p` of the disc without the origin which starts at `b` to the point `b`, and at the end,
if the path also ends at `b`, fixes the disc of a given radius. -/
private theorem exists_correction {b : ℂ} {R : ℝ} (hR : R < 1) (hb : ‖b‖ ≤ R) {p : ℝ → ℂ}
    (hp : ContinuousOn p (Icc 0 1)) (hp0 : ∀ t ∈ Icc (0 : ℝ) 1, p t ≠ 0)
    (hp1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖p t‖ < 1) (hs : p 0 = b) (he : p 1 = b) :
    ∃ U : ℝ → ℂ → ℂ, ContinuousOn (fun q : ℝ × ℂ => U q.1 q.2) (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (U t) ∧ U t 0 = 0 ∧ U t (p t) = b ∧
        ∀ z, z ∉ ball (0 : ℂ) 1 → U t z = z) ∧
      (∀ z, U 0 z = z) ∧ ∀ z, ‖z‖ ≤ R → U 1 z = z := by
  have hb0 : b ≠ 0 := hs ▸ hp0 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨l, hl, hle⟩ := ContinuousLog.hasLogOn_of_isCompact_convex isCompact_Icc (convex_Icc _ _)
    hp hp0
  let θ : ℝ → ℝ := fun t => (l t).im - (l 0).im
  let c : ℝ → ℝ := fun t => ‖b‖ * (1 - ‖p t‖) / (‖p t‖ * (1 - ‖b‖))
  let χ : ℝ → ℝ := fun r => max 0 (min 1 ((1 - r) / (1 - R)))
  let τ : ℝ → ℂ → ℂ := fun a z => z * Complex.exp (((a * χ ‖z‖ : ℝ) : ℂ) * Complex.I)
  have hb1 : ‖b‖ < 1 := hb.trans_lt hR
  have hb0' : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, 0 < c t := fun t ht => div_pos
    (mul_pos hb0' (sub_pos.2 (hp1 t ht)))
    (mul_pos (norm_pos_iff.2 (hp0 t ht)) (sub_pos.2 hb1))
  have hτn : ∀ a z, ‖τ a z‖ = ‖z‖ := fun a z => by
    simp only [τ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hττ : ∀ a z, τ (-a) (τ a z) = z := by
    intro a z
    show τ a z * Complex.exp (((-a * χ ‖τ a z‖ : ℝ) : ℂ) * Complex.I) = z
    rw [hτn]
    simp only [τ, mul_assoc, ← Complex.exp_add]
    rw [show ((a * χ ‖z‖ : ℝ) : ℂ) * Complex.I + ((-a * χ ‖z‖ : ℝ) : ℂ) * Complex.I = 0 by
      push_cast; ring, Complex.exp_zero, mul_one]
  have hχ1 : ∀ r, r ≤ R → χ r = 1 := fun r hr => by
    simp only [χ]
    rw [min_eq_left ((one_le_div (sub_pos.2 hR)).2 (by linarith)), max_eq_right zero_le_one]
  have hχ0 : ∀ r, 1 ≤ r → χ r = 0 := fun r hr => max_eq_left (min_le_of_right_le
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  refine ⟨fun t z => τ (-θ t) (radial (c t) z), ?_, fun t ht => ⟨?_, by simp [τ, radial], ?_,
    fun z hz => ?_⟩, fun z => ?_, fun z hz => ?_⟩
  · have hθ : ContinuousOn (fun q : ℝ × ℂ => θ q.1) (Icc 0 1 ×ˢ univ) :=
      ((Complex.continuous_im.comp_continuousOn hl).sub continuousOn_const).comp
        continuousOn_fst fun q hq => hq.1
    have hcc : ContinuousOn (fun q : ℝ × ℂ => c q.1) (Icc 0 1 ×ˢ univ) := by
      refine ((continuousOn_const.mul (continuousOn_const.sub hp.norm)).div
        (hp.norm.mul continuousOn_const) fun t ht => ?_).comp continuousOn_fst fun q hq => hq.1
      exact (mul_pos (norm_pos_iff.2 (hp0 t ht)) (sub_pos.2 hb1)).ne'
    have hρc : ContinuousOn (fun q : ℝ × ℂ => radial (c q.1) q.2) (Icc 0 1 ×ˢ univ) :=
      (hcc.div (continuousOn_const.add ((hcc.sub continuousOn_const).mul (by fun_prop)))
        fun q hq => (radial_den_pos (hc q.1 hq.1) q.2).ne').smul continuousOn_snd
    have hτc : Continuous (fun q : ℝ × ℂ => τ q.1 q.2) := by fun_prop
    exact hτc.comp_continuousOn (hθ.neg.prodMk hρc)
  · intro z w h
    have h1 := congrArg (τ (θ t)) h
    rw [← neg_neg (θ t)] at h1
    simp only [neg_neg] at h1
    have h2 : ∀ y, τ (θ t) (τ (-θ t) y) = y := fun y => by
      simpa using hττ (-θ t) y
    rw [h2, h2] at h1
    rw [← radial_inv (hc t ht) z, ← radial_inv (hc t ht) w, h1]
  · have hpn : 0 < ‖p t‖ := norm_pos_iff.2 (hp0 t ht)
    have hd := radial_den_pos (hc t ht) (p t)
    rw [min_eq_left (hp1 t ht).le] at hd
    have hn : ‖radial (c t) (p t)‖ = ‖b‖ := by
      rw [norm_radial (hc t ht) (hp1 t ht).le, div_eq_iff hd.ne']
      have : (1 - ‖b‖) ≠ 0 := (sub_pos.2 hb1).ne'
      simp only [c]
      field_simp
      ring
    have hb' : b = (‖b‖ : ℂ) * Complex.exp ((((l 0).im : ℝ) : ℂ) * Complex.I) := by
      have e := hle 0 (left_mem_Icc.2 zero_le_one)
      rw [hs] at e
      rw [e, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    have hpt : p t = (‖p t‖ : ℂ) * Complex.exp ((((l t).im : ℝ) : ℂ) * Complex.I) := by
      rw [hle t ht, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    have hval : radial (c t) (p t) =
        (‖b‖ : ℂ) * Complex.exp ((((l t).im : ℝ) : ℂ) * Complex.I) := by
      simp only [radial, Complex.real_smul, min_eq_left (hp1 t ht).le]
      rw [norm_radial (hc t ht) (hp1 t ht).le] at hn
      rw [← hn, show ((c t / (1 + (c t - 1) * ‖p t‖) : ℝ) : ℂ) * p t =
        ((c t / (1 + (c t - 1) * ‖p t‖) : ℝ) : ℂ) *
          ((‖p t‖ : ℂ) * Complex.exp ((((l t).im : ℝ) : ℂ) * Complex.I)) from congrArg _ hpt]
      push_cast
      ring
    show radial (c t) (p t) * Complex.exp (((-θ t * χ ‖radial (c t) (p t)‖ : ℝ) : ℂ) * Complex.I) = b
    rw [hn, hχ1 _ hb, mul_one, hval, mul_assoc, ← Complex.exp_add]
    conv_rhs => rw [hb']
    congr 2
    simp only [θ]
    push_cast
    ring
  · rw [mem_ball_zero_iff, not_lt] at hz
    show τ (-θ t) (radial (c t) z) = z
    rw [radial_of_one_le (hc t ht) hz]
    simp [τ, hχ0 _ hz]
  · have : c 0 = 1 := by
      simp only [c, hs]
      exact div_self (mul_pos hb0' (sub_pos.2 hb1)).ne'
    simp [τ, radial, θ, this]
  · have hc1 : c 1 = 1 := by
      simp only [c, he]
      exact div_self (mul_pos hb0' (sub_pos.2 hb1)).ne'
    have hexp : Complex.exp (((-θ 1 : ℝ) : ℂ) * Complex.I) = 1 := by
      have e0 := hle 0 (left_mem_Icc.2 zero_le_one)
      have e1 := hle 1 (right_mem_Icc.2 zero_le_one)
      rw [hs] at e0
      rw [he, e0] at e1
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1
      rw [Complex.exp_eq_one_iff]
      refine ⟨k, ?_⟩
      have := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero] at this
      simp only [θ, this]
      push_cast
      simp only [mul_comm, mul_left_comm]
      simp [Complex.ofReal_mul]
      ring
    show τ (-θ 1) (radial (c 1) z) = z
    simp only [hc1, radial, sub_self, zero_mul, add_zero, div_one, one_smul, τ, hχ1 _ hz, mul_one]
    rw [hexp, mul_one]

/-- **Isotopic arcs.**  Two arcs of the open unit disc with the same end points are carried onto
one another by an isotopy of the plane which fixes the two end points and the points outside the
disc. -/
theorem exists_isotopy_arc {α β : Set ℂ} {a b : ℂ} (hα : IsArc α a b) (hβ : IsArc β a b)
    (hαb : α ⊆ ball 0 1) (hβb : β ⊆ ball 0 1) :
    ∃ Ψ : ℝ → ℂ → ℂ, Continuous (fun p : ℝ × ℂ => Ψ p.1 p.2) ∧
      (∀ t, Function.Injective (Ψ t) ∧ Ψ t a = a ∧ Ψ t b = b ∧
        ∀ z, z ∉ ball (0 : ℂ) 1 → Ψ t z = z) ∧
      (∀ t ≤ 0, ∀ z, Ψ t z = z) ∧ Ψ 1 '' α = β := by
  -- move `a` to the origin
  obtain ⟨K, hK0, hKout, -⟩ := exists_cone (mem_ball_zero_iff.1 (hαb hα.left_mem))
  have hKball : ∀ z ∈ ball (0 : ℂ) 1, K.symm z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    by_contra h
    have e := hKout _ h
    rw [K.apply_symm_apply] at e
    exact h (e ▸ hz)
  have hKa : K.symm a = 0 := by rw [← hK0, K.symm_apply_apply]
  have hKb : ∀ {A : Set ℂ}, A ⊆ ball (0 : ℂ) 1 → K.symm '' A ⊆ ball (0 : ℂ) 1 :=
    fun hA => image_subset_iff.2 fun z hz => hKball z (hA hz)
  have hα' := hKa ▸ hα.image K.symm.continuous.continuousOn K.symm.injective.injOn
  have hβ' := hKa ▸ hβ.image K.symm.continuous.continuousOn K.symm.injective.injOn
  -- a homeomorphism carrying the one arc onto the other
  obtain ⟨g₁, s, t, hs, hst, ht, h₁, h₁a, h₁b, h₁α⟩ :=
    hα'.exists_homeomorph_eq_segment (hKb hαb)
  obtain ⟨g₂, s', t', hs', hst', ht', h₂, h₂a, h₂b, h₂β⟩ :=
    hβ'.exists_homeomorph_eq_segment (hKb hβb)
  obtain ⟨σ, hσ, hσs, hσt, hσI⟩ := exists_shift hs hst ht hs' hst' ht'
  set g := (g₁.trans σ).trans g₂.symm
  have hgout : ∀ z, z ∉ ball (0 : ℂ) 1 → g z = z := fun z hz => by
    show g₂.symm (σ (g₁ z)) = z
    rw [h₁ z hz, hσ z hz, g₂.symm_apply_eq, h₂ z hz]
  have hg0 : g 0 = 0 := by
    show g₂.symm (σ (g₁ 0)) = 0
    rw [h₁a, hσs, g₂.symm_apply_eq, h₂a]
  set b' := K.symm b
  have hgb : g b' = b' := by
    show g₂.symm (σ (g₁ b')) = b'
    rw [h₁b, hσt, g₂.symm_apply_eq, h₂b]
  have hgα : g '' (K.symm '' α) = K.symm '' β := by
    show (fun z => g₂.symm (σ (g₁ z))) '' (K.symm '' α) = _
    rw [← image_image g₂.symm, ← image_image σ, h₁α, hσI, ← h₂β,
      image_image g₂.symm]
    simp
  obtain ⟨F, hFc, hFi, hF0, hF1, hFz, hFout⟩ := exists_alexander g hgout hg0
  -- the track of the second end
  set R := sSup (norm '' (K.symm '' β))
  have hcpt : IsCompact (norm '' (K.symm '' β)) := hβ'.isCompact.image continuous_norm
  have hne : (norm '' (K.symm '' β)).Nonempty := ⟨_, mem_image_of_mem _ hβ'.left_mem⟩
  have hR : R < 1 := by
    obtain ⟨z, hz, e⟩ := hcpt.sSup_mem hne
    rw [show R = ‖z‖ from e.symm]
    exact mem_ball_zero_iff.1 (hKb hβb hz)
  have hRle : ∀ z ∈ K.symm '' β, ‖z‖ ≤ R := fun z hz =>
    le_csSup hcpt.bddAbove (mem_image_of_mem _ hz)
  have hb'0 : b' ≠ 0 := hα'.ne.symm
  have hb'1 : ‖b'‖ < 1 := mem_ball_zero_iff.1 (hKb hαb hα'.right_mem)
  obtain ⟨U, hUc, hU, hU0, hU1⟩ := exists_correction hR (hRle _ hβ'.right_mem)
    (p := fun t => F t b') (hFc.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t _ h => hb'0 (hFi t (h.trans (hFz t).symm)))
    (fun t ht => by
      by_contra h
      have h' : F t b' ∉ ball (0 : ℂ) 1 := by simpa using h
      have := hFi t (hFout t ht _ h')
      rw [this] at h
      exact h hb'1)
    (hF0 b') (by rw [hF1, hgb])
  let clamp : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hclamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hcl : ∀ t, clamp t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc 0 1 zero_le_one t).2
  refine ⟨fun t z => K (U (clamp t) (F (clamp t) (K.symm z))), ?_, fun t => ⟨?_, ?_, ?_,
    fun z hz => ?_⟩, fun t ht z => ?_, ?_⟩
  · have hin : Continuous fun p : ℝ × ℂ => F (clamp p.1) (K.symm p.2) :=
      hFc.comp ((hclamp.comp continuous_fst).prodMk (K.symm.continuous.comp continuous_snd))
    exact K.continuous.comp (hUc.comp_continuous ((hclamp.comp continuous_fst).prodMk hin)
      fun p => ⟨hcl _, mem_univ _⟩)
  · intro z w h
    exact K.symm.injective (hFi _ ((hU _ (hcl t)).1 (K.injective h)))
  · show K (U _ (F _ (K.symm a))) = a
    rw [hKa, hFz, (hU _ (hcl t)).2.1, hK0]
  · show K (U _ (F _ b')) = b
    rw [(hU _ (hcl t)).2.2.1, K.apply_symm_apply]
  · have hz' : K.symm z = z := by rw [K.symm_apply_eq, hKout z hz]
    show K (U _ (F _ (K.symm z))) = z
    rw [hz', hFout _ (hcl t) z hz, (hU _ (hcl t)).2.2.2 z hz, hKout z hz]
  · have : clamp t = 0 := by simp [clamp, projIcc_of_le_left zero_le_one ht]
    simp [this, hF0, hU0]
  · have : clamp 1 = 1 := by simp [clamp]
    simp only [this, hF1]
    rw [← image_image (fun w => K (U 1 w)) (fun z => g (K.symm z)),
      ← image_image g K.symm, hgα, image_congr (g := fun z => K z) (fun z hz => by rw [hU1 z (hRle z hz)]),
      image_image K]
    simp

end Jordan
