/-
Strips of cobordisms near the trivial one are near joined cylinders.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MatchedEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StripDistance

/-!
# Strips near joined cylinders

The cylinders over chords of the lower and of the upper data with one limit are joined to one map.
Strips that are near the first cylinder except near infinity, and near the second one except near
the origin, are near this map everywhere.  At each end they have its limit after a small dilation.

## Main results

* `KnotContact.UniformlyNear.exists_dilation`: dilations at an end.
* `KnotContact.IsNearTrivial.uniformlyNear_joined`: the distance from the joined map.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

/-- **Dilations at an end.**  Maps that are uniformly near homogeneous ones and tend to translates
of them at an end tend there to the homogeneous maps themselves, after dilations near the
identity. -/
theorem UniformlyNear.exists_dilation {S : Set ℂ} {u V : ℕ → ℂ → Phase} (h : UniformlyNear S u V)
    {κ : ℕ → ℝ} {κ₀ : ℝ} (hV : ∀ n, IsHomogeneous (V n) (κ n)) (hκ : ∀ n, κ n ≠ 0)
    (hlim : Tendsto κ atTop (𝓝 κ₀)) (hκ₀ : κ₀ ≠ 0) {l : Filter ℂ} [l.NeBot]
    (hl : ∀ d : ℝ, 0 < d → Tendsto (fun z : ℂ => (d : ℂ) * z) l l)
    (hl' : ∀ᶠ z in l, z ∈ upperHalf ∧ z ≠ 0) (hS : ∀ᶠ z in l, z ∈ S)
    (hu : ∀ n, ∃ s : ℝ, 0 < s ∧
      Tendsto (fun z => relDist (u n z) (scaleFibre s (V n z))) l (𝓝 0)) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 1) ∧ ∀ n, 0 < d n ∧
      Tendsto (fun z => relDist (u n (d n * z)) (V n z)) l (𝓝 0) := by
  choose s hs hsu using hu
  have h1 : Tendsto s atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε => (h (ε / 2) (half_pos hε)).mono fun n hn => ?_
    have h2 := Gluing.abs_div_sub_one_le one_pos (hs n)
      (hl'.mono fun z hz => (hV n).mapsTo ⟨hz.2, hz.1⟩) (hsu n) (g := V n)
      (by simp [scaleFibre, relDist]) (hS.mono hn)
    rw [div_one] at h2
    rw [Real.dist_eq]
    exact h2.trans_lt (half_lt_self hε)
  refine ⟨fun n => s n ^ (-(κ n)⁻¹), ?_, fun n => ⟨Real.rpow_pos_of_pos (hs n) _, ?_⟩⟩
  · simpa using h1.rpow (hlim.inv₀ hκ₀).neg (.inl one_ne_zero)
  · have h2 : 0 < s n ^ (-(κ n)⁻¹) := Real.rpow_pos_of_pos (hs n) _
    refine ((hsu n).comp (hl _ h2)).congr' (hl'.mono fun z hz => ?_)
    rw [Function.comp_apply, (hV n).map_mul _ h2 z hz.1 hz.2, scaleFibre_scaleFibre,
      ← Real.rpow_mul (hs n).le, neg_mul, inv_mul_cancel₀ (hκ n), Real.rpow_neg_one,
      mul_inv_cancel₀ (hs n).ne']
    simp [scaleFibre]

/-- The points of a cylinder are those of its chord. -/
theorem LinkChord.norm_fst_cylinder_le_add {K : SpaceKnot} {p : Space} (c : LinkChord K p) {z : ℂ}
    (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    ‖(c.cylinder false (halfLog z)).1‖ ≤ ‖c.start.1‖ + c.length := by
  have h1 : ‖c.start.2‖ = 1 := (Chord.ofLinkChord c).norm_start
  have h2 : 0 ≤ z.arg / Real.pi := div_nonneg (Complex.arg_nonneg_iff.2 hz) Real.pi_pos.le
  have h3 : z.arg / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (Complex.arg_le_pi z)
  have h4 : (c.cylinder false (halfLog z)).1 =
      c.start.1 + (z.arg / Real.pi * c.length) • c.start.2 := by
    simp [LinkChord.cylinder, flowCylinder, halfLog_eq_log hz h0, Complex.log_im]
  rw [h4]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (mul_nonneg h2 c.length_pos.le)]
  exact mul_le_of_le_one_left c.length_pos.le h3

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)} {R : ℝ}
  {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {f : ℕ → Phase → ℝ} {κ : ℕ → ℝ}
  {𝒯 : Set Target} {c : LinkChord K₀ p₀} {c₀ : ∀ n, LinkChord (K n) (p n)}
  {c₁ : ∀ n, LinkChord (K' n) (p' n)}

/-- The cylinders over chords that converge are bounded. -/
theorem exists_norm_fst_cylinder_le (hs : Tendsto (fun n => (c₀ n).start) atTop (𝓝 c.start))
    (hl : Tendsto (fun n => (c₀ n).length) atTop (𝓝 c.length)) :
    ∃ B : ℝ, ∀ n, ∀ z ∈ upperHalf, z ≠ 0 → ‖((c₀ n).cylinder false (halfLog z)).1‖ ≤ B := by
  obtain ⟨B, hB⟩ := (hs.fst_nhds.norm.add hl).bddAbove_range
  exact ⟨B, fun n z hz h0 => ((c₀ n).norm_fst_cylinder_le_add hz h0).trans (hB (mem_range_self n))⟩

/-- **Strips are near the joined cylinders.** -/
theorem IsNearTrivial.uniformlyNear_joined (h : IsNearTrivial C R J₀)
    (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯)
    (hs₀ : Tendsto (fun n => (c₀ n).start) atTop (𝓝 c.start))
    (hl₀ : Tendsto (fun n => (c₀ n).length) atTop (𝓝 c.length))
    (hs₁ : Tendsto (fun n => (c₁ n).start) atTop (𝓝 c.start))
    (hl₁ : Tendsto (fun n => (c₁ n).length) atTop (𝓝 c.length)) {r : ℝ} {w : ℕ → ℂ → Phase}
    (hends : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, z ≠ 0 →
      (‖z‖ ≤ 1 → cotangentLift (φ n) (w n z) = (c₀ n).cylinder false (halfLog z)) ∧
      (r ≤ ‖z‖ → cotangentLift (φ n) (w n z) = (C n).upperCylinder (c₁ n) false (halfLog z)))
    (hmid : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf, 1 ≤ ‖z‖ → ‖z‖ ≤ r →
      relDist (w n z) (c.cylinder false (halfLog z)) ≤ η) (hr : 0 < r) {u : ℕ → ℂ → Phase}
    (h₁ : UniformlyNear {z ∈ upperHalf | z ≠ 0 ∧ ‖z‖ ≤ r} u
      fun n z => (c₀ n).cylinder false (halfLog z))
    (h₂ : UniformlyNear {z ∈ upperHalf | r ≤ ‖z‖} (fun n z => cotangentLift (C n).map (u n z))
      fun n z => (c₁ n).cylinder false (halfLog z)) :
    UniformlyNear {z ∈ upperHalf | z ≠ 0} (fun n z => cotangentLift (φ n).symm (u n z)) w := by
  obtain ⟨B₀, hB₀⟩ := exists_norm_fst_cylinder_le hs₀ hl₀
  obtain ⟨B₁, hB₁⟩ := exists_norm_fst_cylinder_le hs₁ hl₁
  have hφ := tendstoSmoothlyOn_symm hC.tendsto_map
  have hψ := tendstoSmoothlyOn_symm h.tendsto_map
  have hsymm {z : ℂ} {x : Phase} {n : ℕ} (hx : cotangentLift (φ n) (w n z) = x) :
      cotangentLift (φ n).symm x = w n z := by
    rw [← hx]
    exact cotangentLift_apply_symm (φ n).symm (w n z)
  have hmap (n : ℕ) (x : Phase) : cotangentLift (C n).map.symm (cotangentLift (C n).map x) = x :=
    cotangentLift_apply_symm (C n).map.symm x
  -- near the origin
  have h3 : UniformlyNear {z ∈ upperHalf | (z ≠ 0 ∧ ‖z‖ ≤ r) ∧ ‖z‖ ≤ 1}
      (fun n z => cotangentLift (φ n).symm (u n z)) w := by
    have h3 (n : ℕ) (z : ℂ) (hz : z ∈ {z ∈ upperHalf | (z ≠ 0 ∧ ‖z‖ ≤ r) ∧ ‖z‖ ≤ 1}) :=
      hB₀ n z hz.1 hz.2.1.1
    have h4 (n : ℕ) (z : ℂ) (hz : z ∈ {z ∈ upperHalf | (z ≠ 0 ∧ ‖z‖ ≤ r) ∧ ‖z‖ ≤ 1}) :=
      (c₀ n).snd_cylinder_ne_zero hz.2.1.1
    have h5 := ((h₁.mono fun z hz => ⟨hz.1, hz.2.1⟩).lift hφ h3 h4).of_near
      ((UniformlyNear.refl _ _).lift hφ h3 h4) h4
    intro ε hε
    filter_upwards [h5 ε hε, hends] with n h6 h7 z hz
    have h8 := h6 z hz
    rwa [hsymm ((h7 z hz.1 hz.2.1.1).1 hz.2.2)] at h8
  -- near infinity
  have h0 {z : ℂ} (hz : z ∈ {z ∈ upperHalf | r ≤ ‖z‖}) : z ≠ 0 :=
    norm_pos_iff.1 (hr.trans_le hz.2)
  have h4 : UniformlyNear {z ∈ upperHalf | r ≤ ‖z‖}
      (fun n z => cotangentLift (φ n).symm (u n z)) w := by
    have h5 (n : ℕ) (z : ℂ) (hz : z ∈ {z ∈ upperHalf | r ≤ ‖z‖}) := hB₁ n z hz.1 (h0 hz)
    have h6 (n : ℕ) (z : ℂ) (hz : z ∈ {z ∈ upperHalf | r ≤ ‖z‖}) :=
      (c₁ n).snd_cylinder_ne_zero (h0 hz)
    have h7 := ((h₂.lift hψ h5 h6).lift hφ h5 h6).of_near
      (((UniformlyNear.refl _ _).lift hψ h5 h6).lift hφ h5 h6) h6
    intro ε hε
    filter_upwards [h7 ε hε, hends] with n h8 h9 z hz
    have h10 := h8 z hz
    rwa [hmap, ← Cobordism.upperCylinder, hsymm ((h9 z hz.1 (h0 hz)).2 hz.2)] at h10
  -- between them
  have h5 : UniformlyNear {z ∈ upperHalf | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r}
      (fun n z => cotangentLift (φ n).symm (u n z)) w := by
    have h0 {z : ℂ} (hz : z ∈ {z ∈ upperHalf | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r}) : z ≠ 0 :=
      norm_pos_iff.1 (one_pos.trans_le hz.2.1)
    have h6 (n : ℕ) (z : ℂ) (hz : z ∈ {z ∈ upperHalf | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r}) :=
      c.snd_cylinder_ne_zero (h0 hz)
    have h7 := (h₁.mono (fun z hz => ⟨hz.1, h0 hz, hz.2.2⟩)).of_near
      ((UniformlyNear.refl _ _).of_near (KnotContact.uniformlyNear_cylinder hs₀ hl₀ one_pos r) h6)
        fun n z hz => (c₀ n).snd_cylinder_ne_zero (h0 hz)
    exact (h7.lift hφ (fun n z hz => c.norm_fst_cylinder_le_add hz.1 (h0 hz)) h6).of_near
      (fun ε hε => (hmid ε hε).mono fun n hn z hz => hn z hz.1 hz.2.1 hz.2.2) h6
  refine ((h3.union h5).union h4).mono fun z hz => ?_
  rcases le_total r ‖z‖ with h6 | h6
  · exact .inr ⟨hz.1, h6⟩
  · exact .inl ((le_total ‖z‖ 1).imp (fun h7 => ⟨hz.1, ⟨hz.2, h6⟩, h7⟩) fun h7 => ⟨hz.1, h7, h6⟩)

end KnotContact

end
