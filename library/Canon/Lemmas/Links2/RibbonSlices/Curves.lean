import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Chords of finite systems of curves

Near a simple point of a finite system of continuously differentiable curves the chords of the
system run in the direction of the tangent.
-/

open Set Topology

namespace Published2.RibbonSlices

/-- The chords of a continuously differentiable curve near a point are close to the velocity there.
-/
theorem exists_chord_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set ℝ}
    (hD : Convex ℝ D) {c c' : ℝ → E} (hc : ∀ t ∈ D, HasDerivWithinAt c (c' t) D t) {t₀ : ℝ}
    (hc' : ContinuousWithinAt c' D t₀) {η : ℝ} (hη : 0 < η) : ∃ δ > 0,
      ∀ t ∈ D ∩ Metric.ball t₀ δ, ∀ t' ∈ D ∩ Metric.ball t₀ δ,
        ‖c t - c t' - (t - t') • c' t₀‖ ≤ η * |t - t'| := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 hc' η hη
  refine ⟨δ, hδ, fun t ht t' ht' => ?_⟩
  have key := (hD.inter (convex_ball t₀ δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => c t - t • c' t₀) (f' := fun t => c' t - (1 : ℝ) • c' t₀) (C := η)
    (fun x hx => ((hc x hx.1).mono inter_subset_left).sub ((hasDerivWithinAt_id x _).smul_const _))
    (fun x hx => by rw [one_smul, ← dist_eq_norm]; exact (h hx.1 hx.2).le) ht' ht
  rw [← Real.norm_eq_abs]
  convert key using 2
  module

/-- Near a simple point of a finite system of curves there are only points of the curve through it
with parameters near that of the point. -/
theorem exists_nhds_param {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X] {D : ι → Set ℝ}
    {c : ι → ℝ → X} (hD : ∀ i, IsCompact (D i)) (hc : ∀ i, ContinuousOn (c i) (D i)) {i₀ : ι}
    {t₀ : ℝ} (hinj : ∀ i, ∀ t ∈ D i, c i t = c i₀ t₀ → i = i₀ ∧ t = t₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N ∈ 𝓝 (c i₀ t₀), ∀ i, ∀ t ∈ D i, c i t ∈ N → i = i₀ ∧ t ∈ Metric.ball t₀ δ := by
  set K := ⋃ i, c i '' {t ∈ D i | ¬(i = i₀ ∧ t ∈ Metric.ball t₀ δ)} with hK
  have hKc : IsClosed K := by
    refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
    refine IsCompact.image_of_continuousOn ?_ ((hc i).mono fun t ht => ht.1)
    by_cases hi : i = i₀
    · simp only [hi, true_and]
      exact (hi ▸ hD i).diff Metric.isOpen_ball
    · simpa [hi] using hD i
  refine ⟨Kᶜ, hKc.isOpen_compl.mem_nhds fun h => ?_, fun i t ht hN => ?_⟩
  · obtain ⟨i, t, ht, hi⟩ := mem_iUnion.1 h
    obtain ⟨rfl, rfl⟩ := hinj i t ht.1 hi
    exact ht.2 ⟨rfl, Metric.mem_ball_self hδ⟩
  · by_contra h
    exact hN (mem_iUnion.2 ⟨i, t, ⟨ht, h⟩, rfl⟩)

/-- Near a simple point of a finite system of continuously differentiable curves whose tangent there
is not horizontal, the chords run in the direction of the tangent. -/
theorem exists_nhds_chord_le {ι : Type*} [Finite ι] {D : ι → Set ℝ} {c : ι → ℝ → ℝ × ℝ × ℝ}
    (hD : ∀ i, IsCompact (D i)) (hc : ∀ i, ContinuousOn (c i) (D i)) {i₀ : ι} {t₀ : ℝ}
    (hinj : ∀ i, ∀ t ∈ D i, c i t = c i₀ t₀ → i = i₀ ∧ t = t₀) {v : ℝ × ℝ × ℝ} (hv0 : v.2.2 ≠ 0)
    (hv : ∀ η > 0, ∃ δ > 0, ∀ t ∈ D i₀ ∩ Metric.ball t₀ δ, ∀ t' ∈ D i₀ ∩ Metric.ball t₀ δ,
      ‖c i₀ t - c i₀ t' - (t - t') • v‖ ≤ η * |t - t'|) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ 𝓝 (c i₀ t₀), ∀ p ∈ (⋃ i, c i '' D i) ∩ N, ∀ q ∈ (⋃ i, c i '' D i) ∩ N,
      ‖p - q - ((p.2.2 - q.2.2) / v.2.2) • v‖ ≤ ε * |p.2.2 - q.2.2| := by
  have hpos : 0 < |v.2.2| := abs_pos.2 hv0
  set η := min (|v.2.2| / 2) (ε * |v.2.2| / 2 / (1 + ‖v‖ / |v.2.2|)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hchord⟩ := hv η hη0
  obtain ⟨N, hN, hpar'⟩ := exists_nhds_param hD hc hinj hδ
  have hpar : ∀ p ∈ (⋃ i, c i '' D i) ∩ N, ∃ t ∈ D i₀ ∩ Metric.ball t₀ δ, c i₀ t = p := by
    rintro p ⟨hp, hpN⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨rfl, hb⟩ := hpar' i t ht hpN
    exact ⟨t, ⟨ht, hb⟩, rfl⟩
  refine ⟨N, hN, fun p hp q hq => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hpar p hp
  obtain ⟨t', ht', rfl⟩ := hpar q hq
  have h1 := hchord t ht t' ht'
  set w := c i₀ t - c i₀ t' - (t - t') • v with hw
  have h2 : (c i₀ t).2.2 - (c i₀ t').2.2 = w.2.2 + (t - t') * v.2.2 := by simp [hw]
  have h3 : |w.2.2| ≤ ‖w‖ := (norm_snd_le w.2).trans (norm_snd_le w)
  have h4 : |t - t'| * |v.2.2| / 2 ≤ |(c i₀ t).2.2 - (c i₀ t').2.2| := by
    have e1 : |(t - t') * v.2.2| ≤ |w.2.2 + (t - t') * v.2.2| + |w.2.2| := by
      simpa using abs_sub_abs_le_abs_sub ((t - t') * v.2.2) (-w.2.2) |>.trans_eq (by ring_nf)
    have e2 : η * |t - t'| ≤ |v.2.2| / 2 * |t - t'| :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
    rw [abs_mul] at e1
    rw [h2]
    nlinarith
  have h5 : c i₀ t - c i₀ t' - (((c i₀ t).2.2 - (c i₀ t').2.2) / v.2.2) • v =
      w - (w.2.2 / v.2.2) • v := by
    rw [h2, add_div, mul_div_cancel_right₀ _ hv0, hw]
    module
  have h6 : ‖w - (w.2.2 / v.2.2) • v‖ ≤ ‖w‖ * (1 + ‖v‖ / |v.2.2|) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, mul_add, mul_one,
      div_mul_eq_mul_div, mul_div_assoc]
    gcongr
  have h7 : η * (1 + ‖v‖ / |v.2.2|) ≤ ε * |v.2.2| / 2 := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  rw [h5]
  calc _ ≤ ‖w‖ * (1 + ‖v‖ / |v.2.2|) := h6
    _ ≤ η * |t - t'| * (1 + ‖v‖ / |v.2.2|) := by gcongr
    _ = η * (1 + ‖v‖ / |v.2.2|) * |t - t'| := by ring
    _ ≤ ε * |v.2.2| / 2 * |t - t'| := by gcongr
    _ = ε * (|t - t'| * |v.2.2| / 2) := by ring
    _ ≤ ε * |(c i₀ t).2.2 - (c i₀ t').2.2| := by gcongr

end Published2.RibbonSlices
