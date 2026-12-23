/-
The flow of a manifold along the values of a function without critical points.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.SmoothFlow

/-!
# Motions which raise a function

A smooth function without critical points whose values are between `-r` and `r`, such that the sets
where its modulus is bounded below `r` are compact, is raised at unit speed by a motion of the
manifold, as long as the values stay between `-r` and `r`.

## Main results

* `FurtherProofs.PropertyP.exists_valueFlow`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **The motion which raises a function at unit speed.** -/
theorem exists_valueFlow {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (hd : ∀ x, mfderiv I 𝓘(ℝ) F x ≠ 0) {r : ℝ} (hr : ∀ x, |F x| < r)
    (hK : ∀ a < r, IsCompact {x | |F x| ≤ a}) :
    ∃ Θ : ℝ × M → M, ContMDiffOn (𝓘(ℝ).prod I) I ∞ Θ {p | |F p.2 + p.1| < r} ∧
      (∀ x, Θ (0, x) = x) ∧ ∀ x t, |F x + t| < r → F (Θ (t, x)) = F x + t ∧
        ∀ s, |F x + t + s| < r → Θ (s, Θ (t, x)) = Θ (t + s, x) := by
  obtain ⟨Y, hY, hY1⟩ := exists_field_mfderiv_eq_one hF isClosed_univ fun x _ => hd x
  -- the flow where the modulus is at most `a`
  have h1 : ∀ a : ℝ, ∃ (Θ : ℝ → M → M) (X : (x : M) → TangentSpace I x), a < r →
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ x, IsMIntegralCurve (fun t => Θ t x) X) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ x t, |F x| ≤ a → |F x + t| ≤ a → F (Θ t x) = F x + t) ∧ (∀ x, |F x| ≤ a → X x = Y x) ∧
      ∀ (γ : ℝ → M) (b c : ℝ), 0 ∈ Ioo b c → IsMIntegralCurveOn γ X (Ioo b c) →
        ∀ t ∈ Ioo b c, γ t = Θ t (γ 0) := by
    intro a
    by_cases ha : a < r
    swap
    · exact ⟨fun _ x => x, Y, fun h => absurd h ha⟩
    obtain ⟨b, hab, hbr⟩ := exists_between ha
    obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ)
      (n := (⊤ : ℕ∞)) (s := Icc (-a) a) (t := Icc (-b) b) isClosed_Icc (by
        rw [interior_Icc]
        exact Icc_subset_Ioo (by linarith) hab)
    have hχa : ∀ x, |F x| ≤ a → χ (F x) = 1 := fun x hx =>
      hχ1.self_of_nhdsSet _ (abs_le.1 hx)
    obtain ⟨Θ, h1, h2, h3, h4, -, -, h5⟩ := exists_contMDiff_flow (v := fun x => χ (F x) • Y x)
      ((χ.contMDiff.comp hF).smul_section hY) (hK b hbr)
      (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => by
        rw [hχ0 _ fun h => hx (abs_le.2 h), zero_smul]
    refine ⟨Θ, fun x => χ (F x) • Y x, fun _ => ⟨h1, h2, h3, h4, fun x t hx ht => ?_,
      fun x hx => (congrArg (· • Y x) (hχa x hx)).trans (one_smul ℝ _), h5⟩⟩
    have h6 : ∀ t, HasDerivAt (fun t => F (Θ t x)) (χ (F (Θ t x))) t := fun t => by
      refine (hasDerivAt_comp_of_hasMFDerivAt (f := F) ((hF _).mdifferentiableAt (by simp))
        (h3 x t)).congr_deriv ?_
      rw [map_smul, hY1 _ (mem_univ _)]
      exact mul_one _
    have h7 := eq_add_of_hasDerivAt_comp h6 (fun y => (hχ y).1) (fun y => (hχ y).2)
      (c := -a) (d := a) (fun y hy => hχ1.self_of_nhdsSet y hy) (r := t)
    simp only [h2] at h7
    exact h7 (abs_le.1 hx) (abs_le.1 ht)
  choose Θ X h1 using h1
  -- two of the flows agree where both are defined
  have h2 : ∀ a b x t, a ≤ b → b < r → |F x| < a → |F x + t| < a → Θ b t x = Θ a t x := by
    intro a b x t hab hb hx ht
    obtain ⟨h3, h4, h5, h6, h7, h8, h9⟩ := h1 b hb
    obtain ⟨-, -, -, -, -, h8', h9'⟩ := h1 a (hab.trans_lt hb)
    rw [abs_lt] at hx ht
    have h10 : ∀ s ∈ Ioo (-a - F x) (a - F x), |F x + s| < a := fun s hs =>
      abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h11 := h9' (fun s => Θ b s x) (-a - F x) (a - F x) ⟨by linarith, by linarith⟩
      (fun s hs => by
        have h12 := h7 x s ((abs_lt.2 hx).le.trans hab) ((h10 s hs).le.trans hab)
        have h13 := (h5 x s).hasMFDerivWithinAt (s := Ioo (-a - F x) (a - F x))
        rwa [h8 _ (by rw [h12]; exact (h10 s hs).le.trans hab),
          ← h8' _ (by rw [h12]; exact (h10 s hs).le)] at h13) t ⟨by linarith, by linarith⟩
    rwa [h4] at h11
  let m : ℝ × M → ℝ := fun p => (max |F p.2| |F p.2 + p.1| + r) / 2
  have hm : ∀ x t, |F x + t| < r → |F x| < m (t, x) ∧ |F x + t| < m (t, x) ∧ m (t, x) < r :=
    fun x t ht => by
      have h3 := le_max_left |F x| |F x + t|
      have h4 := le_max_right |F x| |F x + t|
      have h5 := max_lt (hr x) ht
      refine ⟨?_, ?_, ?_⟩ <;> simp only [m] <;> linarith
  have h3 : ∀ b x t, b < r → |F x| < b → |F x + t| < b → Θ (m (t, x)) t x = Θ b t x := by
    intro b x t hb hx ht
    obtain ⟨h4, h5, h6⟩ := hm x t (ht.trans hb)
    rcases le_total b (m (t, x)) with h | h
    · exact h2 _ _ x t h h6 hx ht
    · exact (h2 _ _ x t h hb h4 h5).symm
  refine ⟨fun p => Θ (m p) p.1 p.2, ?_, fun x => ?_, fun x t ht => ⟨?_, fun s hs => ?_⟩⟩
  · rintro ⟨t, x⟩ ht
    obtain ⟨h4, h5, h6⟩ := hm x t ht
    refine (((h1 _ h6).1 (t, x)).congr_of_eventuallyEq ?_).contMDiffWithinAt
    have h7 : ContinuousAt (fun p : ℝ × M => (|F p.2|, |F p.2 + p.1|)) (t, x) := by
      have := hF.continuous
      fun_prop
    filter_upwards [h7.eventually_mem ((isOpen_Iio (a := m (t, x)).prod isOpen_Iio).mem_nhds
      ⟨h4, h5⟩)] with p hp
    exact h3 _ p.2 p.1 h6 hp.1 hp.2
  · have h4 := hm x 0 (by simpa using hr x)
    exact (h1 _ h4.2.2).2.1 x
  · obtain ⟨h4, h5, h6⟩ := hm x t ht
    exact (h1 _ h6).2.2.2.2.1 x t h4.le h5.le
  · obtain ⟨h4, h5, h6⟩ := hm x t ht
    obtain ⟨b, hb, hbr⟩ := exists_between (max_lt (max_lt (hr x) ht) hs)
    simp only [max_lt_iff] at hb
    have h7 : F (Θ b t x) = F x + t := (h1 b hbr).2.2.2.2.1 x t hb.1.1.le hb.1.2.le
    show Θ (m (s, Θ (m (t, x)) t x)) s (Θ (m (t, x)) t x) = Θ (m (t + s, x)) (t + s) x
    rw [h3 b x t hbr hb.1.1 hb.1.2, h3 b x (t + s) hbr hb.1.1 (by rw [← add_assoc]; exact hb.2),
      h3 b _ s hbr (by rw [h7]; exact hb.1.2) (by rw [h7]; exact hb.2), add_comm t s,
      (h1 b hbr).2.2.2.1]

end FurtherProofs.PropertyP
