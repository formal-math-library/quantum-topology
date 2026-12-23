/-
Morse knots of Euclidean 3-space whose critical points are at pairwise distinct heights.
-/
import Canon.Knot.BridgeNumber
import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.Knot.Perturbation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Morse knots with distinct critical values

A Morse knot of `ℝ³` may have several critical points of the height at the same level.  A small
vertical perturbation that is constant near each critical point moves the critical levels apart
without creating or destroying critical points: the perturbed knot is isotopic to the given one,
is a Morse knot with the same number of maxima, and its critical points are at pairwise distinct
heights.  So the bridge number may be computed on such knots only.

## Main results

* `Knot.Perturbation.exists_plateau_perturbation`: a Morse function on the circle becomes one with
  distinct critical values after adding a small function that is constant near its critical
  points.
* `Knot.Link.exists_isotopic_isMorse_distinct_critical_values`: every Morse knot is isotopic to a
  Morse knot with the same number of maxima and with distinct critical values.
* `Knot.bridgeNumber_eq_sInf_distinct_critical_values`: the bridge number is the least number of
  maxima on the Morse knots of the isotopy class that have distinct critical values.
-/

open Real Set Filter Topology
open scoped Manifold ContDiff

namespace Knot

namespace Perturbation

/-- Two cosines `cos (t - a)` and `cos (t - b)` are not both close to `1` unless `cos ((a - b) / 2)`
is close to `±1`: their sum is at most `2 |cos ((a - b) / 2)|`. -/
theorem cos_sub_add_cos_sub_le (t a b : ℝ) :
    cos (t - a) + cos (t - b) ≤ 2 * |cos ((a - b) / 2)| := by
  rw [cos_add_cos]
  have h1 : (t - a - (t - b)) / 2 = -((a - b) / 2) := by ring
  rw [h1, cos_neg, mul_assoc]
  have h2 : cos ((t - a + (t - b)) / 2) * cos ((a - b) / 2) ≤ |cos ((a - b) / 2)| := by
    calc cos ((t - a + (t - b)) / 2) * cos ((a - b) / 2)
        ≤ |cos ((t - a + (t - b)) / 2) * cos ((a - b) / 2)| := le_abs_self _
      _ = |cos ((t - a + (t - b)) / 2)| * |cos ((a - b) / 2)| := abs_mul _ _
      _ ≤ 1 * |cos ((a - b) / 2)| :=
        mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)
      _ = |cos ((a - b) / 2)| := one_mul _
  linarith

/-- For two distinct parameters of `[0, 2π)` the cosine of half their difference is not `±1`. -/
theorem abs_cos_half_sub_lt_one {a b : ℝ} (ha : a ∈ Ico 0 (2 * π)) (hb : b ∈ Ico 0 (2 * π))
    (hab : a ≠ b) : |cos ((a - b) / 2)| < 1 := by
  rw [abs_lt]
  have h1 : -π < (a - b) / 2 := by linarith [ha.1, hb.2]
  have h2 : (a - b) / 2 < π := by linarith [ha.2, hb.1]
  constructor
  · by_contra hcon
    have h3 : cos ((a - b) / 2) = -1 := le_antisymm (not_lt.1 hcon) (neg_one_le_cos _)
    have h4 : 0 < cos ((a - b) / 2 / 2) :=
      cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h5 := Real.cos_two_mul ((a - b) / 2 / 2)
    rw [show 2 * ((a - b) / 2 / 2) = (a - b) / 2 by ring, h3] at h5
    nlinarith
  · by_contra hcon
    have h3 : cos ((a - b) / 2) = 1 := le_antisymm (cos_le_one _) (not_lt.1 hcon)
    have h4 := (cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h3
    apply hab
    linarith

/-- A smooth step: a smooth function equal to `0` on `(-∞, 1 - 2η]` and to `1` on `[1 - η, ∞)`. -/
theorem exists_smooth_step {η : ℝ} (hη : 0 < η) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, x ≤ 1 - 2 * η → β x = 0) ∧ ∀ x, 1 - η ≤ x → β x = 1 := by
  refine ⟨fun x => Real.smoothTransition ((x - (1 - 2 * η)) / η), ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const η)
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hη]
    linarith

/-- **Separating the critical values of a Morse function on the circle.**  Let `h` be a smooth
`2π`-periodic function with only non-degenerate critical points.  For every `ε > 0` there is a
smooth `2π`-periodic function `φ`, of absolute value at most `ε` together with its derivative,
that is constant near each critical point of `h`, such that `h + φ` has no other critical points
than `h` and takes distinct values at critical points that are distinct modulo `2π`. -/
theorem exists_plateau_perturbation {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hp : Function.Periodic h (2 * π)) (hM : ∀ t, deriv h t = 0 → deriv (deriv h) t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Function.Periodic φ (2 * π) ∧ (∀ t, |φ t| ≤ ε) ∧
      (∀ t, |deriv φ t| ≤ ε) ∧
      (∀ t, deriv (fun s => h s + φ s) t = 0 → deriv h t = 0) ∧
      (∀ t, deriv h t = 0 → ∀ᶠ s in 𝓝 t, φ s = φ t) ∧
      ∀ s t, deriv h s = 0 → deriv h t = 0 → h s + φ s = h t + φ t →
        ∃ k : ℤ, s - t = k * (2 * π) := by
  have hT : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_cast)
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hdp : Function.Periodic (deriv h) (2 * π) := periodic_deriv hp
  -- the critical parameters in a period
  have hfin : {t | t ∈ Ico 0 (2 * π) ∧ deriv h t = 0}.Finite :=
    (NondegenerateCritical.finite_critical hh2 hM 0 (2 * π)).subset
      fun t ht => ⟨Ico_subset_Icc_self ht.1, ht.2⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset ℝ, ∀ s, s ∈ F ↔ s ∈ Ico 0 (2 * π) ∧ deriv h s = 0 :=
    ⟨hfin.toFinset, fun s => by simp⟩
  have hcrit : ∀ t, deriv h t = 0 → ∃ s ∈ F, ∃ k : ℤ, t - k * (2 * π) = s := by
    intro t ht
    obtain ⟨k, hk⟩ := exists_int_sub_mul_mem_Ico hT t
    refine ⟨t - k * (2 * π), (hF _).2 ⟨hk, ?_⟩, k, rfl⟩
    rw [hdp.sub_int_mul_eq k]
    exact ht
  -- a margin that separates them
  obtain ⟨m, hm, hm'⟩ := exists_pos_le_of_finite (ι := F × F)
    (fun p => if (p.1 : ℝ) = p.2 then 1 else 1 - |cos (((p.1 : ℝ) - p.2) / 2)|) (by
      rintro ⟨a, b⟩
      dsimp only
      split_ifs with hab
      · exact one_pos
      · have := abs_cos_half_sub_lt_one ((hF _).1 a.2).1 ((hF _).1 b.2).1 hab
        linarith)
  obtain ⟨η, hη, hηm⟩ : ∃ η > 0, 2 * η = m := ⟨m / 2, by positivity, by ring⟩
  have hsep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ t, 1 - 2 * η < cos (t - a) →
      cos (t - b) ≤ 1 - 2 * η := by
    intro a ha b hb hab t h1
    by_contra h2
    rw [not_le] at h2
    have h3 := cos_sub_add_cos_sub_le t a b
    have h4 := hm' (⟨a, ha⟩, ⟨b, hb⟩)
    simp only [if_neg hab] at h4
    linarith
  -- the plateau function: equal to `s` near each critical parameter `s` of the period
  obtain ⟨β, hβ, hβ0, hβ1⟩ := exists_smooth_step hη
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : ℝ → ℝ, ∀ t, φ₀ t = ∑ s ∈ F, s * β (cos (t - s)) := ⟨_, fun _ => rfl⟩
  have hφ₀s : ContDiff ℝ ∞ φ₀ := by
    have : φ₀ = fun t => ∑ s ∈ F, s * β (cos (t - s)) := funext hφ₀
    rw [this]
    exact ContDiff.sum fun s _ =>
      contDiff_const.mul (hβ.comp (contDiff_cos.comp (contDiff_id.sub contDiff_const)))
  have hφ₀diff : Differentiable ℝ φ₀ := hφ₀s.differentiable (by simp)
  have hφ₀p : Function.Periodic φ₀ (2 * π) := by
    intro t
    rw [hφ₀, hφ₀]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show t + 2 * π - s = t - s + 2 * π by ring, cos_add_two_pi]
  have hplat : ∀ s ∈ F, ∀ t, 1 - η < cos (t - s) → φ₀ t = s := by
    intro s hs t ht
    rw [hφ₀, Finset.sum_eq_single s]
    · rw [hβ1 _ ht.le, mul_one]
    · intro b hb hbs
      rw [hβ0 _ (hsep s hs b hb (Ne.symm hbs) t (by linarith)), mul_zero]
    · intro h
      exact absurd hs h
  have hplat' : ∀ s ∈ F, ∀ t, 1 - η < cos (t - s) → ∀ᶠ u in 𝓝 t, φ₀ u = s := by
    intro s hs t ht
    have hopen : IsOpen {u : ℝ | 1 - η < cos (u - s)} :=
      isOpen_lt continuous_const (continuous_cos.comp (continuous_id.sub continuous_const))
    filter_upwards [hopen.mem_nhds ht] with u hu using hplat s hs u hu
  have hderiv0 : ∀ s ∈ F, ∀ t, 1 - η < cos (t - s) → deriv φ₀ t = 0 := by
    intro s hs t ht
    have h1 : φ₀ =ᶠ[𝓝 t] fun _ => s := hplat' s hs t ht
    rw [h1.deriv_eq]
    simp
  have hcrit' : ∀ t, deriv h t = 0 →
      ∃ s ∈ F, ∃ k : ℤ, t - k * (2 * π) = s ∧ 1 - η < cos (t - s) := by
    intro t ht
    obtain ⟨s, hs, k, hk⟩ := hcrit t ht
    refine ⟨s, hs, k, hk, ?_⟩
    have h1 : t - s = k * (2 * π) := by linarith
    rw [h1, Real.cos_int_mul_two_pi]
    linarith
  -- off the plateaus the derivative of `h` is bounded away from zero
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ,
      ∀ t, g t = |deriv h t| + ∑ s ∈ F, max 0 (cos (t - s) - (1 - η)) := ⟨_, fun _ => rfl⟩
  have hgc : Continuous g := by
    have : g = fun t => |deriv h t| + ∑ s ∈ F, max 0 (cos (t - s) - (1 - η)) := funext hg
    rw [this]
    exact (NondegenerateCritical.continuous_deriv hh2).abs.add
      (continuous_finsetSum _ fun s _ => continuous_const.max
        ((continuous_cos.comp (continuous_id.sub continuous_const)).sub continuous_const))
  have hgp : Function.Periodic g (2 * π) := by
    intro t
    rw [hg, hg, hdp t]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show t + 2 * π - s = t - s + 2 * π by ring, cos_add_two_pi]
  have hgpos : ∀ t, 0 < g t := by
    intro t
    rw [hg]
    have hsum : 0 ≤ ∑ s ∈ F, max 0 (cos (t - s) - (1 - η)) :=
      Finset.sum_nonneg fun s _ => le_max_left _ _
    by_cases ht : deriv h t = 0
    · obtain ⟨s, hs, k, hk, hcos⟩ := hcrit' t ht
      have h1 : max 0 (cos (t - s) - (1 - η)) ≤ ∑ s ∈ F, max 0 (cos (t - s) - (1 - η)) :=
        Finset.single_le_sum (f := fun s => max 0 (cos (t - s) - (1 - η)))
          (fun s _ => le_max_left _ _) hs
      have h2 : 0 < max 0 (cos (t - s) - (1 - η)) := lt_max_of_lt_right (by linarith)
      have h3 : 0 ≤ |deriv h t| := abs_nonneg _
      linarith
    · have : 0 < |deriv h t| := abs_pos.2 ht
      linarith
  obtain ⟨μ, hμ, hμ'⟩ := exists_pos_le_of_periodic hT hgc hgp hgpos
  have hoff : ∀ t, (∀ s ∈ F, cos (t - s) ≤ 1 - η) → μ ≤ |deriv h t| := by
    intro t ht
    have h1 := hμ' t
    have h2 : ∑ s ∈ F, max 0 (cos (t - s) - (1 - η)) = 0 :=
      Finset.sum_eq_zero fun s hs => max_eq_left (by linarith [ht s hs])
    rw [hg, h2, add_zero] at h1
    exact h1
  -- bounds for the plateau function and its derivative
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, ∀ t, |φ₀ t| ≤ M₀ := by
    obtain ⟨t₀, -, ht₀⟩ := NondegenerateCritical.exists_forall_le_of_periodic
      (h := fun t => |φ₀ t|) hφ₀s.continuous.abs hT (fun t => by simp only; rw [hφ₀p t]) 0
    exact ⟨_, ht₀⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, ∀ t, |deriv φ₀ t| ≤ M₁ := by
    have hc : Continuous (deriv φ₀) :=
      NondegenerateCritical.continuous_deriv (hφ₀s.of_le (by norm_cast))
    obtain ⟨t₀, -, ht₀⟩ := NondegenerateCritical.exists_forall_le_of_periodic
      (h := fun t => |deriv φ₀ t|) hc.abs hT
      (fun t => by simp only; rw [periodic_deriv hφ₀p t]) 0
    exact ⟨_, ht₀⟩
  obtain ⟨M, hMpos, hMM₀, hMM₁⟩ : ∃ M > 0, (∀ t, |φ₀ t| ≤ M) ∧ ∀ t, |deriv φ₀ t| ≤ M := by
    have h0 : 0 ≤ M₀ := (abs_nonneg (φ₀ 0)).trans (hM₀ 0)
    refine ⟨max M₀ M₁ + 1, by positivity, fun t => ?_, fun t => ?_⟩
    · linarith [hM₀ t, le_max_left M₀ M₁]
    · linarith [hM₁ t, le_max_right M₀ M₁]
  -- the size of the perturbation: small, and outside a finite set of bad values
  obtain ⟨δ, hδpos, hδM1, hδM2, hδbad⟩ : ∃ δ > 0, δ * M ≤ ε ∧ δ * M < μ ∧
      δ ∉ (F ×ˢ F).image fun p : ℝ × ℝ => (h p.2 - h p.1) / (p.1 - p.2) := by
    have hδ₀ : 0 < min (ε / M) (μ / (2 * M)) :=
      lt_min (div_pos hε hMpos) (div_pos hμ (by positivity))
    obtain ⟨δ, hδmem, hδbad⟩ := (Ioo_infinite hδ₀).exists_notMem_finset
      ((F ×ˢ F).image fun p : ℝ × ℝ => (h p.2 - h p.1) / (p.1 - p.2))
    refine ⟨δ, hδmem.1, ?_, ?_, hδbad⟩
    · have h1 : δ ≤ ε / M := hδmem.2.le.trans (min_le_left _ _)
      calc δ * M ≤ ε / M * M := mul_le_mul_of_nonneg_right h1 hMpos.le
        _ = ε := div_mul_cancel₀ ε hMpos.ne'
    · have h1 : δ ≤ μ / (2 * M) := hδmem.2.le.trans (min_le_right _ _)
      have h2 : δ * M ≤ μ / (2 * M) * M := mul_le_mul_of_nonneg_right h1 hMpos.le
      have e : μ / (2 * M) * M = μ / 2 := by field_simp
      linarith
  have hinj : ∀ a ∈ F, ∀ b ∈ F, h a + δ * a = h b + δ * b → a = b := by
    intro a ha b hb hab
    by_contra hne
    apply hδbad
    refine Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, ?_⟩
    have hsub : a - b ≠ 0 := sub_ne_zero.2 hne
    show (h b - h a) / (a - b) = δ
    rw [div_eq_iff hsub]
    linarith
  have hδφ : ∀ t, |δ * φ₀ t| ≤ δ * M := fun t => by
    rw [abs_mul, abs_of_pos hδpos]
    exact mul_le_mul_of_nonneg_left (hMM₀ t) hδpos.le
  have hδφ' : ∀ t, |δ * deriv φ₀ t| ≤ δ * M := fun t => by
    rw [abs_mul, abs_of_pos hδpos]
    exact mul_le_mul_of_nonneg_left (hMM₁ t) hδpos.le
  have hderiv : ∀ t, deriv (fun t => δ * φ₀ t) t = δ * deriv φ₀ t := fun t =>
    deriv_const_mul δ (hφ₀diff t)
  refine ⟨fun t => δ * φ₀ t, contDiff_const.mul hφ₀s, fun t => by simp only; rw [hφ₀p t],
    fun t => (hδφ t).trans hδM1, fun t => by rw [hderiv]; exact (hδφ' t).trans hδM1, ?_, ?_, ?_⟩
  · -- the sum has no critical point that `h` does not have
    intro t ht
    have hd : deriv (fun s => h s + δ * φ₀ s) t = deriv h t + δ * deriv φ₀ t := by
      rw [deriv_fun_add (hdiff t) ((hφ₀diff t).const_mul δ), hderiv]
    rw [hd] at ht
    by_cases hplateau : ∃ s ∈ F, 1 - η < cos (t - s)
    · obtain ⟨s, hs, hts⟩ := hplateau
      rw [hderiv0 s hs t hts, mul_zero, add_zero] at ht
      exact ht
    · push Not at hplateau
      exfalso
      have h1 := hoff t hplateau
      have h3 : deriv h t = -(δ * deriv φ₀ t) := by linarith
      rw [h3, abs_neg] at h1
      linarith [hδφ' t]
  · -- the perturbation is constant near the critical points of `h`
    intro t ht
    obtain ⟨s, hs, k, hk, hcos⟩ := hcrit' t ht
    filter_upwards [hplat' s hs t hcos] with u hu
    rw [hu, hplat s hs t hcos]
  · -- critical points that are distinct modulo `2π` get distinct values
    intro s t hs ht hst
    obtain ⟨a, ha, k, hk, hcosa⟩ := hcrit' s hs
    obtain ⟨b, hb, l, hl, hcosb⟩ := hcrit' t ht
    have h1 : h s = h a := by rw [← hk, hp.sub_int_mul_eq k]
    have h2 : h t = h b := by rw [← hl, hp.sub_int_mul_eq l]
    simp only at hst
    rw [hplat a ha s hcosa, hplat b hb t hcosb, h1, h2] at hst
    have hab := hinj a ha b hb hst
    refine ⟨k - l, ?_⟩
    push_cast
    linarith

end Perturbation

namespace Link

open Perturbation

/-- **Morse knots with distinct critical values.**  Every Morse knot of `ℝ³` is isotopic, by an
arbitrarily small vertical perturbation, to a Morse knot on which the height has the same number
of maxima and takes distinct values at distinct critical points: two critical parameters at the
same height are parameters of the same point of the knot. -/
theorem exists_isotopic_isMorse_distinct_critical_values
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧
      (∀ s t, deriv (K'.height 0) s = 0 → deriv (K'.height 0) t = 0 →
        K'.height 0 s = K'.height 0 t → K' 0 s = K' 0 t) ∧
      (heightMaxima K').encard = (heightMaxima K).encard := by
  obtain ⟨ε, hε, hpert⟩ := K.exists_pos_forall_isotopic_add
  have hsmooth : ContDiff ℝ ∞ (K.height 0) := K.contDiff_coord 0 2
  have hper : Function.Periodic (K.height 0) (2 * π) := K.periodic_coord 0 2
  obtain ⟨φ, hφs, hφp, hφ0, hφ1, hcrit, hconst, hdist⟩ :=
    exists_plateau_perturbation hsmooth hper (hK 0) hε
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨K', hK', hiso⟩ := hpert (fun _ t => φ t • e) (fun _ => hφs.smul contDiff_const)
    (fun _ t => by simp only; rw [hφp t])
    (fun _ t => by rw [norm_smul, he, mul_one, Real.norm_eq_abs]; exact hφ0 t)
    (fun _ t => by
      have hd : HasDerivAt (fun t => φ t • e) (deriv φ t • e) t :=
        ((hφs.differentiable (by simp) t).hasDerivAt).smul_const e
      rw [hd.deriv, norm_smul, he, mul_one, Real.norm_eq_abs]
      exact hφ1 t)
  have hheight : ∀ t, K'.height 0 t = K.height 0 t + φ t := by
    intro t
    show K' 0 t 2 = K 0 t 2 + φ t
    rw [hK' 0 t]
    simp [e]
  have hheight' : K'.height 0 = fun t => K.height 0 t + φ t := funext hheight
  have hcrit' : ∀ t, deriv (K'.height 0) t = 0 → deriv (K.height 0) t = 0 := by
    intro t ht
    rw [hheight'] at ht
    exact hcrit t ht
  have hev : ∀ t, deriv (K.height 0) t = 0 →
      K'.height 0 =ᶠ[𝓝 t] fun s => K.height 0 s + φ t := by
    intro t ht
    filter_upwards [hconst t ht] with s hs
    rw [hheight s, hs]
  have hmax : ∀ t, IsLocalMax (K'.height 0) t ↔ IsLocalMax (K.height 0) t := by
    intro t
    constructor
    · intro h
      filter_upwards [h, hev t (hcrit' t h.deriv_eq_zero)] with s hs hs'
      have h1 := hheight t
      linarith
    · intro h
      filter_upwards [h, hev t h.deriv_eq_zero] with s hs hs'
      have h1 := hheight t
      linarith
  refine ⟨K', hiso, ?_, ?_, ?_⟩
  · intro i t ht
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h0 := hcrit' t ht
    have h1 : deriv (K'.height 0) =ᶠ[𝓝 t] deriv (K.height 0) := by
      filter_upwards [(hev t h0).eventually_nhds] with u hu
      have hu' : K'.height 0 =ᶠ[𝓝 u] fun s => K.height 0 s + φ t := hu
      rw [hu'.deriv_eq, deriv_add_const]
    rw [h1.deriv_eq]
    exact hK 0 t h0
  · intro s t hs ht hst
    rw [hheight s, hheight t] at hst
    obtain ⟨k, hk⟩ := hdist s t (hcrit' s hs) (hcrit' t ht) hst
    have h1 : s = t + k * (2 * π) := by linarith
    rw [h1]
    exact (K'.periodic 0).int_mul k t
  · have h1 := K'.encard_setOf_isLocalMax_coord 0 2
    have h2 := K.encard_setOf_isLocalMax_coord 0 2
    have h3 : {t | t ∈ Set.Ico 0 (2 * π) ∧ IsLocalMax (fun s => K' 0 s 2) t} =
        {t | t ∈ Set.Ico 0 (2 * π) ∧ IsLocalMax (fun s => K 0 s 2) t} := by
      ext t
      exact and_congr_right fun _ => hmax t
    rw [h3] at h1
    exact h1.trans h2.symm

end Link

/-- The bridge number of a knot is also the least number of maxima of the height on the Morse
knots of its isotopy class on which distinct critical points are at distinct heights. -/
theorem bridgeNumber_eq_sInf_distinct_critical_values
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    bridgeNumber K =
      sInf {n : ℕ | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧ K'.IsMorse ∧
        (∀ s t, deriv (K'.height 0) s = 0 → deriv (K'.height 0) t = 0 →
          K'.height 0 s = K'.height 0 t → K' 0 s = K' 0 t) ∧
        (heightMaxima K').encard = n} := by
  unfold bridgeNumber
  congr 1
  ext n
  constructor
  · rintro ⟨K', hiso, hM, hn⟩
    obtain ⟨K'', hiso', hM', hd, hn'⟩ := K'.exists_isotopic_isMorse_distinct_critical_values hM
    exact ⟨K'', hiso.trans hiso', hM', hd, hn'.trans hn⟩
  · rintro ⟨K', hiso, hM, -, hn⟩
    exact ⟨K', hiso, hM, hn⟩

end Knot
