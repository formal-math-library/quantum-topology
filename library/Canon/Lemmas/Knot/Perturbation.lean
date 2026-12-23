/-
Small perturbations of parametrized links in a normed space.
-/
import Canon.Lemmas.Knot.CurveFamily
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Small perturbations of links

A closed curve in a normed space that is embedded (periodic, injective on a period, with
nowhere-vanishing velocity) is bi-Lipschitz for the distance of the circle, and therefore stays
embedded under perturbations that are small in the `C^1` sense.  For links this gives an isotopy
from a link to each of its small perturbations.

## Main results

* `Knot.Perturbation.exists_bilipschitz_of_embedded`: the bi-Lipschitz bound of an embedded closed
  curve.
* `Knot.Perturbation.exists_pos_forall_add_embedded`: embedded closed curves are stable under
  perturbations with small derivative.
* `Knot.Link.exists_pos_le_norm_sub`: distinct components of a link are at positive distance.
* `Knot.Link.exists_pos_forall_isotopic_add`: a link in a normed space is isotopic to every
  sufficiently small perturbation of it.
-/

open Real
open scoped Manifold ContDiff

namespace Knot

namespace Perturbation

/-- Every real number differs from a point of `[0, T)` by an integer multiple of `T`. -/
theorem exists_int_sub_mul_mem_Ico {T : ℝ} (hT : 0 < T) (a : ℝ) :
    ∃ n : ℤ, a - n * T ∈ Set.Ico 0 T := by
  refine ⟨⌊a / T⌋, ?_, ?_⟩
  · have h1 := Int.floor_le (a / T)
    have h2 : (⌊a / T⌋ : ℝ) * T ≤ a := by
      calc (⌊a / T⌋ : ℝ) * T ≤ (a / T) * T := mul_le_mul_of_nonneg_right h1 hT.le
        _ = a := div_mul_cancel₀ a hT.ne'
    linarith
  · have h1 := Int.lt_floor_add_one (a / T)
    have h2 : a < ((⌊a / T⌋ : ℝ) + 1) * T := by
      calc a = (a / T) * T := (div_mul_cancel₀ a hT.ne').symm
        _ < ((⌊a / T⌋ : ℝ) + 1) * T := mul_lt_mul_of_pos_right h1 hT
    linarith

/-- A continuous periodic positive function is bounded below by a positive constant. -/
theorem exists_pos_le_of_periodic {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : Continuous f)
    (hper : Function.Periodic f T) (hpos : ∀ t, 0 < f t) : ∃ m > 0, ∀ t, m ≤ f t := by
  obtain ⟨x, -, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hT.le) hf.continuousOn
  refine ⟨f x, hpos x, fun t => ?_⟩
  obtain ⟨n, hn⟩ := exists_int_sub_mul_mem_Ico hT t
  have h1 : f (t - n * T) = f t := hper.sub_int_mul_eq n
  rw [← h1]
  exact isMinOn_iff.1 hmin _ (Set.Ico_subset_Icc_self hn)

/-- A continuous periodic function is uniformly continuous. -/
theorem uniformContinuous_of_periodic {α : Type*} [PseudoMetricSpace α] {f : ℝ → α} {T : ℝ}
    (hT : 0 < T) (hf : Continuous f) (hper : Function.Periodic f T) : UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have huc : UniformContinuousOn f (Set.Icc (-T) (2 * T)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨min δ T, lt_min hδ hT, ?_⟩
  intro a b hab
  obtain ⟨n, hn⟩ := exists_int_sub_mul_mem_Ico hT a
  have hd : dist (a - n * T) (b - n * T) = dist a b := by
    rw [Real.dist_eq, Real.dist_eq]
    congr 1
    ring
  have hab' : |a - b| < T := by
    rw [← Real.dist_eq]
    exact lt_of_lt_of_le hab (min_le_right _ _)
  rw [abs_lt] at hab'
  have ha : a - n * T ∈ Set.Icc (-T) (2 * T) := ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hb : b - n * T ∈ Set.Icc (-T) (2 * T) := ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have := h _ ha _ hb (by rw [hd]; exact lt_of_lt_of_le hab (min_le_left _ _))
  rwa [hper.sub_int_mul_eq n, hper.sub_int_mul_eq n] at this

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ → E} {T : ℝ}
    (hper : Function.Periodic k T) : Function.Periodic (deriv k) T := by
  intro t
  have h1 : (fun x => k (x + T)) = k := funext hper
  have h2 : deriv (fun x => k (x + T)) t = deriv k (t + T) := deriv_comp_add_const _ _ _
  rw [← h2, h1]

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ m > 0, ∀ i, m ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i0, hi0⟩ := Finite.exists_min f
    exact ⟨f i0, hf i0, hi0⟩

/-- **Bi-Lipschitz bound for an embedded closed curve.**  A `C^1` curve of period `2π` that is
injective on a period and has nowhere-vanishing derivative satisfies, for a constant `c > 0`:
its speed is at least `c`, and `c * |s - t| ≤ ‖k s - k t‖` whenever `|s - t| ≤ π`. -/
theorem exists_bilipschitz_of_embedded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ → E) (hk : ContDiff ℝ 1 k) (hper : Function.Periodic k (2 * π))
    (hinj : ∀ s t, k s = k t → ∃ n : ℤ, s - t = n * (2 * π)) (hd : ∀ t, deriv k t ≠ 0) :
    ∃ c > 0, (∀ t, c ≤ ‖deriv k t‖) ∧ ∀ s t, |s - t| ≤ π → c * |s - t| ≤ ‖k s - k t‖ := by
  have hT : (0 : ℝ) < 2 * π := by positivity
  have hdc : Continuous (deriv k) := hk.continuous_deriv le_rfl
  have hdper : Function.Periodic (deriv k) (2 * π) := periodic_deriv hper
  obtain ⟨m0, hm0, hm0le⟩ := exists_pos_le_of_periodic hT hdc.norm
    (fun t => by simp [hdper t]) (fun t => norm_pos_iff.2 (hd t))
  have huc := uniformContinuous_of_periodic hT hdc hdper
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδle⟩ := huc (m0 / 2) (half_pos hm0)
  -- the local bound
  have hloc : ∀ s t, |s - t| < δ → m0 / 2 * |s - t| ≤ ‖k s - k t‖ := by
    intro s t hst
    let f : ℝ → E := fun τ => k τ - τ • deriv k t
    have hfd : ∀ τ, HasDerivAt f (deriv k τ - deriv k t) τ := by
      intro τ
      have h1 : HasDerivAt k (deriv k τ) τ := (hk.differentiable one_ne_zero τ).hasDerivAt
      have h2 : HasDerivAt (fun τ : ℝ => τ • deriv k t) ((1 : ℝ) • deriv k t) τ :=
        (hasDerivAt_id τ).smul_const (deriv k t)
      have h3 := h1.sub h2
      rw [one_smul] at h3
      exact h3
    have hbound : ‖f s - f t‖ ≤ m0 / 2 * ‖s - t‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.uIcc t s)
        (fun x _ => (hfd x).differentiableAt) ?_ (convex_uIcc t s) Set.left_mem_uIcc
        Set.right_mem_uIcc
      intro x hx
      rw [(hfd x).deriv]
      have hx' : dist x t < δ := by
        rw [Real.dist_eq]
        have h3 : |x - t| ≤ |s - t| := Set.abs_sub_left_of_mem_uIcc hx
        exact lt_of_le_of_lt h3 hst
      have := hδle hx'
      rw [dist_eq_norm] at this
      exact this.le
    have heq : k s - k t = (f s - f t) + (s - t) • deriv k t := by
      simp only [f]
      rw [sub_smul]
      abel
    have h3 : ‖(s - t) • deriv k t‖ = |s - t| * ‖deriv k t‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have h5 : ‖(s - t) • deriv k t‖ ≤ ‖(f s - f t) + (s - t) • deriv k t‖ + ‖f s - f t‖ := by
      have := norm_sub_le ((f s - f t) + (s - t) • deriv k t) (f s - f t)
      simpa using this
    rw [Real.norm_eq_abs] at hbound
    rw [heq]
    have h4 : m0 * |s - t| ≤ |s - t| * ‖deriv k t‖ := by
      nlinarith [abs_nonneg (s - t), hm0le t]
    linarith
  -- the global bound
  have hglob : ∃ m1 > 0, ∀ s t, δ / 2 ≤ |s - t| → |s - t| ≤ π → m1 ≤ ‖k s - k t‖ := by
    let C : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) (2 * π) ×ˢ Set.Icc (-π) (3 * π)) ∩
      {p : ℝ × ℝ | δ / 2 ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ π}
    have hCcompact : IsCompact C := by
      have hcl : IsClosed {p : ℝ × ℝ | δ / 2 ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ π} := by
        apply IsClosed.inter
        · exact isClosed_le continuous_const
            (continuous_abs.comp (continuous_fst.sub continuous_snd))
        · exact isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_snd))
            continuous_const
      exact (isCompact_Icc.prod isCompact_Icc).inter_right hcl
    have hFcont : ContinuousOn (fun p : ℝ × ℝ => ‖k p.1 - k p.2‖) C := by
      have hkc : Continuous k := hk.continuous
      exact ((hkc.comp continuous_fst).sub (hkc.comp continuous_snd)).norm.continuousOn
    have hreduce : ∀ s t, δ / 2 ≤ |s - t| → |s - t| ≤ π →
        ∃ p ∈ C, ‖k p.1 - k p.2‖ = ‖k s - k t‖ := by
      intro s t h1 h2
      obtain ⟨n, hn⟩ := exists_int_sub_mul_mem_Ico hT s
      have h2' := abs_le.1 h2
      have e : s - n * (2 * π) - (t - n * (2 * π)) = s - t := sub_sub_sub_cancel_right _ _ _
      refine ⟨(s - n * (2 * π), t - n * (2 * π)), ⟨⟨⟨hn.1, hn.2.le⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · show -π ≤ t - n * (2 * π)
        linarith [hn.1]
      · show t - n * (2 * π) ≤ 3 * π
        linarith [hn.2]
      · show δ / 2 ≤ |s - n * (2 * π) - (t - n * (2 * π))|
        rw [e]
        exact h1
      · show |s - n * (2 * π) - (t - n * (2 * π))| ≤ π
        rw [e]
        exact h2
      · show ‖k (s - n * (2 * π)) - k (t - n * (2 * π))‖ = ‖k s - k t‖
        rw [hper.sub_int_mul_eq n, hper.sub_int_mul_eq n]
    rcases C.eq_empty_or_nonempty with hC | hC
    · refine ⟨1, one_pos, fun s t h1 h2 => ?_⟩
      obtain ⟨p, hp, -⟩ := hreduce s t h1 h2
      rw [hC] at hp
      exact absurd hp (Set.notMem_empty _)
    · obtain ⟨p, hp, hmin⟩ := hCcompact.exists_isMinOn hC hFcont
      refine ⟨‖k p.1 - k p.2‖, ?_, fun s t h1 h2 => ?_⟩
      · show 0 < ‖k p.1 - k p.2‖
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        obtain ⟨n, hn⟩ := hinj _ _ heq
        obtain ⟨-, h1, h2⟩ := hp
        rw [hn] at h1 h2
        have hn0 : n = 0 := by
          by_contra hne
          have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          rw [abs_mul, abs_of_pos hT] at h2
          nlinarith [pi_pos]
        rw [hn0] at h1
        simp at h1
        linarith
      · obtain ⟨q, hq, hqe⟩ := hreduce s t h1 h2
        rw [← hqe]
        exact isMinOn_iff.1 hmin q hq
  obtain ⟨m1, hm1, hm1le⟩ := hglob
  refine ⟨min (m0 / 2) (m1 / π), lt_min (half_pos hm0) (div_pos hm1 pi_pos), fun t => ?_,
    fun s t hst => ?_⟩
  · exact le_trans (min_le_left _ _) (by linarith [hm0le t])
  · rcases lt_or_ge |s - t| δ with h | h
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)) (hloc s t h)
    · have h1 : min (m0 / 2) (m1 / π) * |s - t| ≤ m1 / π * π :=
        mul_le_mul (min_le_right _ _) hst (abs_nonneg _) (div_pos hm1 pi_pos).le
      rw [div_mul_cancel₀ _ pi_pos.ne'] at h1
      exact le_trans h1 (hm1le s t (by linarith) hst)

/-- **Embedded closed curves form an open set in the `C^1` topology.**  For a `C^1` curve `k` of
period `2π`, injective on a period and with nowhere-vanishing derivative, there is `c > 0` such
that `k + p` has the same properties for every differentiable `2π`-periodic `p` whose derivative
has norm at most `c` everywhere. -/
theorem exists_pos_forall_add_embedded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ → E) (hk : ContDiff ℝ 1 k) (hper : Function.Periodic k (2 * π))
    (hinj : ∀ s t, k s = k t → ∃ n : ℤ, s - t = n * (2 * π)) (hd : ∀ t, deriv k t ≠ 0) :
    ∃ c > 0, ∀ p : ℝ → E, Differentiable ℝ p → Function.Periodic p (2 * π) →
      (∀ t, ‖deriv p t‖ ≤ c) →
      (∀ t, deriv (fun t => k t + p t) t ≠ 0) ∧
        ∀ s t, k s + p s = k t + p t → ∃ n : ℤ, s - t = n * (2 * π) := by
  obtain ⟨c, hc, hc1, hc2⟩ := exists_bilipschitz_of_embedded k hk hper hinj hd
  refine ⟨c / 2, half_pos hc, fun p hp hpper hpd => ⟨fun t h0 => ?_, fun s t hst => ?_⟩⟩
  · have h1 : deriv (fun t => k t + p t) t = deriv k t + deriv p t :=
      deriv_add (hk.differentiable one_ne_zero t) (hp t)
    rw [h1] at h0
    have h2 : deriv k t = -deriv p t := eq_neg_of_add_eq_zero_left h0
    have h3 := hc1 t
    rw [h2, norm_neg] at h3
    exact (hpd t).not_gt ((half_lt_self hc).trans_le h3)
  · have hT : (0 : ℝ) < 2 * π := by positivity
    let n : ℤ := round ((s - t) / (2 * π))
    refine ⟨n, ?_⟩
    have hround : |(s - t) / (2 * π) - n| ≤ 1 / 2 := abs_sub_round _
    have hst' : |s - (t + n * (2 * π))| ≤ π := by
      have e : s - (t + n * (2 * π)) = ((s - t) / (2 * π) - n) * (2 * π) := by
        field_simp
        ring
      rw [e, abs_mul, abs_of_pos hT]
      nlinarith [pi_pos]
    have hk' : k (t + n * (2 * π)) = k t := (hper.int_mul n) t
    have hp' : p (t + n * (2 * π)) = p t := (hpper.int_mul n) t
    have h1 : k s - k (t + n * (2 * π)) = p (t + n * (2 * π)) - p s := by
      rw [hk', hp']
      have h2 : k s + p s - (k t + p s) = k t + p t - (k t + p s) := by rw [hst]
      simpa using h2
    have h2 := hc2 s (t + n * (2 * π)) hst'
    rw [h1] at h2
    have h3 : ‖p (t + n * (2 * π)) - p s‖ ≤ c / 2 * ‖t + n * (2 * π) - s‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (fun x _ => hp x)
        (fun x _ => hpd x) convex_univ (Set.mem_univ _) (Set.mem_univ _)
    rw [Real.norm_eq_abs, abs_sub_comm] at h3
    have h4 : |s - (t + n * (2 * π))| = 0 := by
      nlinarith [abs_nonneg (s - (t + n * (2 * π)))]
    have h5 := abs_eq_zero.1 h4
    linarith


end Perturbation

namespace Link

open Perturbation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Distinct components of a link in a normed space are at positive distance from each other. -/
theorem exists_pos_le_norm_sub (L : Link 𝓘(ℝ, F) F n) :
    ∃ d > 0, ∀ i j, i ≠ j → ∀ s t, d ≤ ‖L i s - L j t‖ := by
  have hT : (0 : ℝ) < 2 * π := by positivity
  have hpair : ∀ p : Fin n × Fin n, ∃ d > 0, p.1 ≠ p.2 → ∀ s t, d ≤ ‖L p.1 s - L p.2 t‖ := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    · have hcont : ContinuousOn (fun p : ℝ × ℝ => ‖L i p.1 - L j p.2‖)
          (Set.Icc (0 : ℝ) (2 * π) ×ˢ Set.Icc (0 : ℝ) (2 * π)) := by
        have hi : Continuous (L i) := (L.contDiff i).continuous
        have hj : Continuous (L j) := (L.contDiff j).continuous
        exact ((hi.comp continuous_fst).sub (hj.comp continuous_snd)).norm.continuousOn
      have hne : (Set.Icc (0 : ℝ) (2 * π) ×ˢ Set.Icc (0 : ℝ) (2 * π)).Nonempty :=
        ⟨(0, 0), ⟨Set.left_mem_Icc.2 hT.le, Set.left_mem_Icc.2 hT.le⟩⟩
      obtain ⟨p, -, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne hcont
      refine ⟨‖L i p.1 - L j p.2‖, ?_, fun _ s t => ?_⟩
      · show 0 < ‖L i p.1 - L j p.2‖
        rw [norm_pos_iff, sub_ne_zero]
        exact fun h => hij (L.injective h).1
      · obtain ⟨a, ha⟩ := exists_int_sub_mul_mem_Ico hT s
        obtain ⟨b, hb⟩ := exists_int_sub_mul_mem_Ico hT t
        have h1 := isMinOn_iff.1 hmin (s - a * (2 * π), t - b * (2 * π))
          ⟨Set.Ico_subset_Icc_self ha, Set.Ico_subset_Icc_self hb⟩
        have h2 : L i (s - a * (2 * π)) = L i s := (L.periodic i).sub_int_mul_eq a
        have h3 : L j (t - b * (2 * π)) = L j t := (L.periodic j).sub_int_mul_eq b
        simp only [h2, h3] at h1
        exact h1
  choose d hd hd' using hpair
  obtain ⟨m, hm, hm'⟩ := exists_pos_le_of_finite d hd
  exact ⟨m, hm, fun i j hij s t => le_trans (hm' (i, j)) (hd' (i, j) hij s t)⟩

/-- **A link is isotopic to its small perturbations.**  For a link `L` in a normed space there is
`ε > 0` such that, for all smooth `2π`-periodic curves `q i` whose values and derivatives have
norm at most `ε`, the curves `L i + q i` form a link, and this link is isotopic to `L`. -/
theorem exists_pos_forall_isotopic_add (L : Link 𝓘(ℝ, F) F n) :
    ∃ ε > 0, ∀ q : Fin n → ℝ → F, (∀ i, ContDiff ℝ ∞ (q i)) →
      (∀ i, Function.Periodic (q i) (2 * π)) → (∀ i t, ‖q i t‖ ≤ ε) →
      (∀ i t, ‖deriv (q i) t‖ ≤ ε) →
      ∃ L' : Link 𝓘(ℝ, F) F n, (∀ i t, L' i t = L i t + q i t) ∧ L.IsotopicB L' := by
  have hcomp : ∀ i, ∃ c > 0, ∀ p : ℝ → F, Differentiable ℝ p → Function.Periodic p (2 * π) →
      (∀ t, ‖deriv p t‖ ≤ c) →
      (∀ t, deriv (fun t => L i t + p t) t ≠ 0) ∧
        ∀ s t, L i s + p s = L i t + p t → ∃ k : ℤ, s - t = k * (2 * π) := fun i =>
    exists_pos_forall_add_embedded (L i) ((L.contDiff i).of_le ENat.LEInfty.out)
      (L.periodic i) (fun s t h => (L.injective h).2) (L.deriv_ne_zero i)
  choose c hc hc' using hcomp
  obtain ⟨cmin, hcmin, hcmin'⟩ := exists_pos_le_of_finite c hc
  obtain ⟨d, hd, hd'⟩ := L.exists_pos_le_norm_sub
  refine ⟨min cmin (d / 3), lt_min hcmin (by positivity), fun q hq hqper hq0 hq1 => ?_⟩
  have hlink : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (∀ i t, deriv (fun t => L i t + u • q i t) t ≠ 0) ∧
        ∀ i j s t, L i s + u • q i s = L j t + u • q j t →
          i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro u hu
    have hu' : |u| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
    have hp : ∀ i, Differentiable ℝ (fun t => u • q i t) := fun i =>
      ((hq i).differentiable (by simp)).const_smul u
    have hpper : ∀ i, Function.Periodic (fun t => u • q i t) (2 * π) := fun i t => by
      show u • q i (t + 2 * π) = u • q i t
      rw [hqper i t]
    have hpd : ∀ i t, ‖deriv (fun t => u • q i t) t‖ ≤ c i := by
      intro i t
      have hds : deriv (fun t => u • q i t) t = u • deriv (q i) t :=
        (((hq i).differentiable (by simp) t).hasDerivAt.const_smul u).deriv
      rw [hds, norm_smul, Real.norm_eq_abs]
      calc |u| * ‖deriv (q i) t‖ ≤ 1 * min cmin (d / 3) :=
            mul_le_mul hu' (hq1 i t) (norm_nonneg _) zero_le_one
        _ ≤ c i := by
            rw [one_mul]
            exact le_trans (min_le_left _ _) (hcmin' i)
    refine ⟨fun i t => (hc' i _ (hp i) (hpper i) (hpd i)).1 t, fun i j s t h => ?_⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, (hc' i _ (hp i) (hpper i) (hpd i)).2 s t h⟩
    · exfalso
      have h1 : L i s - L j t = u • q j t - u • q i s := by
        have h2 : L i s + u • q i s - (L j t + u • q i s) = L j t + u • q j t - (L j t + u • q i s) :=
          by rw [h]
        simpa using h2
      have h3 : ‖u • q j t - u • q i s‖ ≤ d / 3 + d / 3 := by
        refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          calc |u| * ‖q j t‖ ≤ 1 * min cmin (d / 3) :=
                mul_le_mul hu' (hq0 j t) (norm_nonneg _) zero_le_one
            _ ≤ d / 3 := by
                rw [one_mul]
                exact min_le_right _ _
        · rw [norm_smul, Real.norm_eq_abs]
          calc |u| * ‖q i s‖ ≤ 1 * min cmin (d / 3) :=
                mul_le_mul hu' (hq0 i s) (norm_nonneg _) zero_le_one
            _ ≤ d / 3 := by
                rw [one_mul]
                exact min_le_right _ _
      have h4 := hd' i j hij s t
      rw [h1] at h4
      linarith
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hderiv1 : ∀ i t, deriv (fun t => L i t + q i t) t ≠ 0 := by
    intro i t
    have := (hlink 1 h1mem).1 i t
    simpa using this
  have hinj1 : ∀ i j s t, L i s + q i s = L j t + q j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro i j s t h
    exact (hlink 1 h1mem).2 i j s t (by simpa using h)
  let L' : Link 𝓘(ℝ, F) F n := ofContDiff (fun i t => L i t + q i t)
    (fun i => (L.contDiff i).add (hq i))
    (fun i t => by
      show L i (t + 2 * π) + q i (t + 2 * π) = L i t + q i t
      rw [L.periodic i t, hqper i t])
    hderiv1 hinj1
  refine ⟨L', fun i t => rfl, ?_⟩
  refine isotopic_of_curveFamily L L' (fun u i t => L i t + u • q i t) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 := (L.contDiff i).comp contDiff_snd
    have hq' : ContDiff ℝ ∞ fun p : ℝ × ℝ => q i p.2 := (hq i).comp contDiff_snd
    exact hL.add (contDiff_fst.smul hq')
  · intro u _ i t
    show L i (t + 2 * π) + u • q i (t + 2 * π) = L i t + u • q i t
    rw [L.periodic i t, hqper i t]
  · exact fun u hu => (hlink u hu).1
  · exact fun u hu => (hlink u hu).2
  · intro i t
    show L i t + (0 : ℝ) • q i t = L i t
    rw [zero_smul, add_zero]
  · intro i t
    show L i t + (1 : ℝ) • q i t = L i t + q i t
    rw [one_smul]

end Link

end Knot
