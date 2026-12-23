import Canon.Lemmas.Knot.OrientedImage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Transport of a run of a curve into a simple closed curve

A simple closed regular curve `g` in a real normed space is a closed curve, injective modulo its
period, with nowhere vanishing velocity.  A regular curve that stays inside the image of `g` over
an interval runs along `g` there, in one of the two directions and without stopping.  This file
makes that precise, and deduces that a component of a link inside a component of another link is
the whole of it.

## Main results

* `Knot.Link.exists_transport`: a regular curve `γ` with values in the image of `g` on `[a, b]`
  is `x ↦ g (θ + σ * ψ x)` there, for a sign `σ` and a continuous strictly increasing `ψ` with
  `ψ 0 = 0`; inside the interval the velocities of the two curves are proportional, with the
  sign `σ`.
* `Knot.Link.range_eq_of_range_subset`: a component of a link whose image lies in the image of a
  component of another link has the same image.
-/

open scoped Manifold ContDiff

open Set

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Transport of a run into a simple closed curve.**  Let `g` be a smooth closed curve, injective
modulo its period `2π`, with nowhere vanishing velocity, and let `γ` be a smooth curve with nowhere
vanishing velocity that has values in the image of `g` on an interval `[a, b]` around `0`, with
`γ 0 = g θ`.  Then `γ` runs along `g` in one direction on `[a, b]`: there are a sign `σ = ±1` and
a continuous strictly increasing function `ψ` on `[a, b]` with `ψ 0 = 0` and
`γ x = g (θ + σ * ψ x)`, and at every interior point the velocity of `g` at `θ + σ * ψ x` is a
multiple of the velocity of `γ` at `x` by a factor of the sign of `σ`. -/
theorem exists_transport {γ g : ℝ → F} (hγ : ContDiff ℝ ∞ γ) (hγd : ∀ t, deriv γ t ≠ 0)
    (hg : ContDiff ℝ ∞ g) (hper : Function.Periodic g (2 * Real.pi)) (hgd : ∀ t, deriv g t ≠ 0)
    (hinj : ∀ s t, g s = g t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {a b θ : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) (h0 : γ 0 = g θ)
    (hsub : ∀ x ∈ Icc a b, γ x ∈ range g) :
    ∃ (σ : ℝ) (ψ : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧ ContinuousOn ψ (Icc a b) ∧
      StrictMonoOn ψ (Icc a b) ∧ ψ 0 = 0 ∧ (∀ x ∈ Icc a b, γ x = g (θ + σ * ψ x)) ∧
      ∀ x ∈ Ioo a b, ∃ c : ℝ, 0 < c ∧ deriv g (θ + σ * ψ x) = (σ * c) • deriv γ x := by
  obtain ⟨mid, hmid⟩ : ∃ mid : ℝ, mid = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (b - a) / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  -- the auxiliary curve `t ↦ γ (mid + r sin t)` and its lift
  have hmem : ∀ t : ℝ, mid + r * Real.sin t ∈ Icc a b := by
    intro t
    have h1 := Real.neg_one_le_sin t
    have h2 := Real.sin_le_one t
    constructor <;> rw [hmid, hr] <;> nlinarith
  have hγ₁ : ContDiff ℝ ∞ fun t => γ (mid + r * Real.sin t) :=
    hγ.comp (contDiff_const.add (contDiff_const.mul Real.contDiff_sin))
  have hrange : range (fun t => γ (mid + r * Real.sin t)) ⊆ range g := by
    rintro _ ⟨t, rfl⟩
    exact hsub _ (hmem t)
  obtain ⟨φ, hφ, hφγ⟩ := exists_contDiff_lift_of_range_subset hg hper hgd hinj hγ₁ hrange
  have hφd : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hgd' : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    (hg.differentiable (by simp)).differentiableAt.hasDerivAt
  have hγd' : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable (by simp)).differentiableAt.hasDerivAt
  -- the chain rule
  have hchain : ∀ t, (r * Real.cos t) • deriv γ (mid + r * Real.sin t) =
      deriv φ t • deriv g (φ t) := by
    intro t
    have h1 : HasDerivAt (fun t => γ (mid + r * Real.sin t))
        ((r * Real.cos t) • deriv γ (mid + r * Real.sin t)) t :=
      (hγd' _).scomp t (((Real.hasDerivAt_sin t).const_mul r).const_add mid)
    have h2 : HasDerivAt (fun t => γ (mid + r * Real.sin t)) (deriv φ t • deriv g (φ t)) t := by
      have h : (fun t => γ (mid + r * Real.sin t)) = g ∘ φ := funext hφγ
      rw [h]
      exact (hgd' (φ t)).scomp t (hφd t)
    exact h1.unique h2
  have hcos : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ht
  have hne : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), deriv φ t ≠ 0 := by
    intro t ht h0'
    have h := hchain t
    rw [h0', zero_smul] at h
    rcases smul_eq_zero.1 h with h | h
    · exact absurd h (mul_pos hr0 (hcos t ht)).ne'
    · exact hγd _ h
  -- the sign of the derivative of the lift
  have hpi : 0 < Real.pi / 2 := by positivity
  have h0mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hpi⟩
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * deriv φ 0 := by
    rcases lt_or_gt_of_ne (hne 0 h0mem) with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσne : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hcontd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hpos : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < σ * deriv φ t := by
    intro t ht
    by_contra hle
    have hle' := not_lt.1 hle
    have hcont : ContinuousOn (fun s => σ * deriv φ s) (uIcc 0 t) :=
      (continuous_const.mul hcontd).continuousOn
    have hz : (0 : ℝ) ∈ uIcc (σ * deriv φ 0) (σ * deriv φ t) := by
      rw [mem_uIcc]
      exact Or.inr ⟨hle', hσ0.le⟩
    obtain ⟨t', ht', hzero⟩ := intermediate_value_uIcc hcont hz
    have ht'mem : t' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [mem_uIcc] at ht'
      rcases ht' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [h0mem.1], by linarith [ht.2]⟩
      · exact ⟨by linarith [ht.1], by linarith [h0mem.2]⟩
    exact hne t' ht'mem ((mul_eq_zero.1 hzero).resolve_left hσne)
  have hmono : StrictMonoOn (fun t => σ * φ t) (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_const.mul hφ.continuous).continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    have h : deriv (fun t => σ * φ t) t = σ * deriv φ t := ((hφd t).const_mul σ).deriv
    rw [h]
    exact hpos t ht
  -- the change of parameter `x = mid + r sin t`
  have hu_arg : ∀ x ∈ Icc a b, (x - mid) / r ∈ Icc (-1 : ℝ) 1 := by
    intro x hx
    rw [mem_Icc, le_div_iff₀ hr0, div_le_iff₀ hr0]
    constructor <;> rw [hmid, hr] <;> linarith [hx.1, hx.2]
  have hu_mem : ∀ x, Real.arcsin ((x - mid) / r) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    fun x => Real.arcsin_mem_Icc _
  have hu_sin : ∀ x ∈ Icc a b, mid + r * Real.sin (Real.arcsin ((x - mid) / r)) = x := by
    intro x hx
    have h := hu_arg x hx
    rw [Real.sin_arcsin h.1 h.2]
    field_simp
    ring
  have hu_mono : StrictMonoOn (fun x => Real.arcsin ((x - mid) / r)) (Icc a b) := by
    intro x hx y hy hxy
    exact Real.strictMonoOn_arcsin (hu_arg x hx) (hu_arg y hy)
      (div_lt_div_of_pos_right (by linarith) hr0)
  have hu_cont : Continuous fun x => Real.arcsin ((x - mid) / r) :=
    Real.continuous_arcsin.comp ((continuous_id.sub continuous_const).div_const r)
  -- the base point
  have h0ab : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  obtain ⟨k₀, hk₀⟩ := hinj (φ (Real.arcsin ((0 - mid) / r))) θ (by
    rw [← hφγ, hu_sin 0 h0ab, h0])
  have e : ∀ x, θ + σ * (σ * (φ (Real.arcsin ((x - mid) / r)) -
      φ (Real.arcsin ((0 - mid) / r)))) =
      φ (Real.arcsin ((x - mid) / r)) - k₀ * (2 * Real.pi) := by
    intro x
    rw [← mul_assoc, hσ2, one_mul]
    linarith
  refine ⟨σ, fun x => σ * (φ (Real.arcsin ((x - mid) / r)) - φ (Real.arcsin ((0 - mid) / r))),
    hσ, ?_, ?_, by simp, ?_, ?_⟩
  · exact (continuous_const.mul ((hφ.continuous.comp hu_cont).sub continuous_const)).continuousOn
  · intro x hx y hy hxy
    have h := hmono (hu_mem x) (hu_mem y) (hu_mono hx hy hxy)
    simp only at h ⊢
    linarith [mul_sub σ (φ (Real.arcsin ((x - mid) / r))) (φ (Real.arcsin ((0 - mid) / r))),
      mul_sub σ (φ (Real.arcsin ((y - mid) / r))) (φ (Real.arcsin ((0 - mid) / r)))]
  · intro x hx
    simp only
    rw [e, hper.sub_int_mul_eq, ← hφγ, hu_sin x hx]
  · intro x hx
    have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hut : Real.arcsin ((x - mid) / r) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have h1 : -1 < (x - mid) / r := by
        rw [lt_div_iff₀ hr0, hmid, hr]
        linarith [hx.1]
      have h2 : (x - mid) / r < 1 := by
        rw [div_lt_iff₀ hr0, hmid, hr]
        linarith [hx.2]
      exact ⟨Real.neg_pi_div_two_lt_arcsin.2 h1, Real.arcsin_lt_pi_div_two.2 h2⟩
    have hp := hpos _ hut
    have hc := hcos _ hut
    have hφ'ne : deriv φ (Real.arcsin ((x - mid) / r)) ≠ 0 := hne _ hut
    refine ⟨r * Real.cos (Real.arcsin ((x - mid) / r)) /
      (σ * deriv φ (Real.arcsin ((x - mid) / r))), div_pos (mul_pos hr0 hc) hp, ?_⟩
    simp only
    rw [e, (deriv_periodic_of_periodic hper).sub_int_mul_eq]
    have hch := hchain (Real.arcsin ((x - mid) / r))
    rw [hu_sin x hxI] at hch
    have hcoef : σ * (r * Real.cos (Real.arcsin ((x - mid) / r)) /
        (σ * deriv φ (Real.arcsin ((x - mid) / r)))) =
        (deriv φ (Real.arcsin ((x - mid) / r)))⁻¹ *
          (r * Real.cos (Real.arcsin ((x - mid) / r))) := by
      field_simp
    rw [hcoef, mul_smul, hch, smul_smul, inv_mul_cancel₀ hφ'ne, one_smul]

/-- A simple closed curve inside another one is the whole of it: if the image of a component of a
link in a normed space lies in the image of a component of another link, the two images are
equal. -/
theorem range_eq_of_range_subset {n n' : ℕ} (L : Link 𝓘(ℝ, F) F n) (L' : Link 𝓘(ℝ, F) F n')
    {i : Fin n} {j : Fin n'} (h : range (L' j) ⊆ range (L i)) : range (L' j) = range (L i) := by
  refine Subset.antisymm h ?_
  obtain ⟨φ, hφ, hφγ⟩ := exists_contDiff_lift_of_range_subset (L.contDiff i) (L.periodic i)
    (L.deriv_ne_zero i) (fun _ _ h => (L.injective h).2) (L'.contDiff j) h
  have hφd : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
  -- the chain rule: the lift has nowhere vanishing derivative
  have hchain : ∀ t, deriv (L' j) t = deriv φ t • deriv (L i) (φ t) := by
    intro t
    have h1 : HasDerivAt (fun t => L i (φ t)) (deriv φ t • deriv (L i) (φ t)) t :=
      (((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt).scomp t (hφd t)
    have h2 : (fun t => L i (φ t)) = L' j := funext fun t => (hφγ t).symm
    rw [h2] at h1
    exact h1.deriv
  have hne : ∀ t, deriv φ t ≠ 0 := fun t h0 =>
    L'.deriv_ne_zero j t (by rw [hchain t, h0, zero_smul])
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the lift moves by a nonzero multiple of the period over one period
  have hne2 : φ 0 ≠ φ (2 * Real.pi) := by
    intro heq
    obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero hpi hφ.continuous.continuousOn heq
    exact hne c hc
  have hval : L i (φ (2 * Real.pi)) = L i (φ 0) := by
    rw [← hφγ, ← hφγ]
    have := L'.periodic j 0
    rwa [zero_add] at this
  obtain ⟨k, hk⟩ := (L.injective hval).2
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hne2
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have hlen : 2 * Real.pi ≤ |φ (2 * Real.pi) - φ 0| := by
    rw [hk, abs_mul, abs_of_pos hpi]
    nlinarith
  -- every point of the larger curve is reached
  rintro _ ⟨s, rfl⟩
  obtain ⟨y, hy, hys⟩ := (L.periodic i).exists_mem_Ico hpi s (min (φ 0) (φ (2 * Real.pi)))
  have hyI : y ∈ uIcc (φ 0) (φ (2 * Real.pi)) := by
    rw [mem_uIcc]
    rcases le_total (φ 0) (φ (2 * Real.pi)) with hle | hle
    · rw [min_eq_left hle] at hy
      rw [abs_of_nonneg (by linarith)] at hlen
      exact Or.inl ⟨hy.1, by linarith [hy.2]⟩
    · rw [min_eq_right hle] at hy
      rw [abs_of_nonpos (by linarith)] at hlen
      exact Or.inr ⟨hy.1, by linarith [hy.2]⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc
    (hφ.continuous.continuousOn (s := uIcc 0 (2 * Real.pi))) hyI
  exact ⟨t, by rw [hφγ, ht, hys]⟩

end Link

end Knot
