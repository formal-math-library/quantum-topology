/-
Joining closed transversals of continuously differentiable foliations.
-/
import Canon.Lemmas.FurtherNotions.Taut.Push

/-!
# Joining closed transversals

For a foliation with continuously differentiable charts, two closed transversals that meet one leaf
can be moved along the leaves until they pass in the same direction through one point, and then
run through one after the other.

* `FurtherNotions.exists_join`: the result is a closed transversal that meets every leaf met by either.
* `FurtherNotions.exists_c1Transversal_all_leaves`: on a compact connected space, if every leaf meets a
  closed transversal then one closed transversal meets every leaf.
-/

namespace FurtherNotions

open Set Filter Topology.Pseudogroup
open scoped _root_.Manifold _root_.Topology ContDiff

section Glue

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g h : ℝ → X} {t : ℝ}

/-- A continuously differentiable function with value and derivative zero at `t` stays so when it
is replaced by zero to the left of `t`. -/
theorem contDiffAt_comp_max (hf : ContDiffAt ℝ 1 f t) (h0 : f t = 0) (hd : deriv f t = 0) :
    ContDiffAt ℝ 1 (fun s => f (max s t)) t ∧ HasDerivAt (fun s => f (max s t)) 0 t := by
  obtain ⟨f', u, hu, hf'c, hf'⟩ := contDiffAt_one_iff.1 hf
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hu
  have hf't : f' t = 0 := by
    have h1 := (hf' t (hb (Metric.mem_ball_self hδ))).unique
      (hf.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt
    rw [h1, hd]
    ext
    simp
  have hmax : ∀ s ∈ Metric.ball t δ, max s t ∈ Metric.ball t δ := fun s hs => by
    rcases max_choice s t with h | h <;> rw [h]
    exacts [hs, Metric.mem_ball_self hδ]
  have hderiv : ∀ s ∈ Metric.ball t δ, HasFDerivAt (fun s => f (max s t)) (f' (max s t)) s := by
    intro s hs
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · rw [max_eq_right hlt.le, hf't]
      refine (hasFDerivAt_const (0 : X) s).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with a ha
      rw [max_eq_right (le_of_lt ha), h0]
    · rw [max_self, hf't]
      have h1 := hf' s (hb hs)
      rw [hf't, hasFDerivAt_iff_isLittleO_nhds_zero] at h1
      rw [hasFDerivAt_iff_isLittleO]
      have h2 : Tendsto (fun a => max a s - s) (𝓝 s) (𝓝 0) := by
        have : Continuous fun a => max a s - s := by fun_prop
        simpa using this.tendsto s
      have h3 : (fun a => max a s - s) =O[𝓝 s] fun a => a - s :=
        Asymptotics.isBigO_of_le _ fun a => by
          rcases le_total a s with h | h
          · simp [max_eq_right h]
          · rw [max_eq_left h]
      refine ((h1.comp_tendsto h2).trans_isBigO h3).congr (fun a => ?_) fun a => rfl
      simp
    · rw [max_eq_left hgt.le]
      refine (hf' s (hb hs)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with a ha
      rw [max_eq_left (le_of_lt ha)]
  refine ⟨contDiffAt_one_iff.2 ⟨fun s => f' (max s t), _, Metric.ball_mem_nhds t hδ,
    hf'c.comp (by fun_prop) fun s hs => hb (hmax s hs), hderiv⟩, ?_⟩
  have h1 := hderiv t (Metric.mem_ball_self hδ)
  rw [max_self, hf't] at h1
  simpa using h1.hasDerivAt

/-- Two continuously differentiable functions with the same value and the same derivative at `t`
glue to a continuously differentiable function. -/
theorem contDiffAt_glue (hg : ContDiffAt ℝ 1 g t) (hh : ContDiffAt ℝ 1 h t) (h0 : g t = h t)
    (hd : deriv g t = deriv h t) (hl : ∀ᶠ s in 𝓝 t, s ≤ t → f s = g s)
    (hr : ∀ᶠ s in 𝓝 t, t ≤ s → f s = h s) :
    ContDiffAt ℝ 1 f t ∧ deriv f t = deriv g t := by
  have hgd := hg.differentiableAt one_ne_zero
  have hhd := hh.differentiableAt one_ne_zero
  obtain ⟨h1, h2⟩ := contDiffAt_comp_max (f := fun s => h s - g s) (hh.sub hg)
    (sub_eq_zero.2 h0.symm) (by
      rw [show (fun s => h s - g s) = h - g from rfl, deriv_sub hhd hgd, hd, sub_self])
  have he : f =ᶠ[𝓝 t] fun s => g s + (h (max s t) - g (max s t)) := by
    filter_upwards [hl, hr] with s hs hs'
    rcases le_total s t with hst | hst
    · rw [hs hst, max_eq_right hst, h0, sub_self, add_zero]
    · rw [hs' hst, max_eq_left hst, add_sub_cancel]
  refine ⟨(hg.add h1).congr_of_eventuallyEq he, ?_⟩
  exact he.deriv_eq.trans ((hgd.hasDerivAt.add h2).deriv.trans (add_zero _))

end Glue

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {V H : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [ChartedSpace H M]
  {F : CodimensionFoliation n 1 M}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))}
  {γ ρ σ : ℝ → M} {t : ℝ}

/-- A transversal remains one when its parameter is changed by an affine map. -/
theorem CrossesAt.comp_affine {c d : ℝ} (hc : c ≠ 0) (h : CrossesAt I F γ (c * t + d)) :
    CrossesAt I F (fun s => γ (c * s + d)) t := by
  obtain ⟨hγ, φ, hφ, ht, hd, h0⟩ := h
  have ha : HasDerivAt (fun s : ℝ => c * s + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  refine ⟨ContinuousAt.comp (f := fun s => c * s + d) hγ ha.continuousAt, φ, hφ, ht,
    ContDiffAt.comp (f := fun s => c * s + d) t hd (by fun_prop), ?_⟩
  have h1 : DifferentiableAt ℝ (fun s => (φ (γ s)).2 0) (c * t + d) := by
    by_contra h
    exact h0 (deriv_zero_of_not_differentiableAt h)
  have h2 : HasDerivAt (fun s => (φ (γ (c * s + d))).2 0)
      (deriv (fun s => (φ (γ s)).2 0) (c * t + d) * c) t :=
    HasDerivAt.comp (h := fun s => c * s + d) t h1.hasDerivAt ha
  rw [h2.deriv]
  exact mul_ne_zero h0 hc

/-- Two transversals that meet with the same velocity glue to a transversal. -/
theorem crossesAt_of_glue (hφ : IsC1Chart I F φ) (hρ : CrossesAt I F ρ t) (hσ : CrossesAt I F σ t)
    (ht : ρ t ∈ φ.source) (h0 : ρ t = σ t)
    (hd : deriv (fun s => φ (ρ s)) t = deriv (fun s => φ (σ s)) t)
    (hl : ∀ᶠ s in 𝓝 t, s ≤ t → γ s = ρ s) (hr : ∀ᶠ s in 𝓝 t, t ≤ s → γ s = σ s) :
    CrossesAt I F γ t := by
  obtain ⟨hρd, hρ0⟩ := hρ.deriv_ne_zero hφ ht
  obtain ⟨hσd, -⟩ := hσ.deriv_ne_zero hφ (h0 ▸ ht)
  obtain ⟨h1, h2⟩ := contDiffAt_glue (f := fun s => φ (γ s)) hρd hσd (congrArg φ h0) hd
    (hl.mono fun s h hs => congrArg φ (h hs)) (hr.mono fun s h hs => congrArg φ (h hs))
  have hγt : γ t = ρ t := hl.self_of_nhds le_rfl
  have hsrc : ∀ᶠ s in 𝓝 t, γ s ∈ φ.source := by
    filter_upwards [hl, hr, hρ.1.eventually (φ.open_source.mem_nhds ht),
      hσ.1.eventually (φ.open_source.mem_nhds (h0 ▸ ht))] with s h3 h4 h5 h6
    rcases le_total s t with h | h
    · rwa [h3 h]
    · rwa [h4 h]
  refine ⟨?_, φ, hφ, hγt ▸ ht, h1, ?_⟩
  · refine ContinuousAt.congr (f := fun s => φ.symm (φ (γ s))) ?_
      (hsrc.mono fun s hs => φ.left_inv hs)
    exact ContinuousAt.comp (φ.continuousAt_symm (φ.map_source (hγt ▸ ht))) h1.continuousAt
  · rw [deriv_snd_apply (h1.differentiableAt one_ne_zero), h2]
    rwa [deriv_snd_apply (hρd.differentiableAt one_ne_zero)] at hρ0

/-- Running through a curve at `c` times the speed multiplies its derivative by `c`. -/
theorem deriv_comp_affine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X}
    {c d t : ℝ} (hf : DifferentiableAt ℝ f (c * t + d)) :
    deriv (fun s => f (c * s + d)) t = c • deriv f (c * t + d) := by
  have ha : HasDerivAt (fun s : ℝ => c * s + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  exact (HasDerivAt.scomp (h := fun s => c * s + d) t hf.hasDerivAt ha).deriv

/-- Two closed transversals that pass in the same direction through one point join to a closed
transversal through all points of both. -/
theorem exists_join_of_deriv {γ₁ γ₂ : ℝ → M} (hφ : IsC1Chart I F φ)
    (hp₁ : Function.Periodic γ₁ 1) (h₁ : ∀ t, CrossesAt I F γ₁ t)
    (hp₂ : Function.Periodic γ₂ 1) (h₂ : ∀ t, CrossesAt I F γ₂ t)
    (h0 : γ₁ 0 = γ₂ 0) (hs : γ₁ 0 ∈ φ.source) {c₁ c₂ : ℝ} (hc : 0 < c₁ * c₂)
    {v : EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)}
    (hd₁ : deriv (fun s => φ (γ₁ s)) 0 = c₁ • v) (hd₂ : deriv (fun s => φ (γ₂ s)) 0 = c₂ • v) :
    ∃ γ : ℝ → M, Function.Periodic γ 1 ∧ (∀ t, CrossesAt I F γ t) ∧
      range γ₁ ∪ range γ₂ ⊆ range γ := by
  have hc₁ : c₁ ≠ 0 := left_ne_zero_of_mul hc.ne'
  have hc₂ : c₂ ≠ 0 := right_ne_zero_of_mul hc.ne'
  have hsum : c₁ + c₂ ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_right h] at hc
    nlinarith [mul_self_nonneg c₁]
  have hsum2 : 0 < (c₁ + c₂) * (c₁ + c₂) := mul_self_pos.2 hsum
  -- the first curve takes the part `a` of the period, the second one the part `b`
  set a := c₁ / (c₁ + c₂) with ha
  set b := c₂ / (c₁ + c₂) with hb
  have hab : a + b = 1 := by rw [ha, hb, ← add_div, div_self hsum]
  have ha0 : 0 < a := by
    rw [ha, ← mul_div_mul_right _ _ hsum]
    exact div_pos (by nlinarith [mul_self_pos.2 hc₁]) hsum2
  have hb0 : 0 < b := by
    rw [hb, ← mul_div_mul_right _ _ hsum]
    exact div_pos (by nlinarith [mul_self_pos.2 hc₂]) hsum2
  have hca : a⁻¹ * c₁ = c₁ + c₂ := by rw [ha, inv_div, div_mul_cancel₀ _ hc₁]
  have hcb : b⁻¹ * c₂ = c₁ + c₂ := by rw [hb, inv_div, div_mul_cancel₀ _ hc₂]
  have e1 : γ₁ 1 = γ₁ 0 := by simpa using hp₁ 0
  have e2 : γ₂ 1 = γ₂ 0 := by simpa using hp₂ 0
  classical
  set γ : ℝ → M := fun t => if Int.fract t ≤ a then γ₁ (a⁻¹ * Int.fract t)
    else γ₂ (b⁻¹ * (Int.fract t - a)) with hγ
  have hγp : Function.Periodic γ 1 := fun t => by simp only [hγ, Int.fract_add_one]
  have hlow : ∀ k : ℤ, ∀ u ∈ Icc (k : ℝ) (k + a), γ u = γ₁ (a⁻¹ * u + a⁻¹ * (-k)) := by
    intro k u hu
    have hf : Int.fract u = u - k := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [hu.1], by linarith [hu.2], k, by ring⟩
    simp only [hγ, hf]
    rw [if_pos (by linarith [hu.2])]
    congr 1; ring
  have hhigh : ∀ k : ℤ, ∀ u ∈ Icc (k + a : ℝ) (k + 1), γ u = γ₂ (b⁻¹ * u + b⁻¹ * (-(k + a))) := by
    intro k u hu
    rcases eq_or_lt_of_le hu.1 with rfl | h
    · rw [hlow k _ ⟨by linarith, le_rfl⟩, ← mul_add, ← mul_add, add_neg_cancel, mul_zero,
        show (k : ℝ) + a + -k = a by ring, inv_mul_cancel₀ ha0.ne', e1, h0]
    rcases eq_or_lt_of_le hu.2 with rfl | h'
    · rw [hlow (k + 1) _ ⟨by push_cast; linarith, by push_cast; linarith⟩, ← mul_add, ← mul_add]
      push_cast
      rw [add_neg_cancel, mul_zero, show (k : ℝ) + 1 + -(k + a) = b by linarith,
        inv_mul_cancel₀ hb0.ne', e2, h0]
    have hf : Int.fract u = u - k := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, k, by ring⟩
    simp only [hγ, hf]
    rw [if_neg (by linarith)]
    congr 1; ring
  refine ⟨γ, hγp, fun t => ?_, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, t ∈ Ico (k : ℝ) (k + 1) :=
      ⟨⌊t⌋, Int.floor_le t, Int.lt_floor_add_one t⟩
    have hda : ∀ s ∈ ({0, 1} : Set ℝ), γ₁ s = γ₁ 0 ∧ deriv (fun s => φ (γ₁ s)) s = c₁ • v := by
      rintro s (rfl | rfl)
      · exact ⟨rfl, hd₁⟩
      · refine ⟨e1, ?_⟩
        rw [← hd₁, ← zero_add (1 : ℝ), ← deriv_comp_add_const]
        simp only [hp₁ _]
    have hdb : ∀ s ∈ ({0, 1} : Set ℝ), γ₂ s = γ₁ 0 ∧ deriv (fun s => φ (γ₂ s)) s = c₂ • v := by
      rintro s (rfl | rfl)
      · exact ⟨h0.symm, hd₂⟩
      · refine ⟨e2.trans h0.symm, ?_⟩
        rw [← hd₂, ← zero_add (1 : ℝ), ← deriv_comp_add_const]
        simp only [hp₂ _]
    have hva : ∀ d : ℝ, a⁻¹ * t + d ∈ ({0, 1} : Set ℝ) → γ₁ (a⁻¹ * t + d) = γ₁ 0 ∧
        deriv (fun s => φ (γ₁ (a⁻¹ * s + d))) t = (c₁ + c₂) • v := fun d hd => by
      refine ⟨(hda _ hd).1, ?_⟩
      rw [deriv_comp_affine (f := fun s => φ (γ₁ s)), (hda _ hd).2, smul_smul, hca]
      exact ((h₁ _).deriv_ne_zero hφ ((hda _ hd).1 ▸ hs)).1.differentiableAt one_ne_zero
    have hvb : ∀ d : ℝ, b⁻¹ * t + d ∈ ({0, 1} : Set ℝ) → γ₂ (b⁻¹ * t + d) = γ₁ 0 ∧
        deriv (fun s => φ (γ₂ (b⁻¹ * s + d))) t = (c₁ + c₂) • v := fun d hd => by
      refine ⟨(hdb _ hd).1, ?_⟩
      rw [deriv_comp_affine (f := fun s => φ (γ₂ s)), (hdb _ hd).2, smul_smul, hcb]
      exact ((h₂ _).deriv_ne_zero hφ ((hdb _ hd).1 ▸ hs)).1.differentiableAt one_ne_zero
    have hr₁ : ∀ d, CrossesAt I F (fun s => γ₁ (a⁻¹ * s + d)) t := fun d =>
      (h₁ _).comp_affine (inv_ne_zero ha0.ne')
    have hr₂ : ∀ d, CrossesAt I F (fun s => γ₂ (b⁻¹ * s + d)) t := fun d =>
      (h₂ _).comp_affine (inv_ne_zero hb0.ne')
    rcases eq_or_lt_of_le hk.1 with htk | htk
    · have m1 : b⁻¹ * t + b⁻¹ * (-((k - 1 : ℤ) + a)) ∈ ({0, 1} : Set ℝ) := by
        refine Or.inr ?_
        rw [mem_singleton_iff, ← mul_add, ← htk]
        push_cast
        rw [show (k : ℝ) + -(k - 1 + a) = b by linarith, inv_mul_cancel₀ hb0.ne']
      have m2 : a⁻¹ * t + a⁻¹ * (-k) ∈ ({0, 1} : Set ℝ) := by
        refine Or.inl ?_
        rw [← mul_add, ← htk, add_neg_cancel, mul_zero]
      refine crossesAt_of_glue hφ (hr₂ _) (hr₁ _) ((hvb _ m1).1 ▸ hs)
        ((hvb _ m1).1.trans (hva _ m2).1.symm) ((hvb _ m1).2.trans (hva _ m2).2.symm) ?_ ?_
      · filter_upwards [Ioi_mem_nhds (show t - b < t by linarith)] with s hs' hst
        rw [mem_Ioi] at hs'
        exact hhigh (k - 1) s ⟨by push_cast; linarith, by push_cast; linarith⟩
      · filter_upwards [Iio_mem_nhds (show t < t + a by linarith)] with s hs' hst
        rw [mem_Iio] at hs'
        exact hlow k s ⟨by linarith, by linarith⟩
    rcases lt_trichotomy t (k + a) with hlt | heq | hgt
    · refine (hr₁ (a⁻¹ * (-k))).congr ?_
      filter_upwards [Ioo_mem_nhds htk hlt] with s hs'
      exact (hlow k s ⟨hs'.1.le, hs'.2.le⟩).symm
    · have m1 : a⁻¹ * t + a⁻¹ * (-k) ∈ ({0, 1} : Set ℝ) := by
        refine Or.inr ?_
        rw [mem_singleton_iff, ← mul_add, heq, show (k : ℝ) + a + -k = a by ring,
          inv_mul_cancel₀ ha0.ne']
      have m2 : b⁻¹ * t + b⁻¹ * (-(k + a)) ∈ ({0, 1} : Set ℝ) := by
        refine Or.inl ?_
        rw [← mul_add, heq, add_neg_cancel, mul_zero]
      refine crossesAt_of_glue hφ (hr₁ _) (hr₂ _) ((hva _ m1).1 ▸ hs)
        ((hva _ m1).1.trans (hvb _ m2).1.symm) ((hva _ m1).2.trans (hvb _ m2).2.symm) ?_ ?_
      · filter_upwards [Ioi_mem_nhds (show t - a < t by linarith)] with s hs' hst
        rw [mem_Ioi] at hs'
        exact hlow k s ⟨by linarith, by linarith⟩
      · filter_upwards [Iio_mem_nhds (show t < t + b by linarith)] with s hs' hst
        rw [mem_Iio] at hs'
        exact hhigh k s ⟨by linarith, by linarith⟩
    · refine (hr₂ (b⁻¹ * (-(k + a)))).congr ?_
      filter_upwards [Ioo_mem_nhds hgt hk.2] with s hs'
      exact (hhigh k s ⟨hs'.1.le, hs'.2.le⟩).symm
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · refine ⟨a * Int.fract s, ?_⟩
      have hf0 := Int.fract_nonneg s
      have hf1 := (Int.fract_lt_one s).le
      rw [hlow 0 _ ⟨by push_cast; positivity, by push_cast; nlinarith⟩]
      have h3 := hp₁.sub_int_mul_eq ⌊s⌋ (x := s)
      rw [mul_one, Int.self_sub_floor] at h3
      rw [← h3]
      congr 1
      push_cast
      field_simp
      ring
    · refine ⟨a + b * Int.fract s, ?_⟩
      have hf0 := Int.fract_nonneg s
      have hf1 := (Int.fract_lt_one s).le
      rw [hhigh 0 _ ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩]
      have h3 := hp₂.sub_int_mul_eq ⌊s⌋ (x := s)
      rw [mul_one, Int.self_sub_floor] at h3
      rw [← h3]
      congr 1
      push_cast
      field_simp
      ring

/-- A closed transversal that meets the leaf of a point `x` can be moved along the leaves, and
reversed if need be, so that it passes through `x` upwards and straight in a given chart. -/
theorem exists_upward_through (hF : ∀ x, ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source)
    (hper : Function.Periodic γ 1) (hγ : ∀ t, CrossesAt I F γ t) {x : M}
    (hx : ∃ t, γ t ∈ leaf F x) (hφ : IsC1Chart I F φ) (hxφ : x ∈ φ.source) :
    ∃ ρ : ℝ → M, Function.Periodic ρ 1 ∧ (∀ t, CrossesAt I F ρ t) ∧ ρ 0 = x ∧
      (∀ y, (∃ t, γ t ∈ leaf F y) → ∃ t, ρ t ∈ leaf F y) ∧
      ∃ c : ℝ, 0 < c ∧ deriv (fun s => φ (ρ s)) 0 = c • (0, coordOne 1) := by
  obtain ⟨t₀, hx⟩ := hx
  obtain ⟨ρ₁, hp₁, h₁, hl₁, t₁, ht₁⟩ := exists_through hF hper hγ hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ x) (φ.map_source hxφ)
  obtain ⟨ρ₂, hp₂, h₂, hl₂, hv⟩ := exists_vertical hp₁ h₁ hφ hball (t₀ := t₁) (x₁ := (φ x).1)
    (ht₁ ▸ hxφ) (ht₁ ▸ Metric.mem_ball_self hr) (ht₁ ▸ Metric.mem_ball_self hr)
  have h0 : ρ₂ t₁ = x := by
    obtain ⟨h3, h4⟩ := hv.self_of_nhds
    refine φ.injOn h3 hxφ (h4.trans ?_)
    rw [ht₁]
  obtain ⟨hd, hne⟩ := (h₂ t₁).deriv_ne_zero hφ (h0 ▸ hxφ)
  have hd' := hd.differentiableAt one_ne_zero
  set c := deriv (fun s => (φ (ρ₂ s)).2 0) t₁ with hc
  have hderiv : deriv (fun s => φ (ρ₂ s)) t₁ = c • (0, coordOne 1) := by
    refine Prod.ext ?_ ?_
    · have h5 : (fun s => (φ (ρ₂ s)).1) =ᶠ[𝓝 t₁] fun _ => (φ x).1 :=
        hv.mono fun s hs => by simp only [hs.2]
      have h6 : HasDerivAt (fun s => (φ (ρ₂ s)).1) (deriv (fun s => φ (ρ₂ s)) t₁).1 t₁ :=
        hd'.hasDerivAt.fst
      rw [← h6.deriv, h5.deriv_eq, deriv_const]
      simp
    · ext i
      fin_cases i
      show (deriv (fun s => φ (ρ₂ s)) t₁).2 0 = _
      rw [← deriv_snd_apply hd', ← hc]
      show c = c * (coordOne 1 : EuclideanSpace ℝ (Fin 1)) 0
      rw [show (coordOne 1 : EuclideanSpace ℝ (Fin 1)) 0 = 1 from rfl, mul_one]
  have hcov : ∀ y, (∃ t, γ t ∈ leaf F y) → ∃ t, ρ₂ t ∈ leaf F y := fun y ⟨t, ht⟩ =>
    ⟨t, leaf_eq_of_mem ht ▸ leaf_eq_of_mem (hl₁ t) ▸ hl₂ t⟩
  have key : ∀ e : ℝ, e = 1 ∨ e = -1 → 0 < e * c → ∃ ρ : ℝ → M, Function.Periodic ρ 1 ∧
      (∀ t, CrossesAt I F ρ t) ∧ ρ 0 = x ∧
      (∀ y, (∃ t, γ t ∈ leaf F y) → ∃ t, ρ t ∈ leaf F y) ∧
      ∃ c : ℝ, 0 < c ∧ deriv (fun s => φ (ρ s)) 0 = c • (0, coordOne 1) := by
    intro e he hpos
    have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
    refine ⟨fun s => ρ₂ (e * s + t₁), fun s => ?_, fun t => (h₂ _).comp_affine he0, by simpa,
      fun y hy => ?_, e * c, hpos, ?_⟩
    · rcases he with rfl | rfl
      · show ρ₂ (1 * (s + 1) + t₁) = _
        rw [show 1 * (s + 1) + t₁ = 1 * s + t₁ + 1 by ring, hp₂]
      · show ρ₂ (-1 * (s + 1) + t₁) = _
        rw [show -1 * (s + 1) + t₁ = -1 * s + t₁ - 1 by ring, hp₂.sub_eq]
    · obtain ⟨t, ht⟩ := hcov y hy
      refine ⟨e⁻¹ * (t - t₁), ?_⟩
      simpa [he0] using ht
    · rw [deriv_comp_affine (f := fun s => φ (ρ₂ s)) (by simpa using hd'), mul_zero, zero_add,
        hderiv, smul_smul]
  rcases lt_or_gt_of_ne hne with h | h
  · exact key (-1) (Or.inr rfl) (by linarith)
  · exact key 1 (Or.inl rfl) (by linarith)

/-- Two closed transversals that meet one leaf join to a closed transversal that meets every leaf
met by either. -/
theorem exists_join (hF : ∀ x, ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source) {γ₁ γ₂ : ℝ → M}
    (hp₁ : Function.Periodic γ₁ 1) (h₁ : ∀ t, CrossesAt I F γ₁ t)
    (hp₂ : Function.Periodic γ₂ 1) (h₂ : ∀ t, CrossesAt I F γ₂ t) {x : M}
    (hx₁ : ∃ t, γ₁ t ∈ leaf F x) (hx₂ : ∃ t, γ₂ t ∈ leaf F x) :
    ∃ γ : ℝ → M, Function.Periodic γ 1 ∧ (∀ t, CrossesAt I F γ t) ∧
      ∀ y, ((∃ t, γ₁ t ∈ leaf F y) ∨ ∃ t, γ₂ t ∈ leaf F y) → ∃ t, γ t ∈ leaf F y := by
  obtain ⟨φ, hφ, hxφ⟩ := hF x
  obtain ⟨ρ₁, hq₁, k₁, e₁, hl₁, c₁, hc₁, hd₁⟩ := exists_upward_through hF hp₁ h₁ hx₁ hφ hxφ
  obtain ⟨ρ₂, hq₂, k₂, e₂, hl₂, c₂, hc₂, hd₂⟩ := exists_upward_through hF hp₂ h₂ hx₂ hφ hxφ
  obtain ⟨γ, hp, h, hr⟩ := exists_join_of_deriv hφ hq₁ k₁ hq₂ k₂ (e₁.trans e₂.symm) (e₁ ▸ hxφ)
    (mul_pos hc₁ hc₂) hd₁ hd₂
  refine ⟨γ, hp, h, fun y hy => ?_⟩
  rcases hy with hy | hy
  · obtain ⟨t, ht⟩ := hl₁ y hy
    obtain ⟨s, hs⟩ := hr (Or.inl ⟨t, rfl⟩)
    exact ⟨s, hs ▸ ht⟩
  · obtain ⟨t, ht⟩ := hl₂ y hy
    obtain ⟨s, hs⟩ := hr (Or.inr ⟨t, rfl⟩)
    exact ⟨s, hs ▸ ht⟩

/-- Let a compact connected space be covered by non-empty open sets of a family in which any two
sets that meet lie in a third one.  Then one set of the family is the whole space. -/
theorem exists_eq_univ_of_join {ι X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] {S : ι → Set X} (ho : ∀ i, IsOpen (S i)) (hne : ∀ i, (S i).Nonempty)
    (hcov : ∀ x, ∃ i, x ∈ S i) (hjoin : ∀ i j, (S i ∩ S j).Nonempty → ∃ k, S i ∪ S j ⊆ S k) :
    ∃ i, S i = univ := by
  classical
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover S ho fun x _ => mem_iUnion.2 (hcov x)
  have grow : ∀ L : Finset ι, ∀ i, (∀ x, x ∈ S i ∨ ∃ j ∈ L, x ∈ S j) → ∃ k, S k = univ := by
    intro L
    induction L using Finset.strongInduction with
    | _ L ih =>
      intro i hi
      by_cases hall : S i = univ
      · exact ⟨i, hall⟩
      obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 hall
      obtain ⟨z, -, hz₀, hz⟩ := isPreconnected_univ (S i) (⋃ j ∈ L, S j) (ho i)
        (isOpen_biUnion fun j _ => ho j)
        (fun x _ => (hi x).imp id fun ⟨j, hj, hx⟩ => mem_biUnion hj hx)
        ((hne i).imp fun x hx => ⟨mem_univ x, hx⟩)
        ⟨y, mem_univ _, ((hi y).resolve_left hy).elim fun j hj => mem_biUnion hj.1 hj.2⟩
      obtain ⟨j, hj, hzj⟩ : ∃ j ∈ L, z ∈ S j := by simpa using hz
      obtain ⟨k, hk⟩ := hjoin i j ⟨z, hz₀, hzj⟩
      refine ih (L.erase j) (Finset.erase_ssubset hj) k fun x => ?_
      rcases hi x with hx | ⟨l, hl, hx⟩
      · exact Or.inl (hk (Or.inl hx))
      · rcases eq_or_ne l j with rfl | hlj
        · exact Or.inl (hk (Or.inr hx))
        · exact Or.inr ⟨l, Finset.mem_erase.2 ⟨hlj, hl⟩, hx⟩
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨i, -⟩ := hcov x₀
  exact grow T i fun x => Or.inr (by simpa using hT (mem_univ x))

/-- On a compact connected space with a continuously differentiable foliation, if every leaf meets
a closed transversal then one closed transversal meets every leaf. -/
theorem exists_c1Transversal_all_leaves [IsManifold I 1 M] [CompactSpace M] [ConnectedSpace M]
    (hF : ∀ x, ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source)
    (h : ∀ x, ∃ γ, IsC1ClosedTransversal I F γ ∧ ∃ t, γ t ∈ leaf F x) :
    ∃ γ, IsC1ClosedTransversal I F γ ∧ ∀ x, ∃ t, γ t ∈ leaf F x := by
  obtain ⟨⟨γ, hγ⟩, hall⟩ := exists_eq_univ_of_join
    (S := fun γ : {γ : ℝ → M // IsC1ClosedTransversal I F γ} => {x | ∃ t, γ.1 t ∈ leaf F x})
    (fun γ => γ.2.isClosedTransversal.isOpen_setOf_meets)
    (fun γ => ⟨γ.1 0, 0, mem_leaf_self F _⟩)
    (fun x => let ⟨γ, hγ, hx⟩ := h x; ⟨⟨γ, hγ⟩, hx⟩) fun γ₁ γ₂ ⟨x, hx₁, hx₂⟩ => by
      have h₁ := (isC1ClosedTransversal_iff hF).1 γ₁.2
      have h₂ := (isC1ClosedTransversal_iff hF).1 γ₂.2
      obtain ⟨γ, hp, hγ, hl⟩ := exists_join hF h₁.1 h₁.2 h₂.1 h₂.2 hx₁ hx₂
      exact ⟨⟨γ, (isC1ClosedTransversal_iff hF).2 ⟨hp, hγ⟩⟩, fun y hy => hl y hy⟩
  exact ⟨γ, hγ, fun x => (hall ▸ mem_univ x : x ∈ {x | ∃ t, γ t ∈ leaf F x})⟩

end FurtherNotions
