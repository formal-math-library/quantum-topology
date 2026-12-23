/-
The level of a function is carried to the level of another function.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.CassonGordon.Section.Lift
import Canon.Lemmas.FurtherProofs.ContactClass.Levels.AlongField
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Levels of two functions

Let `k` and `k'` be functions on a closed manifold.  At each point where their signs differ let
there be a direction in which `k'` increases, and `k`, too, on its zero level.  Then an isotopy
carries the negative side of `k` to that of `k'`.

## Main results

* `FurtherProofs.ContactClass.exists_isotopy_levels`: the isotopy.  Where a field with such
  directions is given, it moves the zero level along the orbits of this field.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- A function with a positive derivative at each zero has at most one zero. -/
private theorem eq_of_forall_deriv_pos {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t, f t = 0 → 0 < f' t) {a b : ℝ} (ha : f a = 0) (hb : f b = 0) : a = b := by
  wlog hab : a < b generalizing a b
  · rcases (not_lt.1 hab).eq_or_lt with h1 | h1
    · exact h1.symm
    · exact (this hb ha h1).symm
  have h1 := image_le_of_deriv_right_lt_deriv_boundary (a := a) (b := b) (f := fun _ => (0 : ℝ))
    continuousOn_const (fun x _ => hasDerivWithinAt_const x _ _) ha.ge hf fun x _ hx => h x hx.symm
  have h2 := eventually_nhdsWithin_sign_eq_of_deriv_pos ((hf b).deriv ▸ h b hb) hb
  obtain ⟨t, ht, ht'⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hab)).exists
  rw [sign_neg (sub_neg.2 ht'.2), sign_eq_neg_one_iff] at ht
  exact absurd (h1 ⟨ht'.1.le, ht'.2.le⟩) ht.not_ge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] {k k' : M → ℝ} {N : (x : M) → TangentSpace 𝓘(ℝ, E) x} {A : Set M}

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- If a field has the properties of a common direction at a point, then it has them nearby. -/
private theorem eventually_direction (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ k)
    (hk' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ k') {x₀ : M} {U : Set M} (hU : U ∈ 𝓝 x₀)
    {V : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) U)
    (h : k x₀ * k' x₀ ≤ 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k' x₀ (V x₀))
    (h' : k x₀ = 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x₀ (V x₀)) :
    ∀ᶠ x in 𝓝 x₀, (k x * k' x ≤ 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k' x (V x)) ∧
      (k x = 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x (V x)) := by
  have h1 := (Manifold.contMDiffOn_mfderiv_apply_field hk hV).continuousOn.continuousAt hU
  have h2 := (Manifold.contMDiffOn_mfderiv_apply_field hk' hV).continuousOn.continuousAt hU
  refine .and ?_ ?_
  · rcases le_or_gt (k x₀ * k' x₀) 0 with h3 | h3
    · exact (h2.eventually_const_lt (h h3)).mono fun x hx _ => hx
    · exact ((hk.continuous.mul hk'.continuous).continuousAt.eventually_const_lt h3).mono
        fun x hx hx' => absurd hx' hx.not_ge
  · by_cases h3 : k x₀ = 0
    · exact (h1.eventually_const_lt (h' h3)).mono fun x hx _ => hx
    · exact (hk.continuous.continuousAt.eventually_ne h3).mono fun x hx hx' => absurd hx' hx

/-- There is a field of common directions, which agrees with `N` on `A`. -/
private theorem exists_direction (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ k)
    (hk' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ k')
    (hN : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, N x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hA : IsClosed A)
    (h : ∀ x, k x * k' x ≤ 0 → ∃ v : TangentSpace 𝓘(ℝ, E) x,
      (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k' x v ∧
        (k x = 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x v))
    (hNA : ∀ x ∈ A, k x * k' x ≤ 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k' x (N x) ∧
      (k x = 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x (N x))) :
    ∃ v : (x : M) → TangentSpace 𝓘(ℝ, E) x,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      (∀ x ∈ A, v x = N x) ∧
      (∀ x, k x * k' x ≤ 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k' x (v x)) ∧
      ∀ x, k x = 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x (v x) := by
  let t (x : M) : Set (TangentSpace 𝓘(ℝ, E) x) := (⋂ _ : x ∈ A, {N x}) ∩
    ((⋂ _ : k x * k' x ≤ 0, {v | (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k' x v}) ∩
      ⋂ _ : k x = 0, {v | (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x v})
  have hconv (x : M) (f : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) : Convex ℝ {v | 0 < f v} :=
    (convex_Ioi 0).linear_preimage f.toLinearMap
  have ht (x) : Convex ℝ (t x) := (convex_iInter fun _ => convex_singleton _).inter
    ((convex_iInter fun _ => hconv x _).inter (convex_iInter fun _ => hconv x _))
  have hmem (x) (v : TangentSpace 𝓘(ℝ, E) x) : v ∈ t x ↔ (x ∈ A → v = N x) ∧
      (k x * k' x ≤ 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k' x v) ∧
        (k x = 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x v) := by
    simp only [t, mem_inter_iff, mem_iInter, mem_singleton_iff, mem_ofPred_eq]
  have hloc (x₀ : M) : ∃ U ∈ 𝓝 x₀, ∃ V : (x : M) → TangentSpace 𝓘(ℝ, E) x,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) U ∧ ∀ y ∈ U, V y ∈ t y := by
    by_cases hx : x₀ ∈ A
    · have h1 := eventually_direction hk hk' univ_mem hN.contMDiffOn (fun h2 => (hNA x₀ hx h2).1)
        fun h2 => (hNA x₀ hx (by rw [h2, zero_mul])).2 h2
      exact ⟨_, h1, N, hN.contMDiffOn, fun y hy => (hmem y _).2 ⟨fun _ => rfl, hy⟩⟩
    · obtain ⟨w, hw⟩ : ∃ w : TangentSpace 𝓘(ℝ, E) x₀, k x₀ * k' x₀ ≤ 0 →
          (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k' x₀ w ∧
            (k x₀ = 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x₀ w) := by
        by_cases h1 : k x₀ * k' x₀ ≤ 0
        · exact (h x₀ h1).imp fun w hw _ => hw
        · exact ⟨0, fun h2 => absurd h2 h1⟩
      obtain ⟨U, hU, V, hV, rfl⟩ := Manifold.exists_local_field_eq x₀ w
      have h1 := eventually_direction hk hk' hU hV (fun h2 => (hw h2).1)
        fun h2 => (hw (by rw [h2, zero_mul])).2 h2
      exact ⟨_, inter_mem hU (inter_mem (hA.isOpen_compl.mem_nhds hx) h1), V,
        hV.mono inter_subset_left, fun y hy => (hmem y _).2 ⟨fun h2 => absurd h2 hy.2.1, hy.2.2⟩⟩
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, E)
    (TangentSpace 𝓘(ℝ, E)) (n := ⊤) t ht hloc
  exact ⟨fun x => v x, v.contMDiff, fun x hx => ((hmem x _).1 (hv x)).1 hx,
    fun x hx => ((hmem x _).1 (hv x)).2.1 hx, fun x hx => ((hmem x _).1 (hv x)).2.2 hx⟩

/-- A function which vanishes at zero only, increases there and is constant far out. -/
private theorem exists_step : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ u, 0 < u → 0 < χ u) ∧
    (∀ u, u < 0 → χ u < 0) ∧ χ 0 = 0 ∧ 0 < deriv χ 0 ∧ (∀ u, 0 ≤ deriv χ u) ∧
    ∀ u, 1 < |u| → deriv χ u = 0 := by
  let χ (u : ℝ) := Real.smoothTransition ((u + 1) / 2) - 1 / 2
  have hχ : ContDiff ℝ ∞ χ := (Real.smoothTransition.contDiff.comp (by fun_prop)).sub contDiff_const
  have h0 : HasDerivAt χ (2 * (1 / 2)) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => (u + 1) / 2) (1 / 2) 0 :=
      ((hasDerivAt_id (0 : ℝ)).add_const 1).div_const 2
    refine (HasDerivAt.comp (h₂ := Real.smoothTransition) (0 : ℝ) ?_ h1).sub_const _
    rw [zero_add]
    exact Real.smoothTransition_hasDerivAt_half
  refine ⟨χ, hχ, fun u hu => sub_pos.2 (Real.half_lt_smoothTransition (by linarith)),
    fun u hu => sub_neg.2 (Real.smoothTransition_lt_half (by linarith)), ?_, ?_, ?_, fun u hu => ?_⟩
  · show Real.smoothTransition ((0 + 1) / 2) - 1 / 2 = 0
    rw [zero_add, Real.smoothTransition_half, sub_self]
  · rw [h0.deriv]
    norm_num
  · exact fun u => Monotone.deriv_nonneg fun a b hab =>
      sub_le_sub_right (Real.smoothTransition.monotone (by linarith)) _
  · rcases lt_abs.1 hu with h1 | h1
    · refine (EventuallyEq.deriv_eq (f := fun _ => (1 / 2 : ℝ)) ?_).trans (deriv_const _ _)
      filter_upwards [lt_mem_nhds h1] with t ht
      show Real.smoothTransition _ - 1 / 2 = 1 / 2
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      norm_num
    · refine (EventuallyEq.deriv_eq (f := fun _ => (-(1 / 2) : ℝ)) ?_).trans (deriv_const _ _)
      filter_upwards [gt_mem_nhds (show u < -1 by linarith)] with t ht
      show Real.smoothTransition _ - 1 / 2 = -(1 / 2)
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem mfderiv_combination (hk : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k)
    (hk' : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k') {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (a b c : ℝ)
    {x : M} {w : TangentSpace 𝓘(ℝ, E) x} {d d' : ℝ} (hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x w = d)
    (hd' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k' x w = d') :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => a * χ (c * k y) + b * k' y) x w =
      a * (deriv χ (c * k x) * c) * d + b * d' := by
  have h1 : HasDerivAt (fun t => a * χ (c * t)) (a * (deriv χ (c * k x) * (c * 1))) (k x) :=
    ((hχ _).hasDerivAt.comp (k x) ((hasDerivAt_id _).const_mul c)).const_mul a
  have h2 := (h1.hasFDerivAt.hasMFDerivAt.comp x (hk x).hasMFDerivAt).add
    ((hk' x).hasMFDerivAt.const_smul b)
  refine (DFunLike.congr_fun h2.mfderiv w).trans ((congrArg₂ (fun p q : ℝ =>
    p * (a * (deriv χ (c * k x) * (c * 1))) + b * q) hd hd').trans ?_)
  ring

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- An orbit of `N` along which `N` is the field `v` is an orbit of `v`. -/
private theorem eq_flow_of_eqOn {v : (x : M) → TangentSpace 𝓘(ℝ, E) x} {θ : ℝ → M → M}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => θ p.1 p.2)
    (hθ0 : ∀ x, θ 0 x = x) (hθv : ∀ x, IsMIntegralCurve (fun t => θ t x) v)
    (hθa : ∀ s t x, θ (s + t) x = θ s (θ t x)) {γ : ℝ → M} {a : ℝ} (hγ : IsMIntegralCurve γ N)
    (h : ∀ s ∈ uIcc 0 a, v (γ s) = N (γ s)) : γ a = θ a (γ 0) := by
  rcases eq_or_ne 0 a with rfl | ha
  · exact (hθ0 _).symm
  let S := Ioo (min 0 a) (max 0 a)
  have hγc : Continuous γ := hγ.continuous
  have h1 : IsClosed {p : ℝ × ℝ | γ p.2 = θ (p.2 - p.1) (γ p.1)} :=
    isClosed_eq (hγc.comp continuous_snd) (hθ.continuous.comp
      ((continuous_snd.sub continuous_fst).prodMk (hγc.comp continuous_fst)))
  have h2 : S ×ˢ S ⊆ {p : ℝ × ℝ | γ p.2 = θ (p.2 - p.1) (γ p.1)} := fun p hp => by
    have h3 := eq_flow_of_velocity hθ hθ0 hθv hθa (γ := γ) continuous_const (f := fun _ => 1)
      (fun s hs => ?_) hp.1 hp.2
    · simpa using h3
    · rw [one_smul, h s (Ioo_subset_Icc_self hs)]
      exact hγ s
  have h3 := closure_minimal h2 h1
  rw [closure_prod_eq, closure_Ioo (min_lt_max.2 ha).ne] at h3
  have h4 : γ a = θ (a - 0) (γ 0) := h3 (mk_mem_prod (b := a) left_mem_uIcc right_mem_uIcc)
  rwa [sub_zero] at h4

/-- **The level of a function is carried to that of another one.**  At each point where the signs
of `k` and `k'` differ let there be a direction in which `k'` increases, and `k`, too, on its zero
level.  Then an isotopy carries the negative side of `k` to that of `k'`.  If on a closed set `A`
the field `N` has such directions, then the points of the level of `k` from which an orbit of `N` in
`A` leads to the level of `k'` are carried along this orbit. -/
theorem exists_isotopy_levels (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ k)
    (hk' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ k')
    (hN : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, N x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hA : IsClosed A)
    (h : ∀ x, k x * k' x ≤ 0 → ∃ v : TangentSpace 𝓘(ℝ, E) x,
      (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k' x v ∧
        (k x = 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x v))
    (hNA : ∀ x ∈ A, k x * k' x ≤ 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k' x (N x) ∧
      (k x = 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x (N x))) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      ψ 1 '' {x | k x < 0} = {x | k' x < 0} ∧
      ∀ (γ : ℝ → M) (a : ℝ), IsMIntegralCurve γ N → (∀ s ∈ uIcc 0 a, γ s ∈ A) → k (γ 0) = 0 →
        k' (γ a) = 0 → ψ 1 (γ 0) = γ a := by
  obtain ⟨v, hv, hvA, hv', hvk⟩ := exists_direction hk hk' hN hA h hNA
  obtain ⟨χ, hχ, hpos, hneg, hχ0, hd0, hd, hd1⟩ := exists_step
  obtain ⟨θ, hθ, hθ0, hθv, hθa, -⟩ := Manifold.exists_contMDiff_flow hv isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  let g (x : M) : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x (v x)
  have hg : Continuous g := continuousOn_univ.1
    (Manifold.contMDiffOn_mfderiv_apply_field hk hv.contMDiffOn).continuousOn
  obtain ⟨c, hc, hc'⟩ : ∃ c > 0, ∀ x, k x * k' x ≤ 0 → g x ≤ 0 → 1 < |c * k x| := by
    have h1 : IsCompact {x | k x * k' x ≤ 0 ∧ g x ≤ 0} :=
      ((isClosed_le (hk.continuous.mul hk'.continuous) continuous_const).inter
        (isClosed_le hg continuous_const)).isCompact
    obtain ⟨e, he, he'⟩ := h1.exists_forall_le' hk.continuous.abs.continuousOn (a := 0)
      fun x hx => abs_pos.2 fun h2 => (hvk x h2).not_ge hx.2
    refine ⟨2 / e, by positivity, fun x h2 h3 => ?_⟩
    have h4 := he' x ⟨h2, h3⟩
    rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, one_lt_div he]
    linarith
  have hχk (x : M) : (0 < k x → 0 < χ (c * k x)) ∧ (k x < 0 → χ (c * k x) < 0) :=
    ⟨fun h1 => hpos _ (mul_pos hc h1), fun h1 => hneg _ (mul_neg_of_pos_of_neg hc h1)⟩
  let H (p : ℝ × M) : ℝ := (1 - p.1) * χ (c * k p.2) + p.1 * k' p.2
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ H :=
    ((contMDiff_const.sub contMDiff_fst).mul (hχ.contMDiff.comp
      ((contMDiff_const.mul hk).comp contMDiff_snd))).add
        (contMDiff_fst.mul (hk'.comp contMDiff_snd))
  have hHv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : M) (hx : H (s, x) = 0) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => H (s, y)) x (v x) ≠ 0 := by
    have h1 : k x * k' x ≤ 0 := by
      by_contra! h1
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact ((convex_Ioi (0 : ℝ)) ((hχk x).1 h2) h3 (sub_nonneg.2 hs.2) hs.1
          (sub_add_cancel 1 s)).ne' hx
      · exact ((convex_Iio (0 : ℝ)) ((hχk x).2 h2) h3 (sub_nonneg.2 hs.2) hs.1
          (sub_add_cancel 1 s)).ne hx
    let d' : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k' x (v x)
    have h2 : 0 < d' := hv' x h1
    refine ne_of_eq_of_ne (mfderiv_combination (hk.mdifferentiable (by simp))
      (hk'.mdifferentiable (by simp)) (hχ.differentiable (by simp)) (1 - s) s c (d := g x)
        (d' := d') rfl rfl) (ne_of_gt (α := ℝ) ?_)
    rcases hs.1.eq_or_lt with rfl | h3
    · have h4 : χ (c * k x) = 0 := by simpa [H] using hx
      have h5 : k x = 0 := le_antisymm (not_lt.1 fun h5 => ((hχk x).1 h5).ne' h4)
        (not_lt.1 fun h5 => ((hχk x).2 h5).ne h4)
      have h6 : 0 < g x := hvk x h5
      rw [h5, mul_zero]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact mul_pos (mul_pos hd0 hc) h6
    · refine add_pos_of_nonneg_of_pos ?_ (mul_pos h3 h2)
      rcases le_or_gt (g x) 0 with h4 | h4
      · rw [hd1 _ (hc' x h1 h4), zero_mul, mul_zero, zero_mul]
      · exact mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg (hd _) hc.le)) h4.le
  obtain ⟨ψ, hψ, himage, horb, ⟨σ, -, -, hσ1, -, hσ⟩, -⟩ :=
    exists_isotopy_level_along hv hθ hθ0 hθv hθa hH hHv
  refine ⟨ψ, hψ, ?_, fun γ a hγ hγA h0 ha => ?_⟩
  · have h1 : {x | k x < 0} = {x | H (0, x) < 0} := Set.ext fun x => by
      have h2 : H (0, x) = χ (c * k x) := by simp [H]
      refine ⟨fun h3 => h2.trans_lt ((hχk x).2 h3), fun h3 => lt_of_not_ge (α := ℝ) fun h4 => ?_⟩
      have h5 : χ (c * k x) < 0 := h2.symm.trans_lt h3
      rcases h4.eq_or_lt with h4 | h4
      · rw [← h4, mul_zero, hχ0] at h5
        exact h5.false
      · exact h5.not_gt ((hχk x).1 h4)
    have h2 : {x | k' x < 0} = {x | H (1, x) < 0} := by simp [H]
    rw [h1, h2, himage]
  · have h1 := eq_flow_of_eqOn hθ hθ0 hθv hθa hγ fun s hs => hvA _ (hγA s hs)
    obtain ⟨b, -, -, hb⟩ := horb (γ 0)
    have h2 : k' (θ (b 1) (γ 0)) = 0 := by
      obtain ⟨e, -, he⟩ := hσ 1 (γ 0)
      rw [hσ1, hb] at he
      simpa [H, h0, hχ0] using he
    have h3 : b 1 = a := eq_of_forall_deriv_pos (f := fun t => k' (θ t (γ 0)))
      (fun t => Manifold.hasDerivAt_comp_of_hasMFDerivAt (hk'.mdifferentiableAt (by simp))
        (hθv _ t)) (fun t ht => hv' _ (by rw [ht, mul_zero])) h2 (h1 ▸ ha)
    rw [hb, h3, h1]

end FurtherProofs.ContactClass
