/-
Supporting position of a knot in Euclidean 3-space.
-/
import Canon.Lemmas.Knot.StandardCap.Ambient
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Analysis.EuclideanDeriv

/-!
# Supporting position

A knot in `ℝ³` is in *supporting position* here when it passes through the origin at the
parameter `0`, lies in the half-space `x ≤ 0`, meets the plane `x = 0` only at the origin, and
crosses the origin with increasing second coordinate.  Every knot is isotopic to one in
supporting position: the plane tangent at a point of the knot farthest from a distant centre
touches the knot at that point only, and a translation, a shear along the first axis and a
rotation about it bring that plane and the tangent of the knot into place.
-/

open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Knot

namespace Link


/-- A continuous periodic real function attains its maximum. -/
theorem exists_forall_le_of_periodic {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic f T) : ∃ t₀, ∀ t, f t ≤ f t₀ := by
  obtain ⟨t₀, -, h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hT.le) hf.continuousOn
  refine ⟨t₀, fun t => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ hT t
  rw [hxy]
  exact h ⟨hy.1, hy.2.le⟩

/-- The inner product of two vectors of `ℝ³` in coordinates. -/
theorem inner_vec3 (v e : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, e⟫ = v 0 * e 0 + v 1 * e 1 + v 2 * e 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Every knot in `ℝ³` is isotopic to a knot in supporting position: one that is at the origin
for the parameter `0`, has first coordinate `≤ 0` everywhere and `= 0` only at the origin, and
whose second coordinate has positive derivative at the parameter `0`. -/
theorem exists_isotopic_supporting
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, K.IsotopicB K' ∧
      K' 0 0 = 0 ∧ (∀ t, K' 0 t 0 ≤ 0) ∧ (∀ t, K' 0 t 0 = 0 → K' 0 t = 0) ∧
      0 < deriv (fun s => K' 0 s 1) 0 := by
  have hKc : Continuous (K 0) := (K.contDiff 0).continuous
  have hpi : 0 < 2 * Real.pi := by positivity
  -- a bound for the norm
  obtain ⟨t₁, ht₁⟩ := exists_forall_le_of_periodic (f := fun t => ‖K 0 t‖) hKc.norm hpi
    (fun t => by simp only [K.periodic 0 t])
  set R₀ : ℝ := ‖K 0 t₁‖ with hR₀
  -- the centre and the farthest point from it
  set c : EuclideanSpace ℝ (Fin 3) := !₂[-(R₀ + 1), 0, 0] with hc
  obtain ⟨t₀, ht₀⟩ := exists_forall_le_of_periodic (f := fun t => ‖K 0 t - c‖)
    (hKc.sub continuous_const).norm hpi (fun t => by simp only [K.periodic 0 t])
  set p : EuclideanSpace ℝ (Fin 3) := K 0 t₀ with hp
  -- shift of the parameter
  have h01 : K.IsotopicB (K.reparam (fun _ t => t + t₀) (fun _ => contDiff_id.add contDiff_const)
      (fun _ t => by
        have hd : HasDerivAt (fun t : ℝ => t + t₀) 1 t := (hasDerivAt_id t).add_const t₀
        rw [hd.deriv]
        exact one_pos) (fun _ t => by ring)) := isotopic_reparam K _ _ _ _
  set K₁ := K.reparam (fun _ t => t + t₀) (fun _ => contDiff_id.add contDiff_const)
      (fun _ t => by
        have hd : HasDerivAt (fun t : ℝ => t + t₀) 1 t := (hasDerivAt_id t).add_const t₀
        rw [hd.deriv]
        exact one_pos) (fun _ t => by ring) with hK₁
  have hK₁a : ∀ t, K₁ 0 t = K 0 (t + t₀) := fun t => rfl
  -- translation
  obtain ⟨K₂, h12, hK₂⟩ := exists_isotopic_translate K₁ p
  -- the vector from the centre to the farthest point
  set e : EuclideanSpace ℝ (Fin 3) := p - c with he
  have he0 : 1 ≤ e 0 := by
    have h1 : |p 0| ≤ ‖p‖ := by
      have := PiLp.norm_apply_le (p := 2) p 0
      simpa using this
    have h2 : ‖p‖ ≤ R₀ := ht₁ t₀
    have h3 : e 0 = p 0 + (R₀ + 1) := by
      simp [he, hc]
      ring
    rw [h3]
    have := neg_abs_le (p 0)
    linarith
  have he0' : 0 < e 0 := by linarith
  have hkey : ∀ t, ‖K₂ 0 t‖ ^ 2 + 2 * ⟪K₂ 0 t, e⟫ ≤ 0 := by
    intro t
    have h1 : K₂ 0 t + e = K 0 (t + t₀) - c := by
      rw [hK₂, hK₁a, he]
      abel
    have h2 : ‖K₂ 0 t + e‖ ≤ ‖e‖ := by
      rw [h1, he]
      exact ht₀ (t + t₀)
    have h3 : ‖K₂ 0 t + e‖ ^ 2 ≤ ‖e‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [norm_add_sq_real] at h3
    linarith
  -- shear
  obtain ⟨K₃, h23, hK₃⟩ := exists_isotopic_shearX K₂ (e 1 / e 0) (e 2 / e 0)
  have hx₃ : ∀ t, K₃ 0 t 0 = ⟪K₂ 0 t, e⟫ / e 0 := by
    intro t
    rw [hK₃, inner_vec3]
    simp
    field_simp
  have hb₃ : ∀ t, K₃ 0 t 0 ≤ 0 := by
    intro t
    rw [hx₃]
    apply div_nonpos_of_nonpos_of_nonneg _ he0'.le
    nlinarith [hkey t, sq_nonneg ‖K₂ 0 t‖]
  have hc₃ : ∀ t, K₃ 0 t 0 = 0 → K₃ 0 t = 0 := by
    intro t h
    rw [hx₃, div_eq_zero_iff] at h
    have h1 : ⟪K₂ 0 t, e⟫ = 0 := h.resolve_right he0'.ne'
    have h2 : ‖K₂ 0 t‖ ^ 2 ≤ 0 := by
      have := hkey t
      rw [h1] at this
      linarith
    have h3 : K₂ 0 t = 0 := by
      have : ‖K₂ 0 t‖ = 0 := by
        have h4 := sq_nonneg ‖K₂ 0 t‖
        exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h2 h4)
      exact norm_eq_zero.1 this
    rw [hK₃, h3]
    simp [vec3_zero]
  have ha₃ : K₃ 0 0 = 0 := by
    have h1 : K₂ 0 0 = 0 := by
      rw [hK₂, hK₁a, zero_add, hp, sub_self]
    rw [hK₃, h1]
    simp [vec3_zero]
  -- the tangent vector at the touching point
  have hd₃ : DifferentiableAt ℝ (K₃ 0) 0 := (K₃.contDiff 0).differentiable (by simp) 0
  have hT : deriv (K₃ 0) 0 ≠ 0 := K₃.deriv_ne_zero 0 0
  have hT0 : deriv (fun s => K₃ 0 s 0) 0 = 0 := by
    apply IsLocalMax.deriv_eq_zero
    apply Filter.Eventually.of_forall
    intro t
    show K₃ 0 t 0 ≤ K₃ 0 0 0
    rw [ha₃]
    exact hb₃ t
  have hT12 : deriv (fun s => K₃ 0 s 1) 0 ≠ 0 ∨ deriv (fun s => K₃ 0 s 2) 0 ≠ 0 := by
    by_contra hcon
    simp only [not_or, not_not] at hcon
    apply hT
    ext j
    rw [deriv_euclidean_apply hd₃ j]
    fin_cases j
    · exact hT0
    · exact hcon.1
    · exact hcon.2
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, 0 < Real.cos θ * deriv (fun s => K₃ 0 s 1) 0 -
      Real.sin θ * deriv (fun s => K₃ 0 s 2) 0 := by
    rcases lt_trichotomy (deriv (fun s => K₃ 0 s 1) 0) 0 with h | h | h
    · exact ⟨Real.pi, by simp; linarith⟩
    · rcases hT12 with h' | h'
      · exact absurd h h'
      · rcases lt_or_gt_of_ne h' with h'' | h''
        · exact ⟨Real.pi / 2, by simp [h]; linarith⟩
        · exact ⟨-(Real.pi / 2), by simp [h]; linarith⟩
    · exact ⟨0, by simp; linarith⟩
  -- rotation
  obtain ⟨K₄, h34, hK₄⟩ := exists_isotopic_rotX K₃ θ
  refine ⟨K₄, h01.trans (h12.trans (h23.trans h34)), ?_, ?_, ?_, ?_⟩
  · rw [hK₄, ha₃]
    simp [vec3_zero]
  · intro t
    rw [hK₄]
    exact hb₃ t
  · intro t h
    rw [hK₄] at h
    have h1 : K₃ 0 t = 0 := hc₃ t h
    rw [hK₄, h1]
    simp [vec3_zero]
  · have hfun : (fun s => K₄ 0 s 1) =
        fun s => Real.cos θ * K₃ 0 s 1 - Real.sin θ * K₃ 0 s 2 := by
      funext s
      rw [hK₄]
      rfl
    have hd1 : DifferentiableAt ℝ (fun s => K₃ 0 s 1) 0 := by
      have := (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp (0 : ℝ) hd₃
      exact this
    have hd2 : DifferentiableAt ℝ (fun s => K₃ 0 s 2) 0 := by
      have := (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp (0 : ℝ) hd₃
      exact this
    rw [hfun]
    have hder : HasDerivAt (fun s => Real.cos θ * K₃ 0 s 1 - Real.sin θ * K₃ 0 s 2)
        (Real.cos θ * deriv (fun s => K₃ 0 s 1) 0 - Real.sin θ * deriv (fun s => K₃ 0 s 2) 0) 0 :=
      (hd1.hasDerivAt.const_mul (Real.cos θ)).sub (hd2.hasDerivAt.const_mul (Real.sin θ))
    rw [hder.deriv]
    exact hθ

end Link

end Knot
