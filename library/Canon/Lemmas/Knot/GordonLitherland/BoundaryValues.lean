/-
The boundary values of a section of a pushed surface.
-/
import Canon.Lemmas.Knot.FramedWinding
import Canon.Lemmas.Knot.GordonLitherland.InwardPush
import Canon.Lemmas.Knot.GordonLitherland.PushIn
import Canon.Lemmas.Knot.GordonLitherland.PushedSurface

/-!
# The boundary values of a section

Let a section of the normal bundle of a pushed surface agree on the link, modulo tangent vectors,
with a field `ν` normal to the link.  Along the link the pair of its normal component and its
height is then the image of the pair `(⟪ν, q⟫, ⟪ν, vₙ⟫)` under a triangular matrix with positive
diagonal, `vₙ` and `q` being the inward direction and its quarter turn.  So the windings of the
two pairs are equal.

## Main results

* `Knot.Link.AngularForm.integral_angVel_eq_of_not_antipodal`: plane curves that are never
  opposite wind equally.
* `Knot.integral_angVel_boundary_eq`: the winding of the boundary values of a section.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

noncomputable section

namespace Knot

namespace Link.AngularForm

variable {x y x' y' : ℝ → ℝ}

/-- Two closed plane curves that are never opposite have the same winding integral. -/
theorem integral_angVel_eq_of_not_antipodal (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hx' : ContDiff ℝ ∞ x') (hy' : ContDiff ℝ ∞ y')
    (hxp : Function.Periodic x (2 * Real.pi)) (hyp : Function.Periodic y (2 * Real.pi))
    (hxp' : Function.Periodic x' (2 * Real.pi)) (hyp' : Function.Periodic y' (2 * Real.pi))
    (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2) (hN' : ∀ t, 0 < x' t ^ 2 + y' t ^ 2)
    (hop : ∀ t, x t * y' t = y t * x' t → 0 < x t * x' t + y t * y' t) :
    ∫ t in (0 : ℝ)..2 * Real.pi, angVel x y t = ∫ t in (0 : ℝ)..2 * Real.pi, angVel x' y' t := by
  obtain ⟨Θ, k, hΘ, hΘp, hpol, hint⟩ := exists_polar_angle_integral hx hy hxp hyp hN
  obtain ⟨Θ', k', hΘ', hΘp', hpol', hint'⟩ :=
    exists_polar_angle_integral hx' hy' hxp' hyp' hN'
  rw [hint, hint']
  have havoid : ∀ t (j : ℤ), Θ t - Θ' t ≠ Real.pi + j * (2 * Real.pi) := by
    intro t j h
    have hr := Real.sqrt_pos.2 (hN t)
    have hr' := Real.sqrt_pos.2 (hN' t)
    have hd : Θ t = Θ' t + Real.pi + j * (2 * Real.pi) := by linarith
    have hc : Real.cos (Θ t) = -Real.cos (Θ' t) := by
      rw [hd, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    have hs : Real.sin (Θ t) = -Real.sin (Θ' t) := by
      rw [hd, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
    obtain ⟨hx1, hy1⟩ := hpol t
    obtain ⟨hx2, hy2⟩ := hpol' t
    rw [hc] at hx1
    rw [hs] at hy1
    generalize Real.sqrt (x t ^ 2 + y t ^ 2) = r at hr hx1 hy1
    generalize Real.sqrt (x' t ^ 2 + y' t ^ 2) = r' at hr' hx2 hy2
    have h1 := hop t (by rw [hx1, hy1, hx2, hy2]; ring)
    have h2 : x t * x' t + y t * y' t = -(r * r') := by
      rw [hx1, hy1, hx2, hy2]
      linear_combination -(r * r') * Real.cos_sq_add_sin_sq (Θ' t)
    nlinarith [mul_pos hr hr']
  have hδ0 := hΘp 0
  have hδ0' := hΘp' 0
  rw [zero_add] at hδ0 hδ0'
  have hgap : ∀ c : ℝ, (∃ j : ℤ, c = Real.pi + j * (2 * Real.pi)) →
      c ∉ uIcc (Θ 0 - Θ' 0) (Θ (2 * Real.pi) - Θ' (2 * Real.pi)) := by
    rintro c ⟨j, rfl⟩ hc
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc
      (hΘ.continuous.sub hΘ'.continuous).continuousOn hc
    exact havoid t j ht
  have hend : Θ (2 * Real.pi) - Θ' (2 * Real.pi) =
      Θ 0 - Θ' 0 + ((k : ℝ) - k') * (2 * Real.pi) := by
    rw [hδ0, hδ0']
    ring
  set δ := Θ 0 - Θ' 0
  set j : ℤ := ⌈(δ - Real.pi) / (2 * Real.pi)⌉ with hj
  have hpi := Real.two_pi_pos
  have h1 : δ - Real.pi ≤ j * (2 * Real.pi) := (div_le_iff₀ hpi).1 (Int.le_ceil _)
  have h2 : (j : ℝ) * (2 * Real.pi) < δ - Real.pi + 2 * Real.pi := by
    have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((δ - Real.pi) / (2 * Real.pi))) hpi
    rw [← hj, add_mul, div_mul_cancel₀ _ hpi.ne', one_mul] at this
    exact this
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · have hle : (k : ℝ) - k' ≤ -1 := by
      have h3 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hlt
      linarith
    refine absurd (mem_uIcc.2 (Or.inr ⟨?_, ?_⟩))
      (hgap (Real.pi + ((j - 1 : ℤ) : ℝ) * (2 * Real.pi)) ⟨_, rfl⟩)
    · push_cast
      nlinarith
    · push_cast
      nlinarith
  · rw [heq]
  · have hge : (1 : ℝ) ≤ (k : ℝ) - k' := by
      have h3 : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hgt
      linarith
    refine absurd (mem_uIcc.2 (Or.inl ⟨?_, ?_⟩))
      (hgap (Real.pi + (j : ℝ) * (2 * Real.pi)) ⟨_, rfl⟩)
    · linarith
    · nlinarith

/-- Exchanging the coordinates changes the sign of the angular velocity. -/
theorem angVel_swap (x y : ℝ → ℝ) (t : ℝ) : angVel y x t = -angVel x y t := by
  rw [angVel, angVel, ← neg_div, neg_sub, add_comm]

end Link.AngularForm

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

namespace Link

/-- The depth is constant along the edge, so its derivative vanishes on the velocity. -/
theorem fderiv_deriv_eq_zero {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) (j : Fin n) (t : ℝ) :
    fderiv ℝ f (L j t) (deriv (L j) t) = 0 := by
  have h := (hf.differentiable (by simp) (L j t)).hasFDerivAt.comp_hasDerivAt t
    ((L.contDiff j).differentiable (by simp) t).hasDerivAt
  have h0 : f ∘ L j = fun _ => (0 : ℝ) :=
    funext fun s => hf0 _ (mem_iUnion.2 ⟨j, s, rfl⟩)
  rw [h0] at h
  exact h.unique (hasDerivAt_const t 0)

/-- The unit normal along the edge is positive on inward directions. -/
theorem inner_normal_cross_pos
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p ∈ L.carrier, f p = 0)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w) {j : Fin n} {t : ℝ} {v μ w : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ posTangentConeAt F (L j t)) (hvT : ∀ c : ℝ, v ≠ c • deriv (L j) t)
    (hμ : μ = ‖cross (deriv (L j) t) v‖⁻¹ • cross (deriv (L j) t) v)
    (hμn : ∀ u ∈ tangentConeAt ℝ F (L j t), ⟪μ, u⟫_ℝ = 0)
    (hw : w ∈ posTangentConeAt F (L j t)) (hwT : ∀ c : ℝ, w ≠ c • deriv (L j) t) :
    0 < ⟪μ, cross (deriv (L j) t) w⟫_ℝ := by
  set T := deriv (L j) t with hT
  have hX := inner_cross_self_pos (L.deriv_ne_zero j t) hvT
  have hXn : ‖cross T v‖ ≠ 0 := fun h => by
    rw [real_inner_self_eq_norm_sq, h] at hX
    norm_num at hX
  have hXw : ⟪cross T v, w⟫_ℝ = 0 := by
    have h := hμn w (tangentConeAt_mono_field hw)
    rw [hμ, inner_smul_left, conj_trivial] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hXn)
  have hdec := inner_cross_self_smul T v w
  rw [hXw, zero_smul, zero_add] at hdec
  set A := ⟪v, v⟫_ℝ * ⟪w, T⟫_ℝ - ⟪T, v⟫_ℝ * ⟪w, v⟫_ℝ
  set B := ⟪T, T⟫_ℝ * ⟪w, v⟫_ℝ - ⟪T, v⟫_ℝ * ⟪w, T⟫_ℝ
  have hB : 0 < B := by
    have h := congrArg (fderiv ℝ f (L j t)) hdec
    simp only [map_smul, map_add, smul_eq_mul, hT, fderiv_deriv_eq_zero hf hf0 j t, mul_zero,
      zero_add] at h
    exact pos_of_mul_pos_left (h ▸ mul_pos hX (hfd j t w hw hwT)) (hfd j t v hv hvT).le
  have hc : ⟪cross T v, cross T v⟫_ℝ * ⟪μ, cross T w⟫_ℝ =
      ⟪μ, B • cross T v⟫_ℝ := by
    rw [← inner_smul_right]
    congr 1
    have h2 := cross_add_smul T T v A B
    rw [cross_self, smul_zero, zero_add] at h2
    rw [← h2, ← hdec]
    ext i
    fin_cases i <;> simp [cross] <;> ring
  rw [inner_smul_right, hμ, inner_smul_left, inner_smul_left, conj_trivial] at hc
  rw [hμ, inner_smul_left, conj_trivial]
  have hm : 0 < B * (‖cross T v‖⁻¹ * ⟪cross T v, cross T v⟫_ℝ) := by positivity
  nlinarith

end Link

/-- **The boundary values of a section.**  The winding of the pair of the normal component and
the height of a section along a component is minus the winding of the framing about the inward
direction. -/
theorem integral_angVel_boundary_eq (hF : L.IsSpanningSurface F)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p ∈ L.carrier, f p = 0)
    (hlt : ∀ y ∈ F, f y < 1)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w)
    {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hs : ContDiff ℝ ∞ s)
    (hnorm : ∀ x ∈ F, ∀ u ∈ tangentConeAt ℝ F x, ⟪pushField f s x, u⟫_ℝ = 0)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    (j : Fin n) (hνT : ∀ t, ‖ν (L j t)‖ = 1 ∧ ⟪ν (L j t), deriv (L j) t⟫_ℝ = 0)
    (hbd : ∀ t, s (pushPoint f (L j t)) -
        fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) (L j t) (ν (L j t)) ∈
      Submodule.span ℝ (tangentConeAt ℝ (pushPoint f '' F) (pushPoint f (L j t))))
    {v : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ ∞ v)
    (hvp : Function.Periodic v (2 * Real.pi))
    (hin : ∀ t, v t ∈ posTangentConeAt F (L j t) ∧ ∀ c : ℝ, v t ≠ c • deriv (L j) t)
    {μ : ℝ → EuclideanSpace ℝ (Fin 3)} (hμ : ContDiff ℝ ∞ μ)
    (hμp : Function.Periodic μ (2 * Real.pi))
    (hμn : ∀ t, ∀ u ∈ tangentConeAt ℝ F (L j t), ⟪μ t, u⟫_ℝ = 0)
    (hμX : ∀ t, μ t = ‖cross (deriv (L j) t) (v t)‖⁻¹ • cross (deriv (L j) t) (v t)) :
    (∀ t, s (pushPoint f (L j t)) ≠ 0) ∧
      ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel
          (fun t => ⟪pushField f s (L j t), μ t⟫_ℝ) (fun t => pushHeight f s (L j t)) t =
        -∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel
          (fun t => ⟪ν (L j t), normalPart (deriv (L j) t) (v t)⟫_ℝ)
          (fun t => ⟪ν (L j t), normalQuarter (deriv (L j) t)
            (normalPart (deriv (L j) t) (v t))⟫_ℝ) t := by
  set T := fun t => deriv (L j) t with hTdef
  set p := fun t => normalPart (T t) (v t) with hpdef
  set q := fun t => normalQuarter (T t) (p t) with hqdef
  have hmem : ∀ t, L j t ∈ F := fun t => hF.apply_mem j t
  have hqX : ∀ t, q t = ‖T t‖⁻¹ • cross (T t) (v t) := fun t => by
    simp only [hqdef, hpdef, normalQuarter, normalPart]
    congr 1
    ext i
    fin_cases i <;> simp [cross] <;> ring
  have hX : ∀ t, 0 < ⟪cross (T t) (v t), cross (T t) (v t)⟫_ℝ := fun t =>
    inner_cross_self_pos (L.deriv_ne_zero j t) (hin t).2
  have hαβ : ∀ t, 0 < ⟪ν (L j t), q t⟫_ℝ ^ 2 + ⟪ν (L j t), p t⟫_ℝ ^ 2 := by
    intro t
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h => ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
    rw [sq_eq_zero_iff] at h1 h2
    have hv0 : ⟪ν (L j t), v t⟫_ℝ = 0 := by
      simpa [hpdef, hTdef, normalPart, inner_sub_right, inner_smul_right, (hνT t).2] using h2
    have hX0 : ⟪ν (L j t), cross (T t) (v t)⟫_ℝ = 0 := by
      rw [hqX, inner_smul_right] at h1
      exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (L.deriv_ne_zero j t)))
    have hdec := inner_cross_self_smul (T t) (v t) (ν (L j t))
    rw [real_inner_comm] at hX0
    simp only [hTdef] at hX0
    simp only [hX0, hv0, hTdef, (hνT t).2, mul_zero, sub_zero, zero_smul, add_zero] at hdec
    rcases smul_eq_zero.1 hdec with h3 | h3
    · exact (hX t).ne' h3
    · simpa [h3] using (hνT t).1
  have key : ∀ t, ∃ m k : ℝ, 0 < m ∧ 0 < k ∧
      ⟪pushField f s (L j t), μ t⟫_ℝ = m * ⟪ν (L j t), q t⟫_ℝ -
        k * ⟪ν (L j t), p t⟫_ℝ * fderiv ℝ f (L j t) (μ t) ∧
      pushHeight f s (L j t) = k * ⟪ν (L j t), p t⟫_ℝ := by
    intro t
    set x := L j t with hx
    set J := fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x with hJ
    have hTmem : T t ∈ tangentConeAt ℝ F x := hF.deriv_mem_tangentConeAt j t
    have hvmem : v t ∈ tangentConeAt ℝ F x := tangentConeAt_mono_field (hin t).1
    obtain ⟨c, hxc⟩ := exists_edgeParam L.isClosed_carrier hF.2.2.1 hF.2.2.2 (hmem t)
    obtain ⟨hqd, hq0, hqp⟩ := c.coord_mem_dom hxc (hmem t)
    set D := (fderiv ℝ (pushPoint f) x).comp (fderiv ℝ c.param (c.coord x)) with hD
    have hspan : Submodule.span ℝ (tangentConeAt ℝ (pushPoint f '' F) (pushPoint f x)) ≤
        LinearMap.range D.toLinearMap := by
      refine Submodule.span_le.2 fun w hw => ?_
      obtain ⟨u, hu, rfl⟩ := (mem_tangentConeAt_image_pushPoint_iff hf hlt (hmem t)).1 hw
      have hu' : u ∈ range (fderiv ℝ c.param (c.coord x)) := by
        rw [← c.mem_tangentConeAt_iff hqd hq0, hqp]
        exact hu
      obtain ⟨ξ, rfl⟩ := hu'
      exact ⟨ξ, rfl⟩
    obtain ⟨ξ, hξ⟩ := hspan (hbd t)
    set w := fderiv ℝ c.param (c.coord x) ξ with hw
    have hwmem : w ∈ tangentConeAt ℝ F x := by
      have h1 := (c.mem_tangentConeAt_iff hqd hq0).2 (mem_range_self ξ)
      rwa [hqp] at h1
    have hfx : f x = 0 := hf0 _ (mem_iUnion.2 ⟨j, t, rfl⟩)
    have hseq : s (pushPoint f x) = J (ν x + w) -
        fderiv ℝ f x w • (stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
      have h1 : fderiv ℝ (pushPoint f) x w = s (pushPoint f x) - J (ν x) := hξ
      rw [fderiv_pushPoint hf, hfx, sub_zero, one_smul, ← hJ] at h1
      rw [map_add, eq_add_of_sub_eq h1.symm]
      abel
    have hb : pushHeight f s x = -fderiv ℝ f x w := by
      rw [pushHeight, hseq, inner_sub_left, inner_smul_left, inner_stereoInv_self,
        real_inner_comm, hJ, inner_stereoInv_fderiv]
      simp
    have hUu : ∀ u, ⟪pushField f s x, u⟫_ℝ =
        stereoLam x ^ 2 * ⟪ν x + w, u⟫_ℝ + fderiv ℝ f x w * fderiv ℝ f x u := fun u => by
      rw [inner_pushField_eq hf, hfx, sub_zero, one_mul, ← hJ, hb, hseq, inner_sub_left,
        inner_smul_left, hJ, inner_fderiv_stereoInv_eq_stereoLam, inner_stereoInv_fderiv]
      simp
    have hfT : fderiv ℝ f x (T t) = 0 :=
      Link.fderiv_deriv_eq_zero hf hf0 j t
    have hl := pow_pos (stereoLam_pos x) 2
    have hwT : ⟪w, T t⟫_ℝ = 0 := by
      have h1 := hnorm x (hmem t) _ hTmem
      rw [hUu, hfT, mul_zero, add_zero, inner_add_left, (hνT t).2, zero_add] at h1
      exact (mul_eq_zero.1 h1).resolve_left hl.ne'
    have hXn : ‖cross (T t) (v t)‖ ≠ 0 := fun h => by
      have h1 := hX t
      rw [real_inner_self_eq_norm_sq, h] at h1
      norm_num at h1
    have hμw : ⟪μ t, w⟫_ℝ = 0 := hμn t w hwmem
    have hXw : ⟪cross (T t) (v t), w⟫_ℝ = 0 := by
      rw [hμX, inner_smul_left, conj_trivial] at hμw
      exact (mul_eq_zero.1 hμw).resolve_left (inv_ne_zero hXn)
    have hdec := inner_cross_self_smul (T t) (v t) w
    rw [hXw, zero_smul, zero_add] at hdec
    set P := ⟪cross (T t) (v t), cross (T t) (v t)⟫_ℝ with hP
    set A := ⟪v t, v t⟫_ℝ * ⟪w, T t⟫_ℝ - ⟪T t, v t⟫_ℝ * ⟪w, v t⟫_ℝ
    set B := ⟪T t, T t⟫_ℝ * ⟪w, v t⟫_ℝ - ⟪T t, v t⟫_ℝ * ⟪w, T t⟫_ℝ
    have hTT : 0 < ⟪T t, T t⟫_ℝ := real_inner_self_pos.2 (L.deriv_ne_zero j t)
    have hA : A = -(B * (⟪v t, T t⟫_ℝ / ⟪T t, T t⟫_ℝ)) := by
      have h1 := congrArg (fun z => ⟪z, T t⟫_ℝ) hdec
      simp only [inner_smul_left, inner_add_left, conj_trivial, hwT, mul_zero] at h1
      field_simp
      linarith
    have hwp : P • w = B • p t := by
      rw [hdec, hA]
      simp only [hpdef, normalPart]
      module
    have hd : 0 < fderiv ℝ f x (v t) := hfd j t _ (hin t).1 (hin t).2
    have hfp : fderiv ℝ f x (p t) = fderiv ℝ f x (v t) := by
      simp [hpdef, normalPart, hfT]
    have hνp : ⟪ν x, v t⟫_ℝ = ⟪ν x, p t⟫_ℝ := by
      simp [hpdef, hTdef, normalPart, inner_sub_right, inner_smul_right, hx, (hνT t).2]
    have hpv : ⟪p t, v t⟫_ℝ = ⟪p t, p t⟫_ℝ := by
      have h1 : ⟪p t, T t⟫_ℝ = 0 := inner_normalPart (L.deriv_ne_zero j t) (v t)
      simp only [hpdef, normalPart] at h1 ⊢
      simp only [inner_sub_right, inner_smul_right, h1, mul_zero, sub_zero]
    have hQ : 0 < ⟪p t, p t⟫_ℝ := real_inner_self_pos.2 (normalPart_ne_zero (hin t).2)
    set c₀ := B / P with hc₀
    have hw' : w = c₀ • p t := by
      rw [hc₀, div_eq_inv_mul, ← smul_smul, ← hwp, smul_smul, inv_mul_cancel₀ (hX t).ne', one_smul]
    set d := fderiv ℝ f x (v t) with hdd
    set Q := ⟪p t, p t⟫_ℝ
    have hden : 0 < stereoLam x ^ 2 * Q + d * d := by positivity
    have hv1 := hnorm x (hmem t) _ hvmem
    rw [hUu, inner_add_left, hνp, hw', map_smul, hfp, inner_smul_left, conj_trivial, hpv,
      smul_eq_mul, ← hdd] at hv1
    set k := d * stereoLam x ^ 2 / (stereoLam x ^ 2 * Q + d * d) with hk
    have hc : c₀ * d = -(k * ⟪ν x, p t⟫_ℝ) := by
      clear_value c₀ d Q
      rw [hk, div_mul_eq_mul_div, ← neg_div, eq_div_iff hden.ne']
      linear_combination d * hv1
    refine ⟨stereoLam x ^ 2 * (‖T t‖ / ‖cross (T t) (v t)‖), k, ?_, by positivity, ?_, ?_⟩
    · have := norm_pos_iff.2 (L.deriv_ne_zero j t)
      have := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hXn)
      positivity
    · rw [hUu, inner_add_left, real_inner_comm (μ t) w, hμw, add_zero, hw', map_smul, hfp,
        smul_eq_mul, hc, show μ t = ‖cross (T t) (v t)‖⁻¹ • cross (T t) (v t) from hμX t, hqX,
        inner_smul_right, inner_smul_right]
      have hTn : ‖T t‖ ≠ 0 := norm_ne_zero_iff.2 (L.deriv_ne_zero j t)
      field_simp
      ring
    · rw [hb, hw', map_smul, hfp, smul_eq_mul, hc, neg_neg]
  have hne : ∀ t, 0 < ⟪pushField f s (L j t), μ t⟫_ℝ ^ 2 + pushHeight f s (L j t) ^ 2 := by
    intro t
    obtain ⟨m, k, hm, hk, ha, hb⟩ := key t
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h => ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
    rw [sq_eq_zero_iff] at h1 h2
    have hα : ⟪ν (L j t), p t⟫_ℝ = 0 := (mul_eq_zero.1 (hb.symm.trans h2)).resolve_left hk.ne'
    rw [ha, hα, mul_zero, zero_mul, sub_zero, mul_eq_zero] at h1
    have h3 := hαβ t
    rw [h1.resolve_left hm.ne', hα] at h3
    norm_num at h3
  refine ⟨fun t h0 => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (eq_zero_iff_pushHeight_pushField hf
      (hlt _ (hmem t))).1 h0
    have := hne t
    rw [h1, h2, inner_zero_left] at this
    norm_num at this
  rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr
    (g := fun t => -Link.AngularForm.angVel (fun t => ⟪ν (L j t), p t⟫_ℝ)
      (fun t => ⟪ν (L j t), q t⟫_ℝ) t) fun t _ => rfl]
  simp only [← Link.AngularForm.angVel_swap]
  have hTs : ContDiff ℝ ∞ T := (contDiff_infty_iff_deriv.1 (L.contDiff j)).2
  have hTne : ∀ t, T t ≠ 0 := L.deriv_ne_zero j
  have hps : ContDiff ℝ ∞ p := by
    simp only [hpdef, normalPart]
    exact hv.sub (((hv.inner ℝ hTs).div (hTs.inner ℝ hTs)
      fun t => (real_inner_self_pos.2 (hTne t)).ne').smul hTs)
  have hqs : ContDiff ℝ ∞ q := by
    simp only [hqdef, normalQuarter]
    exact ((hTs.norm ℝ hTne).inv fun t => norm_ne_zero_iff.2 (hTne t)).smul
      (contDiff_cross hTs hps)
  have hTp : Function.Periodic T (2 * Real.pi) := fun t =>
    (deriv_comp_add_const (L j) (2 * Real.pi) t).symm.trans
      (congrFun (congrArg deriv (funext fun s => L.periodic j s)) t)
  have hpp : Function.Periodic p (2 * Real.pi) := fun t => by simp only [hpdef, hTp t, hvp t]
  have hqp : Function.Periodic q (2 * Real.pi) := fun t => by simp only [hqdef, hTp t, hpp t]
  have hLs : ContDiff ℝ ∞ (L j) := L.contDiff j
  refine Link.AngularForm.integral_angVel_eq_of_not_antipodal
    (((contDiff_pushField hf hs).comp hLs).inner ℝ hμ) ((contDiff_pushHeight hf hs).comp hLs)
    ((hν.comp hLs).inner ℝ hqs) ((hν.comp hLs).inner ℝ hps)
    (fun t => by simp only [L.periodic j t, hμp t]) (fun t => by simp only [L.periodic j t])
    (fun t => by simp only [L.periodic j t, hqp t]) (fun t => by simp only [L.periodic j t, hpp t])
    hne hαβ fun t heq => ?_
  obtain ⟨m, k, hm, hk, ha, hb⟩ := key t
  rw [ha, hb] at heq ⊢
  have h3 := hαβ t
  set α := ⟪ν (L j t), p t⟫_ℝ
  set β := ⟪ν (L j t), q t⟫_ℝ
  set e := fderiv ℝ f (L j t) (μ t)
  rcases eq_or_ne α 0 with h0 | h0
  · rw [h0] at h3 ⊢
    simp only [mul_zero, zero_mul, sub_zero, add_zero]
    nlinarith
  · have h4 : m * β - k * α * e = k * β := mul_right_cancel₀ h0 (by linarith)
    rw [h4]
    have h5 : 0 < α * α := mul_self_pos.2 h0
    nlinarith [mul_pos hk h5, mul_nonneg hk.le (mul_self_nonneg β)]

end Knot
