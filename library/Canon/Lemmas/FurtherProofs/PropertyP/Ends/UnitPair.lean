/-
Pairs of anticommuting imaginary units which depend on a point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TwistedPair
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TwistedPair.Core

/-!
# Anticommuting imaginary units

Two anticommuting square roots of minus one in the quaternions are conjugate to any other two, by a
unit quaternion which is unique up to sign.  If they depend smoothly on the points of a convex set,
then so does the unit quaternion: it is the transport of the flat connection which makes both of
them parallel.

## Main definitions

* `FurtherProofs.PropertyP.IsUnitPair e`: anticommuting square roots of minus one.

## Main results

* `FurtherProofs.PropertyP.IsUnitPair.exists_conj_eq`: such pairs are conjugate.
* `FurtherProofs.PropertyP.exists_conj_eq_of_isUnitPair`: smooth families of them are constant in
  a smooth gauge.
-/

open scoped ContDiff Quaternion RealInnerProductSpace Topology
open Set Gauge.RadialGauge Gauge.RemovableSingularity

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] starModule_quaternion

/-- Two anticommuting square roots of minus one. -/
structure IsUnitPair (e : Fin 2 → ℍ[ℝ]) : Prop where
  mul_self (k : Fin 2) : e k * e k = -1
  anticommute : e 0 * e 1 = -(e 1 * e 0)

namespace IsUnitPair

variable {e d : Fin 2 → ℍ[ℝ]}

/-- The units have norm one. -/
theorem norm_eq_one (h : IsUnitPair e) (k : Fin 2) : ‖e k‖ = 1 := by
  have h1 := congrArg norm (h.mul_self k)
  rw [norm_mul, norm_neg, norm_one] at h1
  nlinarith [norm_nonneg (e k)]

/-- The units are imaginary. -/
theorem re_eq_zero (h : IsUnitPair e) (k : Fin 2) : (e k).re = 0 := by
  have h1 : star (e k) = -e k := by
    rw [star_eq_inv_of_norm (h.norm_eq_one k), inv_eq_iff_eq_inv, inv_neg, eq_neg_iff_add_eq_zero]
    have h2 : (e k)⁻¹ = -e k := inv_eq_of_mul_eq_one_left (by rw [neg_mul, h.mul_self, neg_neg])
    rw [h2, add_neg_cancel]
  exact Quaternion.star_eq_neg.1 h1

/-- An imaginary quaternion which commutes with both units vanishes. -/
theorem eq_zero_of_commute (h : IsUnitPair e) {v : ℍ[ℝ]} (hv : v.re = 0)
    (hve : ∀ k, v * e k = e k * v) : v = 0 := by
  have h1 := norm_le_of_norm_anticommutator_le hv (h.norm_eq_one 0) (h.norm_eq_one 1) (by
    rw [h.anticommute, neg_add_cancel, norm_zero]
    exact zero_le_one)
  rw [hve, hve, sub_self, sub_self, norm_zero, add_zero] at h1
  exact norm_le_zero_iff.1 h1

/-- **A unit quaternion which commutes with both units is one or minus one.** -/
theorem eq_one_or_of_commute (h : IsUnitPair e) {v : ℍ[ℝ]} (hv : ‖v‖ = 1)
    (hve : ∀ k, v * e k = e k * v) : v = 1 ∨ v = -1 := by
  have h1 : v.im = 0 := h.eq_zero_of_commute (by simp) fun k => by
    have h2 := hve k
    rw [← Quaternion.re_add_im v, add_mul, mul_add, Quaternion.coe_commutes] at h2
    exact add_left_cancel h2
  have h2 : v = (v.re : ℍ[ℝ]) := by
    conv_lhs => rw [← Quaternion.re_add_im v, h1, add_zero]
  rw [h2, Quaternion.norm_coe, Real.norm_eq_abs] at hv
  rcases (abs_eq zero_le_one).1 hv with h3 | h3
  · left; rw [h2, h3]; simp
  · right; rw [h2, h3]; simp

/-- The trace of the product with two quaternions. -/
theorem trace_mul_mul {i j k : ℍ[ℝ]} (hi : i = ⟨0, 1, 0, 0⟩) (hj : j = ⟨0, 0, 1, 0⟩)
    (hk : k = ⟨0, 0, 0, 1⟩) (a b : ℍ[ℝ]) :
    (a * 1 * b).re + (a * i * b).imI + (a * j * b).imJ + (a * k * b).imK = 4 * (a.re * b.re) := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, mul_one]
  rw [hi, hj, hk]
  ring

/-- **Pairs of units are conjugate.** -/
theorem exists_conj_eq (he : IsUnitPair e) (hd : IsUnitPair d) :
    ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ ∀ k, e k * p = p * d k := by
  set P : ℍ[ℝ] → ℍ[ℝ] := fun v =>
    v - e 0 * v * d 0 - e 1 * v * d 1 - e 0 * e 1 * v * (d 0 * d 1) with hP
  have e1 : ∀ k X, e k * (e k * X) = -X := fun k X => by
    rw [← mul_assoc, he.mul_self, neg_one_mul]
  have e2 : ∀ X, e 1 * (e 0 * X) = -(e 0 * (e 1 * X)) := fun X => by
    rw [← mul_assoc, ← mul_assoc, he.anticommute, neg_mul, neg_neg]
  have d1 : ∀ k X, d k * (d k * X) = -X := fun k X => by
    rw [← mul_assoc, hd.mul_self, neg_one_mul]
  have d2 : d 1 * d 0 = -(d 0 * d 1) := by rw [hd.anticommute, neg_neg]
  have h0 : ∀ k v, e k * P v = P v * d k := fun k v => by
    fin_cases k
    · simp [hP, mul_sub, sub_mul, mul_assoc, e1, hd.mul_self, d1, d2]
      abel
    · simp [hP, mul_sub, sub_mul, mul_assoc, e1, e2, hd.mul_self]
      abel
  obtain ⟨v, hv⟩ : ∃ v, P v ≠ 0 := by
    by_contra! h1
    obtain ⟨i, hi⟩ : ∃ i : ℍ[ℝ], i = ⟨0, 1, 0, 0⟩ := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : ℍ[ℝ], j = ⟨0, 0, 1, 0⟩ := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : ℍ[ℝ], k = ⟨0, 0, 0, 1⟩ := ⟨_, rfl⟩
    have h2 := trace_mul_mul hi hj hk (e 0) (d 0)
    have h3 := trace_mul_mul hi hj hk (e 1) (d 1)
    have h4 := trace_mul_mul hi hj hk (e 0 * e 1) (d 0 * d 1)
    have h5 : (e 0 * e 1).re = 0 := by
      have h6 : (e 0 * e 1).re = -(e 1 * e 0).re := by rw [he.anticommute, Quaternion.re_neg]
      simp only [Quaternion.re_mul] at h6 ⊢
      linarith
    rw [he.re_eq_zero] at h2 h3
    rw [h5] at h4
    have k1 := congrArg (fun w : ℍ[ℝ] => w.re) (h1 1)
    have k2 := congrArg (fun w : ℍ[ℝ] => w.imI) (h1 i)
    have k3 := congrArg (fun w : ℍ[ℝ] => w.imJ) (h1 j)
    have k4 := congrArg (fun w : ℍ[ℝ] => w.imK) (h1 k)
    have l2 : i.imI = 1 := by rw [hi]
    have l3 : j.imJ = 1 := by rw [hj]
    have l4 : k.imK = 1 := by rw [hk]
    simp only [hP, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_one, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
      Quaternion.imK_zero] at k1 k2 k3 k4
    linarith
  refine ⟨‖P v‖⁻¹ • P v, by simp [norm_smul, hv], fun k => ?_⟩
  rw [mul_smul_comm, h0, smul_mul_assoc]

/-- The component of the flat connection for which the units `e` are parallel, along a vector along
which their derivatives are `x`. -/
def flatForm (e x : Fin 2 → ℍ[ℝ]) : ℍ[ℝ] :=
  -(4 : ℝ)⁻¹ • (e 0 * x 0 + (e 1 * x 1 + e 1 * x 1) + e 0 * (e 1 * (x 0 * e 1)))

/-- **The units are parallel** for the flat connection. -/
theorem flatForm_commutator (h : IsUnitPair e) {x : Fin 2 → ℍ[ℝ]}
    (h1 : ∀ k, e k * x k + x k * e k = 0)
    (h2 : e 0 * x 1 + x 0 * e 1 + (e 1 * x 0 + x 1 * e 0) = 0) (k : Fin 2) :
    x k + (flatForm e x * e k - e k * flatForm e x) = 0 := by
  have r1 : ∀ k X, e k * (e k * X) = -X := fun k X => by
    rw [← mul_assoc, h.mul_self, neg_one_mul]
  have r2 : ∀ X, e 1 * (e 0 * X) = -(e 0 * (e 1 * X)) := fun X => by
    rw [← mul_assoc, ← mul_assoc, h.anticommute, neg_mul, neg_neg]
  have r3 : e 1 * e 0 = -(e 0 * e 1) := by rw [h.anticommute, neg_neg]
  have r4 : ∀ k, x k * e k = -(e k * x k) := fun k => eq_neg_of_add_eq_zero_right (h1 k)
  have r5 : ∀ k X, x k * (e k * X) = -(e k * (x k * X)) := fun k X => by
    rw [← mul_assoc, r4, neg_mul, mul_assoc]
  have r6 : x 1 * e 0 = -(e 0 * x 1 + x 0 * e 1 + e 1 * x 0) := by
    rw [eq_neg_iff_add_eq_zero, ← h2]
    abel
  fin_cases k
  · simp [flatForm, add_mul, mul_add, mul_assoc, r1, r2, r3, r4, r5, r6]
    module
  · simp [flatForm, add_mul, mul_add, mul_assoc, h.mul_self, r1, r2, r4]
    module

/-- The flat connection is imaginary. -/
theorem re_flatForm (h : IsUnitPair e) {x : Fin 2 → ℍ[ℝ]}
    (h1 : ∀ k, e k * x k + x k * e k = 0) : (flatForm e x).re = 0 := by
  have h2 : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
    simp only [Quaternion.re_mul]
    ring
  have h3 : ∀ k, (e k * x k).re = 0 := fun k => by
    have h4 := congrArg (fun w : ℍ[ℝ] => w.re) (h1 k)
    simp only [Quaternion.re_add, Quaternion.re_zero] at h4
    linarith [h2 (e k) (x k)]
  have h4 : (e 0 * (e 1 * (x 0 * e 1))).re = 0 := by
    have h5 : e 1 * (e 0 * e 1) = e 0 := by
      rw [h.anticommute, mul_neg, ← mul_assoc, h.mul_self, neg_one_mul, neg_neg]
    rw [← mul_assoc, ← mul_assoc, h2, ← mul_assoc, h5, h3]
  simp [flatForm, h3, h4]

end IsUnitPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
  {e : Fin 2 → E → ℍ[ℝ]}

/-- The derivative of a unit which depends on a point anticommutes with it. -/
theorem mul_fderiv_add (hU : IsOpen U) (he : ∀ k, ContDiffOn ℝ ∞ (e k) U)
    (h : ∀ x ∈ U, IsUnitPair fun k => e k x) {x : E} (hx : x ∈ U) (v : E) (k : Fin 2) :
    e k x * fderiv ℝ (e k) x v + fderiv ℝ (e k) x v * e k x = 0 := by
  have hd := ((he k).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h1 : (fun y => e k y * e k y) =ᶠ[𝓝 x] fun _ => -1 :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => (h y hy).mul_self k
  have h2 := fderiv_mul_apply hd hd v
  rw [h1.fderiv_eq, fderiv_const_apply, zero_apply] at h2
  exact h2.symm

/-- **Units which depend on a point are parallel** for the flat connection. -/
theorem fderiv_add_flatForm_commutator (hU : IsOpen U) (he : ∀ k, ContDiffOn ℝ ∞ (e k) U)
    (h : ∀ x ∈ U, IsUnitPair fun k => e k x) {x : E} (hx : x ∈ U) (v : E) (k : Fin 2) :
    fderiv ℝ (e k) x v +
      (IsUnitPair.flatForm (fun k => e k x) (fun k => fderiv ℝ (e k) x v) * e k x -
        e k x * IsUnitPair.flatForm (fun k => e k x) (fun k => fderiv ℝ (e k) x v)) = 0 := by
  have hd : ∀ k, DifferentiableAt ℝ (e k) x := fun k =>
    ((he k).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  refine (h x hx).flatForm_commutator (x := fun k => fderiv ℝ (e k) x v)
    (mul_fderiv_add hU he h hx v) ?_ k
  have h1 : (fun y => e 0 y * e 1 y + e 1 y * e 0 y) =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => by
      rw [show e 0 y * e 1 y = -(e 1 y * e 0 y) from (h y hy).anticommute, neg_add_cancel]
  have h2 := h1.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_add ((hd 0).fun_mul (hd 1)) ((hd 1).fun_mul (hd 0)), fderiv_const_apply] at h2
  have h3 := DFunLike.congr_fun h2 v
  rwa [add_apply, fderiv_mul_apply (hd 0) (hd 1), fderiv_mul_apply (hd 1) (hd 0)] at h3

/-- **Smooth families of anticommuting units on convex sets are constant in a smooth gauge.** -/
theorem exists_conj_eq_of_isUnitPair [FiniteDimensional ℝ E] (hU : IsOpen U) (hc : Convex ℝ U)
    (he : ∀ k, ContDiffOn ℝ ∞ (e k) U) (h : ∀ x ∈ U, IsUnitPair fun k => e k x)
    {d : Fin 2 → ℍ[ℝ]} (hd : IsUnitPair d) :
    ∃ u : E → ℍ[ℝ], ContDiffOn ℝ ∞ u U ∧ (∀ x ∈ U, ‖u x‖ = 1) ∧
      ∀ x ∈ U, ∀ k, e k x * u x = u x * d k := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · exact ⟨fun _ => 1, contDiffOn_const, by simp, by simp⟩
  obtain ⟨p, hp, hpd⟩ := (h o ho).exists_conj_eq hd
  set γ : E × ℝ → E := fun y => o + y.2 • (y.1 - o) with hγ
  have hγs : ContDiff ℝ ∞ γ := by fun_prop
  set D : Set (E × ℝ) := γ ⁻¹' U with hD
  have hDo : IsOpen D := hU.preimage hγs.continuous
  set f : Fin 2 → E × ℝ → ℍ[ℝ] := fun k y => e k (γ y) with hf
  have hfs : ∀ k, ContDiffOn ℝ ∞ (f k) D := fun k => (he k).comp hγs.contDiffOn fun y hy => hy
  have hfU : ∀ y ∈ D, IsUnitPair fun k => f k y := fun y hy => h _ hy
  set ℓ : E × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E ℝ with hℓ
  set ε : E × ℝ := (0, 1) with hε
  have hℓε : ℓ ε = 1 := rfl
  have hseg : ∀ y ∈ D, ∀ τ ∈ uIcc 0 (ℓ y), y + (τ - ℓ y) • ε ∈ D := fun y hy τ hτ => by
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, θ * y.2 = τ := by
      rw [← segment_eq_uIcc, segment_eq_image'] at hτ
      obtain ⟨θ, hθ, rfl⟩ := hτ
      exact ⟨θ, hθ, by simp [hℓ]⟩
    have h1 : γ (y + (θ * y.2 - ℓ y) • ε) = o + θ • (γ y - o) := by
      simp [hγ, hε, hℓ, mul_smul]
    show γ _ ∈ U
    rw [h1]
    exact hc.add_smul_sub_mem ho hy hθ
  set B : E × ℝ → ℍ[ℝ] := fun y =>
    IsUnitPair.flatForm (fun k => f k y) (fun k => fderiv ℝ (f k) y ε) with hB
  have hBs : ContDiffOn ℝ ∞ B D := by
    have h1 : ∀ k, ContDiffOn ℝ ∞ (fun y => fderiv ℝ (f k) y ε) D := fun k =>
      ((hfs k).fderiv_of_isOpen hDo (by simp)).clm_apply contDiffOn_const
    have h2 := (hfs 1).mul (h1 1)
    exact ((((hfs 0).mul (h1 0)).add (h2.add h2)).add
      ((hfs 0).mul ((hfs 1).mul ((h1 0).mul (hfs 1))))).const_smul _
  obtain ⟨w, hw, hw1, hdw, hw0⟩ := exists_unitTransport hDo hℓε hseg hBs fun y hy =>
    (hfU y hy).re_flatForm (mul_fderiv_add hDo hfs hfU hy ε)
  have hwU : ∀ y ∈ D, w y ∈ unitary ℍ[ℝ] := fun y hy => mem_unitary_of_norm (hw1 y hy)
  have hd' : ∀ {g : E × ℝ → ℍ[ℝ]}, ContDiffOn ℝ ∞ g D → ∀ y ∈ D, DifferentiableAt ℝ g y :=
    fun hg y hy => (hg.contDiffAt (hDo.mem_nhds hy)).differentiableAt (by simp)
  have hconj : ∀ k, ∀ y ∈ D, conj w (f k) y = e k o := fun k y hy => by
    have hs : ContDiffOn ℝ ∞ (conj w (f k)) D :=
      (((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn hw).mul (hfs k)).mul hw
    have h1 : ∀ y ∈ D, fderiv ℝ (conj w (f k)) y ε = 0 := fun y hy => by
      have h2 := fderiv_conj_add_bracket (A := B) hDo (hd' hw y hy) (hd' (hfs k) y hy) hwU hy ε
      have h3 : transformed w B ε y = 0 := by simp [transformed, hdw y hy, mul_assoc]
      rw [h3, zero_mul, mul_zero, sub_zero, add_zero] at h2
      rw [h2, conj, fderiv_add_flatForm_commutator hDo hfs hfU hy ε k, mul_zero, zero_mul]
    have h4 := apply_eq_of_invariant (φ := id) (A := fun _ => 0)
      (u := fun y => -(conj w (f k) y * e k o)) hℓε hseg
      (fun y hy => ((hd' hs y hy).mul_const _).neg) (fun y hy => ?_) (fun y hy hy0 => ?_)
      differentiable_id (fun y hy => by simp) hy
    · have h5 : conj w (f k) y * e k o = -1 := neg_eq_iff_eq_neg.1 h4
      have h6 := congrArg (· * e k o) h5
      simp only [mul_assoc, (h o ho).mul_self k] at h6
      simpa using h6
    · have h5 := fderiv_mul_apply (hd' hs y hy) (differentiableAt_const (e k o)) ε
      rw [fderiv_const_apply, zero_apply, mul_zero, zero_add, h1 y hy, zero_mul] at h5
      rw [fderiv_fun_neg, neg_apply, h5]
      simp
    · have h5 : γ y = o := by simp [hγ, show y.2 = 0 from hy0]
      simp [conj, hw0 y hy hy0, hf, h5, (h o ho).mul_self k]
  have hx1 : ∀ x, γ (x, 1) = x := fun x => by simp [hγ]
  have hx : ∀ x ∈ U, ((x, 1) : E × ℝ) ∈ D := fun x hx => by
    show γ (x, 1) ∈ U
    rwa [hx1]
  refine ⟨fun x => w (x, 1) * p, (hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn hx).mul
    contDiffOn_const, fun x hxU => by rw [norm_mul, hw1 _ (hx x hxU), hp, one_mul],
    fun x hxU k => ?_⟩
  have h1 := hconj k _ (hx x hxU)
  have h2 : e k x * w (x, 1) = w (x, 1) * e k o := by
    rw [← h1, conj, ← mul_assoc, ← mul_assoc, (Unitary.mem_iff.1 (hwU _ (hx x hxU))).2, one_mul]
    simp [hf, hx1]
  rw [← mul_assoc, h2, mul_assoc, hpd, mul_assoc]

end FurtherProofs.PropertyP
