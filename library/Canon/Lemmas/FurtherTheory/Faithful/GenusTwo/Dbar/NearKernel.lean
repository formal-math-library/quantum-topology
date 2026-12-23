/-
The behaviour of the kernel of `∂̄` near the parameters where it does not exist.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.TwoPoles

/-!
# The kernel near factors with holomorphic forms

The kernel `S` of `∂̄` of a family of factors of automorphy exists where there are no holomorphic
forms.  Near a parameter with holomorphic forms its singular part is `S z q * S p q⁻¹ * S p w` for
suitable points `p` and `q`.

## Main definitions

* `FurtherTheory.Faithful.IsKernelNear`

## Main results

* `FurtherTheory.Faithful.IsKernelNear.exists_frame`
* `FurtherTheory.Faithful.IsKernelNear.isSmoothWithin_right`
* `FurtherTheory.Faithful.IsKernelNear.isSmoothWithin_sub`
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

section Static

variable {Γ : Type*} [Group Γ] {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A} {M : ℂ → A} {S : ℂ → ℂ → A} {r : A} {p q w : ℂ}

/-- If there are no holomorphic automorphic functions, then one with a pole at `q` whose value at
`p` is invertible determines all. -/
theorem HasNoForm.hasNoTwistedForm (h0 : HasNoForm ι j) (hM : IsPoleForm ι j q 1 M)
    (hr : r * M p = 1) (hj : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet)
    (h : IsProperCocompact ι) (hp : p ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet)
    (hqp : ∀ γ, moebius (ι γ) q ≠ p) : HasNoTwistedForm ι j p q := fun c u hu hup z hz hne => by
  have h1 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ z) → u z = M z * c :=
    fun z hz hne => hu.eq (one_mul c ▸ hM.mul_const c) hj h h0 hq hz hne
  have h2 : c = 0 := by rw [← one_mul c, ← hr, mul_assoc, ← h1 p hp hqp, hup, mul_zero]
  rw [h1 z hz hne, h2, mul_zero]

/-- The kernel without its singular part has two poles. -/
theorem isTwoPoleForm_sub (hS : ∀ w ∈ upperHalfPlaneSet, IsPoleForm ι j w 1 fun z => S z w)
    (h : IsProperCocompact ι) (hr : S p q * r = 1) (hq : q ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hqw : ∀ γ, moebius (ι γ) q ≠ w) :
    IsTwoPoleForm ι j q (-(r * S p w)) w (fun z => S z w - S z q * r * S p w) ∧
      S p w - S p q * r * S p w = 0 := by
  refine ⟨?_, by rw [hr, one_mul, sub_self]⟩
  have h1 := ((hS w hw).isTwoPoleForm h hw hq (moebius_ne_of_forall_ne hw hqw)).sub_mul (hS q hq) h
    hq hw hqw (r * S p w)
  simpa only [zero_sub, one_mul, ← mul_assoc] using h1

end Static

variable {Γ : Type*} [Group Γ] {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A] {R R' : Set E} {x₀ : E}
  {ι : E → Γ →* SL(2, ℝ)} {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A} {S : E → ℂ → ℂ → A} {p q w₀ : ℂ}

/-- The kernels `S` of a family for the parameters in `R'`, near a parameter `x₀` for which there
may be holomorphic forms, but the automorphic functions with at most a simple pole at `q` have
arbitrary values at `p`. -/
structure IsKernelNear (R R' : Set E) (x₀ : E) (ι : E → Γ →* SL(2, ℝ)) (m : Γ → E → ℂ → ℂ)
    (j : Γ → E → ℂ → A) (p q : ℂ) (S : E → ℂ → ℂ → A) : Prop extends
    IsTwistFamily R x₀ ι m j p q where
  subset : R' ⊆ R
  isPoleForm : ∀ᶠ x in 𝓝[R'] x₀, ∀ w ∈ upperHalfPlaneSet,
    IsPoleForm (ι x) (fun γ => j γ x) w 1 fun z => S x z w
  hasNoForm : ∀ᶠ x in 𝓝[R'] x₀, HasNoForm (ι x) fun γ => j γ x

namespace IsKernelNear

/-- **The inverse of the kernel at `p` and `q`** and the kernel with the second point `q`,
normalised at `p`, are smooth. -/
theorem exists_frame (h : IsKernelNear R R' x₀ ι m j p q S) :
    ∃ (r : E → A) (M : E → ℂ → A), IsSmoothWithin r R x₀ ∧
      (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) q ≠ z) →
        IsSmoothWithin (fun y : E × ℂ => M y.1 y.2) (R ×ˢ univ) (x₀, z)) ∧
      (∀ᶠ x in 𝓝[R] x₀, IsUnit (r x) → HasNoDualForm (ι x) fun γ => j γ x) ∧
      (∀ᶠ x in 𝓝[R'] x₀, IsPoleForm (ι x) (fun γ => j γ x) q (r x) (M x) ∧ M x p = 1 ∧
        r x * S x p q = 1 ∧ S x p q * r x = 1 ∧
        ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x γ) q ≠ z) → M x z = S x z q * r x) := by
  have := FiniteDimensional.complete ℂ A
  have : IsNoetherianRing A := IsNoetherianRing.of_finite ℂ A
  obtain ⟨V, c, h₀, h₁⟩ := h.exists_data
  have hp := h.left_mem
  have hq := h.right_mem
  have hf := h.isFactorFamily
  obtain ⟨M, r, hr, hM, hMr⟩ := hf.exists_isPoleForm hp hq h.moebius_ne
    (fun γ => h.eq_one_of_fixed γ q hq) h.eq_zero_of_apply h₀ h₁
  obtain ⟨K, c, -, -, -, hK⟩ := hf.exists_isTwoPoleForm hq hp h.moebius_ne h.eq_one_of_fixed
    h.eq_zero_of_apply
  refine ⟨r, M, hr, hM, ?_, ?_⟩
  · rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hK
    filter_upwards [hMr, hK.curry] with x hx hxK hu φ hφ z hz
    have h2 : ∀ a, φ q a = 0 := fun a => by
      rw [← hx.2.2 φ hφ (Ring.inverse (r x) * a), ← mul_assoc, Ring.mul_inverse_cancel _ hu,
        one_mul]
    refine hφ.eq_zero_of_eventually hp (fun a => ?_) hz
    filter_upwards [hxK] with w hw
    rw [← hw.2 φ hφ a, h2, add_zero]
  · obtain ⟨N, -, -, hN⟩ := hf.exists_isCompact
    have t : Tendsto (fun x : E => ((x, q), p)) (𝓝[R] x₀)
        (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, q), p)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto (by fun_prop) x₀).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun x hx => ⟨⟨hx, mem_univ _⟩, mem_univ _⟩)
    have hR := nhdsWithin_mono x₀ h.subset
    filter_upwards [hR hMr, hR hN, self_mem_nhdsWithin, h.isPoleForm, h.hasNoForm,
      hR (t.eventually (hf.eventually_forall_moebius_ne hq hp h.moebius_ne))]
      with x hx hxN hxR hxS hx0 hxp
    have h2 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x γ) q ≠ z) → M x z = S x z q * r x :=
      fun z hz hne => hx.1.eq (one_mul (r x) ▸ (hxS q hq).mul_const (r x))
        (hf.differentiableOn x (h.subset hxR)) hxN.1 hx0 hq hz hne
    have h3 : S x p q * r x = 1 := by rw [← h2 p hp hxp, hx.2.1]
    exact ⟨hx.1, hx.2.1, mul_eq_one_symm h3, h3, h2⟩

/-- Near `x₀` the kernel without its singular part is the automorphic function with two poles. -/
theorem isSmoothWithin (h : IsKernelNear R R' x₀ ι m j p q S) (hw₀ : w₀ ∈ upperHalfPlaneSet)
    (hqw : ∀ γ, moebius (ι x₀ γ) q ≠ w₀) (hwp : ∀ γ, moebius (ι x₀ γ) w₀ ≠ p) :
    IsSmoothWithin (fun y : E × ℂ => -(Ring.inverse (S y.1 p q) * S y.1 p y.2)) (R' ×ˢ univ)
        (x₀, w₀) ∧
      (∀ z₀ ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) q ≠ z₀) →
        (∀ γ, moebius (ι x₀ γ) w₀ ≠ z₀) → IsSmoothWithin (fun y : E × ℂ × ℂ => S y.1 y.2.1 y.2.2 -
          S y.1 y.2.1 q * Ring.inverse (S y.1 p q) * S y.1 p y.2.2) (R' ×ˢ univ) (x₀, z₀, w₀)) ∧
      ∃ B : E × ℂ × ℂ → A, ContDiffAt ℝ ∞ B (x₀, w₀, w₀) ∧
        ∀ᶠ y in 𝓝[R' ×ˢ univ] (x₀, w₀, w₀), y.2.1 ≠ y.2.2 → S y.1 y.2.1 y.2.2 -
          S y.1 y.2.1 q * Ring.inverse (S y.1 p q) * S y.1 p y.2.2 =
            (y.2.1 - y.2.2)⁻¹ • 1 + B y := by
  have := FiniteDimensional.complete ℂ A
  obtain ⟨r, M, -, -, -, hr⟩ := h.exists_frame
  have hf := h.isFactorFamily
  obtain ⟨N, -, -, hN⟩ := hf.exists_isCompact
  have t : Tendsto (fun x : E => ((x, q), p)) (𝓝[R] x₀) (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, q), p)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto (by fun_prop) x₀).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun x hx => ⟨⟨hx, mem_univ _⟩, mem_univ _⟩)
  have hR := nhdsWithin_mono x₀ h.subset
  have h1 : ∀ᶠ x in 𝓝[R'] x₀,
      Ring.inverse (S x p q) * S x p q = 1 ∧ S x p q * Ring.inverse (S x p q) = 1 := by
    filter_upwards [hr] with x hx
    have h2 : IsUnit (S x p q) := ⟨⟨S x p q, r x, hx.2.2.2.1, hx.2.2.1⟩, rfl⟩
    exact ⟨Ring.inverse_mul_cancel _ h2, Ring.mul_inverse_cancel _ h2⟩
  refine h.toIsTwistFamily.isSmoothWithin (c := fun x w => -(Ring.inverse (S x p q) * S x p w))
    (T := fun x z w => S x z w - S x z q * Ring.inverse (S x p q) * S x p w) h.subset ?_ ?_ hw₀ hqw
      hwp
  · filter_upwards [h1, h.isPoleForm, h.hasNoForm, self_mem_nhdsWithin, hR hN,
      hR (t.eventually (hf.eventually_forall_moebius_ne h.right_mem h.left_mem h.moebius_ne))]
      with x hx hxS hx0 hxR hxN hxp
    exact hx0.hasNoTwistedForm (hxS q h.right_mem) hx.1 (hf.differentiableOn x (h.subset hxR)) hxN.1
      h.left_mem h.right_mem hxp
  · filter_upwards [h1, h.isPoleForm, hR hN] with x hx hxS hxN w hw hqw hwp
    exact isTwoPoleForm_sub hxS hxN.1 hx.2 h.right_mem hw hqw

/-- **The kernel with the first point `p`**, normalised at `q`, is smooth. -/
theorem isSmoothWithin_right (h : IsKernelNear R R' x₀ ι m j p q S) (hw₀ : w₀ ∈ upperHalfPlaneSet)
    (hqw : ∀ γ, moebius (ι x₀ γ) q ≠ w₀) (hwp : ∀ γ, moebius (ι x₀ γ) w₀ ≠ p) :
    IsSmoothWithin (fun y : E × ℂ => Ring.inverse (S y.1 p q) * S y.1 p y.2) (R' ×ˢ univ)
      (x₀, w₀) := by
  obtain ⟨F, hF, hSF⟩ := (h.isSmoothWithin hw₀ hqw hwp).1
  exact ⟨fun y => -F y, hF.neg, hSF.mono fun y hy => (neg_eq_iff_eq_neg.1 hy)⟩

/-- **The kernel without its singular part** is smooth, up to the pole on the diagonal. -/
theorem isSmoothWithin_sub (h : IsKernelNear R R' x₀ ι m j p q S) (hw₀ : w₀ ∈ upperHalfPlaneSet)
    (hqw : ∀ γ, moebius (ι x₀ γ) q ≠ w₀) (hwp : ∀ γ, moebius (ι x₀ γ) w₀ ≠ p) :
    (∀ z₀ ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) q ≠ z₀) → (∀ γ, moebius (ι x₀ γ) w₀ ≠ z₀) →
      IsSmoothWithin (fun y : E × ℂ × ℂ => S y.1 y.2.1 y.2.2 -
        S y.1 y.2.1 q * Ring.inverse (S y.1 p q) * S y.1 p y.2.2) (R' ×ˢ univ) (x₀, z₀, w₀)) ∧
      ∃ B : E × ℂ × ℂ → A, ContDiffAt ℝ ∞ B (x₀, w₀, w₀) ∧
        ∀ᶠ y in 𝓝[R' ×ˢ univ] (x₀, w₀, w₀), y.2.1 ≠ y.2.2 → S y.1 y.2.1 y.2.2 -
          S y.1 y.2.1 q * Ring.inverse (S y.1 p q) * S y.1 p y.2.2 =
            (y.2.1 - y.2.2)⁻¹ • 1 + B y :=
  (h.isSmoothWithin hw₀ hqw hwp).2

end IsKernelNear

end FurtherTheory.Faithful

end
