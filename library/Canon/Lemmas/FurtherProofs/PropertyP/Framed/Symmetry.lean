/-
The symmetry of a twisted framed manifold: everything built from the frame commutes with it.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic

/-!
# The symmetry of a twisted framed manifold

The elements of the group of a twist carry the frame to itself, so they preserve its volume, its
structure functions and derivatives along it.  So the derivatives, the curvature and the
deformation operator of twisted forms are twisted.

## Main results

* `FurtherProofs.PropertyP.IsTwist.isFrameIdentification`: the elements of the group as
  identifications of the framed manifold with itself.
* `FurtherProofs.PropertyP.IsTwisted.frameDeriv`: derivatives of twisted functions.
* `FurtherProofs.PropertyP.IsConnection.isTwisted_curvature`: the curvature is twisted.
* `FurtherProofs.PropertyP.isTwisted_deformation`: the deformation operator preserves twisted
  forms.
* `FurtherProofs.PropertyP.IsConnection.gaugeTransform`: transforms of connections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Functions

variable {M G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {f h : M → ℍ[ℝ]}

theorem isTwisted_zero : IsTwisted q (0 : M → ℍ[ℝ]) := fun g x => by simp

theorem IsTwisted.add (hf : IsTwisted q f) (hh : IsTwisted q h) :
    IsTwisted q fun x => f x + h x := fun g x => by
  simp only [hf g x, hh g x, mul_add, add_mul]

theorem IsTwisted.sub (hf : IsTwisted q f) (hh : IsTwisted q h) :
    IsTwisted q fun x => f x - h x := fun g x => by
  simp only [hf g x, hh g x, mul_sub, sub_mul]

theorem IsTwisted.neg (hf : IsTwisted q f) : IsTwisted q fun x => -f x := fun g x => by
  simp only [hf g x, mul_neg, neg_mul]

/-- Products with functions that the group preserves. -/
theorem IsTwisted.smul {w : M → ℝ} (hw : ∀ (g : G) (x : M), w (g • x) = w x)
    (hf : IsTwisted q f) : IsTwisted q fun x => w x • f x := fun g x => by
  simp only [hw g x, hf g x, mul_smul_comm, smul_mul_assoc]

theorem IsTwisted.sum {κ : Type*} {s : Finset κ} {f : κ → M → ℍ[ℝ]}
    (hf : ∀ k ∈ s, IsTwisted q (f k)) : IsTwisted q fun x => ∑ k ∈ s, f k x := fun g x => by
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk => hf k hk g x

theorem IsTwisted.mul (hq : ∀ g, q g ≠ 0) (hf : IsTwisted q f) (hh : IsTwisted q h) :
    IsTwisted q fun x => f x * h x := fun g x => by
  have h1 : ∀ X : ℍ[ℝ], (q g)⁻¹ * (q g * X) = X := fun X => by
    rw [← mul_assoc, inv_mul_cancel₀ (hq g), one_mul]
  simp only [hf g x, hh g x, mul_assoc, h1]

theorem IsTwisted.lie (hq : ∀ g, q g ≠ 0) (hf : IsTwisted q f) (hh : IsTwisted q h) :
    IsTwisted q fun x => ⁅f x, h x⁆ :=
  (hf.mul hq hh).sub (hh.mul hq hf)

theorem IsTwisted.inv (hf : IsTwisted q f) : IsTwisted q fun x => (f x)⁻¹ := fun g x => by
  simp only [hf g x, mul_inv_rev, inv_inv, mul_assoc]

end Functions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

namespace IsTwist

theorem ne_zero (h : IsTwist e q) (g : G) : q g ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [h.norm_eq_one g])

/-- The homeomorphism given by an element of the group. -/
def homeomorph (h : IsTwist e q) (g : G) : M ≃ₜ M where
  toEquiv := MulAction.toPerm g
  continuous_toFun := (h.contMDiff_smul g).continuous
  continuous_invFun := (h.contMDiff_smul g⁻¹).continuous

/-- **The elements of the group are identifications** of the framed manifold with itself. -/
theorem isFrameIdentification (h : IsTwist e q) (g : G) :
    IsFrameIdentification e e (h.homeomorph g).toOpenPartialHomeomorph where
  contMDiffOn := (h.contMDiff_smul g).contMDiffOn
  contMDiffOn_symm := (h.contMDiff_smul g⁻¹).contMDiffOn
  mfderiv_eq x _ i := h.mfderiv_smul g i x

end IsTwist

variable {f : M → ℍ[ℝ]}

/-- **Derivatives of twisted functions along the frame are twisted.** -/
theorem IsTwisted.frameDeriv (hf : IsTwisted q f) (h : IsTwist e q)
    (hd : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) f) (i : ι) : IsTwisted q (frameDeriv e i f) := fun g x => by
  have h1 := (h.isFrameIdentification g).frameDeriv_comp (x := x) (mem_univ x) i (f := f) (hd _)
  refine h1.symm.trans ?_
  have h2 : f ∘ (h.homeomorph g).toOpenPartialHomeomorph =
      fun y => (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g) (q g)⁻¹) (f y) := funext fun y => by
    rw [ContinuousLinearMap.mulLeftRight_apply]
    exact hf g y
  rw [h2, frameDeriv_clm_apply e i _ (hd x), ContinuousLinearMap.mulLeftRight_apply]

/-- Gauge transformations are twisted functions. -/
theorem isTwisted_of_mem_gaugeGroup (h : IsTwist e q) {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) :
    IsTwisted q u := fun g x => by
  rw [eq_mul_inv_iff_mul_eq₀ (h.ne_zero g)]
  exact hu.2.2 g x

/-- The real part of a product does not depend on the order. -/
theorem re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  rw [Quaternion.re_mul, Quaternion.re_mul]
  ring

/-- The function `u⁻¹ du` of a function to the unit quaternions has imaginary values. -/
theorem re_inv_mul_frameDeriv {u : M → ℍ[ℝ]} (hu : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) u)
    (h1 : ∀ x, ‖u x‖ = 1) (i : ι) (x : M) : ((u x)⁻¹ * frameDeriv e i u x).re = 0 := by
  have hinv : (u x)⁻¹ = star (u x) := inv_eq_of_mul_eq_one_left (by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h1 x]
    simp)
  have h := frameDeriv_fun_bilin e i (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) (hu x) (hu x)
  have h0 : (fun y => (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) (u y) (u y)) = fun _ => (1 : ℝ) :=
    funext fun y => by
      show inner ℝ (u y) (u y) = 1
      rw [real_inner_self_eq_norm_sq, h1 y, one_pow]
  have h2 : inner ℝ (frameDeriv e i u x) (u x) + inner ℝ (u x) (frameDeriv e i u x) = 0 := by
    rw [h0, frameDeriv_fun_const] at h
    exact h.symm
  rw [real_inner_comm, ← two_mul] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [Quaternion.inner_def, ← Quaternion.re_star, star_mul, star_star] at h3
  rw [hinv, re_mul_comm]
  exact h3

/-- **The transform of a connection by a gauge transformation is a connection.** -/
theorem IsConnection.gaugeTransform [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] {A : ι → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (h : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) {u : M → ℍ[ℝ]}
    (hu : u ∈ gaugeGroup I q) : IsConnection I q (gaugeTransform e u A) := by
  have hu0 : ∀ x, u x ≠ 0 := fun x => norm_ne_zero_iff.1 (by simp [hu.2.1 x])
  have hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (u x)⁻¹ := fun x => by
    have h1 : ContDiffAt ℝ ∞ Inv.inv (u x) := by
      simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (u x) (hu0 x))
    exact h1.comp_contMDiffAt (hu.1 x)
  have hm : ∀ {f g : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => f x * g x := fun hf hg =>
    contDiff_mul.comp_contMDiff (hf.prodMk_space hg)
  have hd : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e i u) := fun i =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hu.1
  have hud : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) u := hu.1.mdifferentiable (by simp)
  have ht := isTwisted_of_mem_gaugeGroup h hu
  refine fun i => ⟨(hm (hm hs (hA i).1) hu.1).add (hm hs (hd i)), fun x => ?_,
    ((ht.inv.mul h.ne_zero (hA i).2.2).mul h.ne_zero ht).add
      (ht.inv.mul h.ne_zero (ht.frameDeriv h hud i))⟩
  rw [FurtherProofs.PropertyP.gaugeTransform, Quaternion.re_add,
    re_inv_mul_frameDeriv hud hu.2.1, add_zero, mul_assoc, re_mul_comm, mul_assoc,
    mul_inv_cancel₀ (hu0 x), mul_one]
  exact (hA i).2.1 x

variable [IsManifold I ∞ M] [CompleteSpace E] {he : IsLocalFrameOn I E ∞ e univ}

/-- The group preserves the structure functions. -/
theorem IsTwist.structureFunction_smul (h : IsTwist e q) (i j k : ι) (g : G) (x : M) :
    structureFunction he i j k (g • x) = structureFunction he i j k x :=
  ((h.isFrameIdentification g).structureFunction_eq (mem_univ x) i j k).symm

variable [Fintype ι] {A a : ι → M → ℍ[ℝ]}

/-- The group preserves the divergences. -/
theorem IsTwist.frameDivergence_smul (h : IsTwist e q) (i : ι) (g : G) (x : M) :
    frameDivergence he i (g • x) = frameDivergence he i x := by
  simp only [frameDivergence, h.structureFunction_smul]

/-- The exterior derivative of a twisted form is twisted. -/
theorem isTwisted_extDeriv (h : IsTwist e q) (hd : ∀ i, MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) (a i))
    (ha : ∀ i, IsTwisted q (a i)) (i j : ι) : IsTwisted q (extDeriv he a i j) :=
  (((ha j).frameDeriv h (hd j) i).sub ((ha i).frameDeriv h (hd i) j)).sub
    (IsTwisted.sum fun k _ => (ha k).smul fun g x => h.structureFunction_smul i j k g x)

/-- **The curvature of a connection is twisted.** -/
theorem IsConnection.isTwisted_curvature (hA : IsConnection I q A) (h : IsTwist e q) (i j : ι) :
    IsTwisted q (curvature he A i j) :=
  (isTwisted_extDeriv h (fun i => (hA i).1.mdifferentiable (by simp)) (fun i => (hA i).2.2) i j).add
    ((hA i).2.2.lie h.ne_zero (hA j).2.2)

/-- The covariant exterior derivative preserves twisted forms. -/
theorem isTwisted_covExtDeriv (h : IsTwist e q) (hA : ∀ i, IsTwisted q (A i))
    (hd : ∀ i, MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) (a i)) (ha : ∀ i, IsTwisted q (a i)) (i j : ι) :
    IsTwisted q (covExtDeriv he A a i j) :=
  ((isTwisted_extDeriv h hd ha i j).add ((hA i).lie h.ne_zero (ha j))).sub
    ((hA j).lie h.ne_zero (ha i))

/-- The covariant divergence of a twisted form is twisted. -/
theorem isTwisted_covDivergence (h : IsTwist e q) (hA : ∀ i, IsTwisted q (A i))
    (hd : ∀ i, MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) (a i)) (ha : ∀ i, IsTwisted q (a i)) :
    IsTwisted q (covDivergence he A a) :=
  IsTwisted.sum fun i _ => (((ha i).frameDeriv h (hd i) i).add
    ((ha i).smul fun g x => h.frameDivergence_smul i g x)).add ((hA i).lie h.ne_zero (ha i))

/-- **The deformation operator preserves twisted forms.** -/
theorem isTwisted_deformation {e : Fin 4 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {A a : Fin 4 → M → ℍ[ℝ]} (h : IsTwist e q)
    (hA : ∀ i, IsTwisted q (A i)) (hd : ∀ i, MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) (a i))
    (ha : ∀ i, IsTwisted q (a i)) (i : Fin 4) : IsTwisted q (deformation he A a i) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact isTwisted_covDivergence h hA hd ha
  · exact (isTwisted_covExtDeriv h hA hd ha 0 i.succ).add
      (isTwisted_covExtDeriv h hA hd ha (i + 1).succ (i + 2).succ)

end FurtherProofs.PropertyP
