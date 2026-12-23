import Canon.Lemmas.Hyperbolic.FrameFlow.Elements
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Orthogonal representations of `SL(2, ℂ)` with a smooth core

The analysis of the frame flow uses only the following data: a strongly continuous orthogonal
representation on a real Hilbert space, a dense invariant subspace and the derived representation
of the Lie algebra on it.
-/

noncomputable section

open Matrix Complex
open scoped RealInnerProductSpace Topology

namespace Hyperbolic.FrameFlow

/-- A strongly continuous orthogonal representation of `SL(2, ℂ)` with a dense invariant subspace
`dom` on which the Lie algebra acts by derivatives. -/
structure SmoothRep (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The representation. -/
  rep : G →* (E ≃ₗᵢ[ℝ] E)
  /-- Orbit maps are continuous. -/
  continuous_rep : ∀ x, Continuous fun g => rep g x
  /-- The smooth vectors in use. -/
  dom : Submodule ℝ E
  /-- The smooth vectors are invariant. -/
  rep_mem : ∀ g, ∀ x ∈ dom, rep g x ∈ dom
  /-- The smooth vectors are dense. -/
  dense_dom : Dense (dom : Set E)
  /-- The derived representation. -/
  deriv : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] dom →ₗ[ℝ] dom
  /-- The derived representation is equivariant. -/
  deriv_rep : ∀ g X (v : dom),
    (deriv X ⟨rep g v, rep_mem g v v.2⟩ : E) = rep g (deriv (conjMat g⁻¹ X) v : E)
  /-- The derived representation respects brackets. -/
  deriv_lie : ∀ X Y v, deriv X (deriv Y v) - deriv Y (deriv X v) = deriv (X * Y - Y * X) v
  /-- The derivative along the flow. -/
  hasDerivAt_flow : ∀ v : dom, HasDerivAt (fun s => rep (flow s) (v : E)) (deriv hMat v : E) 0
  /-- The derivative along the rotations. -/
  hasDerivAt_rot : ∀ v : dom,
    HasDerivAt (fun s => rep (rot s) (v : E)) (deriv (I • hMat) v : E) 0
  /-- The derivative along lower translations. -/
  hasDerivAt_lower : ∀ (z : ℂ) (v : dom),
    HasDerivAt (fun s : ℝ => rep (lower (s * z)) (v : E)) (deriv (z • fMat) v : E) 0
  /-- The derivative along upper translations. -/
  hasDerivAt_upper : ∀ (z : ℂ) (v : dom),
    HasDerivAt (fun s : ℝ => rep (upper (s * z)) (v : E)) (deriv (z • eMat) v : E) 0

namespace SmoothRep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : SmoothRep E)

/-- The action of a group element on smooth vectors. -/
def act (g : G) (v : S.dom) : S.dom := ⟨S.rep g v, S.rep_mem g v v.2⟩

@[simp] lemma coe_act (g : G) (v : S.dom) : (S.act g v : E) = S.rep g v := rfl

lemma rep_mul_apply (g k : G) (x : E) : S.rep (g * k) x = S.rep g (S.rep k x) := by
  rw [map_mul]; rfl

@[simp] lemma rep_one_apply (x : E) : S.rep 1 x = x := by
  rw [map_one]; rfl

@[simp] lemma rep_inv_rep_apply (g : G) (x : E) : S.rep g⁻¹ (S.rep g x) = x := by
  rw [← rep_mul_apply, inv_mul_cancel, rep_one_apply]

@[simp] lemma rep_rep_inv_apply (g : G) (x : E) : S.rep g (S.rep g⁻¹ x) = x := by
  rw [← rep_mul_apply, mul_inv_cancel, rep_one_apply]

lemma norm_rep (g : G) (x : E) : ‖S.rep g x‖ = ‖x‖ := (S.rep g).norm_map x

lemma inner_rep_left (g : G) (x y : E) : ⟪S.rep g x, y⟫ = ⟪x, S.rep g⁻¹ y⟫ := by
  conv_lhs => rw [← S.rep_rep_inv_apply g y, LinearIsometryEquiv.inner_map_map]

lemma act_mul (g k : G) (v : S.dom) : S.act (g * k) v = S.act g (S.act k v) :=
  Subtype.ext (S.rep_mul_apply g k v)

lemma deriv_act (g : G) (X : Matrix (Fin 2) (Fin 2) ℂ) (v : S.dom) :
    S.deriv X (S.act g v) = S.act g (S.deriv (conjMat g⁻¹ X) v) :=
  Subtype.ext (S.deriv_rep g X v)

lemma act_deriv (g : G) (X : Matrix (Fin 2) (Fin 2) ℂ) (v : S.dom) :
    S.act g (S.deriv X v) = S.deriv (conjMat g X) (S.act g v) := by
  rw [deriv_act, ← conjMat_mul, inv_mul_cancel]
  simp [conjMat]

/-- A derivative at the identity along a one-parameter group propagates to every parameter. -/
lemma hasDerivAt_of_zero {c : ℝ → G} (hc : ∀ s t, c (s + t) = c s * c t) {X}
    {v : S.dom} (hd : HasDerivAt (fun s => S.rep (c s) (v : E)) (S.deriv X v : E) 0) (t : ℝ) :
    HasDerivAt (fun s => S.rep (c s) (v : E)) (S.rep (c t) (S.deriv X v : E)) t := by
  have h0 : HasDerivAt (fun s => S.rep (c s) (v : E)) (S.deriv X v : E) (t - t) := by rwa [sub_self]
  have h1 := (S.rep (c t)).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (h0.comp_sub_const t t)
  refine h1.congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp [← rep_mul_apply, ← hc]

lemma hasDerivAt_rep_flow (v : S.dom) (t : ℝ) :
    HasDerivAt (fun s => S.rep (flow s) (v : E)) (S.rep (flow t) (S.deriv hMat v : E)) t :=
  S.hasDerivAt_of_zero flow_add (S.hasDerivAt_flow v) t

lemma hasDerivAt_rep_rot (v : S.dom) (t : ℝ) :
    HasDerivAt (fun s => S.rep (rot s) (v : E)) (S.rep (rot t) (S.deriv (I • hMat) v : E)) t :=
  S.hasDerivAt_of_zero rot_add (S.hasDerivAt_rot v) t

lemma hasDerivAt_rep_lower (z : ℂ) (v : S.dom) (t : ℝ) :
    HasDerivAt (fun s : ℝ => S.rep (lower (s * z)) (v : E))
      (S.rep (lower (t * z)) (S.deriv (z • fMat) v : E)) t :=
  S.hasDerivAt_of_zero (c := fun s : ℝ => lower (s * z))
    (fun a b => by rw [ofReal_add, add_mul, lower_add]) (S.hasDerivAt_lower z v) t

lemma hasDerivAt_rep_upper (z : ℂ) (v : S.dom) (t : ℝ) :
    HasDerivAt (fun s : ℝ => S.rep (upper (s * z)) (v : E))
      (S.rep (upper (t * z)) (S.deriv (z • eMat) v : E)) t :=
  S.hasDerivAt_of_zero (c := fun s : ℝ => upper (s * z))
    (fun a b => by rw [ofReal_add, add_mul, upper_add]) (S.hasDerivAt_upper z v) t

/-- The derived representation is skew along any one-parameter group of the core. -/
lemma deriv_skew_of_hasDerivAt {c : ℝ → G} {X : Matrix (Fin 2) (Fin 2) ℂ} (h0 : c 0 = 1)
    (hd : ∀ v : S.dom, HasDerivAt (fun s => S.rep (c s) (v : E)) (S.deriv X v : E) 0)
    (v w : S.dom) : ⟪(S.deriv X v : E), (w : E)⟫ = -⟪(v : E), (S.deriv X w : E)⟫ := by
  have h := (hd v).inner ℝ (hd w)
  simp only [h0, rep_one_apply, LinearIsometryEquiv.inner_map_map] at h
  have := h.unique (hasDerivAt_const (0 : ℝ) ⟪(v : E), (w : E)⟫)
  linarith

lemma deriv_skew_lower (z : ℂ) (v w : S.dom) :
    ⟪(S.deriv (z • fMat) v : E), (w : E)⟫ = -⟪(v : E), (S.deriv (z • fMat) w : E)⟫ :=
  S.deriv_skew_of_hasDerivAt (c := fun s : ℝ => lower (s * z)) (by simp)
    (S.hasDerivAt_lower z) v w

lemma deriv_skew_upper (z : ℂ) (v w : S.dom) :
    ⟪(S.deriv (z • eMat) v : E), (w : E)⟫ = -⟪(v : E), (S.deriv (z • eMat) w : E)⟫ :=
  S.deriv_skew_of_hasDerivAt (c := fun s : ℝ => upper (s * z)) (by simp)
    (S.hasDerivAt_upper z) v w

/-- Complex multiples act by the real and imaginary parts. -/
lemma deriv_smul (z : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (v : S.dom) :
    S.deriv (z • X) v = z.re • S.deriv X v + z.im • S.deriv (I • X) v := by
  have : z • X = z.re • X + z.im • (I • X) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
  rw [this, map_add, map_smul, map_smul]; rfl

lemma deriv_skew_diag (z : ℂ) (v w : S.dom) :
    ⟪(S.deriv (z • hMat) v : E), (w : E)⟫ = -⟪(v : E), (S.deriv (z • hMat) w : E)⟫ := by
  have h1 := S.deriv_skew_of_hasDerivAt flow_zero S.hasDerivAt_flow v w
  have h2 := S.deriv_skew_of_hasDerivAt rot_zero S.hasDerivAt_rot v w
  simp only [deriv_smul S z, Submodule.coe_add, Submodule.coe_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, h1, h2, RCLike.conj_to_real]
  ring

/-- A vector moves under a lower translation by at most the size of its derivative. -/
lemma norm_rep_lower_sub_le (z : ℂ) (v : S.dom) :
    ‖S.rep (lower z) (v : E) - v‖ ≤
      ‖z‖ * (‖(S.deriv fMat v : E)‖ + ‖(S.deriv (I • fMat) v : E)‖) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => S.rep (lower (s * z)) (v : E)) (C := ‖(S.deriv (z • fMat) v : E)‖)
    (fun x _ => (S.hasDerivAt_rep_lower z v x).hasDerivWithinAt)
    (fun x _ => (S.norm_rep _ _).le)
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, lower_zero, rep_one_apply] at h
  refine h.trans ?_
  rw [deriv_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, mul_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  gcongr
  · exact abs_re_le_norm z
  · exact abs_im_le_norm z

end SmoothRep

end Hyperbolic.FrameFlow
