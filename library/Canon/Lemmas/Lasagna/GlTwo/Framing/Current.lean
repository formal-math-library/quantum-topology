/-
Intersection numbers of surfaces in four-space by a smoothed diagonal.
-/
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Smoothed intersection numbers of two-currents of four-space

An oriented compact surface of `ℝ⁴` integrates two-forms.  We keep of it the six functionals
`g ↦ ∫ g dxᵢ ∧ dxⱼ` on bounded continuous functions.  A kernel `f` supported near `0` pairs two
of them by `∫∫ f (x - y) vol (dx, dy)`, a smoothed intersection number: it is zero when they are
further apart than the support of `f`, and zero for two cycles.

## Main definitions

* `Lasagna.GlTwo.Current₁`, `Lasagna.GlTwo.Current₂`: currents by components.
* `Lasagna.GlTwo.IsTest`: bounded functions with bounded uniformly continuous derivative.
* `Lasagna.GlTwo.pairing`: the smoothed intersection number.

## Main results

* `Lasagna.GlTwo.pairing_eq_zero_of_cycles`: two cycles have number zero.
* `Lasagna.GlTwo.pairing_eq_zero_of_separated`: so have separated currents.
* `Lasagna.GlTwo.dualForm_closed`: the two-form by which one pairs with a current is closed off
  the boundary of that current.
-/

open scoped BoundedContinuousFunction
open Set Filter Topology

noncomputable section

namespace Lasagna.GlTwo

/-- Euclidean four-space. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A unit coordinate vector of four-space. -/
abbrev axis4 (i : Fin 4) : R4 := EuclideanSpace.single i (1 : ℝ)

/-- A one-current by components: `g ↦ ∫ g dxⱼ`. -/
abbrev Current₁ : Type := Fin 4 → (R4 →ᵇ ℝ) →L[ℝ] ℝ

/-- A two-current by components: `g ↦ ∫ g dxᵢ ∧ dxⱼ`. -/
abbrev Current₂ : Type := Fin 4 → Fin 4 → (R4 →ᵇ ℝ) →L[ℝ] ℝ

/-- The bounded function `g` is continuously differentiable, with the uniformly continuous
bounded partial derivatives `g'`. -/
structure IsTest (g : R4 →ᵇ ℝ) (g' : Fin 4 → (R4 →ᵇ ℝ)) : Prop where
  /-- The function is uniformly continuous. -/
  uniform : UniformContinuous g
  /-- So are its derivatives. -/
  uniform' : ∀ i, UniformContinuous (g' i)
  /-- They are its derivatives. -/
  hasFDerivAt : ∀ x, HasFDerivAt g (∑ i, g' i x • EuclideanSpace.proj (𝕜 := ℝ) i) x

/-- The two-current `A` has the boundary `b`: `∫_A dg ∧ dxⱼ = ∫_b g dxⱼ`, and it is
alternating. -/
def HasBoundary (A : Current₂) (b : Current₁) : Prop :=
  (∀ i j, A j i = -A i j) ∧
    ∀ g g', IsTest g g' → ∀ j, ∑ i, A i j (g' i) = b j g

/-- The current sees only the values on `S`. -/
def IsCarried₁ (b : Current₁) (S : Set R4) : Prop :=
  ∀ j (g : R4 →ᵇ ℝ), (∀ x ∈ S, g x = 0) → b j g = 0

/-- The current sees only the values on `S`. -/
def IsCarried₂ (A : Current₂) (S : Set R4) : Prop :=
  ∀ i j (g : R4 →ᵇ ℝ), (∀ x ∈ S, g x = 0) → A i j g = 0

/-- The function `y ↦ f (x - y)`. -/
def shift (f : R4 →ᵇ ℝ) (x : R4) : R4 →ᵇ ℝ :=
  f.compContinuous ⟨fun y => x - y, continuous_const.sub continuous_id⟩

@[simp]
theorem shift_apply (f : R4 →ᵇ ℝ) (x y : R4) : shift f x y = f (x - y) := rfl

theorem norm_shift_le (f : R4 →ᵇ ℝ) (x : R4) : ‖shift f x‖ ≤ ‖f‖ :=
  (shift f x).norm_le (norm_nonneg f) |>.2 fun y => f.norm_coe_le_norm _

/-- The translates of a uniformly continuous function depend continuously on the translation. -/
theorem continuous_shift {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) : Continuous (shift f) := by
  refine Metric.continuous_iff.2 fun x ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hf (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x' hx' => lt_of_le_of_lt
    ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun y => ?_) (half_lt_self hε)⟩
  exact (h (by simpa [dist_eq_norm] using hx')).le

/-- The function `x ↦ ∫ f (x - y)`, the integral being the functional `L`. -/
def conv (L : (R4 →ᵇ ℝ) →L[ℝ] ℝ) {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) : R4 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => L (shift f x))
    (L.continuous.comp (continuous_shift hf)) (‖L‖ * ‖f‖) fun x =>
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_shift_le f x) (norm_nonneg L))

@[simp]
theorem conv_apply (L : (R4 →ᵇ ℝ) →L[ℝ] ℝ) {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) (x : R4) :
    conv L hf x = L (shift f x) := rfl

theorem uniformContinuous_shift {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) :
    UniformContinuous (shift f) := by
  refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hf (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x' x hx' => lt_of_le_of_lt
    ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun y => ?_) (half_lt_self hε)⟩
  exact (h (by simpa [dist_eq_norm] using hx')).le

theorem uniformContinuous_conv (L : (R4 →ᵇ ℝ) →L[ℝ] ℝ) {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) :
    UniformContinuous (conv L hf) :=
  L.uniformContinuous.comp (uniformContinuous_shift hf)

namespace IsTest

variable {f : R4 →ᵇ ℝ} {f' : Fin 4 → (R4 →ᵇ ℝ)}

/-- The translates of a test function depend differentiably on the translation, in the sup
norm. -/
theorem hasFDerivAt_shift (h : IsTest f f') (x : R4) :
    HasFDerivAt (shift f) (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (shift (f' i) x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have h4 : 0 < c / 4 := by positivity
  choose δ hδ hd using fun i =>
    Metric.uniformContinuous_iff.1 (h.uniform' i) (c / 4) h4
  set d := Finset.univ.inf' Finset.univ_nonempty δ
  have hd0 : 0 < d := (Finset.lt_inf'_iff _).2 fun i _ => hδ i
  filter_upwards [Metric.ball_mem_nhds (0 : R4) hd0] with v hv
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hc.le (norm_nonneg v))).2 fun y => ?_
  set z := x - y with hz
  set G : R4 → ℝ := fun u => f (z + u) - ∑ i, u i * f' i z
  have hG : ∀ u, HasFDerivAt G
      (∑ i, (f' i (z + u) - f' i z) • EuclideanSpace.proj (𝕜 := ℝ) i) u := by
    intro u
    have h1 : HasFDerivAt (fun u => f (z + u)) _ u :=
      (h.hasFDerivAt (z + u)).comp u ((hasFDerivAt_id u).const_add z)
    have h2 : HasFDerivAt (fun u : R4 => ∑ i, u i * f' i z)
        (∑ i, f' i z • EuclideanSpace.proj (𝕜 := ℝ) i) u := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      simpa [mul_comm] using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul (f' i z)
    refine ((h1.sub h2).congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    ext w
    simp [sub_mul, Finset.sum_sub_distrib]
  have hb : ∀ u ∈ Metric.closedBall (0 : R4) ‖v‖,
      ‖∑ i, (f' i (z + u) - f' i z) • EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ c := by
    intro u hu
    refine ContinuousLinearMap.opNorm_le_bound _ hc.le fun w => ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
    calc ‖∑ i, (f' i (z + u) - f' i z) * w i‖ ≤ ∑ i : Fin 4, c / 4 * ‖w‖ := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          rw [norm_mul]
          refine mul_le_mul ?_ (PiLp.norm_apply_le w i) (norm_nonneg _) h4.le
          have : dist (z + u) z < δ i := by
            rw [dist_eq_norm, add_sub_cancel_left]
            exact (mem_closedBall_zero_iff.1 hu).trans_lt
              ((mem_ball_zero_iff.1 hv).trans_le (Finset.inf'_le _ (Finset.mem_univ i)))
          simpa [dist_eq_norm] using (hd i this).le
      _ = c * ‖w‖ := by simp; ring
  have key := (convex_closedBall (0 : R4) ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u _ => (hG u).hasFDerivWithinAt) hb (Metric.mem_closedBall_self (norm_nonneg v))
    (mem_closedBall_zero_iff.2 le_rfl)
  simp only [G, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero] at key
  simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.smulRight_apply, BoundedContinuousFunction.coe_sum,
    BoundedContinuousFunction.coe_smul, shift_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  rw [show x + v - y = z + v by rw [hz]; abel]
  refine le_trans (le_of_eq ?_) key
  congr 1
  exact sub_right_comm _ _ _

/-- A smoothed function is a test function, with the smoothed derivatives. -/
theorem conv (h : IsTest f f') (L : (R4 →ᵇ ℝ) →L[ℝ] ℝ) :
    IsTest (GlTwo.conv L h.uniform) fun i => GlTwo.conv L (h.uniform' i) where
  uniform := uniformContinuous_conv L h.uniform
  uniform' i := uniformContinuous_conv L (h.uniform' i)
  hasFDerivAt x := by
    have e : L.comp (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (shift (f' i) x)) =
        ∑ i, GlTwo.conv L (h.uniform' i) x • EuclideanSpace.proj (𝕜 := ℝ) i := by
      ext v
      simp [mul_comm]
    exact e ▸ L.hasFDerivAt.comp x (h.hasFDerivAt_shift x)

/-- The reflected translate `y ↦ f (x - y)` is a test function. -/
theorem shift (h : IsTest f f') (x : R4) :
    IsTest (GlTwo.shift f x) fun i => -GlTwo.shift (f' i) x where
  uniform := h.uniform.comp (uniformContinuous_const.sub uniformContinuous_id)
  uniform' i := ((h.uniform' i).comp (uniformContinuous_const.sub uniformContinuous_id)).neg
  hasFDerivAt y := by
    have e : (∑ i, f' i (x - y) • EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (-ContinuousLinearMap.id ℝ R4) =
        ∑ i, (-GlTwo.shift (f' i) x) y • EuclideanSpace.proj (𝕜 := ℝ) i := by
      ext v
      simp [Finset.sum_neg_distrib]
    exact e ▸ (h.hasFDerivAt (x - y)).comp y ((hasFDerivAt_id y).const_sub x)

end IsTest

variable {A A' B B' : Current₂} {a b : Current₁}

/-- The smoothed intersection number `∫∫ f (x - y) vol (dx, dy)` of two currents. -/
def pairing {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) (A B : Current₂) : ℝ :=
  A 0 1 (conv (B 2 3) hf) - A 0 2 (conv (B 1 3) hf) + A 0 3 (conv (B 1 2) hf) +
    A 1 2 (conv (B 0 3) hf) - A 1 3 (conv (B 0 2) hf) + A 2 3 (conv (B 0 1) hf)

theorem conv_add (L L' : (R4 →ᵇ ℝ) →L[ℝ] ℝ) {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) :
    conv (L + L') hf = conv L hf + conv L' hf := rfl

theorem pairing_add_left {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) :
    pairing hf (A + A') B = pairing hf A B + pairing hf A' B := by
  simp only [pairing, Pi.add_apply, add_apply]
  ring

theorem pairing_add_right {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) :
    pairing hf A (B + B') = pairing hf A B + pairing hf A B' := by
  simp only [pairing, Pi.add_apply, conv_add, map_add]
  ring

/-- Currents on sets that differ by no vector of the support of the kernel have number zero. -/
theorem pairing_eq_zero_of_separated {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) {S T : Set R4}
    (hA : IsCarried₂ A S) (hB : IsCarried₂ B T) (h : ∀ x ∈ S, ∀ y ∈ T, f (x - y) = 0) :
    pairing hf A B = 0 := by
  have e : ∀ i j k l, A i j (conv (B k l) hf) = 0 := fun i j k l =>
    hA i j _ fun x hx => hB k l _ (h x hx)
  simp [pairing, e]

/-- What the boundary rule says for a translate of the kernel. -/
theorem HasBoundary.sum_conv_eq (hB : HasBoundary B b) {f : R4 →ᵇ ℝ} {f' : Fin 4 → (R4 →ᵇ ℝ)}
    (h : IsTest f f') (l : Fin 4) (x : R4) :
    ∑ k, conv (B k l) (h.uniform' k) x = -b l (shift f x) := by
  rw [← hB.2 _ _ (h.shift x) l]
  simp

/-- **Two cycles have intersection number zero**: the kernel is a derivative of a test
function. -/
theorem pairing_eq_zero_of_cycles (hA : HasBoundary A 0) (hB : HasBoundary B 0) {Q : R4 →ᵇ ℝ}
    {Q' : Fin 4 → (R4 →ᵇ ℝ)} (h : IsTest Q Q') : pairing (h.uniform' 0) A B = 0 := by
  have hG : ∀ l, conv (B 0 l) (h.uniform' 0) + conv (B 1 l) (h.uniform' 1) +
      conv (B 2 l) (h.uniform' 2) + conv (B 3 l) (h.uniform' 3) = 0 := fun l => by
    ext x
    simpa [Fin.sum_univ_four] using hB.sum_conv_eq h l x
  have hs : ∀ m i j, conv (B j i) (h.uniform' m) = -conv (B i j) (h.uniform' m) :=
    fun m i j => BoundedContinuousFunction.ext fun x => by simp [hB.1 i j]
  have hd : ∀ i, conv (B i i) (h.uniform' i) = 0 := fun i => by
    have := hs i i i
    rwa [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right (two_ne_zero' ℝ)] at this
  have e3 : conv (B 0 3) (h.uniform' 0) =
      -conv (B 1 3) (h.uniform' 1) - conv (B 2 3) (h.uniform' 2) := by
    have := hG 3
    rw [hd 3, add_zero] at this
    linear_combination (norm := module) this
  have e2 : conv (B 0 2) (h.uniform' 0) =
      -conv (B 1 2) (h.uniform' 1) + conv (B 2 3) (h.uniform' 3) := by
    have := hG 2
    rw [hd 2, add_zero, hs 3 2 3] at this
    linear_combination (norm := module) this
  have e1 : conv (B 0 1) (h.uniform' 0) =
      conv (B 1 2) (h.uniform' 2) + conv (B 1 3) (h.uniform' 3) := by
    have := hG 1
    rw [hd 1, add_zero, hs 2 1 2, hs 3 1 3] at this
    linear_combination (norm := module) this
  have hA' : ∀ j k l, A 0 j (conv (B k l) (h.uniform' 0)) + A 1 j (conv (B k l) (h.uniform' 1)) +
      A 2 j (conv (B k l) (h.uniform' 2)) + A 3 j (conv (B k l) (h.uniform' 3)) = 0 :=
    fun j k l => by simpa [Fin.sum_univ_four] using hA.2 _ _ (h.conv (B k l)) j
  have ha : ∀ i j g, A j i g = -A i j g := fun i j g => by rw [hA.1 i j]; rfl
  have ha0 : ∀ i g, A i i g = 0 := fun i g => self_eq_neg.1 (ha i i g)
  have a1 := hA' 1 2 3
  have a2 := hA' 2 1 3
  have a3 := hA' 3 1 2
  simp only [pairing, e1, e2, e3, map_add, map_sub, map_neg]
  simp only [ha0, ha 1 2, ha 1 3, ha 2 3, add_zero] at a1 a2 a3
  linarith

/-- The components of the two-form by which one pairs with `B`. -/
def dualForm {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) (B : Current₂) :
    Fin 4 → Fin 4 → (R4 →ᵇ ℝ) :=
  ![![0, conv (B 2 3) hf, -conv (B 1 3) hf, conv (B 1 2) hf],
    ![-conv (B 2 3) hf, 0, conv (B 0 3) hf, -conv (B 0 2) hf],
    ![conv (B 1 3) hf, -conv (B 0 3) hf, 0, conv (B 0 1) hf],
    ![-conv (B 1 2) hf, conv (B 0 2) hf, -conv (B 0 1) hf, 0]]

theorem dualForm_swap {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) (B : Current₂) (i j : Fin 4) :
    dualForm hf B j i = -dualForm hf B i j := by
  fin_cases i <;> fin_cases j <;> simp [dualForm]

/-- The intersection number is the integral of the dual form. -/
theorem two_mul_pairing (hA : ∀ i j, A j i = -A i j) {f : R4 →ᵇ ℝ} (hf : UniformContinuous f)
    (B : Current₂) : 2 * pairing hf A B = ∑ i, ∑ j, A i j (dualForm hf B i j) := by
  simp [Fin.sum_univ_four, dualForm, pairing, hA 0 1, hA 0 2, hA 0 3, hA 1 2, hA 1 3, hA 2 3]
  ring

/-- **The dual form is closed off the boundary**: where no vector of the support of the kernel
ends on the boundary of `B`. -/
theorem dualForm_closed (hB : HasBoundary B b) {T : Set R4} (hb : IsCarried₁ b T) {f : R4 →ᵇ ℝ}
    {f' : Fin 4 → (R4 →ᵇ ℝ)} (h : IsTest f f') {x : R4} (hx : ∀ y ∈ T, f (x - y) = 0)
    (i j k : Fin 4) :
    dualForm (h.uniform' i) B j k x + dualForm (h.uniform' j) B k i x +
      dualForm (h.uniform' k) B i j x = 0 := by
  have hG : ∀ l, conv (B 0 l) (h.uniform' 0) x + conv (B 1 l) (h.uniform' 1) x +
      conv (B 2 l) (h.uniform' 2) x + conv (B 3 l) (h.uniform' 3) x = 0 := fun l => by
    have := hB.sum_conv_eq h l x
    rw [Fin.sum_univ_four, hb l _ hx, neg_zero] at this
    exact this
  have hs : ∀ m i j, conv (B j i) (h.uniform' m) x = -conv (B i j) (h.uniform' m) x :=
    fun m i j => by simp [hB.1 i j]
  have hd : ∀ m i, conv (B i i) (h.uniform' m) x = 0 := fun m i => self_eq_neg.1 (hs m i i)
  have g0 := hG 0
  have g1 := hG 1
  have g2 := hG 2
  have g3 := hG 3
  simp only [hd, hs _ 0 1, hs _ 0 2, hs _ 0 3, hs _ 1 2, hs _ 1 3, hs _ 2 3, zero_add, add_zero]
    at g0 g1 g2 g3
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [dualForm] <;> simp at g0 g1 g2 g3 <;>
    linarith

end Lasagna.GlTwo

end
