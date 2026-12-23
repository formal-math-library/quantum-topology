/-
Twisted functions from functions on the box of a family of paths.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Average
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathMajorant

/-!
# Twisted functions from functions on the box

The average over the group of the imaginary part of a function on the box is a twisted function with
imaginary values.

## Main definition

* `FurtherProofs.PropertyP.PathFamily.spread γ q f`: the average.
-/

open scoped Manifold ContDiff Quaternion ENNReal Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The quaternions with real part zero. -/
def imaginaries : Submodule ℝ ℍ[ℝ] where
  carrier := {v | v.re = 0}
  add_mem' {v w} (hv : v.re = 0) (hw : w.re = 0) := by
    show (v + w).re = 0
    rw [Quaternion.re_add, hv, hw, add_zero]
  zero_mem' := rfl
  smul_mem' c v (hv : v.re = 0) := by
    show (c • v).re = 0
    rw [Quaternion.re_smul, hv, smul_zero]

/-- The difference of the imaginary parts of two quaternions which are intertwined up to an
error. -/
theorem norm_mul_im_sub_le (f v w : ℍ[ℝ]) : ‖f * v.im - w.im * f‖ ≤ ‖f * v - w * f‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  have h : f * v - w * f = f * v.im - w.im * f + (v.re - w.re) • f := by
    ext <;> simp <;> ring
  have h1 : inner ℝ (f * v.im - w.im * f) f = 0 := by
    rw [Quaternion.inner_def]
    simp
    ring
  rw [h, @norm_add_sq_real, inner_smul_right, h1]
  nlinarith [sq_nonneg ‖(v.re - w.re) • f‖]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

theorem IsTwist.isTwistedProjection {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
    (ht : IsTwist e q) : IsTwistedProjection (twistValue q) imaginaryPart imaginaries where
  one v := by
    have h1 : q 1 = 1 ∨ q 1 = -1 := by
      have h := ht.mul 1 1
      have h0 := ht.ne_zero 1
      rw [mul_one] at h
      rcases h with h | h
      · exact Or.inl (mul_right_cancel₀ h0 (by rw [one_mul]; exact h.symm))
      · rw [← neg_eq_iff_eq_neg, ← neg_one_mul] at h
        exact Or.inr (mul_right_cancel₀ h0 h.symm)
    rcases h1 with h1 | h1 <;> simp [h1]
  mul g h v := by
    simp only [twistValue_apply]
    rcases ht.mul g h with h1 | h1 <;> rw [h1] <;> simp [mul_assoc]
  mem v := rfl
  eq_self v hv := eq_im hv
  smul_mem g v hv := by
    show (q g * v * (q g)⁻¹).re = 0
    rw [re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ht.ne_zero g), one_mul]
    exact hv

namespace PathFamily

variable (γ : PathFamily e G)

variable {γ} {f h : (Fin 4 → ℝ) → ℍ[ℝ]}

theorem push_add : γ.push (f + h) = γ.push f + γ.push h := by
  funext x
  by_cases hx : x ∈ γ.coord '' γ.box
  · obtain ⟨p, hp, rfl⟩ := hx
    simp only [Pi.add_apply, γ.push_coord _ hp]
  · simp only [Pi.add_apply, γ.push_eq_zero _ hx, add_zero]

theorem push_smul (c : ℝ) : γ.push (c • f) = c • γ.push f := by
  funext x
  by_cases hx : x ∈ γ.coord '' γ.box
  · obtain ⟨p, hp, rfl⟩ := hx
    simp only [Pi.smul_apply, γ.push_coord _ hp]
  · simp only [Pi.smul_apply, γ.push_eq_zero _ hx, smul_zero]

variable [Fintype G]

variable (γ) in
/-- The average over the group of the imaginary part of a function on the box. -/
def spread (q : G → ℍ[ℝ]) (f : (Fin 4 → ℝ) → ℍ[ℝ]) : M → ℍ[ℝ] :=
  average (twistValue q) imaginaryPart (γ.push f)

theorem spread_add : γ.spread q (f + h) = γ.spread q f + γ.spread q h := by
  funext x
  simp only [spread, average, push_add, Pi.add_apply, map_add, Finset.sum_add_distrib, smul_add]

theorem spread_smul (c : ℝ) : γ.spread q (c • f) = c • γ.spread q f := by
  funext x
  simp only [spread, average, push_smul, Pi.smul_apply, map_smul, Finset.smul_sum, smul_comm c]

theorem spread_sub : γ.spread q (f - h) = γ.spread q f - γ.spread q h := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ h, spread_add, spread_smul, neg_one_smul, ← sub_eq_add_neg]

theorem isCarried_spread (ht : IsTwist e q) (f : (Fin 4 → ℝ) → ℍ[ℝ]) :
    IsCarried (twistValue q) imaginaries (γ.spread q f) :=
  ht.isTwistedProjection.isCarried_average _

/-- **The size of the average.** -/
theorem enorm_spread_le (ht : IsTwist e q) {u : M → ℝ≥0∞}
    (hu : ∀ p ∈ γ.box, ‖f p‖ₑ ≤ u (γ.coord p)) (x : M) :
    ‖γ.spread q f x‖ₑ ≤ ∑ g : G, u (g • x) := by
  have h1 : ∀ y, ‖γ.push f y‖ₑ ≤ u y := fun y => by
    by_cases hy : y ∈ γ.coord '' γ.box
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [γ.push_coord _ hp]
      exact hu p hp
    · rw [γ.push_eq_zero _ hy, enorm_zero]
      exact zero_le
  have h2 : ‖((Fintype.card G : ℝ)⁻¹)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Real.norm_natCast, ENNReal.ofReal_le_one]
    exact inv_le_one_of_one_le₀ (mod_cast Fintype.card_pos)
  rw [spread, average, enorm_smul]
  refine (mul_le_of_le_one_left zero_le h2).trans ((enorm_sum_le _ _).trans
    (Finset.sum_le_sum fun g _ => ?_))
  refine le_trans ?_ (h1 (g • x))
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [twistValue_apply, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, inv_one, mul_one, one_mul]
  exact norm_im_le _

/-- **The average is equivariant**: a twisted function which intertwines two functions on the box
up to an error intertwines the averages up to the sum of the errors. -/
theorem enorm_mul_spread_sub_le (ht : IsTwist e q) {F : M → ℍ[ℝ]} (hF : IsTwisted q F)
    {u : M → ℝ≥0∞} (hu : ∀ p ∈ γ.box, ‖F (γ.coord p) * f p - h p * F (γ.coord p)‖ₑ ≤ u (γ.coord p))
    (x : M) : ‖F x * γ.spread q f x - γ.spread q h x * F x‖ₑ ≤ ∑ g : G, u (g • x) := by
  have h1 : ∀ y, ‖F y * (γ.push f y).im - (γ.push h y).im * F y‖ₑ ≤ u y := fun y => by
    by_cases hy : y ∈ γ.coord '' γ.box
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [γ.push_coord _ hp, γ.push_coord _ hp]
      refine le_trans ?_ (hu p hp)
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_mul_im_sub_le _ _ _)
    · simp [γ.push_eq_zero _ hy]
  have h2 : ‖((Fintype.card G : ℝ)⁻¹)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Real.norm_natCast, ENNReal.ofReal_le_one]
    exact inv_le_one_of_one_le₀ (mod_cast Fintype.card_pos)
  have h3 : ∀ g : G, F x = q g⁻¹ * F (g • x) * (q g⁻¹)⁻¹ := fun g => by
    rw [← hF g⁻¹ (g • x), inv_smul_smul]
  have h4 : F x * γ.spread q f x - γ.spread q h x * F x = (Fintype.card G : ℝ)⁻¹ • ∑ g : G,
      q g⁻¹ * (F (g • x) * (γ.push f (g • x)).im - (γ.push h (g • x)).im * F (g • x)) *
        (q g⁻¹)⁻¹ := by
    simp only [spread, average, mul_smul_comm, smul_mul_assoc, ← smul_sub, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have h5 : ∀ X : ℍ[ℝ], (q g⁻¹)⁻¹ * (q g⁻¹ * X) = X := fun X => by
      rw [← mul_assoc, inv_mul_cancel₀ (ht.ne_zero _), one_mul]
    rw [h3 g]
    simp only [twistValue_apply, imaginaryPart_apply, mul_assoc, h5, mul_sub, sub_mul]
  rw [h4, enorm_smul]
  refine (mul_le_of_le_one_left zero_le h2).trans ((enorm_sum_le _ _).trans
    (Finset.sum_le_sum fun g _ => ?_))
  refine le_trans (le_of_eq ?_) (h1 (g • x))
  rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, inv_one, mul_one,
    one_mul]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

theorem contMDiff_spread (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hf : γ.IsBoxFunction f) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (γ.spread q f) :=
  ht.contMDiff_average (contMDiff_push he hf)

theorem frameDeriv_spread (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hf : γ.IsBoxFunction f) (k : Fin 4) :
    frameDeriv e k (γ.spread q f) = γ.spread q (γ.boxDeriv k f) := by
  funext x
  rw [spread, ht.frameDeriv_average (contMDiff_push he hf), frameDeriv_push he hf]
  rfl

end PathFamily

end FurtherProofs.PropertyP
