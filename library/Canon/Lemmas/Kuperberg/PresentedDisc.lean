/-
An obstruction to a presented framing: a circle of the diagram which runs along the core of its
handlebody bounds no disc there.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Surface.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Circles of a presented framing bound discs

A handlebody with a fan (`Kuperberg.IsPresentedFraming.IsFan`) is cut along discs which the
circles of the diagram bound. So a circle of a presented framing is contractible in its
handlebody: no continuous map from the handlebody to the punctured plane takes the circle once
around the origin.

## Main results

* `Kuperberg.IsPresentedFraming.IsFan.not_forall_apply_eq_mul`: the obstruction for a fan.
* `Kuperberg.Integrals.IsFramedValue.IsPresented.not_forall_lower_apply_eq_mul`,
  `Kuperberg.Integrals.IsFramedValue.IsPresented.not_forall_upper_apply_eq_mul`: the obstruction
  for the lower and for the upper circles of a presented framing.
* `Kuperberg.Integrals.IsFramedValue.not_isPresented_sphere_of_lower_longitude`,
  `Kuperberg.Integrals.IsFramedValue.not_isPresented_sphere_of_upper_longitude`: in the 3-sphere
  with the solid tori `x₀² + x₁² ≤ x₂² + x₃²` and `x₂² + x₃² ≤ x₀² + x₁²`, a diagram one of
  whose circles runs once along the core of its solid torus presents no framing.
-/

open scoped Manifold ContDiff
open Set Metric
open Kuperberg.IsPresentedFraming (IsFan)

namespace Kuperberg.Integrals.IsFramedValue

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ}

omit [IsManifold I ∞ M] in
/-- The circles of a handlebody with a fan bound discs in it: no continuous map from the
handlebody to the punctured plane takes one of them once around the origin, as
`u ↦ c u` with `c > 0`. -/
theorem _root_.Kuperberg.IsPresentedFraming.IsFan.not_forall_apply_eq_mul {H S : Set M} {γ : Fin g → Circle → M} {ε : ℝ}
    {e Θ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFan F H S γ ε e Θ) {r : M → ℂ}
    (hr : ContinuousOn r H) (h0 : ∀ x ∈ H, r x ≠ 0) (j : Fin g) {c : ℝ} (hc : 0 < c) :
    ¬∀ u : Circle, r (γ j u) = c * u := by
  intro hj
  obtain ⟨-, -, -, -, ⟨d, hd, -⟩, -⟩ := h
  obtain ⟨hemb, hsub, -, hbd, -⟩ := hd j
  let f : C(closedBall (0 : ℂ) 1, {z : ℂ // z ≠ 0}) :=
    ⟨fun z => ⟨r (d j z), h0 _ (hsub (mem_range_self z))⟩,
      Continuous.subtype_mk
        (hr.comp_continuous hemb.continuous fun z => hsub (mem_range_self z)) _⟩
  have hn := Circle.nullhomotopic_of_extends_closedBall (Circle.ofNonzero.comp f)
  have hid : (Circle.ofNonzero.comp f).comp Circle.toClosedBall = ContinuousMap.id Circle := by
    ext u
    have h1 : d j (Circle.toClosedBall u) = γ j u := hbd _ u rfl
    change ((Circle.ofNonzero ⟨r (d j (Circle.toClosedBall u)), _⟩ : Circle) : ℂ) = u
    simp only [h1, hj u]
    change ((c : ℂ) * u) / ((‖(c : ℂ) * u‖ : ℝ) : ℂ) = u
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc.le,
      mul_div_assoc, mul_comm, div_mul_cancel₀ _ hc']
  rw [hid] at hn
  exact Circle.not_nullhomotopic_id hn

variable {o : Manifold.Orientation I M} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}

/-- A lower circle of a presented framing bounds a disc in the lower handlebody: no continuous
map from the lower handlebody to the punctured plane takes it once around the origin. -/
theorem IsPresented.not_forall_lower_apply_eq_mul (h : IsPresented o F H₁ H₂ α β) {r : M → ℂ}
    (hr : ContinuousOn r H₁) (h0 : ∀ x ∈ H₁, r x ≠ 0) (i : Fin g) {c : ℝ} (hc : 0 < c) :
    ¬∀ u : Circle, r (α i u) = c * u := by
  obtain ⟨χ, -, -, -, -, -, -, -, Θ₁, h₁⟩ := h
  exact h₁.not_forall_apply_eq_mul hr h0 i hc

/-- An upper circle of a presented framing bounds a disc in the upper handlebody: no continuous
map from the upper handlebody to the punctured plane takes it once around the origin. -/
theorem IsPresented.not_forall_upper_apply_eq_mul (h : IsPresented o F H₁ H₂ α β) {r : M → ℂ}
    (hr : ContinuousOn r H₂) (h0 : ∀ x ∈ H₂, r x ≠ 0) (j : Fin g) {c : ℝ} (hc : 0 < c) :
    ¬∀ u : Circle, r (β j u) = c * u := by
  obtain ⟨χ, -, -, -, -, -, -, ⟨Θ₂, h₂⟩, -⟩ := h
  exact h₂.not_forall_apply_eq_mul hr h0 j hc

section Sphere

variable {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {F : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {α β : Fin g → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The squares of the four coordinates of a point of the 3-sphere add up to `1`. -/
private theorem sum_sq_eq_one (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
  have h : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Two real numbers `a`, `b` with `a + b i = 0` in the complex numbers vanish. -/
private theorem eq_zero_of_add_mul_I_eq_zero {a b : ℝ} (h : (a : ℂ) + (b : ℂ) * Complex.I = 0) :
    a = 0 ∧ b = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  exact ⟨hre, him⟩

/-- In the 3-sphere, let the lower handlebody lie in the solid torus `x₀² + x₁² ≤ x₂² + x₃²`,
whose core is the circle `x₀ = x₁ = 0`. A diagram with a lower circle `u ↦ (*, *, u / c)`,
which runs once along this core, presents no framing: the circle bounds no disc in the lower
handlebody. -/
theorem not_isPresented_sphere_of_lower_longitude
    (hH₁ : ∀ x ∈ H₁, (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)
    (i : Fin g) {c : ℝ} (hc : 0 < c)
    (hα : ∀ u : Circle, (α i u : EuclideanSpace ℝ (Fin 4)) 2 = (u : ℂ).re / c ∧
      (α i u : EuclideanSpace ℝ (Fin 4)) 3 = (u : ℂ).im / c) :
    ¬IsPresented o F H₁ H₂ α β := by
  intro h
  refine h.not_forall_lower_apply_eq_mul
    (r := fun x => (((x : EuclideanSpace ℝ (Fin 4)) 2 : ℝ) : ℂ) +
      (((x : EuclideanSpace ℝ (Fin 4)) 3 : ℝ) : ℂ) * Complex.I)
    (Continuous.continuousOn (by fun_prop))
    (fun x hx h0 => ?_) i (inv_pos.2 hc) fun u => ?_
  · obtain ⟨h2, h3⟩ := eq_zero_of_add_mul_I_eq_zero h0
    have h1 := hH₁ x hx
    have hs := sum_sq_eq_one x
    rw [h2, h3] at h1 hs
    nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 0),
      sq_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 1)]
  · rw [(hα u).1, (hα u).2]
    apply Complex.ext <;> simp [div_eq_inv_mul]

/-- In the 3-sphere, let the upper handlebody lie in the solid torus `x₂² + x₃² ≤ x₀² + x₁²`,
whose core is the circle `x₂ = x₃ = 0`. A diagram with an upper circle `u ↦ (u / c, *, *)`,
which runs once along this core, presents no framing: the circle bounds no disc in the upper
handlebody. -/
theorem not_isPresented_sphere_of_upper_longitude
    (hH₂ : ∀ x ∈ H₂, (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2)
    (j : Fin g) {c : ℝ} (hc : 0 < c)
    (hβ : ∀ u : Circle, (β j u : EuclideanSpace ℝ (Fin 4)) 0 = (u : ℂ).re / c ∧
      (β j u : EuclideanSpace ℝ (Fin 4)) 1 = (u : ℂ).im / c) :
    ¬IsPresented o F H₁ H₂ α β := by
  intro h
  refine h.not_forall_upper_apply_eq_mul
    (r := fun x => (((x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
      (((x : EuclideanSpace ℝ (Fin 4)) 1 : ℝ) : ℂ) * Complex.I)
    (Continuous.continuousOn (by fun_prop))
    (fun x hx h0 => ?_) j (inv_pos.2 hc) fun u => ?_
  · obtain ⟨h0', h1'⟩ := eq_zero_of_add_mul_I_eq_zero h0
    have h1 := hH₂ x hx
    have hs := sum_sq_eq_one x
    rw [h0', h1'] at h1 hs
    nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 2),
      sq_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 3)]
  · rw [(hβ u).1, (hβ u).2]
    apply Complex.ext <;> simp [div_eq_inv_mul]

end Sphere

end Kuperberg.Integrals.IsFramedValue
