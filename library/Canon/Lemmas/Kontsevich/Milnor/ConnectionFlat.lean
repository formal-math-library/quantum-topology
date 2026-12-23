/-
The connection of a Wirtinger–KZ family on the complement of a string picture is flat.
-/
import Canon.Lemmas.Kontsevich.Milnor.WirtingerKZ

/-!
# The connection of a Wirtinger–KZ family is flat

Let `Θ` be a family of noncommutative power series along the edges of a string picture, given by
coefficients.  On the space `ℂ × ℝ` of the points `(z, t)`, position and height, it defines the
form

`θ = (2πi)⁻¹ ∑_f ε_f Θ_f(t) dlog (z - z_f(t))`,

the sum being over the edges `f` that live at the height `t`, with `ε_f` the sign of `f` and
`z_f(t)` its position.  The coefficient of a word `w` in `θ` is a real-linear form on `ℂ × ℝ`
with complex values, `StringPicture.connection`.

If `Θ` solves the Wirtinger–KZ system, then `θ` is flat, `dθ + θ ∧ θ = 0`, at every point whose
height is not an end of the interval of heights of any edge and whose position is not on an edge:
the derivative of `Θ_f` is given by the system, the forms `dlog (z - z_f)` are closed, and the
rest is the partial fraction identity
`1 / ((z - a) (z - b)) = (1 / (z - a) - 1 / (z - b)) / (a - b)`.
In coefficients, flatness of `θ` reads
`dθ_w (u, v) - dθ_w (v, u) + ∑ (θ_{w'} u * θ_{w''} v - θ_{w'} v * θ_{w''} u) = 0`,
the sum being over the ways of cutting the word `w` into `w'` and `w''`.

## Main definitions

* `Kontsevich.Milnor.dlogForm`: the differential of `log (z - p t)` for a curve `p` in the plane.
* `StringPicture.dlogForm`: the same for the position of an edge of a string picture.
* `StringPicture.connection`: the coefficients of the form `θ`.

## Main results

* `Kontsevich.Milnor.exists_hasFDerivAt_smul_dlogForm`: the derivative of `A(t) dlog (z - p t)`
  and its antisymmetric part.
* `StringPicture.differentiableAt_connection`, `StringPicture.connection_flat`: the form `θ` of a
  solution of the Wirtinger–KZ system is differentiable and flat at the regular points.
-/

open Set

open scoped ContDiff Topology

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

/-- The differential of `log (z - p t)` at the point `x = (z, t)`, for a curve `p` in the plane:
the real-linear form `(dz - p'(t) dt) / (z - p t)` on `ℂ × ℝ`.  Where `z = p t` the division
makes it zero. -/
def dlogForm (p : ℝ → ℂ) (x : ℂ × ℝ) : ℂ × ℝ →L[ℝ] ℂ :=
  (x.1 - p x.2)⁻¹ • (ContinuousLinearMap.fst ℝ ℂ ℝ -
    deriv p x.2 • (Complex.ofRealCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℝ))

/-- The value of the differential of `log (z - p t)` at `x = (z, t)` on a vector `v = (v₁, v₂)` is
`(v₁ - p'(t) v₂) / (z - p t)`. -/
theorem dlogForm_apply (p : ℝ → ℂ) (x v : ℂ × ℝ) :
    dlogForm p x v = (v.1 - deriv p x.2 * v.2) / (x.1 - p x.2) := by
  simp [dlogForm, div_eq_inv_mul]

/-- The form `A(t) dlog (z - p t)` is differentiable at a point `(z, t)` off the curve `p`, if
`A` is differentiable at `t` and `p` is twice continuously differentiable at `t`; the
antisymmetric part of its derivative is that of `A'(t) dt ∧ dz / (z - p t)`, because
`dlog (z - p t)` is closed. -/
theorem exists_hasFDerivAt_smul_dlogForm {A : ℝ → ℂ} {A' : ℂ} {p : ℝ → ℂ} {x : ℂ × ℝ}
    (hA : HasDerivAt A A' x.2) (hp : ContDiffAt ℝ 2 p x.2) (hx : x.1 ≠ p x.2) :
    ∃ D : ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℂ,
      HasFDerivAt (fun y : ℂ × ℝ => A y.2 • dlogForm p y) D x ∧
      ∀ u v : ℂ × ℝ, D u v - D v u = A' * (u.2 * v.1 - v.2 * u.1) / (x.1 - p x.2) := by
  obtain ⟨z, t⟩ := x
  simp only at hA hp hx
  have hp1 : HasDerivAt p (deriv p t) t := (hp.differentiableAt (by norm_num)).hasDerivAt
  have hp2 : HasDerivAt (deriv p) (deriv (deriv p) t) t :=
    ((hp.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hsnd : HasFDerivAt (fun y : ℂ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) (z, t) :=
    hasFDerivAt_snd
  have hfst : HasFDerivAt (fun y : ℂ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℂ ℝ) (z, t) :=
    hasFDerivAt_fst
  have hA' := hA.hasFDerivAt.comp (z, t) hsnd
  have hp1' := hp1.hasFDerivAt.comp (z, t) hsnd
  have hp2' := hp2.hasFDerivAt.comp (z, t) hsnd
  have hinv := (hasFDerivAt_inv' (𝕜 := ℝ) (sub_ne_zero.mpr hx)).comp (z, t) (hfst.sub hp1')
  have hform := (hasFDerivAt_const (ContinuousLinearMap.fst ℝ ℂ ℝ) (z, t)).sub
    (hp2'.smul_const (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)))
  have hz : z - p t ≠ 0 := sub_ne_zero.mpr hx
  refine ⟨_, hA'.smul (hinv.smul hform), fun u v => ?_⟩
  simp
  field_simp
  ring

/-- A double sum of terms that change sign when the two indices are exchanged vanishes. -/
private theorem sum_sum_eq_zero_of_antisymm {ι : Type*} [Fintype ι] (K : ι → ι → ℂ)
    (h : ∀ f g, K f g + K g f = 0) : ∑ f, ∑ g, K f g = 0 := by
  have h2 : ∑ f, ∑ g, K f g + ∑ f, ∑ g, K f g = 0 := by
    nth_rewrite 2 [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib, h, Finset.sum_const_zero]
  exact add_self_eq_zero.mp h2

/-- The product of two linear combinations of series, in coefficients. -/
private theorem sum_mul_sum_eq_wordMul {m : ℕ} {ι : Type*} [Fintype ι] (a b : ι → ℂ)
    (X : ι → List (Fin m) → ℂ) (w : List (Fin m)) :
    ∑ i ∈ Finset.range (w.length + 1),
      (∑ f, a f * X f (w.take i)) * (∑ g, b g * X g (w.drop i)) =
      ∑ f, ∑ g, a f * b g * wordMul (X f) (X g) w := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [wordMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

namespace StringPicture

variable {m : ℕ} (M : StringPicture m)

/-- The differential of `log (z - z_f(t))` at the point `x = (z, t)`, for the position `z_f` of
the edge `f` of a string picture. -/
def dlogForm (f : Fin M.c) (x : ℂ × ℝ) : ℂ × ℝ →L[ℝ] ℂ :=
  Milnor.dlogForm (M.pos f) x

/-- The value of the differential of `log (z - z_f(t))` at `x = (z, t)` on a vector `v = (v₁, v₂)`
is `(v₁ - z_f'(t) v₂) / (z - z_f(t))`. -/
theorem dlogForm_apply (f : Fin M.c) (x v : ℂ × ℝ) :
    M.dlogForm f x v = (v.1 - deriv (M.pos f) x.2 * v.2) / (x.1 - M.pos f x.2) :=
  Milnor.dlogForm_apply _ x v

/-- The connection form of a family `Θ` of series along the edges of a string picture, in
coefficients: the coefficient of the word `w` in
`(2πi)⁻¹ ∑_f ε_f Θ_f(t) dlog (z - z_f(t))` at the point `x = (z, t)`, the sum being over the
edges `f` that live at the height `t`, with `ε_f` the sign of `f`. -/
def connection (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) (w : List (Fin m)) (x : ℂ × ℝ) :
    ℂ × ℝ →L[ℝ] ℂ :=
  open Classical in
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∑ f : Fin M.c, if M.Alive f x.2 then (M.dir f * Θ f x.2 w) • M.dlogForm f x else 0

open Classical in
/-- The value of the connection form at `x = (z, t)` on a vector `v = (v₁, v₂)`: `(2πi)⁻¹` times the
sum, over the edges `f` that live at the height `t`, of
`ε_f Θ_f(t)(w) (v₁ - z_f'(t) v₂) / (z - z_f(t))`. -/
theorem connection_apply (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) (w : List (Fin m))
    (x v : ℂ × ℝ) :
    M.connection Θ w x v = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∑ f : Fin M.c, if M.Alive f x.2 then
        M.dir f * Θ f x.2 w * ((v.1 - deriv (M.pos f) x.2 * v.2) / (x.1 - M.pos f x.2))
      else 0 := by
  simp only [connection, smul_apply, sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs
  · simp [dlogForm_apply]
  · simp

/-- The connection form of a solution of the Wirtinger–KZ system has no constant term. -/
theorem connection_nil {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} (hΘ : M.IsWirtingerKZ Θ)
    (x : ℂ × ℝ) : M.connection Θ [] x = 0 := by
  classical
  rw [connection, Finset.sum_eq_zero, smul_zero]
  intro f _
  split_ifs with hf
  · rw [hΘ.nil f x.2 ⟨hf.1.le, hf.2.le⟩, mul_zero]
    exact zero_smul ℂ (M.dlogForm f x)
  · rfl

/-- Near a height that is not an end of the interval of heights of any edge, the edges that live
at a height do not change. -/
theorem eventually_alive_iff {t : ℝ} (ht : ∀ f, t ≠ M.lo f ∧ t ≠ M.hi f) :
    ∀ᶠ s in 𝓝 t, ∀ f, M.Alive f s ↔ M.Alive f t := by
  rw [Filter.eventually_all]
  intro f
  by_cases h : M.Alive f t
  · filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs
    exact iff_of_true hs h
  · rcases lt_or_gt_of_ne (ht f).1 with h1 | h1
    · filter_upwards [Iio_mem_nhds h1] with s hs
      exact iff_of_false (fun h' => lt_asymm h'.1 hs) h
    · have h2 : M.hi f < t := by
        rcases lt_or_gt_of_ne (ht f).2 with h2 | h2
        · exact absurd ⟨h1, h2⟩ h
        · exact h2
      filter_upwards [Ioi_mem_nhds h2] with s hs
      exact iff_of_false (fun h' => lt_asymm h'.2 hs) h

open Classical in
/-- The connection form of a solution of the Wirtinger–KZ system is differentiable at every point
whose height is not an end of the interval of heights of any edge and whose position is not on an
edge, and the antisymmetric part of its derivative is that of
`(2πi)⁻¹ ∑_f ε_f Θ_f'(t) dt ∧ dz / (z - z_f(t))`, with `Θ_f'` given by the system. -/
theorem exists_hasFDerivAt_connection
    (hs : ∀ e, ContDiffOn ℝ ∞ (M.pos e) (Ioo (M.lo e) (M.hi e)))
    {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} (hΘ : M.IsWirtingerKZ Θ) (w : List (Fin m))
    {x : ℂ × ℝ} (ht : ∀ f, x.2 ≠ M.lo f ∧ x.2 ≠ M.hi f)
    (hz : ∀ f, M.Alive f x.2 → x.1 ≠ M.pos f x.2) :
    ∃ D : ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℂ, HasFDerivAt (M.connection Θ w) D x ∧
      ∀ u v : ℂ × ℝ, D u v - D v u = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∑ f : Fin M.c, if M.Alive f x.2 then
          M.dir f * M.kzRate Θ f x.2 w * (u.2 * v.1 - v.2 * u.1) / (x.1 - M.pos f x.2)
        else 0 := by
  have key : ∀ f : Fin M.c, ∃ D : ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℂ, M.Alive f x.2 →
      HasFDerivAt (fun y : ℂ × ℝ => (M.dir f * Θ f y.2 w) • M.dlogForm f y) D x ∧
      ∀ u v : ℂ × ℝ, D u v - D v u =
        M.dir f * M.kzRate Θ f x.2 w * (u.2 * v.1 - v.2 * u.1) / (x.1 - M.pos f x.2) := by
    intro f
    by_cases hf : M.Alive f x.2
    · have hA : HasDerivAt (fun s => M.dir f * Θ f s w) (M.dir f * M.kzRate Θ f x.2 w) x.2 :=
        (hΘ.hasDerivAt f x.2 hf ht w).const_mul _
      have hp : ContDiffAt ℝ 2 (M.pos f) x.2 :=
        ((hs f).contDiffAt (Ioo_mem_nhds hf.1 hf.2)).of_le
          (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
      obtain ⟨D, hD, hD'⟩ := exists_hasFDerivAt_smul_dlogForm hA hp (hz f hf)
      exact ⟨D, fun _ => ⟨hD, hD'⟩⟩
    · exact ⟨0, fun h => absurd h hf⟩
  choose D hD using key
  refine ⟨(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∑ f : Fin M.c, if M.Alive f x.2 then D f else 0,
    ?_, fun u v => ?_⟩
  · have h1 : HasFDerivAt (fun y : ℂ × ℝ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∑ f : Fin M.c, if M.Alive f x.2 then (M.dir f * Θ f y.2 w) • M.dlogForm f y else 0)
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∑ f : Fin M.c, if M.Alive f x.2 then D f else 0)
        x := by
      refine HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum fun f _ => ?_) _
      split_ifs with hf
      · exact (hD f hf).1
      · exact hasFDerivAt_const _ _
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto x).eventually (M.eventually_alive_iff ht)] with y hy
    simp only [connection, hy]
  · simp only [smul_apply, sum_apply, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · exact (hD f hf).2 u v
    · simp

/-- The connection form of a solution of the Wirtinger–KZ system is differentiable at every point
whose height is not an end of the interval of heights of any edge and whose position is not on an
edge. -/
theorem differentiableAt_connection
    (hs : ∀ e, ContDiffOn ℝ ∞ (M.pos e) (Ioo (M.lo e) (M.hi e)))
    {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} (hΘ : M.IsWirtingerKZ Θ) (w : List (Fin m))
    {x : ℂ × ℝ} (ht : ∀ f, x.2 ≠ M.lo f ∧ x.2 ≠ M.hi f)
    (hz : ∀ f, M.Alive f x.2 → x.1 ≠ M.pos f x.2) :
    DifferentiableAt ℝ (M.connection Θ w) x :=
  let ⟨_, hD, _⟩ := M.exists_hasFDerivAt_connection hs hΘ w ht hz
  hD.differentiableAt

/-- **Flatness of the connection of a Wirtinger–KZ family.**  Let `Θ` solve the Wirtinger–KZ
system of a string picture whose positions are smooth and distinct.  At every point `x` whose
height is not an end of the interval of heights of any edge and whose position is not on an edge,
the connection form `θ` of `Θ` satisfies `dθ + θ ∧ θ = 0`: for every word `w` and all vectors
`u`, `v`, the antisymmetric part of the derivative of the coefficient of `w`, evaluated at
`(u, v)`, plus the sum over the ways of cutting `w` in two of the products of the coefficients,
antisymmetrized in `u` and `v`, vanishes. -/
theorem connection_flat
    (hs : ∀ e, ContDiffOn ℝ ∞ (M.pos e) (Ioo (M.lo e) (M.hi e)))
    (hne : ∀ e f t, e ≠ f → M.Alive e t → M.Alive f t → M.pos e t ≠ M.pos f t)
    {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} (hΘ : M.IsWirtingerKZ Θ) (w : List (Fin m))
    {x : ℂ × ℝ} (ht : ∀ f, x.2 ≠ M.lo f ∧ x.2 ≠ M.hi f)
    (hz : ∀ f, M.Alive f x.2 → x.1 ≠ M.pos f x.2) (u v : ℂ × ℝ) :
    fderiv ℝ (M.connection Θ w) x u v - fderiv ℝ (M.connection Θ w) x v u +
      ∑ i ∈ Finset.range (w.length + 1),
        (M.connection Θ (w.take i) x u * M.connection Θ (w.drop i) x v -
          M.connection Θ (w.take i) x v * M.connection Θ (w.drop i) x u) = 0 := by
  classical
  obtain ⟨D, hD, hDa⟩ := M.exists_hasFDerivAt_connection hs hΘ w ht hz
  rw [hD.fderiv, hDa]
  obtain ⟨z, t⟩ := x
  simp only at ht hz ⊢
  set c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ with hc
  set a : Fin M.c → ℂ := fun f => if M.Alive f t then
    M.dir f * ((u.1 - deriv (M.pos f) t * u.2) / (z - M.pos f t)) else 0 with ha
  set b : Fin M.c → ℂ := fun f => if M.Alive f t then
    M.dir f * ((v.1 - deriv (M.pos f) t * v.2) / (z - M.pos f t)) else 0 with hb
  have hu : ∀ w' : List (Fin m), M.connection Θ w' (z, t) u = c * ∑ f, a f * Θ f t w' := by
    intro w'
    rw [connection_apply]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [ha]
    split_ifs
    · ring
    · simp
  have hv : ∀ w' : List (Fin m), M.connection Θ w' (z, t) v = c * ∑ f, b f * Θ f t w' := by
    intro w'
    rw [connection_apply]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [hb]
    split_ifs
    · ring
    · simp
  have hquad : ∑ i ∈ Finset.range (w.length + 1),
      (M.connection Θ (w.take i) (z, t) u * M.connection Θ (w.drop i) (z, t) v -
        M.connection Θ (w.take i) (z, t) v * M.connection Θ (w.drop i) (z, t) u) =
      c * (c * ∑ f, ∑ g, a f * b g * wordBracket (Θ f t) (Θ g t) w) := by
    have h1 := sum_mul_sum_eq_wordMul a b (fun f => Θ f t) w
    have h2 := sum_mul_sum_eq_wordMul b a (fun f => Θ f t) w
    rw [Finset.sum_comm] at h2
    calc ∑ i ∈ Finset.range (w.length + 1),
          (M.connection Θ (w.take i) (z, t) u * M.connection Θ (w.drop i) (z, t) v -
            M.connection Θ (w.take i) (z, t) v * M.connection Θ (w.drop i) (z, t) u)
        = c * (c * (∑ i ∈ Finset.range (w.length + 1),
            (∑ f, a f * Θ f t (w.take i)) * (∑ g, b g * Θ g t (w.drop i)) -
          ∑ i ∈ Finset.range (w.length + 1),
            (∑ f, b f * Θ f t (w.take i)) * (∑ g, a g * Θ g t (w.drop i)))) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hu, hv, hu, hv]
          ring
      _ = c * (c * ∑ f, ∑ g, a f * b g * wordBracket (Θ f t) (Θ g t) w) := by
          rw [h1, h2, ← Finset.sum_sub_distrib]
          congr 2
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [wordBracket]
          ring
  rw [hquad]
  set A : ℂ := u.2 * v.1 - v.2 * u.1 with hA
  set K : Fin M.c → Fin M.c → ℂ := fun f g =>
    (if M.Alive f t ∧ M.Alive g t ∧ g ≠ f then
        M.dir f * M.dir g * M.form (f, g) t * (A / (z - M.pos f t)) else 0) *
      wordBracket (Θ f t) (Θ g t) w + a f * b g * wordBracket (Θ f t) (Θ g t) w with hK
  have hkz : ∑ f, (if M.Alive f t then
        M.dir f * M.kzRate Θ f t w * A / (z - M.pos f t) else 0) =
      c * ∑ f, ∑ g, (if M.Alive f t ∧ M.Alive g t ∧ g ≠ f then
        M.dir f * M.dir g * M.form (f, g) t * (A / (z - M.pos f t)) else 0) *
      wordBracket (Θ f t) (Θ g t) w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : M.Alive f t
    · rw [if_pos hf, kzRate, ← hc,
        show M.dir f * (c * ∑ g, if g ≠ f ∧ M.Alive g t then
            M.dir g * M.form (f, g) t * wordBracket (Θ f t) (Θ g t) w else 0) * A /
            (z - M.pos f t) = c * ((∑ g, if g ≠ f ∧ M.Alive g t then
            M.dir g * M.form (f, g) t * wordBracket (Θ f t) (Θ g t) w else 0) *
            (M.dir f * A / (z - M.pos f t))) by ring, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : g ≠ f ∧ M.Alive g t
      · rw [if_pos hg, if_pos ⟨hf, hg.2, hg.1⟩]
        ring
      · rw [if_neg hg, if_neg (fun h => hg ⟨h.2.2, h.2.1⟩)]
        ring
    · rw [if_neg hf]
      simp [hf]
  have hsum : c * ∑ f, (if M.Alive f t then
        M.dir f * M.kzRate Θ f t w * A / (z - M.pos f t) else 0) +
      c * (c * ∑ f, ∑ g, a f * b g * wordBracket (Θ f t) (Θ g t) w) =
      c * (c * ∑ f, ∑ g, K f g) := by
    rw [hkz, ← mul_add, ← mul_add, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_add_distrib]
  rw [hsum, sum_sum_eq_zero_of_antisymm K, mul_zero, mul_zero]
  intro f g
  have hB : wordBracket (Θ g t) (Θ f t) w = - wordBracket (Θ f t) (Θ g t) w := by
    simp [wordBracket]
  rcases eq_or_ne f g with rfl | hfg
  · have : wordBracket (Θ f t) (Θ f t) w = 0 := by simp [wordBracket]
    simp [hK, this]
  · by_cases hf : M.Alive f t
    · by_cases hg : M.Alive g t
      · have h1 : z - M.pos f t ≠ 0 := sub_ne_zero.mpr (hz f hf)
        have h2 : z - M.pos g t ≠ 0 := sub_ne_zero.mpr (hz g hg)
        have h3 : M.pos f t - M.pos g t ≠ 0 := sub_ne_zero.mpr (hne f g t hfg hf hg)
        have h4 : M.pos g t - M.pos f t ≠ 0 := sub_ne_zero.mpr (hne g f t hfg.symm hg hf)
        simp only [hK, ha, hb, if_pos hf, if_pos hg, hB, Picture.form,
          if_pos (⟨hf, hg, hfg.symm⟩ : M.Alive f t ∧ M.Alive g t ∧ g ≠ f),
          if_pos (⟨hg, hf, hfg⟩ : M.Alive g t ∧ M.Alive f t ∧ f ≠ g)]
        field_simp
        ring
      · simp [hK, ha, hb, hf, hg]
    · simp [hK, ha, hb, hf]

end StringPicture

end Milnor

end Kontsevich

end
