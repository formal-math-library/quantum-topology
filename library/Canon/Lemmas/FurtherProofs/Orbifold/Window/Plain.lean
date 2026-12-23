/-
Multiples of the velocity of a path of connections, where no perturbation acts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Velocity
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Basic

/-!
# Where no perturbation acts

On an open set a path of connections moves by its curvature, and a path of one-forms by its
covariant curl.  The product of the forms with the weight of a window is a constant multiple of the
velocity.  Then the forms are zero there: the velocity solves an equation without the forms, of
which the weight is no solution.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath.hasDerivAt_covExtDeriv`: the
  derivative of the covariant exterior derivative along a path.
* `FurtherProofs.Orbifold.IsWindow.eq_zero_of_smul_eq`: the forms are zero.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N]

section Path

variable {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
  {a w : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The derivative of a path of connections at a point. -/
private theorem hasDerivAt_path (ha : F.IsConnectionPath a) (t : ℝ) (x : N) (i : Fin n) :
    HasDerivAt (fun s => a s x i) (pathVelocity a t x i) t :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt t
    (MetricBundle.hasDerivAt_cylinder (ha.isSmooth.isDiffAt (t, x))).differentiableAt.hasDerivAt

/-- **The derivative of the covariant exterior derivative** along a path of connections. -/
theorem QuaternionBundle.IsConnectionPath.hasDerivAt_covExtDeriv [I.Boundaryless]
    (ha : F.IsConnectionPath a) (hw : F.IsConnectionPath w) (i j : Fin n) (t : ℝ) (x : N) :
    HasDerivAt (fun s => F.covExtDeriv (a s) (w s) i j x)
      (F.covExtDeriv (a t) (pathVelocity w t) i j x + ⁅pathVelocity a t x i, w t x j⁆ -
        ⁅pathVelocity a t x j, w t x i⁆) t := by
  have h1 (i j : Fin n) : HasDerivAt (fun s => F.forms.deriv i (w s) x j)
      (F.forms.deriv i (pathVelocity w t) x j) t := (PiLp.proj (𝕜 := ℝ) 2
    (fun _ : Fin n => ℍ[ℝ]) j).hasFDerivAt.comp_hasDerivAt t (hw.isSmooth.hasDerivAt_deriv i t x)
  have h2 := hasDerivAt_path ha t x
  have h3 := hasDerivAt_path hw t x
  simp only [QuaternionBundle.covExtDeriv, Ring.lie_def, MetricBundle.extDeriv]
  refine ((((h1 i j).sub (h1 j i)).add (((h2 i).mul (h3 j)).sub ((h3 j).mul (h2 i)))).sub
    (((h2 j).mul (h3 i)).sub ((h3 i).mul (h2 j)))).congr_deriv ?_
  abel

end Path

variable {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {a w : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {J : Set ℝ} {O : Set N} {t : ℝ} {x : N}

/-- The covariant exterior derivative of a multiple of a form, on an open set. -/
private theorem covExtDeriv_eq_smul {A b b' : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : F.forms.IsSmooth b) (hO : IsOpen O) {c : ℝ} (h : ∀ x ∈ O, b' x = c • b x) (i j : Fin 3)
    (hx : x ∈ O) : F.covExtDeriv A b' i j x = c • F.covExtDeriv A b i j x := by
  have h1 : b' =ᶠ[𝓝 x] c • b := by filter_upwards [hO.mem_nhds hx] with y hy using h y hy
  rw [← QuaternionBundle.covExtDeriv_smul (hb.isDiffAt x), QuaternionBundle.covExtDeriv,
    QuaternionBundle.covExtDeriv, MetricBundle.extDeriv, MetricBundle.extDeriv,
    MetricBundle.deriv_congr_of_eventuallyEq h1, MetricBundle.deriv_congr_of_eventuallyEq h1,
    h1.eq_of_nhds]

variable [I.Boundaryless]

/-- The second derivative of a path which moves by its curvature. -/
private theorem velocity_velocity (ha : F.IsConnectionPath a) (hJ : IsOpen J)
    (hv : ∀ t ∈ J, ∀ x ∈ O, ∀ i, pathVelocity a t x i = -F.curvature (a t) (i + 1) (i + 2) x)
    (ht : t ∈ J) (hx : x ∈ O) (i : Fin 3) : pathVelocity (pathVelocity a) t x i =
      -F.covExtDeriv (a t) (pathVelocity a t) (i + 1) (i + 2) x := by
  refine (hasDerivAt_path ha.velocity t x i).unique
    ((ha.hasDerivAt_curvature (i + 1) (i + 2) t x).neg.congr_of_eventuallyEq ?_)
  filter_upwards [hJ.mem_nhds ht] with s hs using hv s hs x hx i

/-- A path which moves by its curvature, and whose second derivative is a multiple of the first.
The factor solves a differential equation where the path moves. -/
private theorem smul_velocity_eq_zero (ha : F.IsConnectionPath a) (hJ : IsOpen J) (hO : IsOpen O)
    (hv : ∀ t ∈ J, ∀ x ∈ O, ∀ i, pathVelocity a t x i = -F.curvature (a t) (i + 1) (i + 2) x)
    {β : ℝ → ℝ} (hβ : ContDiffOn ℝ ∞ β J)
    (h : ∀ t ∈ J, ∀ x ∈ O, pathVelocity (pathVelocity a) t x = β t • pathVelocity a t x)
    (ht : t ∈ J) (hx : x ∈ O) :
    (deriv (deriv β) t - β t * deriv β t) • pathVelocity a t x = 0 := by
  -- the brackets of the components of the velocity
  have h1 (s : ℝ) (hs : s ∈ J) (i : Fin 3) :
      2 * (pathVelocity a s x (i + 1) * pathVelocity a s x (i + 2) -
        pathVelocity a s x (i + 2) * pathVelocity a s x (i + 1)) =
          -(deriv β s • pathVelocity a s x i) := by
    have h2 := (ha.hasDerivAt_covExtDeriv ha.velocity (i + 1) (i + 2) s
      x).neg.congr_of_eventuallyEq (f₁ := fun s => pathVelocity (pathVelocity a) s x i) (by
        filter_upwards [hJ.mem_nhds hs] with r hr using velocity_velocity ha hJ hv hr hx i)
    have h3 := h2.unique ((((hβ.contDiffAt (hJ.mem_nhds hs)).differentiableAt
      (by simp)).hasDerivAt.smul (hasDerivAt_path ha.velocity s x i)).congr_of_eventuallyEq (by
        filter_upwards [hJ.mem_nhds hs] with r hr using congrArg (fun v => v.ofLp i) (h r hr x hx)))
    rw [covExtDeriv_eq_smul (ha.velocity.isConnection s).1 hO (h s hs) _ _ hx,
      ← neg_neg (F.covExtDeriv _ _ _ _ x), ← velocity_velocity ha hJ hv hs hx i, Ring.lie_def,
      Ring.lie_def, smul_neg] at h3
    linear_combination (norm := (simp only [two_mul]; module)) -h3
  -- the derivative of this equation
  have h2 : HasDerivAt (deriv β) (deriv (deriv β) t) t :=
    (((hβ.deriv_of_isOpen (m := 1) hJ (by norm_cast)).contDiffAt (hJ.mem_nhds ht)).differentiableAt
      (by simp)).hasDerivAt
  have h3 (i : Fin 3) := hasDerivAt_path ha.velocity t x i
  have h4 (i : Fin 3) : pathVelocity (pathVelocity a) t x i = β t • pathVelocity a t x i :=
    congrArg (fun v => v.ofLp i) (h t ht x hx)
  ext1 i
  have h5 := ((((h3 (i + 1)).mul (h3 (i + 2))).sub ((h3 (i + 2)).mul (h3 (i + 1)))).const_mul
    2).unique ((h2.smul (h3 i)).neg.congr_of_eventuallyEq (by
      filter_upwards [hJ.mem_nhds ht] with s hs using h1 s hs i))
  simp only [h4, smul_mul_assoc, mul_smul_comm] at h5
  show (deriv (deriv β) t - β t * deriv β t) • pathVelocity a t x i = 0
  linear_combination (norm := (simp only [two_mul]; module)) h5 - (2 * β t) • h1 t ht i

/-- **Solutions of the adjoint equation which are multiples of the velocity** in a window vanish on
the open sets where no perturbation acts. -/
theorem IsWindow.eq_zero_of_smul_eq {L : ℝ} {b : ℝ → ℝ} (hb : IsWindow L b)
    (ha : F.IsConnectionPath a) (hJ : IsOpen J) (hJL : J ⊆ Ioo 0 L) (hO : IsOpen O)
    (hv : ∀ t ∈ J, ∀ x ∈ O, ∀ i, pathVelocity a t x i = -F.curvature (a t) (i + 1) (i + 2) x)
    (hd : ∀ t ∈ J, ∀ x ∈ O, HasDerivAt (fun s => w s x) (WithLp.toLp 2 fun i =>
      F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x) t) {c : ℝ}
    (h : ∀ t ∈ J, ∀ x ∈ O, b t • w t x = c • pathVelocity a t x) :
    ∀ t ∈ J, ∀ x ∈ O, w t x = 0 := by
  have h0 (t : ℝ) (ht : t ∈ J) : b t ≠ 0 := (hb.pos t (hJL ht)).ne'
  have h1 (t : ℝ) (ht : t ∈ J) (x : N) (hx : x ∈ O) : w t x = (c / b t) • pathVelocity a t x := by
    rw [div_eq_inv_mul, mul_smul, ← h t ht x hx, inv_smul_smul₀ (h0 t ht)]
  obtain rfl | hc := eq_or_ne c 0
  · exact fun t ht x hx => (h1 t ht x hx).trans (by rw [zero_div, zero_smul])
  -- the two equations give the second derivative of the path
  have h2 (t : ℝ) (ht : t ∈ J) (x : N) (hx : x ∈ O) :
      pathVelocity (pathVelocity a) t x = (logDeriv b t / 2) • pathVelocity a t x := by
    ext1 i
    have h3 : HasDerivAt (fun s => w s x i) (F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x) t :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt t (hd t ht x hx)
    have h4 : F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x =
        (c / b t) • pathVelocity (pathVelocity a) t x i +
          ((0 * b t - c * deriv b t) / b t ^ 2) • pathVelocity a t x i :=
      h3.unique ((((hasDerivAt_const t c).div (hb.contDiff.differentiable (by simp) t).hasDerivAt
        (h0 t ht)).smul (hasDerivAt_path ha.velocity t x i)).congr_of_eventuallyEq (by
          filter_upwards [hJ.mem_nhds ht] with s hs
            using congrArg (fun v => v.ofLp i) (h1 s hs x hx)))
    rw [covExtDeriv_eq_smul (ha.velocity.isConnection t).1 hO (h1 t ht) _ _ hx,
      ← neg_neg (F.covExtDeriv _ _ _ _ x), ← velocity_velocity ha hJ hv ht hx i] at h4
    refine smul_right_injective _ (div_ne_zero hc (h0 t ht)) ?_
    show (c / b t) • pathVelocity (pathVelocity a) t x i =
      (c / b t) • (deriv b t / b t / 2) • pathVelocity a t x i
    have h5 := h0 t ht
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (-1 / 2 : ℝ) • h4
  have h3 : ContDiffOn ℝ ∞ (fun t => logDeriv b t / 2) J :=
    ((hb.contDiff.deriv' (n := ∞)).contDiffOn.div hb.contDiff.contDiffOn h0).div_const 2
  have h4 : deriv (fun t => logDeriv b t / 2) = fun t => deriv (logDeriv b) t / 2 :=
    funext fun t => deriv_div_const _
  -- so the path does not move
  intro t ht x hx
  suffices h5 : pathVelocity a t x = 0 by rw [h1 t ht x hx, h5, smul_zero]
  by_contra h5
  obtain ⟨s, h6, h7, h8⟩ := ((hb.frequently_ne t (hJL ht)).and_eventually
    ((hJ.eventually_mem ht).and ((MetricBundle.hasDerivAt_cylinder
      (ha.velocity.isSmooth.isDiffAt (t, x))).continuousAt.eventually_ne h5))).exists
  have h9 := (smul_eq_zero.1 (smul_velocity_eq_zero ha hJ hO hv h3 h2 h7 hx)).resolve_right h8
  rw [h4, deriv_div_const] at h9
  exact h6 (by linear_combination 4 * h9)

end FurtherProofs.Orbifold
