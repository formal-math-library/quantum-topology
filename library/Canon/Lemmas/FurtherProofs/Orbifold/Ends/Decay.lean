/-
Exponential decay of gradient lines with little energy.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathDecay
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Gap
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.NearDecay

/-!
# Decay of gradient lines

The velocity of a gradient line of the perturbed Chern-Simons function runs against the extended
Hessian, which is symmetric.  If all critical connections are irreducible and non-degenerate, the
Hessian is bounded below along a slow line and varies slowly.  So the velocity of a line with little
energy falls exponentially off the ends of its interval, first in the mean and then at each point.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.velocityPath`: the velocity as a path of
  pairs.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.hasDerivAt_velocityPath`: its equation.
* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.sq_norm_velocityPath_le`: the decay in `L²`.
* `FurtherProofs.Orbifold.SliceTerm.exists_velocity_decay`: the decay at each point.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (consForm norm_headForm pathVelocity sq_norm_le_add_exp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

namespace SliceTerm

variable {S : SliceTerm F}

namespace IsFlowLine

variable {s : Set ℝ} {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsFlowLine s A) {t : ℝ}

/-- The velocity of a gradient line as a path of pairs. -/
def velocityPath : ℝ → SmoothSection F.imaginaryPairs :=
  h.isConnectionPath.velocity.isConnection_pathForm.isSmooth_pair.path

/-- **The velocity of a gradient line** solves the linearised equation. -/
theorem hasDerivAt_velocityPath (ht : s ∈ 𝓝 t) : HasDerivAt h.velocityPath
    (-S.hessian (h.isConnectionPath.isConnection t) (h.velocityPath t)) t := by
  have hv := h.isConnectionPath.velocity.isConnection_pathForm
  refine (hv.isSmooth_pair.hasDerivAt_path t).congr_deriv
    (eq_neg_of_add_eq_zero_left (DFunLike.ext _ _ fun x => Subtype.ext ?_))
  have h1 := (hv.consForm_deriv_add_hessian (h.isConnectionPath.isConnection t).1 (t, x)).trans
    (h.deformation_velocity ht x)
  refine (consForm 3 ℍ[ℝ]).injective ((congrArg (consForm 3 ℍ[ℝ]) (add_assoc _ _ _).symm).trans
    ((map_add (consForm 3 ℍ[ℝ]) _ _).trans ((congrArg (· + _) h1).trans ?_)))
  refine PiLp.ext (Fin.cases (add_zero 0) fun i => neg_add_cancel _)

omit [T2Space N] [CompactSpace N] in
/-- The norm of the velocity as a pair. -/
theorem norm_velocityPath_apply (t : ℝ) (x : N) : ‖h.velocityPath t x‖ = ‖pathVelocity A t x‖ :=
  (h.isConnectionPath.velocity.isConnection_pathForm.norm_pair (t, x)).trans
    (norm_headForm (pathVelocity A t x))

/-- **The decay in `L²`** of the velocity of a slow gradient line from both ends of an interval, if
the extended Hessian is bounded below along the line. -/
theorem sq_norm_velocityPath_le {a b c K m : ℝ} (hc : 0 < c) (hKm : 2 * (K * m) ≤ 3 * c ^ 2)
    (hab : Ioo a b ⊆ s) (hK : ∀ (A B) (hA : F.IsConnection A) (hB : F.IsConnection B) (ε : ℝ),
      (∀ x, ‖A x - B x‖ ≤ ε) → ∀ u, ‖S.hessian hA u - S.hessian hB u‖ ≤ K * ε * ‖u‖)
    (hm : ∀ t ∈ Ioo a b, ∀ x, ‖S.gradient (A t) x‖ ≤ m) (hgap : ∀ t ∈ Ioo a b, ∀ u,
      c * ‖u‖ ≤ ‖S.hessian (h.isConnectionPath.isConnection t) u‖) (ht : t ∈ Icc a b) :
    ‖h.velocityPath t‖ ^ 2 ≤ ‖h.velocityPath a‖ ^ 2 * Real.exp (-c * (t - a)) +
      ‖h.velocityPath b‖ ^ 2 * Real.exp (-c * (b - t)) := by
  have hv := h.isConnectionPath.velocity.isConnection_pathForm.isSmooth_pair
  refine sq_norm_le_add_exp (K := K * m)
    (H := fun t => S.hessian (h.isConnectionPath.isConnection t)) hc hc.le (by linarith)
    hv.hasDerivAt_path hv.cylinder_deriv_zero.hasDerivAt_path (fun t _ => S.isSymmetric_hessian _)
    (fun t ht => (hv.hasDerivAt_path t).unique
      (h.hasDerivAt_velocityPath (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hab)))
    (fun t ht => hgap t ht _) (fun t ht r hr => ?_) ht
  refine (hK _ _ _ _ (m * |r - t|) (fun x => ?_) _).trans_eq (by ring)
  exact (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (h.hasDerivAt u (hab hu) x).hasDerivWithinAt)
    (fun u hu => (norm_neg _).trans_le (hm u hu x)) ht hr

omit [T2Space N] in
/-- The square of the gradient over a slice. -/
theorem integral_sq_gradient_eq (ht : t ∈ s) :
    ∫ x, ‖S.gradient (A t) x‖ ^ 2 ∂T.volume = ‖h.velocityPath t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
  simp only [real_inner_self_eq_norm_sq, h.norm_velocityPath_apply, h.velocity_eq ht, norm_neg]

end IsFlowLine

variable (S) in
/-- **Gradient lines with little energy** slow down exponentially off the ends of the interval, if
all critical connections are irreducible and non-degenerate. -/
theorem exists_velocity_decay [ConnectedSpace N] (hS : S.IsRegular) : ∃ ε > 0, ∃ δ > 0, ∃ C > 0,
    ∀ (A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (a b e : ℝ), S.IsFlowLine (Ioo a b) A → 0 ≤ e →
      e ≤ ε → ∫ s in Ioo a b, ∫ x, ‖S.gradient (A s) x‖ ^ 2 ∂T.volume ≤ e ^ 2 →
        ∀ t ∈ Icc (a + 1) (b - 1), ∀ x,
          ‖S.gradient (A t) x‖ ≤ C * e * Real.exp (-δ * min (t - a) (b - t)) := by
  obtain ⟨δ, hδ, c, hc, hgap⟩ := S.exists_norm_le_hessian hS
  obtain ⟨ε, hε, C, hC, hslow⟩ := S.exists_velocity_le
  obtain ⟨K, hK0, hK⟩ := S.exists_norm_hessian_sub_le
  set V := √(T.volume.real univ)
  obtain ⟨η, hη, hηε, hηδ, hηK, hηV⟩ : ∃ η > 0, η ≤ ε ∧ C * η ≤ δ ∧
      2 * (K * (C * η)) ≤ 3 * c ^ 2 ∧ 2 * V * C * η ≤ ε := by
    have h1 (k r : ℝ) (hr : 0 < r) : ∀ᶠ η in 𝓝[>] (0 : ℝ), k * η ≤ r :=
      (((continuous_const_mul k).tendsto' 0 0 (mul_zero k)).eventually_le_const hr).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨η, ⟨h2, h3, h4, h5⟩, h6⟩ := ((h1 1 ε hε).and ((h1 C δ hδ).and
      ((h1 (2 * (K * C)) (3 * c ^ 2) (by positivity)).and (h1 (2 * V * C) ε hε)))).and
        self_mem_nhdsWithin |>.exists
    exact ⟨η, h6, by simpa using h2, h3, by linarith, h5⟩
  refine ⟨η, hη, c / 2, by positivity, C * Real.exp c * (1 + 2 * V * C), by positivity,
    fun A a b e h he heη hint t ht x => ?_⟩
  have hsub {s : ℝ} (hs : s ∈ Icc (a + 1) (b - 1)) : Ioo (s - 1) (s + 1) ⊆ Ioo a b :=
    Ioo_subset_Ioo (by linarith [hs.1]) (by linarith [hs.2])
  have hv (s : ℝ) (hs : s ∈ Icc (a + 1) (b - 1)) (x : N) : ‖S.gradient (A s) x‖ ≤ C * e := by
    refine hslow A s e (h.mono (hsub hs)) he (heη.trans hηε) ?_ s (by simp) x
    rw [(h.mono (hsub hs)).integral_gradient_eq measurableSet_Ioo]
    exact (h.integral_velocity_le (by linarith [hs.1]) (by linarith [hs.2])).trans hint
  set μ := min (t - a) (b - t)
  have h1 : C * Real.exp c * (1 + 2 * V * C) * e * Real.exp (-(c / 2) * μ) =
      (C * e + C * (2 * V * C * e)) * Real.exp (-(c / 2) * (μ - 2)) := by
    have h2 : Real.exp (-(c / 2) * (μ - 2)) = Real.exp c * Real.exp (-(c / 2) * μ) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h2]
    ring
  rw [h1]
  rcases le_or_gt μ 2 with hμ | hμ
  · refine ((hv t ht x).trans (le_add_of_nonneg_right (by positivity))).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_))
    nlinarith
  have hE : Real.exp (-(c / 2) * (μ - 2)) ^ 2 = Real.exp (-c * (μ - 2)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 (s : ℝ) (hs : s ∈ Ioo (t - 1) (t + 1)) :
      ∫ x, ‖S.gradient (A s) x‖ ^ 2 ∂T.volume ≤
        2 * (V * (C * e)) ^ 2 * Real.exp (-c * (μ - 2)) := by
    have h3 : μ ≤ t - a := min_le_left _ _
    have h4 : μ ≤ b - t := min_le_right _ _
    have hs1 : s ∈ Icc (a + 1) (b - 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h5 (r : ℝ) (hr : r ∈ Icc (a + 1) (b - 1)) : ‖h.velocityPath r‖ ≤ V * (C * e) :=
      SmoothSection.norm_le _ (by positivity) fun x => by
        rw [h.norm_velocityPath_apply, h.velocity_eq (hsub hr (by simp)), norm_neg]
        exact hv r hr x
    rw [h.integral_sq_gradient_eq (hsub hs1 (by simp))]
    refine (h.sq_norm_velocityPath_le (a := a + 1) (b := b - 1) (m := C * e) hc ?_
      (Ioo_subset_Ioo (by linarith) (by linarith)) hK (fun r hr => hv r (Ioo_subset_Icc_self hr))
        (fun r hr => hgap _ _ fun x => (hv r (Ioo_subset_Icc_self hr) x).trans ?_) hs1).trans ?_
    · refine le_trans ?_ hηK
      gcongr
    · refine le_trans ?_ hηδ
      gcongr
    · have h6 (r : ℝ) (hr : μ - 2 ≤ r) : Real.exp (-c * r) ≤ Real.exp (-c * (μ - 2)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hr (neg_nonpos.2 hc.le))
      rw [mul_assoc, two_mul]
      exact add_le_add
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h5 _ ⟨le_rfl, by linarith⟩) 2)
          (h6 _ (by linarith [hs.1])) (Real.exp_pos _).le (sq_nonneg _))
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h5 _ ⟨by linarith, le_rfl⟩) 2)
          (h6 _ (by linarith [hs.2])) (Real.exp_pos _).le (sq_nonneg _))
  refine (hslow A t (2 * V * C * e * Real.exp (-(c / 2) * (μ - 2))) (h.mono (hsub ht))
    (by positivity) ?_ ?_ t (by simp) x).trans ?_
  · refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by nlinarith))).trans
      (le_trans ?_ hηV)
    gcongr
  · have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioo_lt_top fun s hs =>
      (Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _)).trans_le (h2 s hs)
    refine (le_abs_self _).trans (h3.trans_eq ?_)
    rw [Real.volume_real_Ioo_of_le (by linarith), ← hE]
    ring
  · rw [← mul_assoc]
    gcongr
    exact le_add_of_nonneg_left (by positivity)

end SliceTerm

end FurtherProofs.Orbifold
