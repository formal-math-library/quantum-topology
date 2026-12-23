/-
Obstructions on the ends of a bordism which cylinder functions do not see.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndLines
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.SimpleTimes

/-!
# Hidden obstructions on ends

Ends of bordisms with the same slice carry a perturbation of the slice that is switched on between
two times.  An obstruction to a solution is hidden if it is orthogonal to all cylinder functions on
the slice which vanish near critical connections and are switched on in the same way.  At a time
whose gauge class comes at no other time a hidden obstruction is a multiple of the velocity of the
solution.

## Main definitions

* `FurtherProofs.Orbifold.IsEndCutoff`: functions which switch a perturbation on.
* `FurtherProofs.Orbifold.SliceTerm.IsHiddenOnEnds`: hidden obstructions.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsHiddenOnEnds.exists_smul_eq`: the multiple.
* `FurtherProofs.Orbifold.SliceTerm.IsHiddenOnEnds.deriv_eq_zero`: its factor.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Functions which are zero up to the time `1 / 2`, then grow, and are one from the time `1` on. -/
structure IsEndCutoff (φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  eq_zero (t : ℝ) : t ≤ 1 / 2 → φ t = 0
  eq_one (t : ℝ) : 1 ≤ t → φ t = 1
  strictMonoOn : StrictMonoOn φ (Icc (1 / 2) 1)

theorem IsEndCutoff.abs_le {φ : ℝ → ℝ} (h : IsEndCutoff φ) (t : ℝ) : |φ t| ≤ 1 := by
  rcases le_total t (1 / 2) with h1 | h1
  · simp [h.eq_zero t h1]
  rcases le_total 1 t with h2 | h2
  · simp [h.eq_one t h2]
  have h3 := h.strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨h1, h2⟩ h1
  have h4 := h.strictMonoOn.monotoneOn ⟨h1, h2⟩ ⟨by norm_num, le_rfl⟩ h2
  rw [h.eq_zero _ le_rfl] at h3
  rw [h.eq_one _ le_rfl] at h4
  exact _root_.abs_le.2 ⟨by linarith, h4⟩

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X]
  [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U} {S : SliceTerm F} {κ : Type*} [Fintype κ] {φ : ℝ → ℝ}
  {ε : κ → ℝ} {a w : κ → ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {b : κ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}

variable (S e A₀) in
/-- **Obstructions on ends which cylinder functions do not see.**  On each end the path `a k` runs
to the critical connection `b k`, against the gradient of the Chern-Simons function with `φ` times
the perturbation.  The forms `w k` solve the adjoint of the linearised equation and are small at
some late times, and no cylinder function which vanishes near the critical connections in `Γ` sees
them. -/
structure SliceTerm.IsHiddenOnEnds (φ : ℝ → ℝ) (ε : κ → ℝ)
    (a w : κ → ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (b : κ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) : Prop where
  isEndCutoff : IsEndCutoff φ
  sign_mul_self (k : κ) : ε k * ε k = 1
  injective : Function.Injective ε
  isEndLine (k : κ) : S.IsEndLine φ (ε k) (a k) (b k)
  isConnectionPath (k : κ) : F.IsConnectionPath (w k)
  hasDerivAt (k : κ) (t : ℝ) (x : X) : 1 / 4 < ε k * t →
    HasDerivAt (fun s => w k s x) (WithLp.toLp 2 fun i =>
      F.covExtDeriv (a k t) (w k t) (i + 1) (i + 2) x +
        φ (ε k * t) • S.deriv (a k t) (w k t) x i) t
  covDivergence_eq_zero (k : κ) (t : ℝ) : 1 / 4 < ε k * t → F.covDivergence (a k t) (w k t) = 0
  exists_integral_le (k : κ) (R : ℝ) : ∃ t, R ≤ ε k * t ∧ ∫ x, ‖w k t x‖ ^ 2 ∂T.volume ≤ 1
  eq_zero_of_covForm (k : κ) (t : ℝ) : 1 / 4 < ε k * t → ∀ f, F.IsSmooth f →
    (∀ x, (f x).re = 0) → F.covForm (a k t) f = 0 → f = 0
  finite : Γ.Finite
  mem (k : κ) : b k ∈ Γ
  isCritical : ∀ γ ∈ Γ, S.IsCritical γ
  sum_integral_eq_zero (D : CylinderData U) : (∀ γ ∈ Γ, ∃ η > 0, ∀ b, F.IsConnection b →
    (∀ x, ‖b x - γ x‖ ≤ η) → D.eval e (A₀ + onPart U b) = 0) → ∑ k, ∫ t, deriv (fun s : ℝ =>
      D.eval e (A₀ + onPart U (a k t) + s • onPart U (φ (ε k * t) • w k t))) 0 = 0

namespace SliceTerm.IsHiddenOnEnds

variable (h : S.IsHiddenOnEnds e A₀ φ ε a w b Γ)
include h

omit [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The forms on the ends as forms for all times. -/
theorem isHidden : F.IsHidden e A₀ a (fun k t => φ (ε k * t) • w k t)
    (fun k => {t | 1 / 2 ≤ ε k * t}) b Γ where
  isConnectionPath k := (h.isEndLine k).isConnectionPath
  isConnectionPath_form k := by
    refine ⟨(h.isConnectionPath k).isSmooth.smul (h.isEndCutoff.contDiff.contMDiff.comp
      (contMDiff_const.mul contMDiff_fst)), fun t x i => ?_⟩
    simp [(h.isConnectionPath k).re_eq_zero]
  isClosed k := isClosed_le continuous_const (continuous_const.mul continuous_id)
  eq_zero k t ht := by
    rw [h.isEndCutoff.eq_zero _ (not_le.1 ht).le, zero_smul]
  mem := h.mem
  exists_norm_sub_le k η hη := by
    obtain ⟨R, hR⟩ := (h.isEndLine k).exists_norm_sub_le η hη
    refine ⟨R, fun t ht hRt x => hR t (hRt.trans_eq ?_) x⟩
    have h1 : |ε k| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq, h.sign_mul_self, one_pow]
    have h2 : (0 : ℝ) ≤ ε k * t := le_trans (by norm_num) ht
    rw [← abs_of_nonneg h2, abs_mul, h1, one_mul]
  finite := h.finite
  isConnection γ hγ := (h.isCritical γ hγ).1
  sum_integral_eq_zero D hD := h.sum_integral_eq_zero D hD

omit [ConnectedSpace X] in
/-- The velocity is coclosed. -/
theorem covDivergence_velocity {k : κ} {t : ℝ} (ht : 1 / 2 < ε k * t) :
    F.covDivergence (a k t) (pathVelocity (a k) t) = 0 := funext fun x => by
  have h1 : pathVelocity (a k) t = (-1 : ℝ) • (φ (ε k * t) • S).gradient (a k t) :=
    funext fun x => by
    rw [(h.isEndLine k).velocity_eq t x (lt_trans (by norm_num) ht), Pi.smul_apply, neg_one_smul]
  have h2 := (h.isEndLine k).isConnectionPath.isConnection t
  rw [h1]
  refine (QuaternionBundle.covDivergence_smul (A := a k t)
    (((φ (ε k * t) • S).isConnection_gradient h2).1.isDiffAt x) (-1)).trans ?_
  exact (congrArg (-1 • ·) ((φ (ε k * t) • S).divergence_gradient h2 x)).trans (smul_zero _)

omit [CompactSpace X] [ConnectedSpace X] [T2Space X] h in
/-- Connections which are not critical are not equivalent to critical ones. -/
private theorem not_isGaugeEquivalent {c d : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h1 : S.gradient c ≠ 0) (hd : S.IsCritical d) : ¬F.IsGaugeEquivalent c d := fun h2 => by
  obtain ⟨u, hu, hu'⟩ := h2.symm
  exact h1 (funext fun x => (S.isCritical_iff.1 (hu' ▸ hd.gaugeTransform hu)).2 x)

omit [CompactSpace X] [ConnectedSpace X] [T2Space X] h in
private theorem mem_nhds_of_lt {r E t : ℝ} (ht : r < E * t) : {t | r ≤ E * t} ∈ 𝓝 t :=
  mem_of_superset ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds ht)
    fun s (hs : r < E * s) => hs.le

variable (hU : F.IsPart e A₀) {k : κ} {t : ℝ} (ht : 1 / 2 < ε k * t)
  (h1 : S.gradient (a k t) ≠ 0)
  (h3 : ∀ l, ∀ s, 1 / 2 ≤ ε l * s → (l = k → s ≠ t) → ¬F.IsGaugeEquivalent (a k t) (a l s))
include hU ht h1 h3

/-- **The forms at a simple time** are multiples of the velocity. -/
theorem exists_smul_eq (h2 : pathVelocity (a k) t ≠ 0) :
    ∃ r : ℝ, φ (ε k * t) • w k t = r • pathVelocity (a k) t := by
  have h5 : 1 / 4 < ε k * t := lt_trans (by norm_num) ht
  refine hU.exists_eq_smul_velocity h.isHidden
    (fun γ hγ => not_isGaugeEquivalent h1 (h.isCritical γ hγ))
    (fun l => not_isGaugeEquivalent h1 (h.isEndLine l).isCritical) (h.eq_zero_of_covForm k t h5) h3
    (mem_nhds_of_lt ht) h2 (h.covDivergence_velocity ht) (funext fun x => ?_)
  refine (QuaternionBundle.covDivergence_smul (A := a k t)
    (((h.isConnectionPath k).isConnection t).1.isDiffAt x) (φ (ε k * t))).trans ?_
  rw [h.covDivergence_eq_zero k t h5, Pi.zero_apply, smul_zero]

/-- **The factor at a simple time** is constant to first order. -/
theorem deriv_eq_zero {r : ℝ → ℝ} (hr : ContDiffAt ℝ 1 r t)
    (h2 : ∀ᶠ s in 𝓝 t, φ (ε k * s) • w k s = r s • pathVelocity (a k) s) : deriv r t = 0 :=
  hU.deriv_eq_zero_of_eq_smul_velocity h.isHidden
    (fun γ hγ => not_isGaugeEquivalent h1 (h.isCritical γ hγ))
    (fun l => not_isGaugeEquivalent h1 (h.isEndLine l).isCritical)
    (h.eq_zero_of_covForm k t (lt_trans (by norm_num) ht)) h3 (mem_nhds_of_lt ht) hr h2

end SliceTerm.IsHiddenOnEnds

end FurtherProofs.Orbifold
