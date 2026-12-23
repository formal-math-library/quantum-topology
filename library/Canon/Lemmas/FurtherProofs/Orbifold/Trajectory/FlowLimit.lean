/-
Limits of gradient lines.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.NewtonStep
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.SectionLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.VelocityOrder

/-!
# Limits of gradient lines

A gradient line of the perturbed Chern-Simons function whose velocity decays exponentially tends to
a critical connection, and the difference decays exponentially with all its derivatives.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.exists_isCritical_expDecays`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module Filter

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ExpDecays pathVelocity tendsto_mul_exp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} [CompactSpace N] [T2Space N]

namespace SliceTerm

variable {S : SliceTerm F} {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a C δ ε : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [T2Space N] [I.Boundaryless] in
/-- The limit is a connection. -/
private theorem isConnection_of_expDecays (hδ : 0 < δ) (hA : F.IsConnectionPath A)
    (hX : F.forms.IsSmooth X) (h : ExpDecays δ fun s => ⨆ x, F.forms.cylinder.orderSize 0
      (fun p => A p.1 p.2 - X p.2) (ε * s, x)) : F.IsConnection X := by
  refine ⟨hX, fun x i => ?_⟩
  obtain ⟨C, -, hC⟩ := h.exists_norm_le (z := fun s x => A (ε * s) x - X x)
    (Eventually.of_forall fun s x => le_iSup
      (fun x => F.forms.cylinder.orderSize 0 (fun p => A p.1 p.2 - X p.2) (ε * s, x)) x)
  have h1 : Tendsto (fun s => A (ε * s) x - X x) atTop (𝓝 0) :=
    squeeze_zero_norm' (hC.mono fun s hs => hs x) (tendsto_mul_exp hδ C)
  have h2 := ((PiLp.continuous_ofLp 2 fun _ : Fin 3 => ℍ[ℝ]).tendsto 0).comp h1
  have h3 := (Quaternion.continuous_re.tendsto _).comp (tendsto_pi_nhds.1 h2 i)
  simpa [Function.comp_def, hA.re_eq_zero] using h3

/-- The components of one-forms converge. -/
private theorem tendsto_apply {V : Type*} [NormedAddCommGroup V] {n : ℕ}
    {z : ℝ → PiLp 2 fun _ : Fin n => V} (h : Tendsto z atTop (𝓝 0)) (i : Fin n) :
    Tendsto (fun s => z s i) atTop (𝓝 0) :=
  tendsto_pi_nhds.1 (((PiLp.continuous_ofLp 2 fun _ : Fin n => V).tendsto 0).comp h) i

omit [T2Space N] in
/-- The limit is critical if the gradient tends to zero. -/
private theorem isCritical_of_expDecays (hδ : 0 < δ) (hA : F.IsConnectionPath A)
    (hX : F.IsConnection X) (h : ExpDecays δ fun s => ⨆ x, F.forms.cylinder.orderSize 1
      (fun p => A p.1 p.2 - X p.2) (ε * s, x))
    (hS : ∀ x, Tendsto (fun s => S.gradient (A (ε * s)) x) atTop (𝓝 0)) : S.IsCritical X := by
  refine S.isCritical_iff.2 ⟨hX, fun x => PiLp.ext fun i => ?_⟩
  have ha (s : ℝ) : F.IsConnection fun x => A (ε * s) x - X x :=
    ⟨(hA.isConnection _).1.sub hX.1, fun x i => by
      rw [PiLp.sub_apply, Quaternion.re_sub, hA.re_eq_zero, hX.2, sub_zero]⟩
  set f : ℝ × N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun p => A p.1 p.2 - X p.2
  have hf : F.forms.cylinder.IsSmooth f := hA.isSmooth.sub hX.1.comp_snd
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_le (z := fun s x => A (ε * s) x - X x)
    (Eventually.of_forall fun s x => (F.forms.cylinder.enorm_le_orderSize 1 f (ε * s, x)).trans
      (le_iSup (fun x => F.forms.cylinder.orderSize 1 f (ε * s, x)) x))
  obtain ⟨C', -, hC'⟩ := h.exists_norm_le (z := fun s x => F.forms.cylinder.gradient f (ε * s, x))
    (Eventually.of_forall fun s x => (le_add_self.trans
      (le_iSup (fun x => F.forms.cylinder.orderSize 1 f (ε * s, x)) x)))
  have h1 (i : Fin 3) : Tendsto (fun s => A (ε * s) x i - X x i) atTop (𝓝 0) :=
    tendsto_apply (squeeze_zero_norm' (hC.mono fun s hs => hs x) (tendsto_mul_exp hδ C)) i
  have h2 (i j : Fin 3) : Tendsto (fun s => F.forms.deriv i (fun y => A (ε * s) y - X y) x j) atTop
      (𝓝 0) := by
    have h3 := tendsto_apply (tendsto_apply (squeeze_zero_norm' (hC'.mono fun s hs => hs x)
      (tendsto_mul_exp hδ C')) i.succ) j
    exact h3.congr fun s => congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v j)
      (MetricBundle.cylinder_deriv_succ (hf.isDiffAt (ε * s, x)) i)
  -- the gradient is linear up to the second order
  obtain ⟨K, -, hK⟩ := S.exists_norm_gradient_add_le
  have h3 : Tendsto (fun s => S.gradient (A (ε * s)) x - S.gradient X x -
      (S.hessian hX (formPair (ha s)) x).1.snd) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => K * (C * Real.exp (-δ * s)) ^ 2)
      (hC.mono fun s hs => ?_) (by simpa using ((tendsto_mul_exp hδ C).pow 2).const_mul K)
    have h4 := hK X _ hX (ha s) _ hs x
    rwa [show X + (fun x => A (ε * s) x - X x) = A (ε * s) from
      funext fun x => add_sub_cancel _ _] at h4
  have h4 : Tendsto (fun s => S.deriv X (fun x => A (ε * s) x - X x) x) atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun s => S.bound * (C * Real.exp (-δ * s)))
      (hC.mono fun s hs => S.norm_deriv_le hX (ha s) hs x)
      (by simpa using (tendsto_mul_exp hδ C).const_mul (S.bound : ℝ))
  have h5 : Tendsto (fun s => (S.hessian hX (formPair (ha s)) x).1.snd i) atTop (𝓝 0) := by
    simp only [hessian_formPair_snd, QuaternionBundle.covExtDeriv, MetricBundle.extDeriv,
      Ring.lie_def]
    have h6 (j k : Fin 3) : Tendsto (fun s => X x j * (A (ε * s) x k - X x k) -
        (A (ε * s) x k - X x k) * X x j) atTop (𝓝 0) := by
      simpa using ((h1 k).const_mul (X x j)).sub ((h1 k).mul_const (X x j))
    simpa using ((((h2 (i + 1) (i + 2)).sub (h2 (i + 2) (i + 1))).add (h6 (i + 1) (i + 2))).sub
      (h6 (i + 2) (i + 1))).add (tendsto_apply h4 i)
  have h6 := ((tendsto_apply (hS x) i).sub (tendsto_apply h3 i)).sub h5
  have h7 (s : ℝ) : S.gradient (A (ε * s)) x i - (S.gradient (A (ε * s)) x - S.gradient X x -
      (S.hessian hX (formPair (ha s)) x).1.snd) i - (S.hessian hX (formPair (ha s)) x).1.snd i =
        S.gradient X x i := by
    rw [PiLp.sub_apply, PiLp.sub_apply]
    abel
  simpa using tendsto_nhds_unique tendsto_const_nhds (h6.congr h7)

/-- **A gradient line whose velocity decays exponentially** tends to a critical connection. -/
theorem IsFlowLine.exists_isCritical_expDecays (hE : finrank ℝ E = 3) (hδ : 0 < δ) (hε : |ε| = 1)
    (h : S.IsFlowLine {t | a < ε * t} A)
    (hv : ∀ t, a < ε * t → ∀ x, ‖pathVelocity A t x‖ ≤ C * Real.exp (-δ * (ε * t))) :
    ∃ X, S.IsCritical X ∧ ∀ m, ExpDecays δ fun s => ⨆ x, F.forms.cylinder.orderSize m
      (fun p => A p.1 p.2 - X p.2) (ε * s, x) := by
  obtain ⟨X, hX, hAX⟩ := MetricBundle.exists_expDecays_sub hδ hε h.isConnectionPath.isSmooth
    (h.expDecays_velocity hE hδ hε hv)
  refine ⟨X, isCritical_of_expDecays hδ h.isConnectionPath
    (isConnection_of_expDecays hδ h.isConnectionPath hX (hAX 0)) (hAX 1) fun x => ?_, hAX⟩
  refine squeeze_zero_norm' ((eventually_gt_atTop a).mono fun s hs => ?_) (tendsto_mul_exp hδ C)
  have hs' : ε * (ε * s) = s := by rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> ring
  have h1 := hv (ε * s) (by rwa [hs']) x
  rwa [h.velocity_eq (by rwa [← hs'] at hs), norm_neg, hs'] at h1

end SliceTerm

end FurtherProofs.Orbifold
