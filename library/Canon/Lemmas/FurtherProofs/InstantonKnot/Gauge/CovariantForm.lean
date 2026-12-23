/-
The covariant exterior derivative of one-forms, and covariant derivatives in the gauges.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantCommutator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Local
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceBracket
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test

/-!
# The covariant exterior derivative

The exterior derivative of a one-form with respect to a connection, and its expression in the
gauges, where the connection is a one-form on a framed manifold.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.covExtDeriv`: the covariant exterior derivative.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.sum_turn_covExtDeriv`: the covariant exterior
  derivative in a gauge.
* `FurtherProofs.InstantonKnot.QuaternionBundle.sum_turn_covExtDeriv_covForm`: the covariant
  exterior derivative of a covariant derivative is the commutator with the curvature.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {x : M} {k : T.Index}

namespace MetricFrame

omit [FiniteDimensional ℝ E] in
/-- Turning a two-form to a gauge and back. -/
theorem sum_turn_sum_turn {W : Type*} [AddCommGroup W] [Module ℝ W] (T : MetricFrame I M n)
    (k : T.Index) (x : M) (X : Fin n → Fin n → W) (p q : Fin n) :
    ∑ a, ∑ b, (T.turn k x a p * T.turn k x b q) •
      ∑ i, ∑ j, (T.turn k x a i * T.turn k x b j) • X i j = X p q := by
  have h (p i : Fin n) : ∑ a, T.turn k x a p * T.turn k x a i =
    (1 : Matrix (Fin n) (Fin n) ℝ) p i := congrFun (congrFun (T.transpose_mul_turn k x) p) i
  have h1 : ∑ a, ∑ b, (T.turn k x a p * T.turn k x b q) •
      ∑ i, ∑ j, (T.turn k x a i * T.turn k x b j) • X i j = ∑ i, ∑ j, ((∑ a, T.turn k x a p *
        T.turn k x a i) * ∑ b, T.turn k x b q * T.turn k x b j) • X i j := by
    simp only [Finset.sum_mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_))))
    congr 1
    ring
  rw [h1]
  simp [h, Matrix.one_apply]

omit [FiniteDimensional ℝ E] in
/-- Derivatives along the frame of a gauge, on its domain. -/
theorem frameDeriv_gaugeFrame_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    {x : T.piece k} (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) (i : Fin n) :
    frameDeriv (T.gaugeFrame k) i (fun y => f y) x = frameDeriv (T.gauge k) i f x :=
  (T.frameDeriv_gaugeFrame k hf i).trans ((map_sum _ _ _).trans
    (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)).symm

end MetricFrame

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A function with values in a power is differentiable if its components are. -/
theorem mdifferentiableAt_piLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : M → PiLp 2 fun _ : Fin n => V}
    (h : ∀ i, MDifferentiableAt I 𝓘(ℝ, V) (fun y => g y i) x) :
    MDifferentiableAt I 𝓘(ℝ, PiLp 2 fun _ : Fin n => V) g x :=
  (mdifferentiableAt_iff _ _).2 ⟨(PiLp.continuous_toLp 2 _).continuousAt.comp
    (continuousAt_pi.2 fun i => (h i).continuousAt), (differentiableWithinAt_piLp 2).2 fun i =>
      ((mdifferentiableAt_iff _ _).1 (h i)).2⟩

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : M → ℍ[ℝ]}

variable (F) in
/-- The covariant exterior derivative `d_A a` on the vectors `i` and `j` of the frame. -/
def covExtDeriv (A a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i j : Fin n) (x : M) : ℍ[ℝ] :=
  F.extDeriv a i j x + ⁅A x i, a x j⁆ - ⁅A x j, a x i⁆

theorem covExtDeriv_zero (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i j : Fin n) (x : M) :
    F.covExtDeriv 0 a i j x = F.extDeriv a i j x := by
  simp [covExtDeriv, Ring.lie_def]

omit [FiniteDimensional ℝ E] in
theorem turn_lie (F : QuaternionBundle T) (k : T.Index) (x : M) (u v : ℍ[ℝ]) :
    F.turn k x ⁅u, v⁆ = ⁅F.turn k x u, F.turn k x v⁆ := by
  simp only [Ring.lie_def, map_sub, F.turn_mul]

omit [FiniteDimensional ℝ E] in
/-- The bracket of two forms in a gauge. -/
theorem sum_turn_lie (F : QuaternionBundle T) (k : T.Index) (x : M) (u v : Fin n → ℍ[ℝ])
    (i j : Fin n) : ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • F.turn k x ⁅u p, v q⁆ =
      ⁅∑ p, T.turn k x i p • F.turn k x (u p), ∑ q, T.turn k x j q • F.turn k x (v q)⁆ := by
  simp only [turn_lie]
  simp only [Ring.lie_def, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul_sum, smul_mul_smul_comm]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [mul_comm]

/-- **The covariant exterior derivative in a gauge.** -/
theorem sum_turn_covExtDeriv {x : T.piece k} (ha : F.forms.IsDiffAt a x) (i j : Fin n) :
    ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • F.turn k x (F.covExtDeriv A a p q x) =
      PropertyP.covExtDeriv (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A)
        (fun i y => F.forms.read k a y i) i j x := by
  have h1 : ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • F.turn k x ⁅A x p, a x q⁆ =
      ⁅∑ p, T.turn k x i p • F.turn k x (A x p), F.forms.read k a x j⁆ := sum_turn_lie F k x _ _ i j
  have h2 : ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • F.turn k x ⁅A x q, a x p⁆ =
      ⁅∑ p, T.turn k x j p • F.turn k x (A x p), F.forms.read k a x i⁆ := by
    refine Eq.trans ?_ (sum_turn_lie F k x (fun p => A x p) (fun q => a x q) j i)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by
      rw [mul_comm (T.turn k x i p)]
  have ha' : MDifferentiableAt I 𝓘(ℝ, PiLp 2 fun _ : Fin n => ℍ[ℝ]) (F.forms.read k a) x :=
    (MetricBundle.isDiffAt_iff x.2).1 ha
  have hd (i j : Fin n) :
      frameDeriv (T.gaugeFrame k) i (fun y : T.piece k => F.forms.read k a y j) x =
        frameDeriv (T.gauge k) i (fun y => F.forms.read k a y j) x :=
    MetricFrame.frameDeriv_gaugeFrame_eq (f := fun y => F.forms.read k a y j)
      ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) j : _ →L[ℝ] ℍ[ℝ]).differentiableAt
        |>.comp_mdifferentiableAt ha') i
  have hA (i : Fin n) : F.localForm k A i x = ∑ p, T.turn k x i p • F.potential k p x +
      ∑ p, T.turn k x i p • F.turn k x (A x p) := by
    simp only [localForm, smul_add, Finset.sum_add_distrib]
  have hp (i : Fin n) (v : ℍ[ℝ]) : ∑ p, T.turn k x i p • F.form k p x v =
      ⁅∑ p, T.turn k x i p • F.potential k p x, v⁆ := by
    simp only [F.form_apply, Ring.lie_def, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  simp only [covExtDeriv, map_sub, map_add, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, h1, h2, MetricBundle.sum_turn_extDeriv x.2 ha, hp]
  rw [PropertyP.covExtDeriv, PropertyP.extDeriv, hd, hd, hA, hA]
  simp only [T.structureFunction_gaugeFrame, Ring.lie_def]
  noncomm_ring

/-- The covariant derivative in a gauge. -/
theorem forms_read_covForm (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hk : x ∈ T.source k)
    (hf : F.IsDiffAt f x) (i : Fin n) : F.forms.read k (F.covForm A f) x i =
      frameDeriv (T.gauge k) i (F.read k f) x +
        ⁅∑ q, T.turn k x i q • (F.potential k q x + F.turn k x (A x q)), F.read k f x⁆ := by
  have h1 : frameDeriv (T.gauge k) i (F.read k f) x =
      ∑ q, T.turn k x i q • frameDeriv T.frame q (F.read k f) x :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun q _ => map_smul _ _ _)
  have h2 : F.forms.read k (F.covForm A f) x i =
      ∑ q, T.turn k x i q • F.turn k x (F.deriv q f x + ⁅A x q, f x⁆) := rfl
  have h3 : F.turn k x (f x) = F.read k f x := rfl
  rw [h1, h2]
  simp only [map_add, MetricBundle.turn_deriv hk hf, F.form_apply, Ring.lie_def, map_sub,
    F.turn_mul, h3, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← smul_sub, ← smul_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  noncomm_ring

/-- The components of the connection in a gauge are differentiable. -/
theorem mdifferentiableAt_sum_turn (hk : x ∈ T.source k) (hA : F.forms.IsDiffAt A x) (i : Fin n) :
    MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
      (fun y => ∑ q, T.turn k y i q • (F.potential k q y + F.turn k y (A y q))) x := by
  have h1 := ((F.contMDiffOn_potential k i).contMDiffAt ((T.isOpen_source k).mem_nhds hk)
    |>.mdifferentiableAt (by simp))
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => F.forms.read k A y i) x :=
    (PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i : _ →L[ℝ] ℍ[ℝ]).differentiableAt
      |>.comp_mdifferentiableAt ((MetricBundle.isDiffAt_iff hk).1 hA)
  refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_add, Finset.sum_add_distrib]
  rfl

/-- The connection in a gauge is differentiable. -/
theorem mdifferentiableAt_localForm {x : T.piece k} (hA : F.forms.IsDiffAt A x) (i : Fin n) :
    MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (F.localForm k A i) x :=
  (mdifferentiableAt_sum_turn x.2 hA i).comp x
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

variable [BoundarylessManifold I M]

/-- The covariant derivative of a smooth section is differentiable. -/
theorem isDiffAt_covForm (hA : F.forms.IsDiffAt A x) (hf : F.IsSmoothAt f x) :
    F.forms.IsDiffAt (F.covForm A f) x := by
  have hk := T.mem_source_index x
  have h0 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) 2 (F.read (T.index x) f) x :=
    ContMDiffAt.of_le hf ENat.LEInfty.out
  have h1 : ∀ᶠ y in 𝓝 x, F.IsDiffAt f y := by
    have : IsManifold I 2 M := IsManifold.of_le (n := ∞) ENat.LEInfty.out
    filter_upwards [(T.isOpen_source (T.index x)).mem_nhds hk,
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h0] with y hy hy'
    exact (MetricBundle.isDiffAt_iff hy).2 (hy'.mdifferentiableAt (by simp))
  have h2 (i : Fin n) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
      (fun y => F.forms.read (T.index x) (F.covForm A f) y i) x := by
    have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (frameDeriv (T.gauge (T.index x)) i
        (F.read (T.index x) f)) x := mdifferentiableAt_frameDeriv
      ((T.isLocalFrameOn_gauge _).contMDiffAt (T.isOpen_source _) hk i) h0
    have h4 := (mdifferentiableAt_sum_turn hk hA i).hasMFDerivAt
    have h5 := (h0.mdifferentiableAt (by simp)).hasMFDerivAt
    refine (h3.add ((h4.mul' h5).mdifferentiableAt.sub
      (h5.mul' h4).mdifferentiableAt)).congr_of_eventuallyEq ?_
    filter_upwards [(T.isOpen_source (T.index x)).mem_nhds hk, h1] with y hy hy'
    rw [forms_read_covForm A hy hy', Ring.lie_def]
    rfl
  exact (MetricBundle.isDiffAt_iff hk).2 (mdifferentiableAt_piLp h2)

/-- The curvature in a gauge as a commutator. -/
theorem sum_turn_covExtDeriv_covForm {x : T.piece k} (hA : F.forms.IsDiffAt A x)
    (hf : F.IsSmoothAt f x) (i j : Fin n) :
    ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) •
        F.turn k x (F.covExtDeriv A (F.covForm A f) p q x) =
      ⁅PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i j x,
        F.read k f x⁆ := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have h0 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) 2 (F.read k f) x :=
    ((MetricBundle.isSmoothAt_iff x.2).1 hf).of_le ENat.LEInfty.out
  have h1 : ∀ᶠ y : T.piece k in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (F.read k f) y :=
    continuous_subtype_val.continuousAt.eventually
      (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h0).mono fun y hy =>
        hy.mdifferentiableAt (by simp))
  have h2 (i : Fin n) : (fun y : T.piece k => F.forms.read k (F.covForm A f) y i) =ᶠ[𝓝 x]
      PropertyP.covDeriv (T.gaugeFrame k) (F.localForm k A) (fun y => F.read k f y) i := by
    filter_upwards [h1] with y hy
    rw [forms_read_covForm A y.2 ((MetricBundle.isDiffAt_iff y.2).2 hy), PropertyP.covDeriv,
      MetricFrame.frameDeriv_gaugeFrame_eq hy]
    rfl
  have h3 (i j : Fin n) : frameDeriv (T.gaugeFrame k) i
      (fun y : T.piece k => F.forms.read k (F.covForm A f) y j) x = frameDeriv (T.gaugeFrame k) i
        (PropertyP.covDeriv (T.gaugeFrame k) (F.localForm k A) (fun y => F.read k f y) j) x :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (T.gaugeFrame k i x)) (h2 j).mfderiv_eq
  rw [← covExtDeriv_covDeriv (T.isLocalFrameOn_gaugeFrame k) (f := fun y => F.read k f y)
    (mdifferentiableAt_localForm hA) (h0.comp x contMDiff_subtype_val.contMDiffAt) i j,
    sum_turn_covExtDeriv (isDiffAt_covForm hA hf),
    PropertyP.covExtDeriv, PropertyP.covExtDeriv, PropertyP.extDeriv, PropertyP.extDeriv, h3, h3]
  simp only [fun i => (h2 i).self_of_nhds]

end QuaternionBundle

end FurtherProofs.InstantonKnot
