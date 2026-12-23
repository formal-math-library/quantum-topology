/-
Cylinder functions over a part with a trivialisation as functions of slice terms.
-/
import Canon.InstantonFloer.Closed.Perturbation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.CurveTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RegaugeConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.TrivialLoops
import Canon.Lemmas.FurtherProofs.Orbifold.Holonomy.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Readings

/-!
# Cylinder functions in a trivialisation

A bundle over an orbifold of dimension three is trivialised over an open part of the orbifold.  The
solid tori of a cylinder function over this part are a system of loops for the trivial bundle, and
the trivialisation carries it to the orbifold.  So the cylinder function is the function of a smooth
slice term over the orbifold.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_sliceTerm`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace MeasureTheory
open InstantonFloer.Closed (CylinderData Form OrientedFrame alongCurve holonomy
  holonomy_eq_of_isTransport)
open FarTopology.InstantonClosed (contDiff_alongCurve re_alongCurve)
open FurtherProofs.InstantonKnot (Plane eq_of_forall_lie formMap velocity)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Trivialization

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} (V : F.Trivialization e)

/-- The reference connection over the part is smooth. -/
private theorem isSmooth_potential :
    (InstantonKnot.QuaternionBundle.trivial (.ofFrame e.isFrame)).forms.IsSmooth V.potential :=
  InstantonKnot.MetricBundle.isSmooth_iff.2 fun x => V.isBundleMap.isSmoothAt_shift (mem_univ x)

/-- The trivial bundle over the part, with the reference connection. -/
private def bundle : InstantonKnot.QuaternionBundle (.ofFrame e.isFrame) :=
  (InstantonKnot.QuaternionBundle.trivial _).recentre V.isSmooth_potential

/-- The trivialisation keeps the reference connections. -/
private theorem isBundleMap_bundle : V.bundle.IsBundleMap F.onRegular
    (U.openPartialHomeomorphSubtypeCoe V.nonempty) V.toFibre V.matrix 0 where
  contMDiffOn := V.isBundleMap.contMDiffOn
  contMDiffOn_symm := V.isBundleMap.contMDiffOn_symm
  mfderiv_frame := V.isBundleMap.mfderiv_frame
  map_mul := V.isBundleMap.map_mul
  isCovered := V.isBundleMap.isCovered
  re_eq_zero _ _ := rfl
  deriv_comp i hx hφ := by
    refine (InstantonKnot.QuaternionBundle.deriv_recentre V.isSmooth_potential i _ _).trans ?_
    rw [V.isBundleMap.deriv_comp i hx hφ]
    simp [Ring.lie_def]

/-- The bundle is trivial over the part. -/
private theorem isTrivialOver_bundle : V.bundle.IsTrivialOver univ V.potential := by
  refine fun x _ => ⟨(), mem_univ x, fun z _ => ⟨fun q => rfl, fun i => ?_⟩⟩
  refine eq_of_forall_lie rfl (V.isBundleMap.re_eq_zero z i) fun p => ?_
  refine (V.bundle.form_apply () i z p).symm.trans ?_
  show (0 : ℍ[ℝ]) + (V.potential z i * p - p * V.potential z i) = _
  rw [zero_add, Ring.lie_def]

/-- One-forms along curves in the part. -/
private theorem value_velocity {q : ℝ × Plane → U} (hq : ContMDiff 𝓘(ℝ, ℝ × Plane) (𝓡 3) ∞ q)
    {b : U → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A : Form U} (hb : ∀ x i, b x i = A i x)
    (p : ℝ × Plane) :
    (InstantonKnot.MetricFrame.ofFrame e.isFrame).value (b (q p)) (q p) (velocity (𝓡 3) q p) =
      alongCurve e A (fun t => q (t, p.2)) p.1 := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Plane) (fun t : ℝ => (t, p.2)) p.1
      (ContinuousLinearMap.inl ℝ ℝ Plane) :=
    ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).hasMFDerivAt
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => q (t, p.2)) p.1 (1 : ℝ) = velocity (𝓡 3) q p :=
    DFunLike.congr_fun (((hq p).mdifferentiableAt (by simp)).hasMFDerivAt.comp p.1 h1).mfderiv
      (1 : ℝ)
  rw [InstantonKnot.MetricFrame.value_apply, alongCurve, h2]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· • ·) ?_ (hb _ i)
  set T' := InstantonKnot.MetricFrame.ofFrame e.isFrame
  set v := velocity (𝓡 3) q p
  have h3 : e.isFrame.coeff i (q p) v = ∑ j, T'.coeff j (q p) v *
      e.isFrame.coeff i (q p) (e.toFun j (q p)) := by
    conv_lhs => rw [← T'.sum_coeff_smul (q p) v]
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
  simp [h3, e.isFrame.coeff_self (mem_univ _)]

/-- The transports around closed curves in the part. -/
private theorem transport_eq {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a)
    {q : ℝ × Plane → U} (hq : ContMDiff 𝓘(ℝ, ℝ × Plane) (𝓡 3) ∞ q)
    {b : U → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : ∀ x i, b x i = V.form a i x) (y : Plane) :
    PropertyP.IsImaginaryPath (fun t => (InstantonKnot.MetricFrame.ofFrame e.isFrame).value
      (b (q (t, y))) (q (t, y)) (velocity (𝓡 3) q (t, y))) ∧
    PropertyP.transport (fun t => (InstantonKnot.MetricFrame.ofFrame e.isFrame).value
      ((V.potential + b) (q (t, y))) (q (t, y)) (velocity (𝓡 3) q (t, y))) (2 * Real.pi) =
        holonomy e (V.connection a) fun t => q (t, y) := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => q (t, y) :=
    hq.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hA := V.isConnection_connection ha
  have h0 := V.isConnection_form ha
  have h1 := funext fun t => value_velocity (e := e) hq (A := V.form a) hb (t, y)
  have h2 := funext fun t => value_velocity (e := e) hq (A := V.connection a) (b := V.potential + b)
    (fun x i => (congrArg (V.potential x i + ·) (hb x i)).trans (add_comm _ _)) (t, y)
  have h3 := (contDiff_alongCurve e hc hA).continuous
  refine ⟨h1 ▸ ⟨(contDiff_alongCurve e hc h0).continuous, re_alongCurve e h0 _⟩, ?_⟩
  rw [h2]
  exact (holonomy_eq_of_isTransport e (fun i => (hA i).1.continuous) (hc.of_le (by simp))
    ⟨PropertyP.transport_zero h3, fun t _ => by
      rw [neg_mul]
      exact (PropertyP.hasDerivAt_transport h3 t).hasDerivWithinAt⟩).symm

/-- The solid tori of a cylinder function are a system of loops. -/
private theorem exists_loopSystem (D : CylinderData U) :
    ∃ L : InstantonKnot.LoopSystem F.onRegular (Fin D.l), L.core = Metric.ball 0 1 ∧
      (∀ j p, L.loop j p = D.q j p.1 p.2) ∧ ∀ a, F.IsConnection a → ∀ y, ‖y‖ < 1 → ∀ j,
        L.holonomy (a ∘ val) y j = holonomy e (V.connection a) fun t => D.q j t y := by
  obtain ⟨η, hη, he⟩ := D.base_q
  obtain ⟨L, hL, hLc, hLh⟩ := V.isTrivialOver_bundle.exists_loopSystem
    (c := fun j p => D.q j p.1 p.2) D.contMDiff_q (fun _ _ => mem_univ _)
    (fun j p hp => D.immersion_q j p.1 p.2 hp) (fun j t y => D.periodic_q j y t) hη he
  have hj : (U.openPartialHomeomorphSubtypeCoe V.nonempty).source = univ := rfl
  refine ⟨L.map V.isBundleMap_bundle hj, hL, fun j p => congrArg (fun c => (c j p).1) hLc,
    fun a ha y hy j => ?_⟩
  obtain ⟨b, hb, h1⟩ : ∃ b : U → PiLp 2 fun _ : Fin 3 => ℍ[ℝ], (∀ x i, b x i = V.form a i x) ∧
      (L.map V.isBundleMap_bundle hj).holonomy (a ∘ val) = L.holonomy b := by
    refine ⟨_, fun x i => ?_, L.holonomy_map V.isBundleMap_bundle hj _⟩
    rw [form]
    rfl
  obtain ⟨h2, h3⟩ := V.transport_eq ha (D.contMDiff_q j) hb y
  exact (congrFun (congrFun h1 y) j).trans ((hLh _ j y hy h2).trans h3)

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- **Cylinder functions in a trivialisation** are functions of smooth slice terms. -/
theorem exists_sliceTerm (D : CylinderData U) :
    ∃ S : SliceTerm F, (S.IsSmoothTerm ∧ DependsOn S.majorant.toFun
      {x | ∃ j t y, ‖y‖ ≤ 1 ∧ (D.q j t y).1.1 = x}) ∧
        ∀ a, F.IsConnection a → S.function a = D.eval e (V.connection a) := by
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  obtain ⟨L, hL, hLc, hLh⟩ := V.exists_loopSystem D
  have hμr : tsupport D.μ ⊆ Metric.closedBall 0 r :=
    closure_minimal (fun y hy => mem_closedBall_zero_iff.2 (not_lt.1 fun h =>
      hy (hμ y h.le))) Metric.isClosed_closedBall
  obtain ⟨P, ⟨hP1, hP2⟩, hP⟩ := F.toMetricBundle.isWindow_onRegular.exists_sliceTerm L D.contDiff_h
    (fun u hu x => D.invariant_h u x hu) D.contDiff_μ (.of_isClosed_subset
      (isCompact_closedBall 0 r) (isClosed_tsupport _) hμr)
    ((hμr.trans (Metric.closedBall_subset_ball hr)).trans_eq hL.symm)
  refine ⟨P, ⟨hP1, hP2.mono ?_⟩, fun a ha => ?_⟩
  · rintro _ ⟨x, ⟨j, p, hp, rfl⟩, rfl⟩
    exact ⟨j, p.1, p.2, hp, congrArg val (hLc j p).symm⟩
  rw [hP, CylinderData.eval]
  refine integral_congr_ae (.of_forall fun y => ?_)
  rcases le_or_gt r ‖y‖ with hy | hy
  · simp only [hμ y hy, zero_mul, mul_zero]
  exact (mul_comm _ _).trans (congrArg (D.h · * D.μ y) (funext (hLh a ha y (hy.trans hr))))

end FurtherProofs.Orbifold.QuaternionBundle.Trivialization
