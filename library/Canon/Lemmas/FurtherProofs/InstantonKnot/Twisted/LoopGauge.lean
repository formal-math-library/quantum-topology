/-
Parallel gauges along curves which lift to a covering with a trivial bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleStabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.CoverCalculus

/-!
# Parallel gauges on a covering

Along curves which lift to the covering a parallel gauge of the quotient of a trivial bundle is
constant on the covering.  So a one-form in the gauge is its pullback on the velocity, up to one
automorphism of the quaternions.

## Main results

* `FurtherProofs.InstantonKnot.TwistedCover.turn_fibre_eq`: the gauge is constant.
* `FurtherProofs.InstantonKnot.TwistedCover.along_eq`: one-forms in the gauge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The value of a one-form on a vector of the frame. -/
theorem MetricFrame.value_frame {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : MetricFrame I M n) (a : PiLp 2 fun _ : Fin n => V) (x : M) (i : Fin n) :
    T.value a x (T.frame i x) = a i := by
  have h : (Matrix.of fun i j => T.coeff j x (T.frame i x)) = 1 :=
    T.eq_of_sum_smul_frame_eq (x := x) fun i => (T.sum_coeff_smul x (T.frame i x)).trans
      (by simp [Matrix.one_apply])
  have h1 (j : Fin n) : T.coeff j x (T.frame i x) = if i = j then 1 else 0 :=
    (congrFun (congrFun h i) j).trans Matrix.one_apply
  simp [T.value_apply, h1]

namespace TwistedCover

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {G : Type*} [Group G] [MulAction G N]
  {e : Fin n → (x : N) → TangentSpace I' x} {F : QuaternionBundle T}
  {he : IsLocalFrameOn I' E' ∞ e univ} {q : G → ℍ[ℝ]} (C : TwistedCover F he q) {x : N}

/-- The value of a one-form on the velocity of a curve which lifts to the covering. -/
theorem value_mfderiv (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : N) (r : ℝ) (i : Fin n) :
    T.value (a (C.toFun x)) (C.toFun x) (mfderiv I' I C.toFun x (r • e i x)) =
      C.fibre x (r • C.pullForm a i x) := by
  rw [map_smul, map_smul, C.mfderiv_toFun, map_sum, map_smul, pullForm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [map_smul, T.value_frame])

/-- Where a section is constant on the covering its covariant derivative vanishes. -/
theorem gradient_eq_zero {φ : M → ℍ[ℝ]} (hφ : F.IsDiffAt φ (C.toFun x)) {v : ℍ[ℝ]}
    (h : C.pull φ =ᶠ[𝓝 x] fun _ => v) : F.gradient φ (C.toFun x) = 0 := by
  have h1 (i : Fin n) : C.pullForm (F.gradient φ) i x = 0 := by
    rw [pullForm_apply]
    refine (C.frameDeriv_pull hφ i).symm.trans ?_
    rw [frameDeriv, h.mfderiv_eq, mfderiv_const]
    rfl
  ext1 i
  rw [← C.fibre_sum_pullForm]
  simp [h1]

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- Sections which are constant on the covering near a given point. -/
theorem exists_isSmooth_pull_eq (x : N) (v : ℍ[ℝ]) :
    ∃ φ, F.IsSmooth φ ∧ C.pull φ =ᶠ[𝓝 x] fun _ => v := by
  obtain ⟨j, hx, hj, -⟩ := C.exists_isBundleMap x
  set w : M → ℍ[ℝ] := fun m => C.fibre (j.symm m) v
  have hw : ∀ y ∈ j.source, C.pull w y = v := fun y hy => by
    show (C.fibre y).symm (C.fibre (j.symm (C.toFun y)) v) = v
    rw [← hj, j.left_inv hy, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨φ, hφ, h⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := F.toMetricBundle)
    (C := {C.toFun x}) isClosed_singleton j.open_target
    (singleton_subset_iff.2 (hj ▸ j.map_source hx)) (w := w) fun m hm => by
      have h1 : C.toFun (j.symm m) = m := by rw [← hj, j.right_inv hm]
      rw [← h1, ← C.contMDiffAt_pull_iff]
      exact contMDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (j.open_source.mem_nhds (j.map_target hm)) hw)
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [j.open_source.mem_nhds hx,
    C.contMDiff_toFun.continuous.continuousAt.eventually (h _ rfl)] with y hy hy'
  exact (congrArg (C.fibre y).symm hy').trans (hw y hy)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ζ : ℝ × Y → N} {s : Set (ℝ × Y)}
  (K : LoopGauge F (C.toFun ∘ ζ) s) {y : Y} {a b t : ℝ}

/-- **A parallel gauge is constant on the covering.** -/
theorem turn_fibre_eq (hζ : Continuous ζ) (hs : ∀ t ∈ Icc a b, (t, y) ∈ s) (ht : t ∈ Icc a b)
    (v : ℍ[ℝ]) : K.turn (t, y) (C.fibre (ζ (t, y)) v) = K.turn (a, y) (C.fibre (ζ (a, y)) v) := by
  have h1 : ∀ t ∈ Icc a b, HasDerivAt (fun t => K.turn (t, y) (C.fibre (ζ (t, y)) v)) 0 t :=
    fun t ht => by
      obtain ⟨φ, hφ, h⟩ := C.exists_isSmooth_pull_eq (ζ (t, y)) v
      refine ((K.hasDerivAt_turn hφ (hs t ht)).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [(hζ.comp (Continuous.prodMk_left y)).continuousAt.eventually h] with r hr
        exact congrArg _ ((C.fibre (ζ (r, y))).symm_apply_eq.1 hr).symm
      · have h2 : F.gradient φ (C.toFun (ζ (t, y))) = 0 := C.gradient_eq_zero (hφ.isDiffAt _) h
        rw [comp_apply, h2, T.value_apply]
        simp
  exact constant_of_has_deriv_right_zero (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) t ht

/-- **One-forms in a parallel gauge**, along curves which are tangent to a field of the frame. -/
theorem along_eq (hζ : ContMDiff 𝓘(ℝ, ℝ × Y) I' ∞ ζ) (hs : ∀ t ∈ Icc a b, (t, y) ∈ s)
    (ht : t ∈ Icc a b) {r : ℝ} {i : Fin n} (hv : velocity I' ζ (t, y) = r • e i (ζ (t, y)))
    (c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    K.along c (t, y) = K.turn (a, y) (C.fibre (ζ (a, y)) (r • C.pullForm c i (ζ (t, y)))) := by
  have h1 : velocity I (C.toFun ∘ ζ) (t, y) =
      mfderiv I' I C.toFun (ζ (t, y)) (r • e i (ζ (t, y))) := by
    rw [← hv]
    exact mfderiv_comp_apply _ (C.contMDiff_toFun.mdifferentiableAt (by simp))
      (hζ.mdifferentiableAt (by simp)) _
  rw [← C.turn_fibre_eq K hζ.continuous hs ht, LoopGauge.along, h1]
  exact congrArg _ (C.value_mfderiv c _ r i)

end TwistedCover

end FurtherProofs.InstantonKnot
