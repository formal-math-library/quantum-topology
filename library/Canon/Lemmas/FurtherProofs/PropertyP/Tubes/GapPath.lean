/-
Slices of forms on a cylinder, on which a slice term has a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.SecondVariation
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapEnergy

/-!
# The derivative of a slice term along a cylinder

Let `B` be a connection on a cylinder over a closed three-manifold in the temporal gauge, whose
curvature in the direction of time vanishes off a hole of the slice term `S`.  Then the derivative
of `S` at the slices of `B` is a constant operator.  So the derivative of `S` in the direction of
the slices of a form only changes by the mixed part of its covariant exterior derivative.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.deriv_timeSlice_eq`: the operator is constant.
* `FurtherProofs.PropertyP.SliceTerm.deriv_velocity`: the derivative along the slices.
* `FurtherProofs.PropertyP.SliceTerm.hasDerivAt_integral_inner`: the second variation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {A : Form N}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {S : SliceTerm f.isFrame q}

namespace SliceTerm

namespace IsHole

variable {O : Set (ℝ × N)} (hO : S.IsHole O)
include hO

/-- The term only depends on the connection off the hole. -/
theorem toFun_congr {A' : Form N} (h : ∀ i y, (∀ t, (t, y) ∉ O) → A i y = A' i y) :
    S.toFun A = S.toFun A' := by
  obtain ⟨η, -, -, -, hη, hS⟩ := hO.exists_cutoff
  exact hS _ _ fun i y hy => h i y fun t ht => one_ne_zero (hy.symm.trans (hη (t, y) ht))

/-- The derivative of the term only depends on the forms off the hole. -/
theorem deriv_congr {A' a a' : Form N} (hA : IsConnection (𝓡 3) q A)
    (hA' : IsConnection (𝓡 3) q A') (ha : IsConnection (𝓡 3) q a) (ha' : IsConnection (𝓡 3) q a')
    (h : ∀ i y, (∀ t, (t, y) ∉ O) → A i y = A' i y ∧ a i y = a' i y) :
    S.deriv A a = S.deriv A' a' := by
  obtain ⟨η, -, -, -, hη, hS⟩ := hO.exists_cutoff
  have h1 : ∀ s : ℝ, S.toFun (A + s • a) = S.toFun (A' + s • a') := fun s =>
    hS _ _ fun i y hy => by
      have h1 := h i y fun t ht => one_ne_zero (hy.symm.trans (hη (t, y) ht))
      simp [h1.1, h1.2]
  funext i y
  have h2 := S.hasDerivAt_line hA ha i y
  simp only [h1] at h2
  exact h2.unique (S.hasDerivAt_line hA' ha' i y)

/-- The derivative of the term vanishes on the hole. -/
theorem deriv_eq_zero (hA : IsConnection (𝓡 3) q A) {a : Form N} (ha : IsConnection (𝓡 3) q a)
    {p : ℝ × N} (hp : p ∈ O) (i : Fin 3) : S.deriv A a i p.2 = 0 := by
  have h2 := S.hasDerivAt_line hA ha i p.2
  simp only [hO.toFun_eq_zero _ p hp] at h2
  exact h2.unique (hasDerivAt_const _ _)

end IsHole

variable [CompactSpace N]

/-- The derivative of the term is linear along paths. -/
theorem deriv_deriv (hA : IsConnection (𝓡 3) q A) {a : ℝ → Form N}
    (ha : IsConnectionPath (𝓡 3) q a) (t : ℝ) (i : Fin 3) (y : N) :
    _root_.deriv (fun s => S.deriv A (a s) i y) t =
      S.deriv A (fun j z => _root_.deriv (fun s => a s j z) t) i y := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (frameVolume f.toFun) := CompactSpace.isFiniteMeasure
  have hk := S.isConnectionPath_deriv hA.path ha
  have hv := ha.velocity.isConnection t
  have hKv := S.isConnection_deriv hA hv
  set c := (fun j z => _root_.deriv (fun s => S.deriv A (a s) j z) t) -
    S.deriv A fun j z => _root_.deriv (fun s => a s j z) t with hc
  have hcc : IsConnection (𝓡 3) q c := (hk.velocity.isConnection t).sub hKv
  have h1 := hk.hasDerivAt_integral_inner (μ := frameVolume f.toFun) hcc.path t
  have h2 := ha.hasDerivAt_integral_inner (μ := frameVolume f.toFun)
    (S.isConnection_deriv hA hcc).path t
  simp only [← S.integral_inner_deriv hA (ha.isConnection _) hcc] at h2
  have h3 := h1.unique h2
  simp only [deriv_const, inner_zero_right, Finset.sum_const_zero, integral_zero, zero_add,
    ← S.integral_inner_deriv hA hv hcc] at h3
  have h4 : c = 0 := by
    refine eq_zero_of_l2Inner_self_eq_zero (e := f) (fun i => (hcc i).1.continuous) ?_
    have hi : ∀ {b : Form N}, IsConnection (𝓡 3) q b →
        Integrable (fun y => ∑ i, ⟪b i y, c i y⟫) (frameVolume f.toFun) := fun hb =>
      (continuous_finsetSum _ fun i _ => (hb i).1.continuous.inner
        (hcc i).1.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← sub_eq_zero, ← integral_sub (hi (hk.velocity.isConnection t)) (hi hKv)] at h3
    rw [l2Inner, ← h3]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [← Finset.sum_sub_distrib, ← inner_sub_left]
    rfl
  exact sub_eq_zero.1 (congrFun₂ h4 i y)

end SliceTerm

variable [CompactSpace N] [T2Space N]

omit [MeasurableSpace N] [BorelSpace N] in
/-- The mixed part of the covariant exterior derivative on a cylinder. -/
theorem IsConnectionOver.covExtDeriv_zero_succ {v : Fin 4 → ℝ × N → ℍ[ℝ]}
    (hv : IsConnectionOver (𝓡 3) q univ v) (B : Fin 4 → ℝ × N → ℍ[ℝ]) (i : Fin 3) (t : ℝ) (y : N) :
    covExtDeriv (isLocalFrameOn_cylinderFrame f.isFrame) B v 0 i.succ (t, y) =
      deriv (fun s => v i.succ (s, y)) t + ⁅B 0 (t, y), v i.succ (t, y)⁆ -
        covDeriv f.toFun (timeSlice B t) (fun y => v 0 (t, y)) i y := by
  rw [covExtDeriv, hv.extDeriv_zero_succ (hf := f.isFrame) isOpen_univ (mem_univ t), covDeriv,
    timeSlice]
  abel

omit [MeasurableSpace N] [BorelSpace N] in
/-- The covariant exterior derivative on the slices of a cylinder. -/
theorem IsConnectionOver.covExtDeriv_succ_succ {v : Fin 4 → ℝ × N → ℍ[ℝ]}
    (hv : IsConnectionOver (𝓡 3) q univ v) (B : Fin 4 → ℝ × N → ℍ[ℝ]) (i j : Fin 3) (t : ℝ)
    (y : N) : covExtDeriv (isLocalFrameOn_cylinderFrame f.isFrame) B v i.succ j.succ (t, y) =
      covExtDeriv f.isFrame (timeSlice B t) (timeSlice v t) i j y := by
  rw [covExtDeriv, covExtDeriv, extDeriv_cylinderFrame_succ_succ f.isFrame
    fun i p => hv.contMDiffAt i p (mem_univ _)]
  rfl

namespace SliceTerm

variable {O : Set (ℝ × N)} {B v : Fin 4 → ℝ × N → ℍ[ℝ]} (hO : S.IsHole O)
  (hB : IsConnectionOver (𝓡 3) q univ B) (hB0 : ∀ p, B 0 p = 0)
  (hF : ∀ p ∉ O, ∀ i : Fin 3, curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ p = 0)
include hO hB hB0 hF

omit [MeasurableSpace N] [BorelSpace N] in
omit hO in
/-- The connections on the slices in the temporal gauge are constant off the hole. -/
private theorem timeSlice_eq (s t : ℝ) (i : Fin 3) (y : N) (hy : ∀ r, (r, y) ∉ O) :
    timeSlice B t i y = timeSlice B s i y := by
  have h1 : ∀ r, HasDerivAt (fun r => B i.succ (r, y)) 0 r := fun r => by
    have h2 := hF (r, y) (hy r) i
    have h3 : (fun y => B 0 (r, y)) = 0 := funext fun y => hB0 _
    rw [hB.curvature_zero_succ f.isFrame isOpen_univ (mem_univ r), h3, covDeriv] at h2
    have h4 : frameDeriv f.toFun i (0 : N → ℍ[ℝ]) y = 0 :=
      frameDeriv_fun_const f.toFun i (0 : ℍ[ℝ]) y
    rw [h4, Pi.zero_apply, Ring.lie_def, mul_zero, zero_mul, sub_zero, add_zero, sub_zero] at h2
    rw [← h2]
    exact (hB.isConnectionPath contDiff_id fun _ => mem_univ _).hasDerivAt r i y
  exact is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt) (fun r => (h1 r).deriv) t s

theorem toFun_timeSlice_eq (s t : ℝ) : S.toFun (timeSlice B t) = S.toFun (timeSlice B s) :=
  hO.toFun_congr fun i y hy => timeSlice_eq hB hB0 hF s t i y hy

theorem deriv_timeSlice_eq (s t : ℝ) {a : Form N} (ha : IsConnection (𝓡 3) q a) :
    S.deriv (timeSlice B t) a = S.deriv (timeSlice B s) a :=
  hO.deriv_congr (hB.isConnection_slice (mem_univ t)) (hB.isConnection_slice (mem_univ s)) ha ha
    fun i y hy => ⟨timeSlice_eq hB hB0 hF s t i y hy, rfl⟩

variable (ht : IsTwist f.toFun q) (hv : IsConnectionOver (𝓡 3) q univ v)
  (hS0 : ∀ t, S.toFun (timeSlice B t) = 0)
include ht hv hS0

omit hO hF in
/-- The mixed part of the covariant exterior derivative is the velocity up to the direction of an
orbit. -/
private theorem velocity_eq (t : ℝ) : ∃ b, IsConnection (𝓡 3) q b ∧ S.deriv (timeSlice B t) b = 0 ∧
    (fun i y => covExtDeriv (isLocalFrameOn_cylinderFrame f.isFrame) B v 0 i.succ (t, y)) + b =
      fun (i : Fin 3) y => _root_.deriv (fun s => timeSlice v s i y) t := by
  have hBt : IsConnection (𝓡 3) q (timeSlice B t) := hB.isConnection_slice (mem_univ t)
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => v 0 (t, y) := fun y =>
    (hv.contMDiffAt 0 (t, y) (mem_univ t)).comp y
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have hφ0 : ∀ y, (v 0 (t, y)).re = 0 := fun y => hv.re_eq_zero 0 (t, y) (mem_univ t)
  have hφq : IsTwisted q fun y => v 0 (t, y) := fun g y => hv.smul 0 g t y (mem_univ t)
  refine ⟨covDeriv f.toFun (timeSlice B t) fun y => v 0 (t, y),
    hBt.covDeriv ht f.isFrame hφ hφ0 hφq, funext₂ fun i y => ?_, funext₂ fun i y => ?_⟩
  · rw [S.deriv_covDeriv ht hBt hφ hφ0 hφq, hS0]
    simp [Ring.lie_def]
  · rw [Pi.add_apply, Pi.add_apply, hv.covExtDeriv_zero_succ, hB0, Ring.lie_def, zero_mul, mul_zero,
      sub_zero, add_zero, sub_add_cancel]
    rfl

omit hO hF in
/-- The mixed part of the covariant exterior derivative on a slice. -/
theorem isConnection_mixed (t : ℝ) : IsConnection (𝓡 3) q fun (i : Fin 3) y =>
    covExtDeriv (isLocalFrameOn_cylinderFrame f.isFrame) B v 0 i.succ (t, y) := by
  obtain ⟨b, hb, -, h⟩ := velocity_eq hB hB0 ht hv hS0 t
  have h1 := ((hv.isConnectionPath contDiff_id fun _ => mem_univ _).velocity.isConnection t).sub hb
  convert h1 using 1
  exact eq_sub_of_add_eq h

theorem deriv_velocity (t : ℝ) (i : Fin 3) (y : N) :
    _root_.deriv (fun s => S.deriv (timeSlice B s) (timeSlice v s) i y) t =
      S.deriv (timeSlice B t) (fun i y =>
        covExtDeriv (isLocalFrameOn_cylinderFrame f.isFrame) B v 0 i.succ (t, y)) i y := by
  have hBt : IsConnection (𝓡 3) q (timeSlice B t) := hB.isConnection_slice (mem_univ t)
  have hvp : IsConnectionPath (𝓡 3) q (timeSlice v) :=
    hv.isConnectionPath contDiff_id fun _ => mem_univ _
  have h1 (s) : S.deriv (timeSlice B s) (timeSlice v s) = S.deriv (timeSlice B t) (timeSlice v s) :=
    deriv_timeSlice_eq hO hB hB0 hF t s (hvp.isConnection s)
  obtain ⟨b, hb, hb0, h⟩ := velocity_eq hB hB0 ht hv hS0 t
  simp only [h1]
  rw [deriv_deriv hBt hvp, ← h, S.deriv_add hBt (isConnection_mixed hB hB0 ht hv hS0 t) hb,
    hb0, add_zero]

/-- The derivative of the second variation. -/
theorem hasDerivAt_integral_inner (t : ℝ) :
    HasDerivAt (fun s => ∫ y, ∑ i, ⟪S.deriv (timeSlice B s) (timeSlice v s) i y, timeSlice v s i y⟫
      ∂frameVolume f.toFun) (2 * ∫ y, ∑ i, ⟪S.deriv (timeSlice B t) (timeSlice v t) i y,
        covExtDeriv (isLocalFrameOn_cylinderFrame f.isFrame) B v 0 i.succ (t, y)⟫
          ∂frameVolume f.toFun) t := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (frameVolume f.toFun) := CompactSpace.isFiniteMeasure
  have hBp : IsConnectionPath (𝓡 3) q (timeSlice B) :=
    hB.isConnectionPath contDiff_id fun _ => mem_univ _
  have hvp : IsConnectionPath (𝓡 3) q (timeSlice v) :=
    hv.isConnectionPath contDiff_id fun _ => mem_univ _
  have hE := isConnection_mixed hB hB0 ht hv hS0 t
  obtain ⟨b, hb, hb0, h⟩ := velocity_eq hB hB0 ht hv hS0 t
  have hk := S.isConnectionPath_deriv hBp hvp
  have hi : ∀ {a c : Form N}, IsConnection (𝓡 3) q a → IsConnection (𝓡 3) q c →
      Integrable (fun y => ∑ i, ⟪a i y, c i y⟫) (frameVolume f.toFun) := fun ha hc =>
    (continuous_finsetSum _ fun i _ => (ha i).1.continuous.inner
      (hc i).1.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (hk.hasDerivAt_integral_inner (μ := frameVolume f.toFun) hvp t).congr_deriv ?_
  simp only [deriv_velocity hO hB hB0 hF ht hv hS0, S.integral_inner_deriv (hBp.isConnection t) hE
    (hvp.isConnection t)]
  rw [two_mul]
  congr 1
  · simp only [fun i y => (congrFun₂ h i y).symm, Pi.add_apply, inner_add_right,
      Finset.sum_add_distrib]
    rw [integral_add (hi (hk.isConnection t) hE) (hi (hk.isConnection t) hb),
      S.integral_inner_deriv (hBp.isConnection t) (hvp.isConnection t) hb, hb0]
    simp
  · simp only [real_inner_comm]

end SliceTerm

end FurtherProofs.PropertyP
