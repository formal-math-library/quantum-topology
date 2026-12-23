/-
Parallel transport of a connection as a transport of the reference connection times a path of
quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.BundleFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TransportGauge

/-!
# Transports of other connections

In gauges which are parallel for the reference connection a one-form is a function of the time, its
value on the velocity.  The transport of the sum of the reference connection and the one-form is the
transport of the reference connection times the path of quaternions which solves the equation of
this function, in the frames of the bundle and in those of a lift.

## Main results

* `FurtherProofs.InstantonKnot.Official.isTransport_mul_conjTurn`: in the frames of the bundle.
* `FurtherProofs.InstantonKnot.Official.isTransport_mul_quaternion`: in those of a lift.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℝ × Y → M} {a b : ℝ}
  {W : Set Y} {u : Y → ℝ → A.Index → Coord n → End3} {i : A.Index} {p : ℝ × Y}

/-- The two forms of the value of a one-form on a tangent vector. -/
theorem value_eq_vectorValue (c : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) (v : TangentSpace I x) :
    (frameCover (I := I) g ho hA).toMetricFrame.value c x v =
      vectorValue (I := I) g ho hA c x v := by
  conv_rhs => rw [← (frameCover (I := I) g ho hA).toMetricFrame.sum_coeff_smul x v]
  rw [map_sum, MetricFrame.value_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, vectorValue_frame]

/-- The derivative of the conjugations by a path of quaternions. -/
theorem hasDerivAt_conjTurn {ρ : ℝ → ℍ[ℝ]} {β : ℍ[ℝ]} {t : ℝ} (hβ : β.re = 0)
    (hρ : HasDerivAt ρ (-(β * ρ t)) t) :
    HasDerivAt (fun s => conjTurn (ρ s)) (-(skewOf β * conjTurn (ρ t))) t := by
  have h1 : DifferentiableAt ℝ (fun s => conjTurn (ρ s)) t :=
    (contDiff_conjTurn.differentiable (by simp) (ρ t)).comp t hρ.differentiableAt
  have h2 := fderiv_conjTurn hρ.differentiableAt (v := 1) (α := 0) rfl hβ (by
    rw [fderiv_apply_one_eq_deriv, hρ.deriv, mul_zero, zero_sub])
  rw [map_zero, mul_zero, zero_sub, fderiv_apply_one_eq_deriv] at h2
  exact h1.hasDerivAt.congr_deriv h2

include hA in
omit [LindelofSpace M] in
/-- The value of a one-form along a lift of a curve to a chart. -/
theorem formPotential_lift (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) (c : FrameOneForm A)
    {γ : ℝ → Coord n}
    (hγ : ∀ᶠ t in 𝓝 p.1, γ t ∈ A.domain i ∧ A.chart i (γ t) = q (t, p.2)) :
    formPotential c i (γ p.1) (deriv γ p.1) = formValue c i (q p) (velocity I q p) := by
  have h1 : γ =ᶠ[𝓝 p.1] fun t => inv A i (q (t, p.2)) := hγ.mono fun t ht => by
    beta_reduce
    rw [← ht.2, inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) ht.1]
  have hi : q p ∈ A.chart i '' A.domain i := ⟨_, hγ.self_of_nhds.1, hγ.self_of_nhds.2⟩
  have h2 := (hasDerivAt_comp_velocity hq (((wholeSection (I := I)
    (hA i)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA i)).isOpen_baseSet.mem_nhds hi)).mdifferentiableAt (by simp))).deriv
  rw [formPotential_apply, formValue_apply, h1.deriv_eq, h1.self_of_nhds]
  exact Finset.sum_congr rfl fun μ _ => congrArg (fun v : Coord n => v μ • _) h2

variable (hB : P.IsConnection B) (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q)
  (hu : (rotationFrames P).IsTransportFamily (fun _ => formPotential B) q a b W u)
  (hr : IsRotationFamily q a b W u) (c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])

/-- A one-form along the curves in a chart. -/
theorem quaternionTurn_along (hp : p ∈ Icc a b ×ˢ W) (hi : q p ∈ A.chart i '' A.domain i) :
    quaternionTurn (u p.2 p.1 i (inv A i (q p))) ((transportGauge g ho hA hB hq hu hr).along c p) =
      chartTurn (I := I) g ho hA P i (q p)
        (vectorValue (I := I) g ho hA (c (q p)) (q p) (velocity I q p)) := by
  refine Eq.trans (congrArg _ (transportTurn_apply g ho hA hu hr hp hi _)) ?_
  rw [LinearIsometryEquiv.apply_symm_apply, value_eq_vectorValue]

/-- The difference of the potentials along a lift of the curve. -/
theorem formPotential_add_ofForm_sub (hp : p ∈ Icc a b ×ˢ W) {γ : ℝ → Coord n}
    (hγ : ∀ᶠ t in 𝓝 p.1, γ t ∈ A.domain i ∧ A.chart i (γ t) = q (t, p.2)) :
    formPotential (B + ofForm g ho hA P c) i (γ p.1) (deriv γ p.1) -
      formPotential B i (γ p.1) (deriv γ p.1) = skewOf (quaternionTurn (u p.2 p.1 i (γ p.1))
        ((transportGauge g ho hA hB hq hu hr).along c p)) := by
  have hi : q p ∈ A.chart i '' A.domain i := ⟨_, hγ.self_of_nhds.1, hγ.self_of_nhds.2⟩
  have h1 : γ p.1 = inv A i (q p) := by
    rw [← hγ.self_of_nhds.2, inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx)
      hγ.self_of_nhds.1]
  have h2 := formPotential_add_smul B (ofForm (I := I) g ho hA P c) 1 i (γ p.1)
  rw [one_smul, one_smul] at h2
  rw [h2, add_apply, add_sub_cancel_left, formPotential_lift hA hq _ hγ,
    formValue_ofForm g ho hA P c hi, h1, quaternionTurn_along g ho hA hB hq hu hr c hp hi]

/-- **The transport of another connection** in the frames of the bundle. -/
theorem isTransport_mul_conjTurn (hc : ∀ x i, (c x i).re = 0) {a' b' : ℝ} (ha : a < a')
    (hb : b' < b) {y : Y} (hy : y ∈ W) {ρ : ℝ → ℍ[ℝ]}
    (hρ : ∀ t ∈ Icc a' b', HasDerivAt ρ
      (-((transportGauge g ho hA hB hq hu hr).along c (t, y) * ρ t)) t) :
    (rotationFrames P).IsTransport (formPotential (B + ofForm g ho hA P c)) (fun t => q (t, y))
      a' b' fun t i x => u y t i x * conjTurn (ρ t) := by
  refine ((hu.1 y hy).1.mono ha.le hb.le).mul_path
    (β := fun t => skewOf ((transportGauge g ho hA hB hq hu hr).along c (t, y)))
    (fun t ht => hasDerivAt_conjTurn (LoopGauge.re_along _ fun i => hc _ i) (hρ t ht))
    fun t ht j γ _ hγ => ?_
  have hγ' := hγ.self_of_nhds
  have ht' : t ∈ Icc a b := ⟨ha.le.trans ht.1.le, ht.2.le.trans hb.le⟩
  rw [formPotential_add_ofForm_sub g ho hA hB hq hu hr c (p := (t, y)) ⟨ht', hy⟩
    (hγ.mono fun s hs => ⟨hs.1.1, hs.2⟩)]
  exact (skewOf_quaternionTurn (hr y hy t ht' j _ hγ'.1.1 hγ'.2) _).symm

/-- **The transport of another connection** in the frames of a lift. -/
theorem isTransport_mul_quaternion (hc : ∀ x i, (c x i).re = 0) {a' b' : ℝ} (ha : a < a')
    (hb : b' < b) {y : Y} (hy : y ∈ W) {ρ : ℝ → ℍ[ℝ]}
    (hρ : ∀ t ∈ Icc a' b', HasDerivAt ρ
      (-((transportGauge g ho hA hB hq hu hr).along c (t, y) * ρ t)) t)
    {R : Set M} (L : SpinLift P R) {v : ℝ → L.pieces → Coord n → ℍ[ℝ]}
    (hv : (spinFrames L).IsTransport (spinPotential L B) (fun t => q (t, y)) a' b' v)
    (hl : ∀ t ∈ Icc a' b', ∀ (o : L.pieces) (x : Coord n), x ∈ o.1.2 →
      A.chart o.1.1 x = q (t, y) → LiftsRotation (v t o x) (u y t o.1.1 x)) :
    (spinFrames L).IsTransport (spinPotential L (B + ofForm g ho hA P c)) (fun t => q (t, y))
      a' b' fun t o x => v t o x * ρ t := by
  refine hv.mul_path (β := fun t => (transportGauge g ho hA hB hq hu hr).along c (t, y)) hρ
    fun t ht o γ _ hγ => ?_
  have hγ' := hγ.self_of_nhds
  have ht' : t ∈ Icc a b := ⟨ha.le.trans ht.1.le, ht.2.le.trans hb.le⟩
  have h1 := formPotential_add_ofForm_sub g ho hA hB hq hu hr c (p := (t, y)) ⟨ht', hy⟩
    (hγ.mono fun s hs => ⟨((L.isOpen_piece o.1 o.2).2 _ hs.1).1.1, hs.2⟩)
  have h2 := hl t (Ioo_subset_Icc_self ht) o _ hγ'.1 hγ'.2
  set β := (transportGauge g ho hA hB hq hu hr).along c (t, y)
  have hβ : β.re = 0 := LoopGauge.re_along _ fun i => hc _ i
  have h3 : (v t o (γ t) * β * star (v t o (γ t))).re = 0 := by
    rw [← imQuaternion_vecPart hβ]
    exact re_conj _ _
  rw [spinPotential_apply, spinPotential_apply, ← spinCLM_apply, ← spinCLM_apply, ← map_sub, h1,
    spinCLM_apply, spinValue_skewOf, quaternionTurn_of_lifts (isRotation_of_lifts h2) h2,
    imQuaternion_vecPart h3, mul_assoc _ _ (v t o (γ t)), (unit_mul_star h2.1).2, mul_one]

end FurtherProofs.InstantonKnot.Official
