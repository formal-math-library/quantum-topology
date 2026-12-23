/-
Parallel transport of the frames of a bifold bundle as gauges along families of curves.
-/
import Canon.Lemmas.GaugeAnalysis.WebFrameFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.CurveDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Transport

/-!
# Gauges from parallel transport

The transports of a bifold bundle along a smooth family of curves, a rotation in each frame over
their points, act on the fibres of its quaternion bundle.  Their inverses are gauges along the
curves which are parallel for the connection of the bundle.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.transportGauge`: the gauges.

## Main results

* `FurtherProofs.InstantonKnot.Official.transportTurn_apply`: the gauges in a chart.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- The inverse of the automorphism over a rotation. -/
theorem quaternionTurn_symm {h : End3} (hh : IsRotation h) (v : ℍ[ℝ]) :
    (quaternionTurn h).symm v = (v.re : ℍ[ℝ]) + imAction (star h) v := by
  rw [LinearIsometryEquiv.symm_apply_eq, quaternionTurn_eq hh, map_add, imAction_coe, zero_add,
    ← imAction_mul_apply, FrameHolonomy.mul_star_of_isRotation hh]
  conv_lhs => rw [← re_add_imQuaternion_vecPart v]
  congr 1
  simp [imAction_apply, im_re]

/-- The derivative of a path read back through rotations which solve the equation of transport. -/
theorem hasDerivAt_quaternionTurn_symm {R : ℝ → End3} {a : End3} {φ : ℝ → ℍ[ℝ]} {φ' : ℍ[ℝ]} {t : ℝ}
    (ha : star a = -a) (hR : HasDerivAt R (-a * R t) t) (hφ : HasDerivAt φ φ' t)
    (hrot : ∀ᶠ s in 𝓝 t, IsRotation (R s)) :
    HasDerivAt (fun s => (quaternionTurn (R s)).symm (φ s))
      ((quaternionTurn (R t)).symm (φ' + imAction a (φ t))) t := by
  have h1 (h : End3) (hh : IsRotation h) (v : ℍ[ℝ]) :
      (quaternionTurn h).symm v = v + imAction.toContinuousBilinearMap (star h - 1) v := by
    have hv : (v.re : ℍ[ℝ]) = v - imAction 1 v :=
      eq_sub_of_add_eq (re_add_imQuaternion_vecPart v)
    rw [quaternionTurn_symm hh, LinearMap.toContinuousBilinearMap_apply, map_sub,
      LinearMap.sub_apply, hv]
    abel
  have hs : HasDerivAt (fun s => star (R s) - 1) (star (R t) * a) t :=
    (hR.star.sub_const 1).congr_deriv (by rw [star_mul, ← ha, star_star])
  refine ((hφ.add (imAction.toContinuousBilinearMap.hasDerivAt_of_bilinear (fun _ => hs)
    fun _ => hφ)).congr_of_eventuallyEq (hrot.mono fun s hs => h1 _ hs _)).congr_deriv ?_
  have h2 : (quaternionTurn (R t)).symm (imAction a (φ t)) = imAction (star (R t) * a) (φ t) := by
    rw [quaternionTurn_symm hrot.self_of_nhds, imAction_mul_apply, imAction_apply a, im_re]
    simp
  rw [map_add, h2, h1 _ hrot.self_of_nhds, add_assoc]
  rfl

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℝ × Y → M} {a b : ℝ}
  {W : Set Y} {u : Y → ℝ → A.Index → Coord n → End3} {i : A.Index} {p : ℝ × Y}

/-- The frames over the points of the curves are rotations. -/
def IsRotationFamily (q : ℝ × Y → M) (a b : ℝ) (W : Set Y)
    (u : Y → ℝ → A.Index → Coord n → End3) : Prop :=
  ∀ y ∈ W, ∀ t ∈ Icc a b, ∀ i, ∀ x ∈ A.domain i, A.chart i x = q (t, y) → IsRotation (u y t i x)

include hA in
/-- The lifts of the curves to a chart. -/
theorem contDiffAt_inv_comp (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q)
    (hi : q p ∈ A.chart i '' A.domain i) : ContDiffAt ℝ ∞ (fun p => inv A i (q p)) p :=
  (((wholeSection (I := I) (hA i)).contMDiffOn_toFun.contMDiffAt
    ((wholeSection (hA i)).isOpen_baseSet.mem_nhds hi)).comp p (hq p)).contDiffAt

omit [FiniteDimensional ℝ E] in
/-- The lifts lie in the chart and over the curves. -/
theorem eventually_inv_comp (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q)
    (hi : q p ∈ A.chart i '' A.domain i) : ∀ᶠ p in 𝓝 p, inv A i (q p) ∈ (rotationFrames P).dom i ∧
      (rotationFrames P).chart i (inv A i (q p)) = q p := by
  filter_upwards [hq.continuous.continuousAt.preimage_mem_nhds
    ((A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).mem_nhds hi)] with p hp
  exact ⟨⟨(inv_spec hp).1, isFree_of_mem_domain (inv_spec hp).1⟩, (inv_spec hp).2⟩

variable [LindelofSpace M]

/-- The fibre of the quaternion bundle at a point of the curves, carried back to the start. -/
def transportTurn (q : ℝ × Y → M) (u : Y → ℝ → A.Index → Coord n → End3) (p : ℝ × Y) :
    ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (quaternionTurn (u p.2 p.1 (baseChart (I := I) g ho hA (q p))
    (inv A (baseChart (I := I) g ho hA (q p)) (q p)))).symm

/-- The gauges in a chart. -/
theorem transportTurn_apply
    (hu : (rotationFrames P).IsTransportFamily (fun _ => formPotential B) q a b W u)
    (hr : IsRotationFamily q a b W u) (hp : p ∈ Icc a b ×ˢ W)
    (hi : q p ∈ A.chart i '' A.domain i) (v : ℍ[ℝ]) :
    transportTurn g ho hA q u p v = (quaternionTurn (u p.2 p.1 i (inv A i (q p)))).symm
      (chartTurn (I := I) g ho hA P i (q p) v) := by
  have hb := mem_baseChart (I := I) g ho hA (q p)
  set j := baseChart (I := I) g ho hA (q p)
  have hj := inv_spec hb
  have hi' := inv_spec hi
  have h1 : u p.2 p.1 i (inv A i (q p)) =
      change (I := I) P hA i j (q p) * u p.2 p.1 j (inv A j (q p)) :=
    (hu.1 p.2 hp.2).1.1 p.1 hp.1 j i _ ⟨hj.1, isFree_of_mem_domain hj.1⟩ _
      ⟨hi'.1, isFree_of_mem_domain hi'.1⟩ hj.2 hi'.2
  refine ((LinearIsometryEquiv.symm_apply_eq _).2 ?_).symm
  rw [h1, quaternionTurn_mul_apply (isRotation_change P hA hi hb)
    (hr p.2 hp.2 p.1 hp.1 j _ hj.1 hj.2), transportTurn, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The covariant derivative of a section on a tangent vector, in a chart. -/
theorem mfderiv_read (hB : P.IsConnection B) {k : (frameCover (I := I) g ho hA).Index} {x : M}
    (hk : x ∈ A.chart k.1 '' A.domain k.1) {f : M → ℍ[ℝ]}
    (hf : (quaternionBundle g ho hA hB).IsSmooth f) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℍ[ℝ]) ((quaternionBundle g ho hA hB).read k f) x v =
      (quaternionBundle g ho hA hB).turn k x ((frameCover (I := I) g ho hA).toMetricFrame.value
        ((quaternionBundle g ho hA hB).gradient f x) x v) -
          imAction (formValue B k.1 x v) ((quaternionBundle g ho hA hB).read k f x) := by
  set T := (frameCover (I := I) g ho hA).toMetricFrame
  set F := quaternionBundle g ho hA hB
  have h1 (i : Fin n) : F.turn k x (F.gradient f x i) =
      frameDeriv T.frame i (F.read k f) x + imAction (formValue B k.1 x (T.frame i x))
        (F.read k f x) :=
    F.toMetricBundle.turn_deriv hk (hf.isDiffAt x) i
  have h2 : mfderiv I 𝓘(ℝ, ℍ[ℝ]) (F.read k f) x v =
      ∑ i, T.coeff i x v • frameDeriv T.frame i (F.read k f) x := by
    conv_lhs => rw [← T.sum_coeff_smul x v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have h3 : imAction (formValue B k.1 x v) (F.read k f x) =
      ∑ i, T.coeff i x v • imAction (formValue B k.1 x (T.frame i x)) (F.read k f x) := by
    conv_lhs => rw [← T.sum_coeff_smul x v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [T.value_apply, map_sum, h2, h3]
  simp only [map_smul, h1, smul_add, Finset.sum_add_distrib, add_sub_cancel_right]
  rfl

/-- **Gauges from parallel transport.** -/
def transportGauge (hB : P.IsConnection B) (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q)
    (hu : (rotationFrames P).IsTransportFamily (fun _ => formPotential B) q a b W u)
    (hr : IsRotationFamily q a b W u) :
    LoopGauge (quaternionBundle g ho hA hB) q (Ioo a b ×ˢ W) where
  turn := transportTurn g ho hA q u
  turn_mul p v w := by
    refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    rw [quaternionTurn_mul]
    unfold transportTurn
    simp only [LinearIsometryEquiv.apply_symm_apply]
  contDiffOn_turn k v p hp := by
    obtain ⟨⟨ht, hy⟩, hk⟩ := hp
    have h1 := hu.2 k.1 _ p.1 p.2 ht hy (contDiffAt_inv_comp hA hq hk) (eventually_inv_comp hq hk)
    have h2 := (imAction.flip v).toContinuousLinearMap.contDiff.contDiffAt.comp p
      ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contDiffAt.comp p h1)
    have h3 : ∀ r ∈ (Ioo a b ×ˢ W) ∩ q ⁻¹' (frameCover (I := I) g ho hA).toMetricFrame.source k,
        transportTurn g ho hA q u r (((quaternionBundle g ho hA hB).turn k (q r)).symm v) =
          (v.re : ℍ[ℝ]) + imAction (star (u r.2 r.1 k.1 (inv A k.1 (q r)))) v := fun r hr' => by
      have hr'' := Ioo_subset_Icc_self hr'.1.1
      have hi := inv_spec hr'.2
      rw [transportTurn_apply g ho hA hu hr ⟨hr'', hr'.1.2⟩ hr'.2,
        ← turn_eq_chartTurn g ho hA hB hr'.2, LinearIsometryEquiv.apply_symm_apply,
        quaternionTurn_symm (hr r.2 hr'.1.2 r.1 hr'' k.1 _ hi.1 hi.2)]
    exact ((contDiffAt_const (c := (v.re : ℍ[ℝ]))).add h2).contDiffWithinAt.congr h3
      (h3 p ⟨⟨ht, hy⟩, hk⟩)
  hasDerivAt_turn {f p} hf hp := by
    obtain ⟨ht, hy⟩ := hp
    set k := (frameCover (I := I) g ho hA).toMetricFrame.index (q p)
    have hk : q p ∈ A.chart k.1 '' A.domain k.1 :=
      (frameCover (I := I) g ho hA).toMetricFrame.mem_source_index (q p)
    set γ : ℝ → Coord n := fun t => inv A k.1 (q (t, p.2))
    have hl : ContDiff ℝ ∞ fun t : ℝ => (t, p.2) := contDiff_id.prodMk contDiff_const
    have hγ : ContDiffAt ℝ ∞ γ p.1 := ContDiffAt.comp (g := fun r => inv A k.1 (q r))
      (f := fun t : ℝ => (t, p.2)) p.1 (contDiffAt_inv_comp hA hq hk) hl.contDiffAt
    have hev := (hl.continuous.continuousAt (x := p.1)).eventually
      (eventually_inv_comp (P := P) hq hk)
    have hR := (hu.1 p.2 hy).1.hasDerivAt ht (hγ.of_le (by simp)) hev
    have hd : deriv γ p.1 = coordinates A k.1 (q p) (velocity I q p) :=
      (hasDerivAt_comp_velocity hq (((wholeSection (I := I) (hA k.1)).contMDiffOn_toFun.contMDiffAt
        ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hk)).mdifferentiableAt (by simp))).deriv
    have ha : formPotential B k.1 (γ p.1) (deriv γ p.1) =
        formValue B k.1 (q p) (velocity I q p) := by
      rw [formPotential_apply, formValue_apply, hd]
    rw [ha] at hR
    have hev' : ∀ᶠ t in 𝓝 p.1, t ∈ Ioo a b ∧ q (t, p.2) ∈ A.chart k.1 '' A.domain k.1 := by
      filter_upwards [hev, Ioo_mem_nhds ht.1 ht.2] with t h1 h2
      exact ⟨h2, _, h1.1.1, h1.2⟩
    have hφ := hasDerivAt_comp_velocity hq (hf.isDiffAt (q p))
    have h1 := hasDerivAt_quaternionTurn_symm (star_formValue hB.2.2.1 k.1 (q p) (velocity I q p))
      hR hφ (hev'.mono fun t h => hr p.2 hy t (Ioo_subset_Icc_self h.1) k.1 _ (inv_spec h.2).1
        (inv_spec h.2).2)
    refine (h1.congr_of_eventuallyEq (hev'.mono fun t h => ?_)).congr_deriv ?_
    · rw [transportTurn_apply g ho hA hu hr (p := (t, p.2)) ⟨Ioo_subset_Icc_self h.1, hy⟩ h.2,
        ← turn_eq_chartTurn g ho hA hB h.2]
      rfl
    · rw [transportTurn_apply g ho hA hu hr ⟨Ioo_subset_Icc_self ht, hy⟩ hk,
        ← turn_eq_chartTurn g ho hA hB hk]
      exact congrArg _ ((congrArg (· + imAction _ _) (mfderiv_read g ho hA hB hk hf _)).trans
        (sub_add_cancel _ _))

end FurtherProofs.InstantonKnot.Official
