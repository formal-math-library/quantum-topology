/-
Fibres of the bundle of quaternion algebras over the singular set of a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedClosed
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Forms

/-!
# Fibres over the singular set of a bifold

At a singular point of a bifold whose stabiliser has order two it acts on the fibre of each bundle.
So not all vectors of the fibre of the bundle of quaternion algebras are values of smooth sections.
In dimension three there are such points near each singular point.

## Main results

* `FurtherProofs.Orbifold.Official.exists_forall_apply_ne`: such a vector.
* `FurtherProofs.Orbifold.Official.isTwistedAt_quaternionBundle`: all singular points of a bifold
  of dimension three.
-/

open scoped Manifold Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame (imQuaternion_injective imQuaternion_vecPart vecPart)
open InstantonWeb.FlatModel (im_re)
open FurtherProofs.InstantonKnot.Official (imAction_apply quaternionTurn quaternionTurn_eq
  quaternionTurn_spinValue_of_mul skewOf_quaternionTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A} (hB : P.IsConnection B)

/-- **The fibre over a singular point** with a stabiliser of order two: not all of its vectors are
values of smooth sections. -/
theorem exists_forall_apply_ne {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) {s : Fin n → ℤˣ}
    (hs : s ∈ signGroup (A.axes i)) (h1 : s ≠ 1) (hsx : signAct s x = x)
    (hst : ∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s) :
    ∃ v, ∀ f, (quaternionBundle g ho hA hB).IsSmooth f → f (A.chart i x) ≠ v := by
  by_contra! h
  have hl : A.IsLift i i (A.domain i) (signAct s) :=
    ⟨A.isOpen_domain i, Subset.rfl, fun z hz => A.stable_domain i s hs hz,
      (contDiff_signAct s).contDiffOn, fun z hz => ((A.chart_eq_iff i z hz _
        (A.stable_domain i s hs hz)).2 ⟨s, hs, rfl⟩).symm⟩
  obtain ⟨k, K⟩ := exists_isFrameChange P hl
  have hk := K.isRotation hx
  refine P.nontrivial_action i x hx s hs h1 hsx hst (A.domain i) k (A.isOpen_domain i) hx
    K.contDiffOn.continuousOn (fun r hr hr' => K.apply_eq hr hr'.2) ?_
  obtain ⟨U, t, ht, hU, -, hT⟩ := exists_isFrameChange_toChosen P hx
  replace ht := ht.isRotation hU
  rw [hT] at ht
  -- a section with a given value in the chart
  refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
  obtain ⟨f, hf, hfv⟩ := h (quaternionTurn (turnChosen P i x) (imQuaternion v))
  have h2 : ofSection P f i x = skewOf (imQuaternion v) := by
    rw [ofSection, if_pos hx, hfv, mul_assoc, skewOf_quaternionTurn ht, ← mul_assoc, ht.1, one_mul]
  have h3 := K.mul_zeroForm (isZeroForm_ofSection g ho hA hB hf) hx
  rw [hsx, h2] at h3
  have h4 := quaternionTurn_spinValue_of_mul hk (star_skewOf _) h3
  have h5 : vecPart (imQuaternion v) = v := imQuaternion_injective (imQuaternion_vecPart (im_re v))
  rwa [spinValue_skewOf, h5, quaternionTurn_eq hk, im_re, Quaternion.coe_zero, zero_add,
    imAction_apply, h5] at h4

/-- Near a point of space which a sign change fixes there are points with a stabiliser of order
two. -/
private theorem exists_stabiliser {T : Finset (Fin 3)} {y : Coord 3} (hy : ¬IsFree T y)
    {W : Set (Coord 3)} (hW : W ∈ 𝓝 y) : ∃ z ∈ W, ∃ s ∈ signGroup T, s ≠ 1 ∧ signAct s z = z ∧
      ∀ s' ∈ signGroup T, signAct s' z = z → s' = 1 ∨ s' = s := by
  obtain ⟨s, hs, hsy, h1⟩ : ∃ s ∈ signGroup T, signAct s y = y ∧ s ≠ 1 := by
    simpa only [IsFree, not_forall, exists_prop] using hy
  have h2 : ∀ s : Fin 3 → ℤˣ, ∏ k, s k = 1 → s ≠ 1 → ∃ k, s k = 1 ∧ ∀ j, j ≠ k → s j = -1 := by
    decide
  obtain ⟨k, hk, hj⟩ := h2 s hs.2 h1
  have h3 : Tendsto (fun t : ℝ => y + t • EuclideanSpace.single k 1) (𝓝 0) (𝓝 y) := by
    have h : ContinuousAt (fun t : ℝ => y + t • EuclideanSpace.single k (1 : ℝ)) 0 := by fun_prop
    simpa [ContinuousAt] using h
  obtain ⟨t, ht, htW⟩ := (dense_compl_singleton (-y k)).inter_nhds_nonempty (h3 hW)
  have h4 (s : Fin 3 → ℤˣ) (z : Coord 3) (j : Fin 3) : signAct s z j = ((s j : ℤ) : ℝ) * z j := rfl
  refine ⟨_, htW, s, hs, h1, PiLp.ext fun j => ?_, fun s' hs' hz => ?_⟩
  · rw [h4]
    by_cases h : j = k
    · simp [h, hk]
    · have h5 := congrArg (fun z : Coord 3 => z j) hsy
      rw [h4, hj j h] at h5
      have h6 : y j = 0 := by push_cast at h5; linarith
      simp [h, h6]
  · have h5 := congrArg (fun z : Coord 3 => z k) hz
    have h6 : s' k = 1 := by
      refine (Int.units_eq_one_or _).resolve_right fun h => ht ?_
      rw [h4, h] at h5
      simp at h5
      exact (by linarith : t = -y k)
    have h7 : ∀ (s : Fin 3 → ℤˣ) k, ∏ j, s j = 1 → s k = 1 → s = 1 ∨ ∀ j, j ≠ k → s j = -1 := by
      decide
    refine (h7 s' k hs'.2 h6).imp_right fun h => funext fun j => ?_
    by_cases hjk : j = k
    · rw [hjk, h6, hk]
    · rw [h j hjk, hj j hjk]

/-- **The fibres over the singular points** of a bifold of dimension three are twisted. -/
theorem isTwistedAt_quaternionBundle {A : BifoldAtlas 3 I M S} (g : BifoldMetric A)
    (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
    (hB : P.IsConnection B) {p : Bifold A} (hp : p ∈ S) :
    (quaternionBundle g ho hA hB).IsTwistedAt p := by
  by_contra h0
  set i := Over.index (lift p : Over A)
  have hpi : A.chart i (Over.coord (lift p : Over A)) = p :=
    (chart_coord (lift p : Over A)).trans (proj_lift p)
  have hd := (A.isOpen_domain i).mem_nhds (Over.coord_mem (lift p : Over A))
  have h1 := QuaternionBundle.isClosed_setOf_isTwistedAt.isOpen_compl.mem_nhds h0
  obtain ⟨z, ⟨hz, hzp⟩, s, hs, hs1, hsz, hst⟩ := exists_stabiliser
    ((A.chart_mem_iff i _ (Over.coord_mem _)).1 (hpi.symm ▸ hp)) (inter_mem hd
      (((A.continuousOn_chart i).continuousAt hd).eventually (hpi.symm ▸ h1)))
  obtain ⟨v, hv⟩ := exists_forall_apply_ne g ho hA hB hz hs hs1 hsz hst
  refine hzp ⟨v, fun f hf hfv => ?_⟩
  obtain ⟨f', hf', hff'⟩ := QuaternionBundle.exists_isSmooth_of_isSmoothAt hf
  exact hv f' hf' (hff'.trans hfv)

end FurtherProofs.Orbifold.Official
