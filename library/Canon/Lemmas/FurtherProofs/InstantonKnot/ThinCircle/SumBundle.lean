/-
The bundle on a sum along a circle with a connection that is joined from given ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Defect
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reidentify
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyConstants
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Joining

/-!
# The bundle of a joined connection

On a sum along a circle let a connection be joined from a constant one on the side of the cylinder
and from one on the other side.  It is made the reference connection, and the fibres are identified
with the quaternions anew.  Then the bundle is that of the constant connection on the side of the
cylinder.  On the other side it is that of the given connection, with another metric.

## Main results

* `FurtherProofs.InstantonKnot.isIdentification_cylinder_recentre`: constant connections on a
  cylinder.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.isIdentification_lower`: the side of the
  cylinder.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.isBundleMap_upper`: the other side.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

variable [MeasurableSpace M] [BorelSpace M]

/-- A function which is a smooth section over an open set and constant off it is measurable. -/
theorem MetricBundle.stronglyMeasurable_piecewise {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {O : Set M}
    (hO : IsOpen O) [DecidablePred (· ∈ O)] {f : M → V} (hf : ∀ x ∈ O, F.IsSmoothAt f x) (c : V) :
    StronglyMeasurable (O.piecewise f fun _ => c) := by
  classical
  refine T.stronglyMeasurable_of_forall fun k => ?_
  have h1 : StronglyMeasurable ((T.source k ∩ O).piecewise (F.read k f) 0) := by
    borelize V
    refine (ContinuousOn.measurable_piecewise (fun x hx => ?_) continuousOn_const
      ((T.isOpen_source k).inter hO).measurableSet).stronglyMeasurable
    exact ((MetricBundle.isSmoothAt_iff hx.1).1 (hf x hx.2)).continuousAt.continuousWithinAt
  refine ⟨O.piecewise (fun x => (F.turn k x).symm ((T.source k ∩ O).piecewise (F.read k f) 0 x))
    fun _ => c, (F.stronglyMeasurable_turn_symm k h1).piecewise hO.measurableSet
      stronglyMeasurable_const, fun x hx => ?_⟩
  by_cases hxO : x ∈ O
  · rw [piecewise_eq_of_mem _ _ _ hxO, piecewise_eq_of_mem _ _ _ hxO,
      piecewise_eq_of_mem _ _ _ (mem_inter hx hxO)]
    exact (F.turn k x).symm_apply_apply _
  · rw [piecewise_eq_of_notMem _ _ _ hxO, piecewise_eq_of_notMem _ _ _ hxO]

end General

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {L : Type*} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] [IsManifold (𝓡 4) ∞ L] {T' : MetricFrame (𝓡 4) L 4}
  {ℓ c ρ r s : ℝ} {U : FlatTube T' ℓ c (-1) ρ} {S : CircleSum N.Slice L M U.map ℓ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {G : T.Stretch}
  {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {A : M → FormSpace} {B' : L → FormSpace}
  {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {w : ℝ × N.Slice → ℍ[ℝ]} {v : M → ℍ[ℝ]}

/-- The covariant derivatives for a constant connection on the cylinder. -/
private theorem deriv_cylinder_recentre (hB : N.bundle.IsConnection B) {φ : ℝ × N.Slice → ℍ[ℝ]}
    {q : ℝ × N.Slice} (hφ : N.bundle.cylinder.IsDiffAt φ q) (i : Fin 4) :
    (N.bundle.recentre hB.1).cylinder.deriv i φ q =
      N.bundle.cylinder.covForm (pathForm fun _ => B) φ q i := by
  have hφ' : (N.bundle.recentre hB.1).cylinder.IsDiffAt φ q := hφ
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [QuaternionBundle.covForm_apply]
    refine (MetricBundle.cylinder_deriv_zero hφ').trans
      ((MetricBundle.cylinder_deriv_zero hφ).symm.trans (Eq.symm ?_))
    show _ + ⁅(0 : ℍ[ℝ]), φ q⁆ = _
    rw [Ring.lie_def, zero_mul, mul_zero, sub_zero]
    exact add_zero _
  · rw [QuaternionBundle.covForm_apply]
    refine (MetricBundle.cylinder_deriv_succ hφ' i).trans
      ((QuaternionBundle.deriv_recentre hB.1 i _ _).trans ?_)
    exact congrArg (· + _) (MetricBundle.cylinder_deriv_succ hφ i).symm

/-- **A constant connection on the cylinder** as the reference connection. -/
theorem isIdentification_cylinder_recentre (hB : N.bundle.IsConnection B) :
    (N.bundle.cylinder.recentre hB.path.isConnection_pathForm.1).IsIdentification
      (N.bundle.recentre hB.1).cylinder.toMetricBundle (.refl _) := by
  refine MetricBundle.isIdentification_of_forall (MetricFrame.isIdentification_refl_iff.2 rfl)
    fun φ q _ hφ => ⟨hφ, fun i => ?_⟩
  have hφ' : N.bundle.cylinder.IsSmoothAt φ q := hφ
  exact (QuaternionBundle.deriv_recentre _ _ _ _).trans
    (deriv_cylinder_recentre hB hφ'.isDiffAt i).symm

namespace CircleSum

omit [MeasurableSpace M] [BorelSpace M] in
/-- A part of the side of the cylinder. -/
theorem IsSplit.isIdentification_symm (h : S.IsSplit W G Q F' Q')
    {lower : OpenPartialHomeomorph M (ℝ × N.Slice)} (hl : lower.target ⊆ S.outer.source)
    (hle : EqOn lower.symm S.outer lower.target) :
    F.IsIdentification N.bundle.cylinder.toMetricBundle lower := by
  have h1 := ((h.isIdentification_outer.restrOpen lower.open_target).of_eqOnSource
    (i := lower.symm) ⟨(inter_eq_right.2 hl).symm, hle⟩).symm
  rwa [lower.symm_symm] at h1

/-- **The side of the cylinder.** -/
theorem IsSplit.isIdentification_lower (h : S.IsSplit W G Q F' Q') (hA : F.IsConnection A)
    (hB : N.bundle.IsConnection B)
    (hw : ∀ q ∈ S.outerPart, N.bundle.cylinder.IsSmoothAt w q ∧ ‖w q‖ = 1)
    (hwA : ∀ q ∈ S.outerPart, A (S.outer q) =
      N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B) q)
    {lower : OpenPartialHomeomorph M (ℝ × N.Slice)} (hl : lower.target ⊆ S.outerPart)
    (hle : EqOn lower.symm S.outer lower.target) (hv : ∀ x, ‖v x‖ = 1) (hm : StronglyMeasurable v)
    (hvw : ∀ x ∈ lower.source, v x = w (lower x)) :
    ((F.recentre hA.1).conjugated hv hm).IsIdentification
      (N.bundle.recentre hB.1).cylinder.toMetricBundle lower := by
  have hlt {x : M} (hx : x ∈ lower.source) : lower x ∈ lower.target := lower.map_source hx
  have hx' {x : M} (hx : x ∈ lower.source) : S.outer (lower x) = x :=
    (hle (hlt hx)).symm.trans (lower.left_inv hx)
  have h1 := h.isIdentification_symm (fun q hq => (hl hq).1) hle
  refine MetricBundle.isIdentification_of_forall h1.toIsIdentification fun φ x hx hφ => ?_
  have hφ' : N.bundle.cylinder.IsSmoothAt φ (lower x) := hφ
  obtain ⟨hws, hwn⟩ := hw _ (hl (hlt hx))
  have h0 : w (lower x) ≠ 0 := norm_ne_zero_iff.1 (hwn.trans_ne one_ne_zero)
  set ψ : ℝ × N.Slice → ℍ[ℝ] := fun q => (w q)⁻¹ * φ q * w q with hψ
  have hψs : N.bundle.cylinder.IsSmoothAt ψ (lower x) := QuaternionBundle.isSmoothAt_mul
    (QuaternionBundle.isSmoothAt_mul (QuaternionBundle.isSmoothAt_inv hws h0) hφ') hws
  have h2 : φ ∘ lower =ᶠ[𝓝 x] fun y => v y * (ψ ∘ lower) y * (v y)⁻¹ := by
    filter_upwards [lower.open_source.mem_nhds hx] with y hy
    have h0 : w (lower y) ≠ 0 :=
      norm_ne_zero_iff.1 ((hw _ (hl (hlt hy))).2.trans_ne one_ne_zero)
    rw [hvw y hy]
    simp [hψ, mul_assoc, h0]
  have h3 : F.IsSmoothAt (ψ ∘ lower) x := (h1.isSmoothAt_comp_iff hx).2 hψs
  refine ⟨((QuaternionBundle.isSmoothAt_conjugated (F := F.recentre hA.1) hv hm).2
    h3).congr_of_eventuallyEq h2, fun i => ?_⟩
  rw [deriv_cylinder_recentre hB hφ'.isDiffAt, MetricBundle.deriv_congr_of_eventuallyEq h2,
    QuaternionBundle.deriv_conjugated, QuaternionBundle.deriv_recentre, h1.deriv_comp hx
      hψs.isDiffAt]
  have h4 := QuaternionBundle.covForm_gaugeTransform (A := pathForm fun _ => B) hws h0
    hφ'.isDiffAt i
  rw [QuaternionBundle.covForm_apply, ← hwA _ (hl (hlt hx)), hx' hx] at h4
  refine (congrArg (fun p => v x * p * (v x)⁻¹) h4).trans ?_
  rw [hvw x hx]
  simp [mul_assoc, h0]

/-- **The other side.** -/
theorem IsSplit.isBundleMap_upper (h : S.IsSplit W G Q F' Q') (hA : F.IsConnection A)
    (hB' : F'.IsConnection B') {upper : OpenPartialHomeomorph M L}
    (hu : upper.target ⊆ S.inner.source) (hue : EqOn upper.symm S.inner upper.target)
    (hAB : ∀ p ∈ upper.target, G.components A (S.inner p) = B' p) (hv : ∀ x, ‖v x‖ = 1)
    (hm : StronglyMeasurable v) : T.IsPositive T' upper ∧
      ((F.recentre hA.1).conjugated hv hm).IsBundleMap (F'.recentre hB'.1) upper
        (fun x => (Official.conjugation (v x) (hv x)).symm) G.inv.toFun 0 := by
  have h1 : (F.stretch G).IsIdentification F'.toMetricBundle upper := by
    have h2 := ((h.isIdentification_inner.restrOpen upper.open_target).of_eqOnSource
      (i := upper.symm) ⟨(inter_eq_right.2 hu).symm, hue⟩).symm
    rwa [upper.symm_symm] at h2
  have hx' {x : M} (hx : x ∈ upper.source) : S.inner (upper x) = x :=
    (hue (upper.map_source hx)).symm.trans (upper.left_inv hx)
  have h2 (i : Fin 4) {x : M} (hx : x ∈ upper.source) : mfderiv I (𝓡 4) upper x (T.frame i x) =
      ∑ l, G.inv.toFun x i l • T'.frame l (upper x) := by
    have h3 := sum_mul_smul (G.toFun x)⁻¹ (G.toFun x) (fun j => T.frame j x) i
    rw [Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit] at h3
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at h3
    rw [h3, map_sum]
    exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
      (congrArg (_ • ·) (h1.mfderiv_frame l x hx))
  refine ⟨⟨h1.contMDiffOn, h1.contMDiffOn_symm, fun x hx => ⟨_, G.inv.det_pos x, fun i => h2 i hx⟩⟩,
    h1.contMDiffOn, h1.contMDiffOn_symm, fun i hx => h2 i hx,
    fun x p q => conjugation_symm_mul (hv x) p q, MetricBundle.isCovered_of_forall
      fun φ x hx hφ => ?_, fun _ _ => rfl, fun {x φ} i hx hφ => ?_⟩
  · exact (MetricBundle.isSmoothAt_reidentify _).2 ((h1.isSmoothAt_comp_iff hx).2 hφ)
  · have h3 : F'.IsDiffAt φ (upper x) := hφ
    have h4 (l : Fin 4) : (F'.recentre hB'.1).deriv l φ (upper x) =
        G.components (F.covForm A (φ ∘ upper)) x l := by
      rw [QuaternionBundle.deriv_recentre, ← h1.deriv_comp hx h3,
        ← QuaternionBundle.covForm_components, QuaternionBundle.covForm_apply,
        ← hAB _ (upper.map_source hx), hx' hx]
      rfl
    refine (MetricBundle.deriv_reidentify _ i (φ ∘ upper) x).trans ?_
    have h5 : (F.recentre hA.1).deriv i (φ ∘ upper) x =
        ∑ l, G.inv.toFun x i l • G.components (F.covForm A (φ ∘ upper)) x l :=
      (QuaternionBundle.deriv_recentre hA.1 i _ x).trans (congrArg (fun a : FormSpace => a i)
        (congrFun (G.components_inv (F.covForm A (φ ∘ upper))) x)).symm
    simp only [h4, h5]
    refine (sub_eq_self.2 ?_).symm
    show (0 : ℍ[ℝ]) * _ - _ * 0 = 0
    rw [zero_mul, mul_zero, sub_zero]

end CircleSum

end FurtherProofs.InstantonKnot
