/-
Bundles which the moves keep at the regular points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DenseIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Bundle

/-!
# Invariance at the regular points

A bundle with a connection on the manifold over an orbifold is invariant if the moves identify it
with itself at the regular points and the maps of the fibres extend smoothly to the other points.
Then it is a bundle over the orbifold.

## Main definitions

* `FurtherProofs.Orbifold.frameOfMoves`, `FurtherProofs.Orbifold.bundleOfMoves`: the metric and
  the bundle over the orbifold.

## Main results

* `FurtherProofs.Orbifold.exists_isInvariant`: invariance.
* `FurtherProofs.Orbifold.exists_isCovered_bundleOfMoves`: the isomorphism with the given bundle.
* `FurtherProofs.Orbifold.isLift_bundleOfMoves`: identifications with other bundles.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace InvariantMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : InstantonKnot.MetricFrame I (Cover I X) n}
  {F : InstantonKnot.QuaternionBundle T}

/-- **Invariance is checked on a dense open set** which the moves keep. -/
theorem exists_isInvariant {R : Set (Cover I X)} {hR : IsOpen R} (hd : Dense R)
    (hmR : ∀ (m : Move I X) {y}, y ∈ (move m).source → y ∈ R → move m y ∈ R)
    (h : ∀ m : Move I X, F.IsIdentificationOn F.toMetricBundle (move m) hR) :
    ∃ U, IsInvariant (fun m => (h m).isIsometry hd) F.toMetricBundle U ∧
      (∀ m y p q, U m y (p * q) = U m y p * U m y q) ∧
        ∀ m, ∀ y ∈ (move m).source ∩ R, U m y = .refl ℝ ℍ[ℝ] := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  choose U B hB hU using fun m =>
    InstantonKnot.QuaternionBundle.exists_isBundleMap_of_dense hd (h m)
  refine ⟨U, ⟨fun m => (hB m).isCovered, fun {m y φ} i hy hφ => ?_, fun {m y} v hm => ?_⟩,
    fun m => (hB m).map_mul, hU⟩
  · have h1 : B m y = spin (fun m => (h m).isIsometry hd) m (move m y) :=
      T.eq_of_sum_smul_frame_eq fun i => ((hB m).mfderiv_frame i hy).symm.trans
        (mfderiv_move_frame (fun m => (h m).isIsometry hd) hy i)
    have h2 := (hB m).deriv_comp i hy hφ.isDiffAt
    rw [h1, PiLp.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_zero, sub_zero] at h2
    exact h2
  · set x : Cover I X := lift (proj y)
    have h1 := lift_mem_source y
    have h2 := lift_mem_source (move m y)
    have h3 := move_base (move m y)
    rw [proj_move m hm.1] at h2 h3
    have hk := T.mem_source_index x
    have hl := T.mem_source_index (move m y)
    set k := T.index x
    set l := T.index (move m y)
    set j := (move (base y)).trans (move m)
    have hj : x ∈ j.source := ⟨h1, (congrArg (· ∈ (move m).source) (move_base y)).mpr hm.1⟩
    have hjx : j x = move m y := congrArg (move m) (move_base y)
    have h4 := ((hB (base y)).isCovered.trans (hB m).isCovered (h _).contMDiffOn l k x hj
      (hjx.symm ▸ hl) hk).continuousAt
    have h5 := ((hB (base (move m y))).isCovered l k x h2 (h3.symm ▸ hl) hk).continuousAt
    have : (𝓝[R] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd x)
    have h6 := tendsto_nhds_unique_of_eventuallyEq (h4.tendsto.mono_left nhdsWithin_le_nhds)
      (h5.tendsto.mono_left (nhdsWithin_le_nhds (s := R))) (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (j.open_source.mem_nhds hj),
          mem_nhdsWithin_of_mem_nhds ((move _).open_source.mem_nhds h2),
          mem_nhdsWithin_of_mem_nhds hm.comp_eventuallyEq] with z hz hz1 hz2 hz3
        refine ContinuousLinearMap.ext fun v => ?_
        have h7 : U m (move (base y) z) = .refl ℝ ℍ[ℝ] := hU _ _ ⟨hz1.2, hmR _ hz1.1 hz⟩
        have h8 : move (base (move m y)) z = j z := hz3.symm
        simp [InstantonKnot.MetricBundle.readMap, hU _ z ⟨hz1.1, hz⟩, h7, hU _ z ⟨hz2, hz⟩, h8]
        rfl)
    refine (F.turn l (move m y)).injective ?_
    have h7 := congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L (F.turn k x v)) h6
    have h8 : move (base y) x = y := move_base y
    have h9 : move (base (move m y)) x = move m y := h3
    simpa [InstantonKnot.MetricBundle.readMap, h8, h9] using h7

variable [I.Boundaryless]
  (h : ∀ m : Move I X, F.IsIdentificationOn F.toMetricBundle (move m) isOpen_regular)

include h in
/-- Invariance at the regular points. -/
private theorem exists_at_regular :
    ∃ U, IsInvariant (fun m => (h m).isIsometry dense_regular) F.toMetricBundle U ∧
      (∀ m y p q, U m y (p * q) = U m y p * U m y q) ∧
        ∀ m, ∀ y ∈ (move m).source ∩ regular, U m y = .refl ℝ ℍ[ℝ] :=
  exists_isInvariant dense_regular (fun m _ hy => (move_mem_regular_iff m hy).2) h

/-- The metric on the orbifold. -/
def frameOfMoves : MetricFrame I X n := metricFrame fun m => (h m).isIsometry dense_regular

/-- The bundle over the orbifold. -/
def bundleOfMoves : QuaternionBundle (frameOfMoves h) :=
  (exists_at_regular h).choose_spec.1.quaternionBundle (exists_at_regular h).choose_spec.2.1

/-- The map from the fibre over the chosen point to another one. -/
private def fibreMap (y : Cover I X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (exists_at_regular h).choose (base y) (lift (proj y))

private theorem fibreMap_of_mem {y : Cover I X} (hy : y = lift (proj y) ∨ y ∈ regular) :
    fibreMap h y = .refl ℝ ℍ[ℝ] := by
  obtain hy | hy := hy
  · rw [fibreMap, hy, proj_lift]
    exact LinearIsometryEquiv.ext ((exists_at_regular h).choose_spec.1.apply_lift _)
  · exact (exists_at_regular h).choose_spec.2.2 _ _
      ⟨lift_mem_source y, lift_mem_regular_iff.2 hy⟩

private theorem spin_of_mem {y : Cover I X} (hy : y = lift (proj y) ∨ y ∈ regular) :
    spin (fun m => (h m).isIsometry dense_regular) (base y) y = 1 := by
  obtain hy | hy := hy
  · rw [hy]
    exact spin_base_lift _ _
  · have h1 := lift_mem_source y
    have h2 : spin (fun m => (h m).isIsometry dense_regular) (base y)
        (move (base y) (lift (proj y))) = 1 := T.eq_of_sum_smul_frame_eq fun i =>
      (mfderiv_move_frame (fun m => (h m).isIsometry dense_regular) h1 i).symm.trans
        (((h (base y)).isIdentification.mfderiv_frame i _ ⟨h1, lift_mem_regular_iff.2 hy⟩).trans
          (Eq.trans (b := T.frame i (move (base y) (lift (proj y)))) rfl
            (by simp [Matrix.one_apply])))
    rwa [move_base] at h2

private theorem frame_of_mem {y : Cover I X} (hy : y = lift (proj y) ∨ y ∈ regular) (i : Fin n) :
    (frameOfMoves h).cover.frame i y = T.frame i y := by
  have h1 : (frameOfMoves h).cover.frame i y = ∑ l, spin
    (fun m => (h m).isIsometry dense_regular) (base y) y i l • T.frame l y := rfl
  rw [h1, spin_of_mem h hy]
  simp [Matrix.one_apply]

/-- Frames of the orbifold which are the given ones on the manifold are identified with those of the
metric on the orbifold. -/
theorem isIdentification_frameOfMoves {T₁ : MetricFrame I X n} (hT : T₁.cover.frame = T.frame) :
    (frameOfMoves h).IsIdentification T₁ (.refl X) := fun x _ =>
  ⟨_, isLift_ofSet isOpen_univ (mem_univ x), fun i z hz hz' => by
    show mfderiv I I id z ((frameOfMoves h).cover.frame i z) = T₁.cover.frame i z
    rw [mfderiv_id, frame_of_mem h (hz'.imp (fun h1 => by rw [h1, proj_lift]) id), hT]
    rfl⟩

/-- The smooth sections of the given bundle and of the one over the orbifold. -/
private theorem isSmoothAt_cover_iff {φ : Cover I X → ℍ[ℝ]} {y : Cover I X} :
    (bundleOfMoves h).cover.IsSmoothAt φ y ↔ F.IsSmoothAt (fun y => fibreMap h y (φ y)) y := by
  have h3 := (exists_at_regular h).choose_spec.1.isSmoothAt_cover
    (φ := fun y => fibreMap h y (φ y)) (y := y)
  refine Iff.trans (iff_of_eq (congrArg (InstantonKnot.MetricBundle.IsSmoothAt _ · y)
    (funext fun y => ?_))) h3
  exact ((fibreMap h y).symm_apply_apply _).symm

/-- **The given bundle is isomorphic** to the one over the orbifold.  At the regular points the
isomorphism is the identity. -/
theorem exists_isCovered_bundleOfMoves : ∃ W, F.toMetricBundle.IsCovered (bundleOfMoves h).cover
    (.refl (Cover I X)) W ∧ ∀ y ∈ regular, W y = .refl ℝ ℍ[ℝ] :=
  ⟨fun y => (fibreMap h y).symm, InstantonKnot.MetricBundle.isCovered_of_forall fun _ _ _ hφ =>
    (isSmoothAt_cover_iff h).1 hφ, fun _ hy =>
      congrArg LinearIsometryEquiv.symm (fibreMap_of_mem h (.inr hy))⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n} {F' : MetricBundle T' ℍ[ℝ]}
  {j : OpenPartialHomeomorph X' X} {x : X'} {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}

/-- **Other bundles are identified with the one over the orbifold** if they are so on the manifolds
over the orbifolds. -/
theorem isLift_bundleOfMoves (hl : OrbifoldSpace.IsLift j x e)
    (he : F'.cover.IsIdentification F.toMetricBundle e) :
    F'.IsLift (bundleOfMoves h).toMetricBundle j x e := by
  have hU := (exists_at_regular h).choose_spec.1
  have h1 {y : Cover I' X'} (hy : y ∈ e.source) (hy' : y ∈ insert (lift x) regular) :
      e y = lift (proj (e y)) ∨ e y ∈ regular := hy'.imp
    (fun h2 : y = lift x => by rw [h2, hl.apply_lift, proj_lift]) (hl.mem_regular_iff hy).2
  have h2 {φ : Cover I X → ℍ[ℝ]} {y : Cover I X} := isSmoothAt_cover_iff h (φ := φ) (y := y)
  have h4 : F'.cover.IsCovered (bundleOfMoves h).cover e fun y => (fibreMap h (e y)).symm :=
    InstantonKnot.MetricBundle.isCovered_of_forall fun φ y hy hφ =>
      (he.isSmoothAt_comp_iff hy).2 (h2.1 hφ)
  have hk := (frameOfMoves h).cover.mem_source_index (lift (j x))
  have hl' := T'.cover.mem_source_index (lift x)
  refine ⟨⟨hl, fun i y hy hy' => (he.mfderiv_frame i y hy).trans
      (frame_of_mem h (h1 hy hy') i).symm⟩,
    InstantonKnot.MetricBundle.isIdentification_of_forall
      ⟨he.contMDiffOn.mono inter_subset_left, he.contMDiffOn_symm.mono inter_subset_left,
        fun i y hy => (he.mfderiv_frame i y hy.1).trans
          (frame_of_mem h (h1 hy.1 (.inr hy.2)) i).symm⟩ fun φ y hy hφ => ?_,
    F'.cover.readMap (bundleOfMoves h).cover e (fun y => (fibreMap h (e y)).symm)
      ((frameOfMoves h).cover.index (lift (j x))) (T'.cover.index (lift x)), ?_, ?_⟩
  · have hr : e y ∈ regular := (hl.mem_regular_iff hy.1).2 hy.2
    have h5 : (fun z => fibreMap h z (φ z)) =ᶠ[𝓝 (e y)] φ := by
      filter_upwards [isOpen_regular.mem_nhds hr] with z hz
      rw [fibreMap_of_mem h (.inr hz)]
      rfl
    have h6 : F.IsSmoothAt φ (e y) := (h2.1 hφ).congr_of_eventuallyEq h5.symm
    refine ⟨(he.isSmoothAt_comp_iff hy.1).2 h6,
      fun i => (he.deriv_comp hy.1 h6.isDiffAt i).trans ?_⟩
    have h7 : (bundleOfMoves h).cover.deriv i (fun z => (fibreMap h z).symm
        (fibreMap h z (φ z))) (e y) = (fibreMap h (e y)).symm (∑ l, spin
          (fun m => (h m).isIsometry dense_regular) (base (e y)) (e y) i l •
            F.deriv l (fun z => fibreMap h z (φ z)) (e y)) :=
      hU.deriv_cover (h2.1 hφ).isDiffAt i
    simp only [LinearIsometryEquiv.symm_apply_apply, fibreMap_of_mem h (.inr hr),
      spin_of_mem h (.inr hr), InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h5,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at h7
    exact h7.symm
  · filter_upwards [e.open_source.mem_nhds hl.lift_mem_source, hl.tendsto_lift.eventually
      (((frameOfMoves h).cover.isOpen_source _).mem_nhds hk),
      (T'.cover.isOpen_source _).mem_nhds hl'] with y hy hy' hy'' using h4 _ _ y hy hy' hy''
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (e.open_source.mem_nhds hl.lift_mem_source)] with y hy hy'
    rw [InstantonKnot.MetricBundle.transition, InstantonKnot.MetricBundle.readMap,
      fibreMap_of_mem h (h1 hy' hy)]
    rfl

end FurtherProofs.Orbifold
