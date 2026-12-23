/-
Bundles on the manifold over an orbifold to which the moves lift.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Frame

/-!
# Invariant bundles

Let the moves of an orbifold lift to a bundle with a connection on the manifold over it, so that the
lifts keep the connection and depend only on the values of the moves at regular points.  Then the
bundle is one over the orbifold: its fibre at a point is that over the chosen point.

## Main definitions

* `FurtherProofs.Orbifold.IsInvariant`: such lifts.
* `FurtherProofs.Orbifold.IsInvariant.metricBundle`,
  `FurtherProofs.Orbifold.IsInvariant.quaternionBundle`: the bundle over the orbifold.

## Main results

* `FurtherProofs.Orbifold.IsInvariant.isSmoothAt_cover`,
  `FurtherProofs.Orbifold.IsInvariant.deriv_cover`: the smooth sections on the manifold over the
  orbifold and their derivatives.
* `FurtherProofs.Orbifold.IsInvariant.isSmooth_metricBundle`,
  `FurtherProofs.Orbifold.IsInvariant.deriv_metricBundle`: the smooth sections and their
  derivatives.
-/

open scoped Manifold ContDiff Topology Matrix MeasureTheory Quaternion
open Set Manifold Filter MeasureTheory
open FurtherProofs.InstantonKnot (sum_mul_smul)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace InvariantMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : InstantonKnot.MetricFrame I (Cover I X) n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The isometries `U m y` from the fibre over `y` to that over `move m y` lift the moves to the
bundle `F` with its connection.  At matched points they agree. -/
structure IsInvariant (hT : ∀ m : Move I X, T.IsIsometry T (move m))
    (F : InstantonKnot.MetricBundle T V) (U : Move I X → Cover I X → V ≃ₗᵢ[ℝ] V) : Prop where
  isCovered (m : Move I X) : F.IsCovered F (move m) (U m)
  deriv_comp {m : Move I X} {y : Cover I X} {φ : Cover I X → V} (i : Fin n) :
    y ∈ (move m).source → F.IsSmoothAt φ (move m y) →
      F.deriv i (fun z => (U m z).symm (φ (move m z))) y =
        (U m y).symm (∑ l, spin hT m (move m y) i l • F.deriv l φ (move m y))
  apply_base {m : Move I X} {y : Cover I X} (v : V) : IsMatched m y →
    U m y (U (base y) (lift (proj y)) v) = U (base (move m y)) (lift (proj y)) v

namespace IsInvariant

variable {hT : ∀ m : Move I X, T.IsIsometry T (move m)} {F : InstantonKnot.MetricBundle T V}
  {U : Move I X → Cover I X → V ≃ₗᵢ[ℝ] V} (hU : IsInvariant hT F U)

/-- The map of the fibres to those over the chosen points. -/
private def back (_ : IsInvariant hT F U) (y : Cover I X) : V ≃ₗᵢ[ℝ] V :=
  (U (base y) (lift (proj y))).symm

variable [FiniteDimensional ℝ V]

private theorem measurable_turn_back (k : T.Index) (v : V) :
    @Measurable (Cover I X) V (borel (Cover I X)) (borel V)
      fun y => F.turn k y ((hU.back y).symm v) := by
  borelize V
  rw [← BorelSpace.measurable_eq (α := Cover I X)]
  choose w hw h1 using fun m =>
    InstantonKnot.MetricBundle.measurable_of_isCovered (hU.isCovered m) v
  have h2 (y : Cover I X) : F.turn k y ((hU.back y).symm v) = F.turn k y (w (base y) y) := by
    have h3 := (move (base y)).map_source (lift_mem_source y)
    have h4 := (move (base y)).left_inv (lift_mem_source y)
    rw [move_base] at h3 h4
    rw [h1 _ _ h3, h4]
    rfl
  simp only [h2]
  refine measurable_comp_base (f := fun m y => F.turn k y (w m y)) fun m => ?_
  have h3 := hw m
  rw [← BorelSpace.measurable_eq (α := Cover I X), ← BorelSpace.measurable_eq (α := V)] at h3
  exact (F.stronglyMeasurable_turn k h3.stronglyMeasurable).measurable

/-- The bundle whose fibres are those over the chosen points. -/
private def carriedBundle : InstantonKnot.MetricBundle (carried hT) V :=
  F.regauge _ _ hU.back hU.measurable_turn_back

/-- The isometries over composites of moves. -/
private def wordMap (U : Move I X → Cover I X → V ≃ₗᵢ[ℝ] V) :
    List (Move I X) → Cover I X → V ≃ₗᵢ[ℝ] V
  | [], _ => .refl ℝ V
  | m :: w, z => (wordMap U w z).trans (U m (word w z))

include hU in
private theorem isCovered_word : ∀ w, F.IsCovered F (word w) (wordMap U w)
  | [] => fun _ _ _ _ hk hl => F.contMDiffAt_change hk hl
  | m :: w => (isCovered_word w).trans (hU.isCovered m) (isIsometry_word hT w).contMDiffOn

/-- The sections which are constant in a gauge. -/
private def constant (_ : IsInvariant hT F U) (k : (coverFrame hT).Index) (v : V) (y : Cover I X) :
    V :=
  wordMap U k.2 ((word k.2).symm y) ((F.turn k.1 ((word k.2).symm y)).symm v)

private theorem isSmoothAt_constant {k : (coverFrame hT).Index} {y : Cover I X}
    (hk : y ∈ (coverFrame hT).source k) (v : V) : F.IsSmoothAt (hU.constant k v) y :=
  InstantonKnot.MetricBundle.IsCovered.isSmoothAt (hU.isCovered_word k.2)
    (isIsometry_word hT k.2).contMDiffOn_symm hk.1
      (f := fun z => (F.turn k.1 z).symm v) ((InstantonKnot.MetricBundle.isSmoothAt_iff hk.2).2
        (contMDiffAt_const.congr_of_eventuallyEq (.of_forall fun _ =>
          (F.turn k.1 _).apply_symm_apply v)))

/-- The gauges of the bundle. -/
private def gaugeMap (k : (coverFrame hT).Index) (y : Cover I X) : V ≃ₗᵢ[ℝ] V :=
  ((hU.back y).symm.trans (wordMap U k.2 ((word k.2).symm y)).symm).trans
    (F.turn k.1 ((word k.2).symm y))

/-- Sections of the bundle which are carried to the fibres over the chosen points. -/
private theorem read_carriedBundle (k : T.Index) (φ : Cover I X → V) :
    hU.carriedBundle.read k (fun y => hU.back y (φ y)) = F.read k φ :=
  F.read_regauge _ _ _ _ k φ

private theorem isSmoothAt_carriedBundle {φ : Cover I X → V} {y : Cover I X} :
    hU.carriedBundle.IsSmoothAt (fun y => hU.back y (φ y)) y ↔ F.IsSmoothAt φ y :=
  (iff_of_eq (congrArg (ContMDiffAt I 𝓘(ℝ, V) ∞ · y) (hU.read_carriedBundle _ φ))).trans
    (InstantonKnot.MetricBundle.isSmoothAt_iff (F := F) ((carried hT).mem_source_index y)).symm

private theorem isDiffAt_carriedBundle {φ : Cover I X → V} {y : Cover I X} :
    hU.carriedBundle.IsDiffAt (fun y => hU.back y (φ y)) y ↔ F.IsDiffAt φ y :=
  (iff_of_eq (congrArg (MDifferentiableAt I 𝓘(ℝ, V) · y) (hU.read_carriedBundle _ φ))).trans
    (InstantonKnot.MetricBundle.isDiffAt_iff (F := F) ((carried hT).mem_source_index y)).symm

private theorem isGauge_gaugeMap : hU.carriedBundle.IsGauge (coverFrame hT) hU.gaugeMap :=
  fun _ _ hk v => hU.isSmoothAt_carriedBundle.2 (hU.isSmoothAt_constant hk v)

/-- The bundle on the manifold with the gauges which composites of moves carry. -/
private def coverBundle : InstantonKnot.MetricBundle (coverFrame hT) V :=
  .withGauges hU.isGauge_gaugeMap (frame_coverFrame hT)

variable {m : Move I X} {k : (coverFrame hT).Index} {y : Cover I X}

omit [FiniteDimensional ℝ V] in
private theorem back_move (h : IsMatched m y) (v : V) :
    hU.back (move m y) v = hU.back y ((U m y).symm v) := by
  have h1 := hU.apply_base ((U (base y) (lift (proj y))).symm ((U m y).symm v)) h
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    ← proj_move m h.1] at h1
  rw [back, LinearIsometryEquiv.symm_apply_eq, back, ← proj_move m h.1]
  exact h1

omit [FiniteDimensional ℝ V] in
/-- A move carries the constant sections of the gauges to each other. -/
private theorem constant_move (h : y ∈ (move m).source) (hk : y ∈ (coverFrame hT).source k)
    (v : V) :
    hU.constant ((metricFrame hT).carry m k) v (move m y) = U m y (hU.constant k v y) := by
  show U m (word k.2 ((word k.2).symm ((move m).symm (move m y)))) (wordMap U k.2
    ((word k.2).symm ((move m).symm (move m y)))
      ((F.turn k.1 ((word k.2).symm ((move m).symm (move m y)))).symm v)) = _
  rw [(move m).left_inv h, (word k.2).right_inv hk.1]
  rfl

private theorem turn_coverBundle (hk : y ∈ (coverFrame hT).source k) :
    hU.coverBundle.turn k y = hU.gaugeMap k y :=
  InstantonKnot.MetricBundle.turn_withGauges _ _ hk

private theorem turn_carry (h : IsMatched m y) (hk : y ∈ (coverFrame hT).source k) :
    hU.coverBundle.turn ((metricFrame hT).carry m k) (move m y) = hU.coverBundle.turn k y := by
  rw [hU.turn_coverBundle hk, hU.turn_coverBundle ((metricFrame hT).mem_source_carry h.1 hk)]
  refine LinearIsometryEquiv.symm_bijective.injective (LinearIsometryEquiv.ext fun v => ?_)
  show hU.back (move m y) (hU.constant ((metricFrame hT).carry m k) v (move m y)) =
    hU.back y (hU.constant k v y)
  rw [hU.constant_move h.1 hk, hU.back_move h, LinearIsometryEquiv.symm_apply_apply]

/-- The derivatives of sections which are carried to the fibres over the chosen points. -/
private theorem deriv_carriedBundle (φ : Cover I X → V) (i : Fin n) (y : Cover I X) :
    hU.carriedBundle.deriv i (fun z => hU.back z (φ z)) y =
      hU.back y (∑ j, spin hT (base y) y i j • F.deriv j φ y) :=
  F.deriv_regauge _ _ _ _ i φ y

private theorem form_carry (i : Fin n) (h : IsMatched m y) (hk : y ∈ (coverFrame hT).source k) :
    hU.coverBundle.form ((metricFrame hT).carry m k) i (move m y) = hU.coverBundle.form k i y := by
  have hk' := (metricFrame hT).mem_source_carry h.1 hk
  refine LinearMap.ext fun v => ?_
  have h1 {k : (coverFrame hT).Index} {y : Cover I X} (hk : y ∈ (coverFrame hT).source k) :
      hU.coverBundle.form k i y v = hU.gaugeMap k y (hU.back y
        (∑ j, spin hT (base y) y i j • F.deriv j (hU.constant k v) y)) :=
    (InstantonKnot.MetricBundle.form_withGauges _ _ hk i v).trans
      (congrArg _ (hU.deriv_carriedBundle _ i y))
  have h2 : hU.gaugeMap ((metricFrame hT).carry m k) (move m y) = hU.gaugeMap k y := by
    rw [← hU.turn_coverBundle hk, ← hU.turn_coverBundle hk', hU.turn_carry h hk]
  have h3 (j : Fin n) : F.deriv j (hU.constant k v) y = (U m y).symm (∑ l,
      spin hT m (move m y) j l •
        F.deriv l (hU.constant ((metricFrame hT).carry m k) v) (move m y)) := by
    rw [← hU.deriv_comp j h.1 (hU.isSmoothAt_constant hk' v)]
    refine InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq ?_ j
    filter_upwards [((move m).open_source.inter ((coverFrame hT).isOpen_source k)).mem_nhds
      ⟨h.1, hk⟩] with z hz
    rw [hU.constant_move hz.1 hz.2, LinearIsometryEquiv.symm_apply_apply]
  rw [h1 hk, h1 hk', h2, hU.back_move h, spin_base hT h, sum_mul_smul]
  simp only [h3, map_sum, map_smul]

/-- **The bundle over the orbifold.** -/
def metricBundle : MetricBundle (metricFrame hT) V where
  cover := hU.coverBundle
  turn_carry := hU.turn_carry
  form_carry := hU.form_carry

/-- The gauges of the bundle on the manifold are among those of the bundle over the orbifold. -/
theorem turn_metricBundle {k : T.Index} (hk : y ∈ T.source k) (v : V) :
    hU.metricBundle.cover.turn (k, []) y v = F.turn k y (U (base y) (lift (proj y)) v) :=
  congrArg (fun L : V ≃ₗᵢ[ℝ] V => L v) (hU.turn_coverBundle (k := (k, [])) ⟨mem_univ y, hk⟩)

/-- **The smooth sections of the bundle on the manifold over the orbifold.** -/
theorem isSmoothAt_cover {φ : Cover I X → V} : hU.metricBundle.cover.IsSmoothAt
    (fun z => (U (base z) (lift (proj z))).symm (φ z)) y ↔ F.IsSmoothAt φ y :=
  (InstantonKnot.MetricBundle.isSmoothAt_withGauges hU.isGauge_gaugeMap
    (frame_coverFrame hT)).trans hU.isSmoothAt_carriedBundle

/-- **Their covariant derivatives.** -/
theorem deriv_cover {φ : Cover I X → V} (hφ : F.IsDiffAt φ y) (i : Fin n) :
    hU.metricBundle.cover.deriv i (fun z => (U (base z) (lift (proj z))).symm (φ z)) y =
      (U (base y) (lift (proj y))).symm (∑ j, spin hT (base y) y i j • F.deriv j φ y) :=
  (InstantonKnot.MetricBundle.deriv_withGauges hU.isGauge_gaugeMap (frame_coverFrame hT)
    (hU.isDiffAt_carriedBundle.2 hφ) i).trans (hU.deriv_carriedBundle φ i y)

omit [FiniteDimensional ℝ V] in
private theorem back_apply (f : X → V) : (fun y => hU.back y (U (base y) (lift (proj y))
    (f (proj y)))) = f ∘ (proj : Cover I X → X) :=
  funext fun y => (U (base y) (lift (proj y))).symm_apply_apply _

/-- **The smooth sections over the orbifold.** -/
theorem isSmooth_metricBundle {f : X → V} : hU.metricBundle.IsSmooth f ↔
    F.IsSmooth fun y => U (base y) (lift (proj y)) (f (proj y)) := by
  rw [InstantonKnot.MetricBundle.isSmooth_iff]
  refine InstantonKnot.MetricBundle.isSmooth_iff.trans (forall_congr' fun y => ?_)
  rw [← hU.isSmoothAt_cover]
  exact iff_of_eq (congrArg (hU.metricBundle.cover.IsSmoothAt · y) (hU.back_apply f).symm)

include hU in
omit [FiniteDimensional ℝ V] in
/-- The lift of the chosen move at a chosen point is the identity. -/
theorem apply_lift (x : X) (v : V) : U (base (lift x)) (lift x) v = v := by
  have h1 := isMatched_base (lift x : Cover I X)
  rw [proj_lift] at h1
  have h2 := move_base (lift x : Cover I X)
  rw [proj_lift] at h2
  have h3 := hU.apply_base v h1
  rw [h2, proj_lift] at h3
  exact (U _ _).injective h3

/-- **The covariant derivatives over the orbifold.** -/
theorem deriv_metricBundle {f : X → V} {x : X}
    (hf : F.IsDiffAt (fun y => U (base y) (lift (proj y)) (f (proj y))) (lift x)) (i : Fin n) :
    hU.metricBundle.deriv i f x =
      F.deriv i (fun y => U (base y) (lift (proj y)) (f (proj y))) (lift x) := by
  have h1 := hU.deriv_cover hf i
  refine (congrArg (hU.metricBundle.cover.deriv i · (lift x)) (hU.back_apply f).symm).trans
    (h1.trans ?_)
  rw [spin_base_lift, proj_lift, LinearIsometryEquiv.symm_apply_eq, hU.apply_lift]
  simp [Matrix.one_apply]

section Quaternion

variable {F : InstantonKnot.QuaternionBundle T} {U : Move I X → Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (hU : IsInvariant hT F.toMetricBundle U) (hmul : ∀ m y p q, U m y (p * q) = U m y p * U m y q)

include hmul in
private theorem wordMap_mul (y : Cover I X) (p q : ℍ[ℝ]) : ∀ w : List (Move I X),
    wordMap U w y (p * q) = wordMap U w y p * wordMap U w y q
  | [] => rfl
  | m :: w => (congrArg (U m (word w y)) (wordMap_mul y p q w)).trans (hmul _ _ _ _)

/-- The bundle of quaternion algebras on the manifold with the gauges which composites of moves
carry. -/
private def quaternionCover : InstantonKnot.QuaternionBundle (coverFrame hT) :=
  have h1 {A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hA : ∀ p q, A (p * q) = A p * A q) (p q : ℍ[ℝ]) :
      A.symm (p * q) = A.symm p * A.symm q := A.injective (by simp [hA])
  .withGauges (F := F.regauge _ _ hU.back hU.measurable_turn_back fun y => h1 (hmul _ _))
    hU.isGauge_gaugeMap (frame_coverFrame hT) fun k y p q =>
      let z := (word k.2).symm y
      (congrArg (fun v => F.turn k.1 z ((wordMap U k.2 z).symm v)) (hmul _ _ p q)).trans
        ((congrArg (F.turn k.1 z) (h1 (fun p q => wordMap_mul hmul _ p q k.2) _ _)).trans
          (F.turn_mul _ _ _ _))

/-- **The bundle of quaternion algebras over the orbifold.** -/
def quaternionBundle : QuaternionBundle (metricFrame hT) where
  toMetricBundle := hU.metricBundle
  turn_mul := (hU.quaternionCover hmul).turn_mul
  form_mul := (hU.quaternionCover hmul).form_mul

end Quaternion

end IsInvariant

end FurtherProofs.Orbifold
