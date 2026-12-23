/-
Bundles with the same sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste

/-!
# Bundles with the same sections

Bundles may be compared along partial diffeomorphisms without regard to their metrics and
connections.  A cylinder agrees with itself if the time is changed.  Each isomorphism of a bundle
with a part of another is the identity if the fibres of the latter are identified anew.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.withFibres`: other identifications of the fibres.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.AgreesAlong.prod`: changes of time.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_agreesAlong`: fibres identified anew.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' ∞ M''] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' M' n}
  {T'' : MetricFrame I'' M'' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace MetricBundle.AgreesAlong

variable {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {j : OpenPartialHomeomorph M' M} {i : OpenPartialHomeomorph M'' M'}

theorem refl (F : MetricBundle T V) [FiniteDimensional ℝ V] : F.AgreesAlong F (.refl M) :=
  ⟨⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x _ => ⟨1, by simp, fun i => by
      show mfderiv I I id x (T.frame i x) =
        ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • T.frame l x
      rw [mfderiv_id]
      simp [Matrix.one_apply]⟩⟩, fun _ _ _ _ hk hl => F.contMDiffAt_change hk hl⟩

theorem trans (h : F''.AgreesAlong F' i) (h' : F'.AgreesAlong F j) :
    F''.AgreesAlong F (i.trans j) where
  isPositive := h.isPositive.trans h'.isPositive
  isCovered := by
    have h1 := h.isCovered.trans h'.isCovered h.isPositive.contMDiffOn
    simpa only [LinearIsometryEquiv.trans_refl] using h1

theorem symm [FiniteDimensional ℝ V] (h : F'.AgreesAlong F j) : F.AgreesAlong F' j.symm :=
  ⟨h.isPositive.symm, h.isCovered.symm h.isPositive.contMDiffOn_symm⟩

theorem of_eqOnSource (h : F'.AgreesAlong F j) {j' : OpenPartialHomeomorph M' M} (hj : j' ≈ j) :
    F'.AgreesAlong F j' :=
  ⟨h.isPositive.of_eqOnSource hj, .of_forall fun x hx => ⟨_, .rfl, j, hj.source_eq ▸ hx, by
    filter_upwards [j'.open_source.mem_nhds hx] with y hy using (hj.eqOn hy).symm, h.isCovered⟩⟩

theorem restrOpen (h : F'.AgreesAlong F j) {s : Set M'} (hs : IsOpen s) :
    F'.AgreesAlong F (j.restrOpen s hs) :=
  ⟨h.isPositive.restrOpen hs, fun k l x hx => h.isCovered k l x hx.1⟩

end MetricBundle.AgreesAlong

/-! ### Cylinders -/

/-- A change of time and a map of the slices which keeps the orientation. -/
theorem MetricFrame.IsPositive.prod {j : OpenPartialHomeomorph M' M} (h : T'.IsPositive T j)
    {φ : OpenPartialHomeomorph ℝ ℝ} (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target) (h0 : ∀ t ∈ φ.source, 0 < deriv φ t) :
    T'.cylinder.IsPositive T.cylinder (φ.prod j) :=
  MetricFrame.isPositive_prod hφ hφ' h.contMDiffOn h.contMDiffOn_symm fun t ht x hx =>
    let ⟨B, hB, hB'⟩ := h.exists_matrix x hx
    ⟨B, mul_pos (h0 t ht) hB, hB'⟩

theorem MetricBundle.AgreesAlong.prod {F' : MetricBundle T' V} {F : MetricBundle T V}
    {j : OpenPartialHomeomorph M' M} (h : F'.AgreesAlong F j) {φ : OpenPartialHomeomorph ℝ ℝ}
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    (h0 : ∀ t ∈ φ.source, 0 < _root_.deriv φ t) :
    F'.cylinder.AgreesAlong F.cylinder (φ.prod j) :=
  ⟨h.isPositive.prod hφ hφ' h0, h.isCovered.prod φ⟩

/-! ### Other identifications of the fibres -/

/-- The same bundle with other identifications of the fibres. -/
def QuaternionBundle.withFibres (F : QuaternionBundle T) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (hU : ∀ k p, @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun x => F.turn k x ((U x).symm p))
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) : QuaternionBundle T where
  turn k x := (U x).symm.trans (F.turn k x)
  measurable_turn := hU
  contMDiffOn_turn k l p := (F.contMDiffOn_turn k l p).congr fun x _ => by simp
  form := F.form
  contMDiffOn_form := F.contMDiffOn_form
  inner_form := F.inner_form
  turn_form k l i x p hk hl := by simpa using F.turn_form k l i x p hk hl
  turn_mul k x p q := by
    have h : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
      (U x).injective (by simp [hmul])
    exact (congrArg (F.turn k x) h).trans (F.turn_mul k x _ _)
  form_mul := F.form_mul

/-- **Fibres identified anew**: each isomorphism with a part of a bundle becomes the identity, and
nothing changes elsewhere. -/
theorem QuaternionBundle.exists_agreesAlong {F' : QuaternionBundle T'} {F : QuaternionBundle T}
    {j : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hj : T'.IsPositive T j)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) (hU : F'.IsCovered F.toMetricBundle j U) :
    ∃ (F₁ : QuaternionBundle T) (U₁ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F.IsCovered F₁.toMetricBundle (.refl M) U₁ ∧ (∀ x p q, U₁ x (p * q) = U₁ x p * U₁ x q) ∧
        (∀ x ∈ j.source, U₁ (j x) = (U x).symm) ∧ (∀ y ∉ j.target, U₁ y = .refl ℝ ℍ[ℝ]) ∧
          F'.AgreesAlong F₁.toMetricBundle j := by
  classical
  let U' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := fun y =>
    if y ∈ j.target then (U (j.symm y)).symm else .refl ℝ ℍ[ℝ]
  have hU'1 {y : M} (hy : y ∉ j.target) : U' y = .refl ℝ ℍ[ℝ] := if_neg hy
  have hU'2 {x : M'} (hx : x ∈ j.source) : U' (j x) = (U x).symm := by
    simp only [U', if_pos (j.map_source hx), j.left_inv hx]
  have hU'm (k : T.Index) (p : ℍ[ℝ]) :
      @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun y => F.turn k y ((U' y).symm p) := by
    obtain ⟨w, hw, hw1⟩ := MetricBundle.measurable_of_isCovered hU p
    borelize M ℍ[ℝ]
    have h1 : Measurable fun y => (U' y).symm p := by
      have h2 : (fun y => (U' y).symm p) = fun y => if y ∈ j.target then w y else p :=
        funext fun y => by
          by_cases hy : y ∈ j.target
          · simp only [U', if_pos hy, hw1 y hy, LinearIsometryEquiv.symm_symm]
          · simp only [if_neg hy, hU'1 hy]
            rfl
      rw [h2]
      exact hw.ite j.open_target.measurableSet measurable_const
    exact (F.stronglyMeasurable_turn k h1.stronglyMeasurable).measurable
  have hU'mul (y : M) (p q : ℍ[ℝ]) : U' y (p * q) = U' y p * U' y q := by
    by_cases hy : y ∈ j.target
    · simp only [U', if_pos hy]
      exact (U (j.symm y)).injective (by simp [hmul])
    · rw [hU'1 hy]
      rfl
  refine ⟨F.withFibres U' hU'm hU'mul, U', fun k l x _ hk hl => ?_, hU'mul, fun x hx => hU'2 hx,
    fun y hy => hU'1 hy, hj, fun k l x hx hk hl => ?_⟩
  · refine (F.contMDiffAt_change hk hl).congr_of_eventuallyEq (.of_forall fun y => ?_)
    refine ContinuousLinearMap.ext fun p => ?_
    show F.turn k y ((U' y).symm (U' y ((F.turn l y).symm p))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  · refine (hU k l x hx hk hl).congr_of_eventuallyEq ?_
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    refine ContinuousLinearMap.ext fun p => ?_
    show F.turn k (j y) ((U' (j y)).symm ((F'.turn l y).symm p)) = _
    rw [hU'2 hy]
    rfl

end FurtherProofs.InstantonKnot
