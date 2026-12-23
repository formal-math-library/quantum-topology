/-
Frames of orbifolds which agree near a point, after rotations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Isometry

/-!
# Turned frames

Frames of orbifolds which agree near a point still agree after rotations which are equal there.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.AgreesAt.regauge`: turned frames.
* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.exists_regauge_of_agreesAt`,
  `FurtherProofs.Orbifold.MetricFrame.IsIsometry.exists_regauge_of_agreesAt`: isometries are
  identifications after rotations, without changes where they are so already.
-/

open scoped Manifold ContDiff MeasureTheory Topology
open Set Filter

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {f : X' → X} {x : X'}

/-- **Frames which agree near a point** agree after rotations which are equal there. -/
theorem AgreesAt.regauge (h : T'.AgreesAt T f x) {U' : X' → Matrix (Fin n) (Fin n) ℝ}
    {U : X → Matrix (Fin n) (Fin n) ℝ}
    (hU' : ∀ x, U' x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm' : ∀ i l, Measurable[borel X'] fun x => U' x i l)
    (hU : ∀ x, U x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i l, Measurable[borel X] fun x => U x i l) (h1 : ∀ᶠ z in 𝓝 x, U (f z) = U' z) :
    (T'.regauge U' hU' hm').AgreesAt (T.regauge U hU hm) f x := by
  obtain ⟨j, hj, h2, h3⟩ := h
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (h1.and h2)
  refine ⟨j.restrOpen O hOo, ⟨hj, hxO⟩, h2, fun z hz => ?_⟩
  obtain ⟨e, he⟩ := h3.restrOpen hOo z hz
  refine ⟨e, he.toIsLift, fun i {y} hy hy' => ?_⟩
  have h4 : U (proj (e y)) = U' (proj y) := by
    rw [he.proj_apply hy]
    obtain ⟨h5, h6⟩ := hO _ (he.proj_mem_source hy).2
    exact (congrArg U h6).trans h5
  show mfderiv I' I e y (∑ l, U' (proj y) i l • T'.cover.frame l y) =
    ∑ l, U (proj (e y)) i l • T.cover.frame l (e y)
  rw [h4]
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
    (congrArg (U' (proj y) i l • ·) (he.mfderiv_frame l hy hy')))

/-- Frames which are not turned near a point. -/
theorem AgreesAt.regauge_right (h : T'.AgreesAt T f x) {U : X → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ x, U x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i l, Measurable[borel X] fun x => U x i l) (h1 : ∀ᶠ z in 𝓝 x, U (f z) = 1) :
    T'.AgreesAt (T.regauge U hU hm) f x := by
  obtain ⟨j, hj, h2, h3⟩ := h.regauge (fun _ => one_mem _) (fun _ _ => measurable_const) hU hm h1
  refine ⟨j, hj, h2, fun z hz => ?_⟩
  obtain ⟨e, he⟩ := h3 z hz
  refine ⟨e, he.toIsLift, fun i {y} hy hy' => (congrArg (mfderiv I' I e y) ?_).trans
    (he.mfderiv_frame i hy hy')⟩
  show _ = ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • T'.cover.frame l y
  simp [Matrix.one_apply]

/-- **Rotations are not needed where the frames agree.**  If turned frames are identified, then they
may be left as they are over `D`, where they agree before. -/
theorem IsIdentification.exists_regauge_of_agreesAt [I'.Boundaryless]
    {j : OpenPartialHomeomorph X' X} {S : X → Matrix (Fin n) (Fin n) ℝ}
    {hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {hm : ∀ i l, Measurable[borel X] fun y => S y i l}
    (h : T'.IsIdentification (T.regauge S hS hm) j) {D : Set X} (hD : IsOpen D)
    (h' : ∀ x ∈ j.source, j x ∈ D → T'.AgreesAt T j x) :
    ∃ (U : X → Matrix (Fin n) (Fin n) ℝ)
      (hU : ∀ y, U y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm' : ∀ i l, Measurable[borel X] fun y => U y i l),
      T'.IsIdentification (T.regauge U hU hm') j ∧ (∀ y ∈ D, U y = 1) ∧ ∀ y ∉ D, U y = S y := by
  classical
  obtain ⟨U, hU⟩ : ∃ U, U = D.piecewise (fun _ => 1) S := ⟨_, rfl⟩
  have hUD {y : X} (hy : y ∈ D) : U y = 1 := hU ▸ piecewise_eq_of_mem _ _ _ hy
  have hUS {y : X} (hy : y ∉ D) : U y = S y := hU ▸ piecewise_eq_of_notMem _ _ _ hy
  have hm' (i l : Fin n) : Measurable[borel X] fun y => U y i l := by
    borelize X
    have h2 : Measurable (D.piecewise (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i l)
      fun y => S y i l) := measurable_const.piecewise hD.measurableSet (hm i l)
    refine (congrArg Measurable (funext fun y => ?_)).mpr h2
    by_cases hy : y ∈ D
    · rw [hUD hy, piecewise_eq_of_mem _ _ _ hy]
    · rw [hUS hy, piecewise_eq_of_notMem _ _ _ hy]
  have hU' (y : X) : U y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
    by_cases hy : y ∈ D
    · exact hUD hy ▸ one_mem _
    · exact hUS hy ▸ hS y
  have h2 : T'.IsIdentification T (j.trans (.ofSet D hD)) := .of_forall fun x hx => h' x hx.1 hx.2
  have h3 {x : X'} (hx : x ∈ j.source) (hr : lift x ∈ (regular : Set (Cover I' X')))
      (hxD : j x ∈ D) : S (j x) = 1 := by
    obtain ⟨e, he⟩ := h x hx
    obtain ⟨e₁, h₁⟩ := h2 x ⟨hx, hxD⟩
    have h3 : T'.cover.derivMatrix T.cover e (lift x) = S (j x) := by
      refine T.cover.eq_of_sum_smul_frame_eq (x := e (lift x)) fun i =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e _ i).symm.trans
          ((he.mfderiv_frame i he.lift_mem_source (mem_insert _ _)).trans ?_)
      show ∑ l, S (proj (e (lift x))) i l • T.cover.frame l (e (lift x)) = _
      rw [he.proj_apply he.lift_mem_source, proj_lift]
    have h4 : T'.cover.derivMatrix T.cover e₁ (lift x) = 1 :=
      T.cover.eq_of_sum_smul_frame_eq (x := e₁ (lift x)) fun i =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e₁ _ i).symm.trans
          ((h₁.mfderiv_frame i h₁.lift_mem_source (mem_insert _ _)).trans
            (by simp [Matrix.one_apply]))
    have h5 := he.toIsLift.derivMatrix_eq T' T he.lift_mem_source hr (e₁ := e₁) (by
      rw [proj_lift]
      exact h₁.toIsLift.congr fun y hy => ⟨(h₁.proj_mem_source hy).1, rfl⟩)
    rw [proj_lift, h3, h4] at h5
    exact h5
  refine ⟨U, hU', hm', fun x hx => ?_, fun y => hUD, fun y => hUS⟩
  by_cases hxD : j x ∈ D
  · obtain ⟨e, he⟩ := h2 x ⟨hx, hxD⟩
    refine ⟨e, he.toIsLift.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl⟩,
      fun i {y} hy hy' => (he.mfderiv_frame i hy hy').trans ?_⟩
    have h4 : U (proj (e y)) = 1 := hUD (by
      rw [he.proj_apply hy]
      exact (he.proj_mem_source hy).2)
    show _ = ∑ l, U (proj (e y)) i l • T.cover.frame l (e y)
    simp [h4, Matrix.one_apply]
  · obtain ⟨e, he⟩ := h x hx
    refine ⟨e, he.toIsLift, fun i {y} hy hy' => (he.mfderiv_frame i hy hy').trans ?_⟩
    have h4 : U (proj (e y)) = S (proj (e y)) := by
      rw [he.proj_apply hy]
      by_cases hyD : j (proj y) ∈ D
      · obtain rfl | hr := hy'
        · exact (hxD (by rwa [proj_lift] at hyD)).elim
        · rw [hUD hyD, h3 (he.proj_mem_source hy) (lift_mem_regular_iff.2 hr) hyD]
      · exact hUS hyD
    show ∑ l, S (proj (e y)) i l • T.cover.frame l (e y) =
      ∑ l, U (proj (e y)) i l • T.cover.frame l (e y)
    rw [h4]

/-- **After a change of the frames an isometry is an identification.**  Nothing changes over `D`,
where it is one already. -/
theorem IsIsometry.exists_regauge_of_agreesAt [I'.Boundaryless] {j : OpenPartialHomeomorph X' X}
    (h : T'.IsIsometry T j) {D : Set X} (hD : IsOpen D)
    (h' : ∀ x ∈ j.source, j x ∈ D → T'.AgreesAt T j x) :
    ∃ (S : X → Matrix (Fin n) (Fin n) ℝ)
      (hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm : ∀ i l, Measurable[borel X] fun y => S y i l),
      T'.IsIdentification (T.regauge S hS hm) j ∧ ∀ y ∈ D, S y = 1 := by
  obtain ⟨S, hS, hm, h1, -⟩ := h.exists_regauge
  obtain ⟨U, hU, hm', h2, h3, -⟩ := h1.exists_regauge_of_agreesAt hD h'
  exact ⟨U, hU, hm', h2, h3⟩

/-- Rotations of the frames do not change the metric. -/
theorem isIsometry_regauge {U : X → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ x, U x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i l, Measurable[borel X] fun x => U x i l) :
    T.IsIsometry (T.regauge U hU hm) (.refl X) := fun x _ =>
  ⟨_, isLift_refl x, (InstantonKnot.MetricFrame.isIsometry_regauge (fun y => hU (proj y))
    fun i k => (hm i k).comp continuous_proj.borel_measurable).symm⟩

end FurtherProofs.Orbifold.MetricFrame
