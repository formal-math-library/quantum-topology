/-
Bundles over four-dimensional orbifolds which are cylinders on one part.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Glue
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedFrame

/-!
# Bundles which are cylinders on one part

Let a part of a four-dimensional orbifold be a part of a cylinder.  A bundle over the slice which
consists of functions and one-forms where this part meets the rest gives a bundle over the orbifold,
which on the rest consists of functions and self-dual two-forms.

## Main results

* `FurtherProofs.Orbifold.exists_joinedBundle`: this bundle.
* `FurtherProofs.Orbifold.agreesAlong_regauge`: other frames and identifications of the fibres.
-/

open scoped Manifold ContDiff Topology Quaternion MeasureTheory
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **Connections which are prescribed along a piece.**  The frames and the sections are kept. -/
private theorem exists_recentre [T2Space X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [I'.Boundaryless] {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ}
    {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X} (hj : T'.IsIdentification T j)
    (hF : F'.AgreesAlong F.toMetricBundle j) {C : Set X} (hC : IsClosed C) (hCj : C ⊆ j.target) :
    ∃ (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hA : F.IsConnection A) (W : Set X), IsOpen W ∧
      C ⊆ W ∧ ∀ x ∈ j.source, j x ∈ W → ∃ e, OrbifoldSpace.IsLift j x e ∧
        F'.cover.IsIdentificationOn (F.recentre hA.1).cover e isOpen_regular := by
  obtain ⟨B, b, hb, -⟩ :=
    QuaternionBundle.exists_isBundleMap hF.isPositive (fun _ _ _ => rfl) hF.isCovered
  have hB {y : Cover I' X'} (hy : y ∈ regular) (hyj : proj y ∈ j.source) : B (proj y) = 1 := by
    obtain ⟨e, U, M, c, he⟩ := hb.exists_lift hyj
    obtain ⟨e₁, h₁⟩ := hj _ hyj
    rw [← he.derivMatrix_eq, he.toIsLift.derivMatrix_eq T' T he.lift_mem_source
      (lift_mem_regular_iff.2 hy) (e₁ := e₁) (by rw [proj_lift]; exact h₁.toIsLift), proj_lift]
    refine T.cover.eq_of_sum_smul_frame_eq (x := e₁ (lift (proj y))) fun i => ?_
    exact (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e₁ _ i).symm.trans
      ((h₁.mfderiv_frame i h₁.lift_mem_source (mem_insert _ _)).trans (by simp [Matrix.one_apply]))
  have h1 := hb.symm hF.isPositive
  obtain ⟨f, hf, h0, hf1, -⟩ := exists_isSmoothFunction_zero_one_nhds I j.open_target.isClosed_compl
    hC (disjoint_compl_left_iff_subset.2 hCj)
  obtain ⟨W, hW, hCW, hW1⟩ := eventually_nhdsSet_iff_exists.1 hf1
  set a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ] := fun y =>
    -formMap (B (j.symm y))⁻¹ (LinearIsometryEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b (j.symm y))
  have hA : F.IsConnection fun y => f y • a y := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => ?_⟩
    · by_cases hy : y ∈ j.target
      · exact (h1.isSmoothAt_shift hy).smul (hf.isSmoothFunctionAt y)
      · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
        filter_upwards [eventually_nhdsSet_iff_forall.1 h0 y hy] with z hz
        simp [hz]
    · rw [PiLp.smul_apply, Quaternion.re_smul, h1.re_eq_zero, smul_zero]
  refine ⟨_, hA, W, hW, hCW, fun x hx hxW => ?_⟩
  have hWj := j.isOpen_inter_preimage hW
  obtain ⟨e, U, M, c, he⟩ := ((hb.recentre hA).restrOpen hWj).exists_lift ⟨hx, hx, hxW⟩
  refine ⟨e, he.toIsLift.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl⟩,
    he.isBundleMap.isIdentificationOn isOpen_regular fun y hy => ?_⟩
  obtain ⟨h2, h3, h4⟩ := he.apply_eq hy.1 (.inr hy.2)
  have h5 := he.proj_mem_source hy.1
  have h6 (v : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
      formMap 1 (LinearIsometryEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v = v := PiLp.ext fun i => by
    rw [InstantonKnot.formMap_apply_eq]
    simp [Matrix.one_apply]
  refine ⟨h2, h3.trans (hB hy.2 h5.1), h4.trans ?_⟩
  simp only [a, hW1 _ h5.2.2, j.left_inv h5.1, hB hy.2 h5.1, inv_one, h6, one_smul]
  exact (congrArg (b (proj y) + ·) (h6 _)).trans (add_neg_cancel _)

/-- **Bundles which are cylinders on one part** and consist of functions and self-dual forms on the
other. -/
theorem exists_joinedBundle [T2Space X] {T₀ : MetricFrame I X 4} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {Y : Type*}
    [TopologicalSpace Y] [OrbifoldSpace I' Y] {S : MetricFrame I' Y 3} {B : QuaternionBundle S}
    {j : OpenPartialHomeomorph (ℝ × Y) X} (hj : S.cylinder.IsPositive T₀ j) {P C : Set X}
    (hP : IsOpen P) (hC : IsClosed C) (hCj : C ⊆ j.target) (hPC : P ∪ C = univ) {O : Set Y}
    (hO : IsOpen O) (hB : S.formAlgebra.AgreesAlong B.toMetricBundle (.ofSet O hO))
    (hPO : ∀ q ∈ j.source, j q ∈ P → q.2 ∈ O) :
    ∃ (T : MetricFrame I X 4) (F : QuaternionBundle T) (W : Set X), IsOpen W ∧
      T.IsPositive T₀ (.refl X) ∧ C ⊆ W ∧
      (∀ q ∈ j.source, j q ∈ W → ∃ e, OrbifoldSpace.IsLift j q e ∧
        B.cylinder.cover.IsIdentificationOn F.cover e isOpen_regular) ∧
      T.selfDualAlgebra.AgreesAlong F.toMetricBundle (.ofSet P hP) := by
  obtain ⟨T₁, W, D', hW, hD', h1, hCW, -, -, h2, -⟩ :=
    MetricFrame.exists_isIdentification hj hC hCj isOpen_empty fun x hx => (hx.2 : False).elim
  have h3 := S.isIdentification_selfDualAlgebra_cylinder.trans h2.selfDualAlgebra_isIdentification
  have h4 := (hB.symm.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id (by simp)).trans
    ⟨h3.toIsIdentification.isPositive, h3.isCovered⟩
  have hCW' : C ⊆ (j.trans (.ofSet W hW)).target := fun x hx => ⟨hCW hx, hCj hx⟩
  obtain ⟨T, F, h5, h6, h7⟩ := QuaternionBundle.exists_glued T₁.selfDualAlgebra B.cylinder hP
    h2.isPositive (eq_univ_of_forall fun x => (hPC.ge (mem_univ x)).imp_right fun hx => hCW' hx)
      (h4.of_eqOn (fun q hq => ⟨⟨mem_univ q.1, hPO q hq.1.1 hq.2⟩, mem_univ q, hq.1⟩)
        fun _ _ => rfl)
  obtain ⟨A, hA, W', hW', hCW'', h8⟩ := exists_recentre (F := F) (by simpa using h2.trans h5.symm)
    h7 hC hCW'
  refine ⟨T, F.recentre hA.1, W ∩ W', hW.inter hW', ?_, subset_inter hCW hCW'', fun q hq hqW => ?_,
    ?_⟩
  · simpa using h5.isPositive.trans h1
  · obtain ⟨e, he, h9⟩ := h8 q ⟨hq, hqW.1⟩ hqW.2
    exact ⟨e, he.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl⟩, h9⟩
  · have h9 := h5.selfDualAlgebra_isIdentification
    have h10 := (MetricBundle.AgreesAlong.trans ⟨h9.toIsIdentification.isPositive, h9.isCovered⟩
      h6).of_eqOn (j' := .ofSet P hP) (fun x hx => ⟨mem_univ x, hx⟩) fun _ _ => rfl
    refine ⟨h10.isPositive, fun x hx => ?_⟩
    obtain ⟨e, U, he⟩ := h10.isCovered x hx
    exact ⟨e, U, he.toIsLift, he.isCovered, he.apply_eq⟩

/-- **Other frames and identifications of the fibres.**  Functions and self-dual forms agree with
the bundle as before if this is so near the points where there is a change. -/
theorem agreesAlong_regauge {T : MetricFrame I X 4} {F : QuaternionBundle T} {P Q : Set X}
    (hP : IsOpen P) (hPQ : IsOpen (P ∩ Q)) {R : X → Matrix (Fin 4) (Fin 4) ℝ}
    (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hm : ∀ i l, Measurable[borel X] fun x => R x i l) {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
      F.cover.turn k y ((U (proj y)).symm p)) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (h : T.selfDualAlgebra.AgreesAlong F.toMetricBundle (.ofSet P hP))
    (hRU : ∀ x, x ∉ Q ∨ (lift x : Cover I X) ∈ regular → R x = 1 ∧ U x = .refl ℝ ℍ[ℝ])
    (h' : (T.regauge R hR hm).selfDualAlgebra.AgreesAlong
      (F.regauge hR hm U hU hmul).toMetricBundle (.ofSet (P ∩ Q) hPQ)) :
    (T.regauge R hR hm).selfDualAlgebra.AgreesAlong (F.regauge hR hm U hU hmul).toMetricBundle
      (.ofSet P hP) := by
  have h1 := ((T.isPositive_regauge hR hm).symm.isCovered_polarTurn (B := R) fun x _ => ⟨_,
    isLift_refl x, T.cover.eq_of_sum_smul_frame_eq (x := lift x) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum (T.regauge R hR hm).cover T.cover id _
        i).symm.trans ?_⟩).trans (h.isCovered.regauge hR hm hU)
  swap
  · rw [mfderiv_id]
    show ∑ l, R (proj (lift x : Cover I X)) i l • T.cover.frame l (lift x) = _
    rw [proj_lift]
  refine ⟨((MetricBundle.AgreesAlong.refl
    (T.regauge R hR hm).selfDualAlgebra.toMetricBundle).of_eqOn (j' := .ofSet P hP) (subset_univ _)
      fun _ _ => rfl).isPositive, fun x hx => ?_⟩
  by_cases hxQ : x ∈ Q
  · obtain ⟨e, W, he⟩ := h'.isCovered x ⟨hx, hxQ⟩
    exact ⟨e, W, he.toIsLift.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl⟩, he.isCovered,
      he.apply_eq⟩
  · obtain ⟨e, W, he⟩ := h1 x ⟨trivial, hx⟩
    refine ⟨e, W, he.toIsLift.congr fun y hy => ⟨(he.proj_mem_source hy).2, rfl⟩, he.isCovered,
      fun {y} hy hy' => (he.apply_eq hy hy').trans ?_⟩
    obtain ⟨h2, h3⟩ := hRU (proj y)
      (hy'.imp (fun h => by rwa [h, proj_lift]) lift_mem_regular_iff.2)
    show (InstantonKnot.polarTurn (R (proj y))).trans ((LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans
      (U (proj y))) = _
    rw [h2, h3, InstantonKnot.polarTurn_eq_refl .one]
    rfl

end FurtherProofs.Orbifold
