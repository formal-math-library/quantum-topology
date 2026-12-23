/-
Crossings and their quarters carried along holomorphic embeddings of pieces of surfaces.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Restrict
import Canon.Lemmas.BorderedFloer.CountModule.CurveClasses
import Canon.Lemmas.FloerAnalysis.IND.Quarters

/-!
# Crossings carried to another surface

A holomorphic chart between two surfaces that carries two families of curves to two others sends
a positive straightening chart at a crossing, shrunk, to one at the image.  So the alternating
sums and the point measures of functions on regions agree at corresponding crossings.

## Main results

* `FloerTheory.BorderedPairing.exists_straightening`: positive charts at the crossings of a diagram.
* `FloerTheory.BorderedPairing.exists_straightening_image`: the image of a positive chart.
* `FloerTheory.BorderedPairing.pointMeasureAt_eq_of_transfer`: point measures agree.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer

noncomputable section

namespace FloerTheory.BorderedPairing

/-- A crossing of a bordered diagram has a positive chart in which the curves are the axes. -/
theorem exists_straightening {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
    {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet) :
    ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ, IsStraightening 1 p Ψ ∧
      ∀ z ∈ Ψ.source, (z ∈ H.alphaSet ↔ (Ψ z).im = 0) ∧ (z ∈ H.betaSet ↔ (Ψ z).re = 0) := by
  have hne : p ≠ H.puncture := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
    exact disjoint_left.1 (H.circle_spec.1 j).2 (h ▸ hj) H.endChart_spec.1
  obtain ⟨i, s, rfl⟩ := DomainFiniteness.exists_alphaCurve H hp.1 hne
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 hp.2
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  obtain ⟨-, -, Ψ, -, -, hΨ, -, -, hax⟩ := IndexAdditivity.exists_chart_of_crossing
    (IndexAdditivity.isBranch_alphaCurve H i hne) (IndexAdditivity.isBranch_beta H j φ) ht.symm
    (IndexAdditivity.transverse_alphaCurve H i j ht.symm)
  exact ⟨Ψ, hΨ, hax⟩

/-- A complex linear map other than zero keeps the orientation. -/
theorem det_restrictScalars_pos {L : ℂ →L[ℂ] ℂ} (hL : L 1 ≠ 0) :
    0 < (L.restrictScalars ℝ).det := by
  rw [← Index.im_conj_mul_eq_det]
  have hI : L Complex.I = Complex.I * L 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp only [ContinuousLinearMap.coe_restrictScalars', hI]
  rw [show conj (L 1) * (Complex.I * L 1) = (Complex.normSq (L 1) : ℂ) * Complex.I by
    rw [Complex.normSq_eq_conj_mul_self]; ring]
  simpa using Complex.normSq_pos.2 hL

/-- **A holomorphic chart between surfaces carries straightenings.**  Where it carries the two
sets of curves to the two others, a straightening chart at a crossing gives one at the image,
each of whose quarters meets the image of that quarter. -/
theorem exists_straightening_image {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    (e : OpenPartialHomeomorph X Y) (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
    (he' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) {A B O : Set X} {L U : Set Y}
    (hO : IsOpen O) (hOe : O ⊆ e.source) (hL : ∀ x ∈ O, (e x ∈ L ↔ x ∈ A))
    (hU : ∀ x ∈ O, (e x ∈ U ↔ x ∈ B)) {p : X} (hp : p ∈ O) {Ψ : OpenPartialHomeomorph X ℂ}
    (hΨ : IsStraightening 1 p Ψ)
    (hax : ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0)) :
    ∃ Ψ' : OpenPartialHomeomorph Y ℂ, IsStraightening 1 (e p) Ψ' ∧
      (∀ y ∈ Ψ'.source, (y ∈ L ↔ (Ψ' y).im = 0) ∧ (y ∈ U ↔ (Ψ' y).re = 0)) ∧
      ∀ j, ∃ x ∈ cornerSet (CornerChart.onUniv Ψ) j ∩ O,
        e x ∈ cornerSet (CornerChart.onUniv Ψ') j := by
  set φ := chartAt ℂ p with hφdef
  set ψ := chartAt ℂ (e p) with hψdef
  set V := O ∩ (e.source ∩ e ⁻¹' ψ.source) with hVdef
  have hV : IsOpen V := hO.inter (e.isOpen_inter_preimage ψ.open_source)
  have hpV : p ∈ V := ⟨hp, hOe hp, mem_chart_source ℂ (e p)⟩
  have h0 : (0 : ℂ) ∈ Ψ.target := hΨ.target_eq ▸ mem_ball_self one_pos
  have hp0 : Ψ.symm 0 = p := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1
    ((Ψ.continuousAt_symm h0).preimage_mem_nhds (hp0.symm ▸ hV.mem_nhds hpV))
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  set Ψ' : OpenPartialHomeomorph Y ℂ :=
    (((e.symm.trans Ψ).symm.restrOpen (ball 0 δ) isOpen_ball).symm).trans
      (Homeomorph.mulLeft₀ ((δ : ℂ)⁻¹) (inv_ne_zero hδC)).toOpenPartialHomeomorph with hΨ'def
  have hball : ∀ z ∈ ball (0 : ℂ) 1, (δ : ℂ) * z ∈ ball (0 : ℂ) δ := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ hz
  have hb1 : ∀ z ∈ ball (0 : ℂ) 1, (δ : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz =>
    ball_subset_ball (min_le_right ε 1) (hball z hz)
  have hmemV : ∀ z ∈ ball (0 : ℂ) 1, Ψ.symm ((δ : ℂ) * z) ∈ V := fun z hz =>
    hεV (ball_subset_ball (min_le_left ε 1) (hball z hz))
  have hmul : ∀ z, (Homeomorph.mulLeft₀ ((δ : ℂ)⁻¹) (inv_ne_zero hδC)).symm z = (δ : ℂ) * z :=
    fun z => (Homeomorph.symm_apply_eq _).2 (by simp [Homeomorph.coe_mulLeft₀, hδC])
  have hs : ∀ z, Ψ'.symm z = e (Ψ.symm ((δ : ℂ) * z)) := fun z => by simp [hΨ'def]
  have hval : ∀ y, Ψ' y = (δ : ℂ)⁻¹ * Ψ (e.symm y) := fun y => by simp [hΨ'def]
  have ht : Ψ'.target = ball 0 1 := by
    ext z
    simp only [hΨ'def, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      mem_inter_iff, mem_univ, true_and, mem_preimage]
    rw [hmul, mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    refine ⟨fun h => (mul_lt_iff_lt_one_right hδ).1 h.2, fun h => ?_⟩
    have hzb := mem_ball_zero_iff.2 h
    exact ⟨⟨hΨ.target_eq ▸ hb1 z hzb, hOe (hmemV z hzb).1⟩, mul_lt_of_lt_one_right hδ h⟩
  have hsrc : ∀ y ∈ Ψ'.source, ∃ z ∈ ball (0 : ℂ) 1, Ψ'.symm z = y := fun y hy =>
    ⟨Ψ' y, ht ▸ Ψ'.map_source hy, Ψ'.left_inv hy⟩
  have hzero : Ψ'.symm 0 = e p := by rw [hs, mul_zero, hp0]
  have h0' : (0 : ℂ) ∈ Ψ'.target := ht ▸ mem_ball_self one_pos
  -- the change of coordinates is holomorphic with non-zero derivative
  set T : ℂ → ℂ := ψ ∘ e ∘ φ.symm with hTdef
  set T' : ℂ → ℂ := φ ∘ e.symm ∘ ψ.symm with hT'def
  have hWd : ∀ x ∈ φ.source ∩ V, DifferentiableAt ℂ T (φ x) := fun x hx => by
    have h := ((mdifferentiableAt_iff_of_mem_source (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))
      hx.1 hx.2.2.2).1
      (he.mdifferentiableAt (e.open_source.mem_nhds hx.2.2.1))).2
    simp only [mfld_simps] at h
    exact differentiableWithinAt_univ.1 h
  have hWd' : ∀ x ∈ φ.source ∩ V, DifferentiableAt ℂ T' (ψ (e x)) := fun x hx => by
    have h := ((mdifferentiableAt_iff_of_mem_source (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))
      hx.2.2.2 (show e.symm (e x) ∈ φ.source by rw [e.left_inv hx.2.2.1]; exact hx.1)).1
      (he'.mdifferentiableAt (e.open_target.mem_nhds (e.map_source hx.2.2.1)))).2
    simp only [mfld_simps] at h
    exact differentiableWithinAt_univ.1 h
  have hW : IsOpen (φ.source ∩ V) := φ.open_source.inter hV
  have hTd : ∀ x ∈ φ.source ∩ V, deriv T (φ x) ≠ 0 := by
    intro x hx h0d
    have hid : T' ∘ T =ᶠ[𝓝 (φ x)] id := by
      filter_upwards [(φ.isOpen_image_of_subset_source hW inter_subset_left).mem_nhds
        ⟨x, hx, rfl⟩] with w ⟨v, hv, hvw⟩
      subst hvw
      simp [hTdef, hT'def, φ.left_inv hv.1, ψ.left_inv hv.2.2.2, e.left_inv hv.2.2.1]
    have hTx : T (φ x) = ψ (e x) := by simp [hTdef, φ.left_inv hx.1]
    have hc := ((hWd' x hx).hasDerivAt.comp_of_eq (φ x) (hWd x hx).hasDerivAt
      hTx.symm).congr_of_eventuallyEq hid.symm
    rw [h0d, mul_zero] at hc
    exact one_ne_zero ((hasDerivAt_id (φ x)).unique hc)
  have hTc : ContDiffOn ℂ 1 T (φ '' (φ.source ∩ V)) := by
    refine (DifferentiableOn.contDiffOn ?_ (φ.isOpen_image_of_subset_source hW inter_subset_left))
    rintro _ ⟨x, hx, rfl⟩
    exact (hWd x hx).differentiableWithinAt
  have hT'c : ContDiffOn ℂ 1 T' (ψ '' (e '' (φ.source ∩ V))) := by
    refine DifferentiableOn.contDiffOn ?_ (ψ.isOpen_image_of_subset_source
      (e.isOpen_image_of_subset_source hW fun x hx => hx.2.2.1)
      (by rintro _ ⟨x, hx, rfl⟩; exact hx.2.2.2))
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hWd' x hx).differentiableWithinAt
  have hzW : ∀ z ∈ ball (0 : ℂ) 1, Ψ.symm ((δ : ℂ) * z) ∈ φ.source ∩ V := fun z hz =>
    ⟨hΨ.source_subset (Ψ.map_target (hΨ.target_eq ▸ hb1 z hz)), hmemV z hz⟩
  have hcomp : ∀ z ∈ ball (0 : ℂ) 1,
      (ψ ∘ Ψ'.symm) z = T ((φ ∘ Ψ.symm) ((δ : ℂ) * z)) := fun z hz => by
    simp [hTdef, hs, φ.left_inv (hzW z hz).1]
  refine ⟨Ψ', ⟨ht, hzero ▸ Ψ'.map_target h0', ?_, fun y hy => ?_, ?_, ?_, fun z hz => ?_⟩,
    fun y hy => ?_, fun j => ?_⟩
  · rw [← hzero]; exact Ψ'.right_inv h0'
  · obtain ⟨z, hz, rfl⟩ := hsrc y hy
    rw [hs]
    exact (hmemV z hz).2.2
  · refine ContDiffOn.congr ?_ hcomp
    exact (hTc.restrict_scalars ℝ).comp (hΨ.contDiffOn.comp
      (contDiffOn_const.mul contDiffOn_id) hb1) fun z hz => ⟨_, hzW z hz, rfl⟩
  · have himg : ∀ w ∈ ψ '' Ψ'.source, ∃ x ∈ (φ.source ∩ V) ∩ Ψ.source,
        ψ (e x) = w := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hsrc y hy
      exact ⟨_, ⟨hzW z hz, Ψ.map_target (hΨ.target_eq ▸ hb1 z hz)⟩, by rw [hs]⟩
    have hfun : ∀ w ∈ ψ '' Ψ'.source,
        (Ψ' ∘ ψ.symm) w = (δ : ℂ)⁻¹ * (Ψ ∘ φ.symm) (T' w) := fun w hw => by
      obtain ⟨x, ⟨hx, -⟩, rfl⟩ := himg w hw
      simp [hT'def, hval, ψ.left_inv hx.2.2.2, e.left_inv hx.2.2.1, φ.left_inv hx.1]
    refine ContDiffOn.congr (contDiffOn_const.mul ((hΨ.contDiffOn_symm.comp
      ((hT'c.restrict_scalars ℝ).mono ?_) ?_))) hfun
    · intro w hw
      obtain ⟨x, ⟨hx, -⟩, rfl⟩ := himg w hw
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · intro w hw
      obtain ⟨x, ⟨hx, hxΨ⟩, rfl⟩ := himg w hw
      exact ⟨x, hxΨ, by simp [hT'def, hφdef, ψ.left_inv hx.2.2.2, e.left_inv hx.2.2.1]⟩
  · set x := Ψ.symm ((δ : ℂ) * z) with hxdef
    have hg : HasFDerivAt (φ ∘ Ψ.symm) (fderiv ℝ (φ ∘ Ψ.symm) ((δ : ℂ) * z)) ((δ : ℂ) * z) :=
      ((hΨ.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hb1 z hz))).differentiableAt
        one_ne_zero).hasFDerivAt
    have hd : HasFDerivAt (fun w : ℂ => (δ : ℂ) * w) (δ • ContinuousLinearMap.id ℝ ℂ) z := by
      refine ((δ • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := z)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => ?_)
      simp [Complex.real_smul]
    have hT1 : HasFDerivAt T
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv T (φ x))).restrictScalars ℝ)
        ((φ ∘ Ψ.symm) ((δ : ℂ) * z)) :=
      (hWd x (hzW z hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hall := (hT1.comp z (hg.comp z hd)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (g := T ∘ (φ ∘ Ψ.symm) ∘ fun w : ℂ => (δ : ℂ) * w)
        (isOpen_ball.mem_nhds hz) fun w hw => hcomp w hw)
    rw [hall.fderiv]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos ?_ (mul_pos (hΨ.det_pos _ (hb1 z hz)) ?_)
    · exact det_restrictScalars_pos (by simpa using hTd x (hzW z hz))
    · simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
        ContinuousLinearMap.coe_id,
        LinearMap.det_id, Complex.finrank_real_complex, mul_one]
      positivity
  · obtain ⟨z, hz, rfl⟩ := hsrc y hy
    have hx := Ψ.map_target (hΨ.target_eq ▸ hb1 z hz)
    rw [Ψ'.right_inv (ht ▸ hz), hs, hL _ (hmemV z hz).1, hU _ (hmemV z hz).1, (hax _ hx).1,
      (hax _ hx).2, Ψ.right_inv (hΨ.target_eq ▸ hb1 z hz), Complex.im_ofReal_mul,
      Complex.re_ofReal_mul, mul_eq_zero, mul_eq_zero]
    simp [hδ.ne']
  · obtain ⟨z, hz, -⟩ := exists_mem_sector_inter_ball j one_pos
    refine ⟨_, ⟨⟨_, smul_mem_sector hz hδ (min_le_right _ _), rfl⟩,
      (hmemV z (sector_subset_ball j hz)).1⟩, z, hz, ?_⟩
    simp only [CornerChart.onUniv_symm_apply, hs]

/-- A value at a quarter is the value at its middle. -/
theorem apply_eq_of_mem_cornerSet {X : Type*} [TopologicalSpace X] {A B : Set X} {n : X → ℤ}
    (hn : ∀ x ∉ A ∪ B, ∀ z ∈ connectedComponentIn (A ∪ B)ᶜ x, n z = n x) {p : X}
    {c : OpenPartialHomeomorph (univ : Set X) ℂ} (hc : IsCrossingChart univ A B p c) {j : ZMod 4}
    {x : X} (hx : x ∈ cornerSet c j) : n x = n (quadrantPoint c j) := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact CornerChart.apply_eq_quadrantPoint hn hc hz

/-- A point of a quarter is off the curves. -/
theorem notMem_of_mem_cornerSet {X : Type*} [TopologicalSpace X] {A B : Set X} {p : X}
    {c : OpenPartialHomeomorph (univ : Set X) ℂ} (hc : IsCrossingChart univ A B p c) {j : ZMod 4}
    {x : X} (hx : x ∈ cornerSet c j) : x ∉ A ∪ B :=
  (hc.cornerSet_subset j hx).2

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Corresponding quarters of two charts read one value from two functions on regions that agree
along the chart between the surfaces. -/
theorem quadrantPoint_eq_of_transfer {A B O : Set X} {L U : Set Y} {e : X → Y} {n : X → ℤ}
    {f : Y → ℤ} (hn : ∀ x ∉ A ∪ B, ∀ z ∈ connectedComponentIn (A ∪ B)ᶜ x, n z = n x)
    (hf : ∀ y ∉ L ∪ U, ∀ z ∈ connectedComponentIn (L ∪ U)ᶜ y, f z = f y)
    (hnf : ∀ x ∈ O, x ∉ A ∪ B → n x = f (e x)) {p : X} {q : Y}
    {c : OpenPartialHomeomorph (univ : Set X) ℂ} {c' : OpenPartialHomeomorph (univ : Set Y) ℂ}
    (hc : IsCrossingChart univ A B p c) (hc' : IsCrossingChart univ L U q c')
    (h : ∀ j, ∃ x ∈ cornerSet c j ∩ O, e x ∈ cornerSet c' j) (j : ZMod 4) :
    n (quadrantPoint c j) = f (quadrantPoint c' j) := by
  obtain ⟨x, ⟨hx, hxO⟩, hex⟩ := h j
  rw [← apply_eq_of_mem_cornerSet hn hc hx, ← apply_eq_of_mem_cornerSet hf hc' hex,
    hnf x hxO (notMem_of_mem_cornerSet hc hx)]

/-- The point measure is a quarter of the sum over the quarters of any crossing chart. -/
theorem pointMeasureAt_eq_sum {d : ℕ} {a b : Fin d → Set X} {A B : Set X}
    (ha : curveUnion a = A) (hb : curveUnion b = B) {n : X → ℤ}
    (hn : ∀ x ∉ A ∪ B, ∀ z ∈ connectedComponentIn (A ∪ B)ᶜ x, n z = n x) {p : X}
    {c : OpenPartialHomeomorph (univ : Set X) ℂ} (hc : IsCrossingChart univ A B p c) :
    pointMeasureAt a b n p = ((∑ j, n (quadrantPoint c j) : ℤ) : ℚ) / 4 := by
  subst ha hb
  have hex : IsCrossing a b p := ⟨c, hc⟩
  have hT : ∀ T : Set X, IsPreconnected T → T ⊆ (curveUnion a ∪ curveUnion b)ᶜ →
      ∀ z ∈ T, ∀ z' ∈ T, n z = n z' := fun T hT hsub z hz z' hz' =>
    hn z' (hsub hz') z (hT.subset_connectedComponentIn hz' hsub hz)
  rw [pointMeasureAt, dif_pos hex,
    ← Index.sum_quadrantPoint_eq hT (c := crossingChart hex) (Classical.choose_spec hex) hc]
  push_cast
  rfl

/-- Point measures agree at corresponding crossings. -/
theorem pointMeasureAt_eq_of_transfer {d d' : ℕ} {a b : Fin d → Set X} {a' b' : Fin d' → Set Y}
    {A B O : Set X} {L U : Set Y} (ha : curveUnion a = A) (hb : curveUnion b = B)
    (ha' : curveUnion a' = L) (hb' : curveUnion b' = U) {e : X → Y} {n : X → ℤ} {f : Y → ℤ}
    (hn : ∀ x ∉ A ∪ B, ∀ z ∈ connectedComponentIn (A ∪ B)ᶜ x, n z = n x)
    (hf : ∀ y ∉ L ∪ U, ∀ z ∈ connectedComponentIn (L ∪ U)ᶜ y, f z = f y)
    (hnf : ∀ x ∈ O, x ∉ A ∪ B → n x = f (e x)) {p : X} {q : Y}
    {c : OpenPartialHomeomorph (univ : Set X) ℂ} {c' : OpenPartialHomeomorph (univ : Set Y) ℂ}
    (hc : IsCrossingChart univ A B p c) (hc' : IsCrossingChart univ L U q c')
    (h : ∀ j, ∃ x ∈ cornerSet c j ∩ O, e x ∈ cornerSet c' j) :
    pointMeasureAt a b n p = pointMeasureAt a' b' f q := by
  rw [pointMeasureAt_eq_sum ha hb hn hc, pointMeasureAt_eq_sum ha' hb' hf hc',
    Finset.sum_congr rfl fun j _ => quadrantPoint_eq_of_transfer hn hf hnf hc hc' h j]

end FloerTheory.BorderedPairing
