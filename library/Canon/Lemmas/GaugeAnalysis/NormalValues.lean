/-
The normal operator takes its values in the normal planes.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The values of the normal operator are normal

For a structure compatible with a contact form the metric `ds² + α² + dα (·, J ·)` of the
symplectisation is symmetric, positive and invariant under the almost complex structure.  So where
a curve is holomorphic and immersed its tangent plane and the orthogonal one are complex lines,
and every value of the deformed normal operator is orthogonal to the curve.

## Main results

* `GaugeAnalysis.metricForm_comm`, `GaugeAnalysis.metricForm_complexStructure`,
  `GaugeAnalysis.metricForm_self_pos`: the metric.
* `GaugeAnalysis.metricForm_normalOperator`: the values are orthogonal to the tangent planes.
* `GaugeAnalysis.normalPart_normalOperator`: the normal projection fixes them.
* `GaugeAnalysis.normalOperator_mul_I`: they are forms of type `(0,1)`.
-/

open scoped Manifold ContDiff
open EmbeddedContact FarFloer.Taubes

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace GaugeAnalysis

namespace Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E →L[ℝ] ℝ} {η : E →L[ℝ] E →L[ℝ] ℝ} {K : E →L[ℝ] E}

/-- A positive complex structure on the plane of a contact pair makes `η (u, K w)` symmetric. -/
theorem IsContactPair.pairing_comm (h : IsContactPair a η) (hE : Module.finrank ℝ E = 3) {R : E}
    (hR : a R = 1) (hη : ∀ w, η R w = 0) (hKR : K R = 0) (hKa : ∀ w, a (K w) = 0)
    (hK : ∀ v, a v = 0 → K (K v) = -v ∧ (v ≠ 0 → 0 < η v (K v))) (u w : E) :
    η u (K w) = η w (K u) := by
  have key : ∀ u w, a u = 0 → a w = 0 → η u (K w) = η w (K u) := fun u w hu hw => by
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    have hpos := (hK u hu).2 hu0
    have hli : LinearIndependent ℝ ![R, u, K u] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
      have h0 : g 0 = 0 := by simpa [hR, hu, hKa] using congrArg a hg
      have h2 : g 2 = 0 := by
        simpa [h0, h.self, hpos.ne'] using congrArg (η u) hg
      have h1 : g 1 = 0 := by
        simpa [h0, h2, h.self, h.skew (K u) u, hpos.ne'] using congrArg (η (K u)) hg
      intro i
      fin_cases i <;> assumption
    let b : Module.Basis (Fin 3) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hE])
    have hb : (b : Fin 3 → E) = ![R, u, K u] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
    have hw' := b.sum_repr w
    simp only [Fin.sum_univ_three, hb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hw'
    have h0 : b.repr w 0 = 0 := by
      have h' := congrArg a hw'
      simpa [hR, hu, hKa, hw] using h'
    rw [← hw', h0]
    simp [(hK u hu).1, h.self]
  have e := key (u - a u • R) (w - a w • R) (by simp [hR]) (by simp [hR])
  simpa [hKR, hη] using e

end Plane

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  (hα : Manifold3.IsContactForm o α) (hJ : IsCompatibleStructure α J)

/-- The value of the structure at a point as an endomorphism of the model space. -/
private abbrev structureAt (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
    (x : M) : E3 →L[ℝ] E3 :=
  J x

/-- The metric in the terms of the pairings at a point. -/
theorem metricForm_eq (x : M) (e e' : ℝ × E3) :
    metricForm α J x e e' = e.1 * e'.1 + formAt α x e.2 * formAt α x e'.2 +
      curvatureAt α x e.2 (structureAt J x e'.2) := by
  simp only [metricForm, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, ← add_assoc]
  rfl

include hα hJ in
/-- At each point the data are a Reeb vector, killed by a positive structure on the plane. -/
theorem exists_reeb_compatible (x : M) :
    ∃ R : E3, reebVector α x = R ∧ formAt α x R = 1 ∧ (∀ w, curvatureAt α x R w = 0) ∧
      structureAt J x R = 0 ∧ (∀ w, formAt α x (structureAt J x w) = 0) ∧
      ∀ v, formAt α x v = 0 → structureAt J x (structureAt J x v) = -v ∧
        (v ≠ 0 → 0 < curvatureAt α x v (structureAt J x v)) := by
  obtain ⟨R, hR, huniq⟩ := Manifold3.Reeb.existsUnique_isReebVector hα x
  refine ⟨R, huniq _ (Classical.epsilon_spec
      (p := fun v : E3 => Manifold3.IsReebVector α x v) ⟨R, hR⟩),
    (covector_apply _ _).trans hR.1, fun w => (bilinear_apply _ R w).trans (hR.2 w),
    hJ.2.1 x R hR, fun w => (covector_apply _ _).trans (hJ.2.2.1 x w), fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hJ.2.2.2 x v ((covector_apply _ _).symm.trans hv)
  exact ⟨h1, fun h => (h2 h).trans_eq (bilinear_apply _ _ _).symm⟩

include hα hJ in
/-- **The metric is symmetric.** -/
theorem metricForm_comm (x : M) (e e' : ℝ × E3) :
    metricForm α J x e e' = metricForm α J x e' e := by
  obtain ⟨R, -, hR, hη, hKR, hKa, hK⟩ := exists_reeb_compatible hα hJ x
  rw [metricForm_eq, metricForm_eq, (isContactPair hα x).pairing_comm finrank_euclideanSpace_fin
    hR hη hKR hKa hK e.2 e'.2]
  ring

include hα hJ in
/-- **The metric is positive.** -/
theorem metricForm_self_pos (x : M) {e : ℝ × E3} (he : e ≠ 0) :
    0 < metricForm α J x e e := by
  obtain ⟨R, -, hR, hη, hKR, hKa, hK⟩ := exists_reeb_compatible hα hJ x
  obtain ⟨c, v⟩ := e
  have hv : curvatureAt α x v (structureAt J x v) = curvatureAt α x (v - formAt α x v • R)
      (structureAt J x (v - formAt α x v • R)) := by simp [hKR, hη]
  rw [metricForm_eq, hv]
  rcases eq_or_ne (v - formAt α x v • R) 0 with h0 | h0
  · rw [h0]
    simp only [map_zero, add_zero]
    rcases eq_or_ne c 0 with rfl | hc
    · rcases eq_or_ne (formAt α x v) 0 with ha | ha
      · rw [ha, zero_smul, sub_zero] at h0
        exact absurd (by rw [h0]; rfl) he
      · simpa using mul_self_pos.2 ha
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 hc) (mul_self_nonneg _)
  · have := (hK _ (by simp [hR])).2 h0
    nlinarith [mul_self_nonneg c, mul_self_nonneg (formAt α x v)]

include hα hJ in
/-- **The metric is invariant under the almost complex structure.** -/
theorem metricForm_complexStructure (x : M) (e e' : ℝ × E3) :
    metricForm α J x (complexStructure α J x e) (complexStructure α J x e') =
      metricForm α J x e e' := by
  obtain ⟨R, hRe, hR, hη, hKR, hKa, hK⟩ := exists_reeb_compatible hα hJ x
  have e1 : ∀ q : ℝ × E3, complexStructure α J x q =
      (-formAt α x q.2, q.1 • R + structureAt J x q.2) := fun q => by
    simp only [complexStructure, ContinuousLinearMap.prod_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', hRe]
    rfl
  have h2 : structureAt J x (structureAt J x e'.2) = formAt α x e'.2 • R - e'.2 := by
    have h := (hK (e'.2 - formAt α x e'.2 • R) (by simp [hR])).1
    simpa [hKR] using h
  rw [metricForm_eq, metricForm_eq, e1, e1]
  have hs := (isContactPair hα x).skew
  simp only [map_add, map_smul, map_sub, add_apply, smul_apply, smul_eq_mul, hR, hKR, hKa, hη, h2,
    smul_zero, zero_add, mul_zero, mul_one, add_zero, zero_sub, hs _ R, neg_zero]
  rw [hs (structureAt J x e.2) e'.2, neg_neg,
    (isContactPair hα x).pairing_comm finrank_euclideanSpace_fin hR hη hKR hKa hK e.2 e'.2]
  ring

include hα hJ in
/-- The almost complex structure squares to minus one. -/
theorem complexStructure_sq (x : M) (e : ℝ × E3) :
    complexStructure α J x (complexStructure α J x e) = -e := by
  obtain ⟨R, hRe, hR, -, hKR, hKa, hK⟩ := exists_reeb_compatible hα hJ x
  have e1 : ∀ q : ℝ × E3, complexStructure α J x q =
      (-formAt α x q.2, q.1 • R + structureAt J x q.2) := fun q => by
    simp only [complexStructure, ContinuousLinearMap.prod_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', hRe]
    rfl
  have h2 : structureAt J x (structureAt J x e.2) = formAt α x e.2 • R - e.2 := by
    have h := (hK (e.2 - formAt α x e.2 • R) (by simp [hR])).1
    simpa [hKR] using h
  rw [e1, e1]
  refine Prod.ext ?_ ?_
  · simp [hR, hKa]
  · simp [hKR, h2]
    abel

variable {v : Parametrisation M} {z : v.Domain}

include hα hJ in
/-- At a holomorphic point the differential of the curve turns `i` into the structure. -/
theorem curveDeriv_mul_I (hv : v.IsHolomorphicAt α J z) (h : ℂ) :
    curveDeriv v z (Complex.I * h) =
      complexStructure α J (v.map z).2 (curveDeriv v z h) := by
  set x := (v.map z).2
  obtain ⟨R, hRe, hR, hη, hKR, hKa, hK⟩ := exists_reeb_compatible hα hJ x
  have hpart : ∀ h : ℂ, v.projDeriv z (Complex.I * h) =
      formAt α x (v.projDeriv z (Complex.I * h)) • R + structureAt J x (v.projDeriv z h) := by
    intro h
    set w : E3 := v.projDeriv z (Complex.I * h) - structureAt J x (v.projDeriv z h)
    have hw : ∀ w', curvatureAt α x w w' = 0 := fun w' =>
      (bilinear_apply _ w w').trans ((hv h).2 w')
    have hz := (isContactPair hα x).nondeg (w - formAt α x w • R) (by simp [hR])
      (fun w' => by simp [hw, hη])
    rw [sub_eq_zero] at hz
    have haw : formAt α x w = formAt α x (v.projDeriv z (Complex.I * h)) := by simp [w, hKa]
    rw [haw] at hz
    exact eq_add_of_sub_eq hz
  have hheight : v.heightDeriv z h = formAt α x (v.projDeriv z (Complex.I * h)) := by
    have e := (hv (Complex.I * h)).1
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg] at e
    exact (neg_injective e).trans (covector_apply _ _).symm
  have hheight' : v.heightDeriv z (Complex.I * h) = -formAt α x (v.projDeriv z h) :=
    (hv h).1.trans (congrArg Neg.neg (covector_apply _ _).symm)
  refine Prod.ext hheight' ?_
  change v.projDeriv z (Complex.I * h) =
    v.heightDeriv z h • reebVector α x + structureAt J x (v.projDeriv z h)
  rw [hRe, hheight]
  exact hpart h

include hα hJ in
/-- The normal part is orthogonal to the tangent plane of an immersed holomorphic curve, and so
is its image under the structure. -/
theorem metricForm_normalPart (hv : v.IsHolomorphicAt α J z) (h0 : curveDeriv v z 1 ≠ 0)
    (e : ℝ × E3) (h : ℂ) :
    metricForm α J (v.map z).2 (curveDeriv v z h) (normalPart α J v z e) = 0 ∧
      metricForm α J (v.map z).2 (curveDeriv v z h)
        (complexStructure α J (v.map z).2 (normalPart α J v z e)) = 0 := by
  set x := (v.map z).2
  set T := complexStructure α J x
  set d := curveDeriv v z
  have hc := metricForm_comm hα hJ x
  have hT : ∀ a b, metricForm α J x (T a) (T b) = metricForm α J x a b :=
    metricForm_complexStructure hα hJ x
  have hT2 : ∀ a, T (T a) = -a := complexStructure_sq hα hJ x
  have hI : d Complex.I = T (d 1) := by simpa using curveDeriv_mul_I hα hJ hv 1
  have h1I : metricForm α J x (d 1) (T (d 1)) = 0 := by
    have := hT (d 1) (T (d 1))
    rw [hT2, map_neg, hc] at this
    linarith
  have hp : 0 < metricForm α J x (d 1) (d 1) := metricForm_self_pos hα hJ x h0
  have hne : (1 : ℂ) ∉ ({Complex.I} : Finset ℂ) := by
    rw [Finset.mem_singleton]
    intro h
    simpa using congrArg Complex.re h
  have hN : normalPart α J v z e = e -
      ((metricForm α J x (d 1) (d 1))⁻¹ * metricForm α J x (d 1) e) • d 1 -
      ((metricForm α J x (d 1) (d 1))⁻¹ * metricForm α J x (T (d 1)) e) • T (d 1) := by
    simp only [normalPart, Finset.sum_insert hne, Finset.sum_singleton, sub_apply,
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul, ← sub_sub]
    rw [show curveDeriv v z Complex.I = T (d 1) from hI, hT]
  have n1 : metricForm α J x (d 1) (normalPart α J v z e) = 0 := by
    simp only [hN, map_sub, map_smul, smul_eq_mul, h1I, mul_zero, sub_zero]
    field_simp
    ring
  have n2 : metricForm α J x (T (d 1)) (normalPart α J v z e) = 0 := by
    simp only [hN, map_sub, map_smul, smul_eq_mul, hT, hc (T (d 1)) (d 1), h1I, mul_zero,
      sub_zero]
    field_simp
    ring
  have hlin : ∀ w, metricForm α J x (d 1) w = 0 → metricForm α J x (T (d 1)) w = 0 →
      metricForm α J x (d h) w = 0 := fun w w1 w2 => by
    have hd : d h = h.re • d 1 + h.im • T (d 1) := by
      rw [← hI, ← map_smul, ← map_smul, ← map_add]
      exact congrArg d (by simp)
    rw [hc, hd, map_add, map_smul, map_smul, hc w, hc w, w1, w2, smul_zero, smul_zero, add_zero]
  refine ⟨hlin _ n1 n2, hlin _ ?_ (by rw [hT, n1])⟩
  have := hT (d 1) (T (normalPart α J v z e))
  rw [hT2, map_neg, n2, neg_zero] at this
  exact this.symm

variable {ι : Type*} {u : ι → Parametrisation M} {k : ι}

include hα hJ in
/-- **The values of the normal operator are orthogonal to the curve** where it is holomorphic and
immersed, whatever the deformation. -/
theorem metricForm_normalOperator {z : (u k).Domain} (hv : (u k).IsHolomorphicAt α J z)
    (h0 : curveDeriv (u k) z 1 ≠ 0) (b : (k : ι) → (u k).Domain → ℝ) (η : SectionAlong u)
    (h h' : ℂ) :
    metricForm α J ((u k).map z).2 (curveDeriv (u k) z h')
      (normalOperator α J u b η k z h) = 0 := by
  have hE : ∀ η : SectionAlong u,
      metricForm α J ((u k).map z).2 (curveDeriv (u k) z h')
        (normalEquation α J u η k z h) = 0 ∧
      metricForm α J ((u k).map z).2 (curveDeriv (u k) z h')
        (complexStructure α J ((u k).map z).2 (normalEquation α J u η k z h)) = 0 := fun η => by
    simp only [normalEquation]
    split_ifs
    · simp
    · simpa using metricForm_normalPart hα hJ hv h0
        (linearisedEquation α J (u k) (η k) z h) h'
  simp [normalOperator, rotateForm, (hE η).1, (hE (rotateSection α J u η)).2]

include hα hJ in
/-- **The normal projection fixes the values of the normal operator.** -/
theorem normalPart_normalOperator {z : (u k).Domain} (hv : (u k).IsHolomorphicAt α J z)
    (h0 : curveDeriv (u k) z 1 ≠ 0) (b : (k : ι) → (u k).Domain → ℝ) (η : SectionAlong u)
    (h : ℂ) :
    normalPart α J (u k) z (normalOperator α J u b η k z h) = normalOperator α J u b η k z h := by
  simp [normalPart, metricForm_normalOperator hα hJ hv h0 b η h]

include hα hJ in
/-- The structure read in a chart squares to minus one near the centre of the chart. -/
theorem structureInChart_sq_eventually (x : M) :
    ∀ᶠ y in nhds (extChartAt (𝓡 3) x x), ∀ e,
      structureInChart α J x y (structureInChart α J x y e) = -e := by
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) x] with y hy e
  set q := (extChartAt (𝓡 3) x).symm y
  have hq : q ∈ (extChartAt (𝓡 3) x).source := (extChartAt (𝓡 3) x).map_target hy
  have hqq : q ∈ (extChartAt (𝓡 3) q).source := mem_extChartAt_source q
  have h₁ : ∀ w : E3, tangentCoordChange (𝓡 3) x q q (tangentCoordChange (𝓡 3) q x q w) = w :=
    fun w => (tangentCoordChange_comp ⟨⟨hqq, hq⟩, hqq⟩).trans (tangentCoordChange_self hqq)
  have h₂ : ∀ w : E3, tangentCoordChange (𝓡 3) q x q (tangentCoordChange (𝓡 3) x q q w) = w :=
    fun w => (tangentCoordChange_comp ⟨⟨hq, hqq⟩, hq⟩).trans (tangentCoordChange_self hq)
  simp only [structureInChart, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap',
    Prod.map, ContinuousLinearMap.id_apply, q] at h₁ h₂ ⊢
  simp only [h₁, Prod.mk.eta, complexStructure_sq hα hJ]
  exact Prod.ext rfl ((map_neg _ _).trans (congrArg Neg.neg (h₂ _)))

include hα hJ in
/-- The derivative of the structure read in a chart anticommutes with it at the centre. -/
theorem fderiv_structureInChart_anticomm (x : M)
    (hd : DifferentiableAt ℝ (structureInChart α J x) (extChartAt (𝓡 3) x x))
    (a : E3) (e : ℝ × E3) :
    fderiv ℝ (structureInChart α J x) (extChartAt (𝓡 3) x x) a (complexStructure α J x e) =
      -complexStructure α J x
        (fderiv ℝ (structureInChart α J x) (extChartAt (𝓡 3) x x) a e) := by
  set y := extChartAt (𝓡 3) x x
  have hN : ∀ w, structureInChart α J x y w = complexStructure α J x w := fun w => by
    simp only [structureInChart, y, (extChartAt (𝓡 3) x).left_inv (mem_extChartAt_source x),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map,
      ContinuousLinearMap.id_apply, tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 3) x)]
  have h := ((hd.hasFDerivAt.clm_comp hd.hasFDerivAt).congr_of_eventuallyEq
    ((structureInChart_sq_eventually hα hJ x).mono fun y' hy' =>
      show -ContinuousLinearMap.id ℝ (ℝ × E3) = _ from
        ContinuousLinearMap.ext fun e' => (hy' e').symm)).unique (hasFDerivAt_const _ y)
  have h' := congrArg (fun D : E3 →L[ℝ] (ℝ × E3) →L[ℝ] ℝ × E3 => D a e) h
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, zero_apply, hN] at h'
  exact eq_neg_of_add_eq_zero_right h'

include hα hJ in
/-- The linearised equation at a holomorphic point is a form of type `(0,1)`. -/
theorem linearisedEquation_mul_I (hv : v.IsHolomorphicAt α J z)
    (hd : DifferentiableAt ℝ (structureInChart α J (v.map z).2)
      (extChartAt (𝓡 3) (v.map z).2 (v.map z).2))
    (η : v.Domain → ℝ × E3) (h : ℂ) :
    linearisedEquation α J v η z (Complex.I * h) =
      -complexStructure α J (v.map z).2 (linearisedEquation α J v η z h) := by
  have hI : mulI (Complex.I * h) = -h := by simp [mulI, ← mul_assoc]
  have hI' : mulI h = Complex.I * h := by simp [mulI]
  simp only [linearisedEquation, add_apply, ContinuousLinearMap.comp_apply, hI, hI', map_neg,
    map_add, curveDeriv_mul_I hα hJ hv, complexStructure_sq hα hJ,
    fderiv_structureInChart_anticomm hα hJ _ hd]
  abel

include hα hJ in
/-- At an immersed holomorphic point the normal projection commutes with the structure. -/
theorem normalPart_complexStructure (hv : v.IsHolomorphicAt α J z) (e : ℝ × E3) :
    normalPart α J v z (complexStructure α J (v.map z).2 e) =
      complexStructure α J (v.map z).2 (normalPart α J v z e) := by
  set x := (v.map z).2
  set T := complexStructure α J x
  have hI : curveDeriv v z Complex.I = T (curveDeriv v z 1) := by
    simpa using curveDeriv_mul_I hα hJ hv 1
  have hne : (1 : ℂ) ∉ ({Complex.I} : Finset ℂ) := by
    rw [Finset.mem_singleton]
    intro h
    simpa using congrArg Complex.re h
  have hT := metricForm_complexStructure hα hJ x
  have hTr : ∀ a b, metricForm α J x a (T b) = -metricForm α J x (T a) b := fun a b => by
    have := hT a (T b)
    rw [complexStructure_sq hα hJ, map_neg] at this
    exact this.symm
  simp only [normalPart, Finset.sum_insert hne, Finset.sum_singleton, sub_apply, add_apply,
    ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, hI]
  simp only [x, T] at hT hTr ⊢
  simp only [map_sub, map_add, map_smul, hT, hTr, complexStructure_sq hα hJ]
  module

include hα hJ in
/-- **The values of the normal operator are forms of type `(0,1)`**: where the curve is
holomorphic and the structure differentiable in the chart, the value at `i h` is minus the
structure applied to the value at `h`, whatever the deformation and the section. -/
theorem normalOperator_mul_I {z : (u k).Domain} (hv : (u k).IsHolomorphicAt α J z)
    (hd : DifferentiableAt ℝ (structureInChart α J ((u k).map z).2)
      (extChartAt (𝓡 3) ((u k).map z).2 ((u k).map z).2))
    (b : (k : ι) → (u k).Domain → ℝ) (η : SectionAlong u) (h : ℂ) :
    normalOperator α J u b η k z (Complex.I * h) =
      -complexStructure α J ((u k).map z).2 (normalOperator α J u b η k z h) := by
  have hE : ∀ η : SectionAlong u, normalEquation α J u η k z (Complex.I * h) =
      -complexStructure α J ((u k).map z).2 (normalEquation α J u η k z h) := fun η => by
    simp only [normalEquation]
    split_ifs
    · simp
    · simp [linearisedEquation_mul_I hα hJ hv hd, normalPart_complexStructure hα hJ hv]
  simp only [normalOperator, rotateForm, sub_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, hE, map_sub, map_smul, map_add, map_neg,
    complexStructure_sq hα hJ]
  module

end GaugeAnalysis
