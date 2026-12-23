/-
The parts of the twisted operator along a unit field, on the sections of pairs of forms.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Stretch
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.SmoothStar
import Canon.Lemmas.Gauge.TwistedSignature.Operator
import Canon.Lemmas.Analysis.DiracSystem.SectionCompare

/-!
# The fibre, horizontal and curvature parts on sections

On the smooth sections of pairs of forms the twisted operator is `A + H + R`, and that of the
metric stretched by `ε` is conjugate to `ε⁻¹ A + H + ε R` by a map that multiplies the inner
product by `ε`.  The curvature part `R` is bounded.

## Main results

* `Gauge.FibreData.pairOp_stretchSection`: the conjugation.
* `Gauge.FibreData.sectionInner_stretchSection`: the factor of the inner product.
* `Gauge.FibreData.exists_sectionInner_curvatureOp_le`: the bound of `R`.
-/

open Module Set
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- A combination of three endomorphisms, transported along a linear equivalence. -/
theorem conj_eq_of_forall {V S : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup S]
    [Module ℝ S] (e : V ≃ₗ[ℝ] S) {f a c : Module.End ℝ V} (b : Module.End ℝ V) {r s : ℝ}
    (h : ∀ v, f v = r • a v + b v + s • c v) :
    e.conj f = r • e.conj a + e.conj b + s • e.conj c := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearEquiv.conj_apply_apply, h, map_add,
    map_smul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)
  (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A smooth section of the bundle of pairs as two smooth forms. -/
def pairEquiv : (pairCharts g o W).SmoothSection ≃ₗ[ℝ]
    valuedForms (𝓡 3) M W 1 × valuedForms (𝓡 3) M W 3 where
  toFun p := (⟨(pairEmbed g o W p).1, ((mem_sections_iff g o _ _).1 p.2).1⟩,
    ⟨(pairEmbed g o W p).2, ((mem_sections_iff g o _ _).1 p.2).2⟩)
  invFun q := ⟨fun x => (q.1.1 x, q.2.1 x), (mem_sections_iff g o _ _).2 ⟨q.1.2, q.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {g o W}

namespace FibreData

variable (D : FibreData g o) {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
  (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x), twistedCurvature Φ x (D.field x) v = 0)
  (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)

/-- The calculus on a three-manifold. -/
abbrev circleCalculus : CircleCalculus fun k => valuedForms (𝓡 3) M W k :=
  D.calculus finrank_euclideanSpace_fin (hasSmoothStar g o W) hF hΦ

/-- The fibre part `A` on sections: the symbol times the Lie derivative. -/
def fibreOp : Module.End ℝ (pairCharts g o W).SmoothSection :=
  (pairEquiv g o W).symm.conj
    ((D.circleCalculus hF hΦ).symbol ∘ₗ (D.circleCalculus hF hΦ).liePair)

/-- The horizontal part `H` on sections. -/
def horizontalOp : Module.End ℝ (pairCharts g o W).SmoothSection :=
  (pairEquiv g o W).symm.conj (D.circleCalculus hF hΦ).horizontalPart

/-- The curvature part `R` on sections. -/
def curvatureOp : Module.End ℝ (pairCharts g o W).SmoothSection :=
  (pairEquiv g o W).symm.conj (D.circleCalculus hF hΦ).curvaturePart

/-- The operator of the stretched metric on the sections of the metric. -/
def stretchedOp (ε : ℝ) : Module.End ℝ (pairCharts g o W).SmoothSection :=
  (pairEquiv g o W).symm.conj ((D.circleCalculus hF hΦ).stretchedSignature ε)

/-- **The three parts of the stretched operator.** -/
theorem stretchedOp_eq (hC : (D.circleCalculus hF hΦ).IsStarInvariant) {ε : ℝ} (hε : ε ≠ 0) :
    D.stretchedOp hF hΦ ε =
      ε⁻¹ • D.fibreOp hF hΦ + D.horizontalOp hF hΦ + ε • D.curvatureOp hF hΦ :=
  conj_eq_of_forall (pairEquiv g o W).symm (D.circleCalculus hF hΦ).horizontalPart
    fun v => CircleCalculus.stretchedSignature_eq hC v hε

/-- The fibre and the horizontal part anticommute. -/
theorem fibreOp_horizontalOp (hC : (D.circleCalculus hF hΦ).IsStarInvariant)
    (p : (pairCharts g o W).SmoothSection) :
    D.fibreOp hF hΦ (D.horizontalOp hF hΦ p) + D.horizontalOp hF hΦ (D.fibreOp hF hΦ p) = 0 := by
  simp only [fibreOp, horizontalOp, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply, LinearMap.comp_apply, ← map_add]
  rw [CircleCalculus.symbol_liePair_horizontalPart hC, map_zero]

/-- The operator of the metric itself. -/
theorem pairOp_eq_stretchedOp_one : pairOp g o Φ = D.stretchedOp hF hΦ 1 := by
  refine LinearMap.ext fun p => pairEmbed_injective ?_
  rw [pairEmbed_pairOp hΦ]
  change _ = ((((D.circleCalculus hF hΦ).stretchedSignature 1 (pairEquiv g o W p)).1.1,
    ((D.circleCalculus hF hΦ).stretchedSignature 1 (pairEquiv g o W p)).2.1))
  simp only [CircleCalculus.stretchedSignature, inv_one, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    CircleCalculus.stretch_one, Submodule.coe_sub]
  rfl

variable {g₂ : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {ε : ℝ}

variable (g₂) in
/-- A section stretched to a section for the stretched metric. -/
def stretchSection (ε : ℝ) :
    (pairCharts g o W).SmoothSection →ₗ[ℝ] (pairCharts g₂ o W).SmoothSection :=
  (pairEquiv g₂ o W).symm.toLinearMap ∘ₗ
    (((D.circleCalculus hF hΦ).stretch ε 0).prodMap ((D.circleCalculus hF hΦ).stretch ε 2)) ∘ₗ
      (pairEquiv g o W).toLinearMap

variable (hg : D.IsStretched g₂ ε) (hε : 0 < ε)

include hg hε in
/-- **The conjugation.** -/
theorem pairOp_stretchSection (p : (pairCharts g o W).SmoothSection) :
    pairOp g₂ o Φ (D.stretchSection hF hΦ g₂ ε p) =
      D.stretchSection hF hΦ g₂ ε (D.stretchedOp hF hΦ ε p) := by
  refine pairEmbed_injective ?_
  rw [pairEmbed_pairOp hΦ]
  refine (twistedSignature_stretchEmbed finrank_euclideanSpace_fin hg hε (hasSmoothStar g o W) hF
    hΦ (pairEquiv g o W p)).trans ?_
  rfl

include hg hε in
/-- The integrand of two stretched sections. -/
theorem innerDensity_stretchSection (p q : (pairCharts g o W).SmoothSection) (x : M) :
    (pairCharts g₂ o W).innerDensity (D.stretchSection hF hΦ g₂ ε p).1
        (D.stretchSection hF hΦ g₂ ε q).1 x =
      ε * (pairCharts g o W).innerDensity p.1 q.1 x := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨B, B', ⟨hB, ho, h0⟩, ⟨hB', ho'⟩, e0, e1, e2⟩ := hg.exists_frame h3 hε x
  have hs := mem_extChartAt_source (I := 𝓡 3) x
  obtain ⟨hv, hC, hCo⟩ := chartBasis_spec (g := g) (o := o) hs
  obtain ⟨hv', hC', hCo'⟩ := chartBasis_spec (g := g₂) (o := o) hs
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : ∀ (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)),
      (∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) →
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x →
      pointDensity g o x = |b.det fun i => (B i : EuclideanSpace ℝ (Fin 3))|⁻¹ := by
    intro g B hB ho
    obtain ⟨hv, hC, hCo⟩ := chartBasis_spec (g := g) (o := o) hs
    have hd : b.det (fun i => (chartBasis g o x x i : EuclideanSpace ℝ (Fin 3))) =
        b.det fun i => chartTriple g o x i (extChartAt (𝓡 3) x x) :=
      congrArg _ (funext fun i => (hv i).trans (tangentCoordChange_self (I := 𝓡 3)
        (v := chartTriple g o x i (extChartAt (𝓡 3) x x)) hs))
    rw [pointDensity, ← hd]
    exact congrArg (fun r => |r|⁻¹) (apply_eq_of_orientedOrthonormal B (chartBasis g o x x)
      hB ho hC hCo (b.det : TangentSpace (𝓡 3) x [⋀^Fin 3]→ₗ[ℝ] ℝ))
  have hBB : b.det (fun i => (B' i : EuclideanSpace ℝ (Fin 3))) =
      ε⁻¹ * b.det fun i => (B i : EuclideanSpace ℝ (Fin 3)) := by
    have h : (fun i => (B' i : EuclideanSpace ℝ (Fin 3))) =
        Function.update (fun i => (B i : EuclideanSpace ℝ (Fin 3))) 0
          (ε⁻¹ • (B 0 : EuclideanSpace ℝ (Fin 3))) := by
      funext i
      fin_cases i <;> simp [e0, e1, e2]
    rw [h]
    refine (b.det.map_update_smul (fun i => (B i : EuclideanSpace ℝ (Fin 3))) 0 ε⁻¹
      (B 0 : EuclideanSpace ℝ (Fin 3))).trans ?_
    exact congrArg (ε⁻¹ * ·) (congrArg b.det (Function.update_eq_self 0 _))
  have hdens : pointDensity g₂ o x = ε * pointDensity g o x := by
    rw [hdet g₂ B' hB' ho', hdet g B hB ho, hBB, abs_mul, abs_inv, abs_of_pos hε, mul_inv, inv_inv]
  have hone : ∀ r : (pairCharts g o W).SmoothSection, ∀ i,
      ((D.stretchSection hF hΦ g₂ ε r).1 x).1 ![B' i] = (r.1 x).1 ![B i] := fun r i =>
    stretchForm_zero_frame hB h0 e0 e1 e2 hε.ne' (fun y => (r.1 y).1) i
  have hthree : ∀ r : (pairCharts g o W).SmoothSection,
      ((D.stretchSection hF hΦ g₂ ε r).1 x).2 (fun j => chartBasis g₂ o x x j) =
        (r.1 x).2 fun j => chartBasis g o x x j := fun r => by
    have hs2 := stretchForm_two_frame hB h0 e0 e1 e2 hε.ne' (fun y => (r.1 y).2)
    have hv3 : ∀ B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
        (fun j => B j) = ![B 0, B 1, B 2] := fun B => funext fun j => by fin_cases j <;> rfl
    refine (apply_eq_of_orientedOrthonormal B' (chartBasis g₂ o x x) hB' ho' hC' hCo'
      ((D.stretchSection hF hΦ g₂ ε r).1 x).2.toAlternatingMap).trans ?_
    refine Eq.trans ?_ (apply_eq_of_orientedOrthonormal B (chartBasis g o x x) hB ho hC hCo
      (r.1 x).2.toAlternatingMap).symm
    exact ((congrArg _ (hv3 B')).trans hs2).trans (congrArg _ (hv3 B)).symm
  rw [innerDensity_pairCharts, innerDensity_pairCharts, hdens,
    sum_inner_apply_eq (chartBasis g₂ o x x) B' hC' hB', sum_inner_apply_eq (chartBasis g o x x) B
      hC hB, hthree, hthree]
  simp only [hone]
  ring

variable [T2Space M] [CompactSpace M]
  (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure]

include hg hε in
omit [μ.IsAddHaarMeasure] in
/-- **The inner product of stretched sections.** -/
theorem sectionInner_stretchSection (p q : (pairCharts g o W).SmoothSection) :
    (pairCharts g₂ o W).sectionInner μ (D.stretchSection hF hΦ g₂ ε p).1
        (D.stretchSection hF hΦ g₂ ε q).1 =
      ε * (pairCharts g o W).sectionInner μ p.1 q.1 :=
  (pairCharts g o W).sectionInner_eq_mul (pairCharts g₂ o W) μ ε
    (D.innerDensity_stretchSection hF hΦ hg hε p q)

/-- **The curvature part is bounded.** -/
theorem exists_sectionInner_curvatureOp_le : ∃ C : ℝ, ∀ p : (pairCharts g o W).SmoothSection,
    (pairCharts g o W).sectionInner μ (D.curvatureOp hF hΦ p).1 (D.curvatureOp hF hΦ p).1 ≤
      C ^ 2 * (pairCharts g o W).sectionInner μ p.1 p.1 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    D.contMDiff_curvature.continuous.continuousOn
  refine ⟨C, fun p => DiracSystem.SectionCharts.sectionInner_le_mul _ _ μ p _ _ fun x => ?_⟩
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨B, hB, ho, h0⟩ := D.exists_frame h3 x
  obtain ⟨hv, hC', hCo⟩ := chartBasis_spec (g := g) (o := o) (mem_extChartAt_source (I := 𝓡 3) x)
  set a := (pairEmbed g o W p).1 with ha
  have h1 : ∀ i, ((D.curvatureOp hF hΦ p).1 x).1 ![B i] =
      D.curvature x • if i = 0 then (p.1 x).1 ![B 0] else 0 := fun i => by
    change Manifold.hodgeStar g o 1 (curvForm D 0 (D.contractForm 0 a)) x ![B i] = _
    rw [Manifold.hodgeStar_two_form_apply_orthonormal_basis g o h3 B hB ho]
    simp only [curvForm, ContinuousAlternatingMap.smul_apply]
    rw [Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B hB ho,
      wedgeForm_zero_frame hB h0, contractForm_apply, ← h0]
    rfl
  have h2 : ((D.curvatureOp hF hΦ p).1 x).2 = 0 := by
    change curvForm D 1 (D.contractForm 1 (Manifold.hodgeStar g o 2 a)) x = 0
    simp only [curvForm]
    rw [contractForm_contractForm, map_zero]
    exact smul_zero _
  rw [innerDensity_pairCharts, innerDensity_pairCharts, h2,
    sum_inner_apply_eq (chartBasis g o x x) B hC' hB, sum_inner_apply_eq (chartBasis g o x x) B
      hC' hB]
  simp only [h1, Fin.sum_univ_three, Fin.isValue, if_true, if_neg (show (1 : Fin 3) ≠ 0 by decide),
    if_neg (show (2 : Fin 3) ≠ 0 by decide), inner_zero_left,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, add_zero, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have hc : D.curvature x * D.curvature x ≤ C ^ 2 := by
    have h := hC x trivial
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_mul_abs_self (D.curvature x), abs_nonneg (D.curvature x)]
  have hd : 0 ≤ pointDensity g o x := inv_nonneg.2 (abs_nonneg _)
  have hq := fun (w : W) => real_inner_self_nonneg (x := w)
  nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hd (hq ((p.1 x).1 ![B 0]))),
    mul_nonneg (mul_nonneg hd (hq ((p.1 x).1 ![B 1]))) (sq_nonneg C),
    mul_nonneg (mul_nonneg hd (hq ((p.1 x).1 ![B 2]))) (sq_nonneg C),
    mul_nonneg (mul_nonneg hd (hq ((p.1 x).2 fun j => chartBasis g o x x j))) (sq_nonneg C)]

end FibreData

end Gauge

end
