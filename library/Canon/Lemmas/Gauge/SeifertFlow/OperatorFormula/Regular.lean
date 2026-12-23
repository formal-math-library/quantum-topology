/-
The regularity of the stretched operators with any multiple of the curvature part.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Sections
import Canon.Lemmas.Gauge.TwistedSignature.SectionRealisation
import Canon.Lemmas.SpectralFlow.RegularTransport

/-!
# Regularity of the stretched operators

In the sections for the stretched metric the curvature part is multiplication by a symmetric
matrix in every chart.  So the twisted operator of that metric plus any multiple of it is of Dirac
type, hence regular, and regularity comes back to the sections of the metric along the stretching.

## Main results

* `Gauge.FibreData.regularOperator_stretchedOp_add_smul`: the regularity.
-/

open Module Set MeasureTheory
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g g₂ : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable (W) in
/-- The map of four components that puts the component `j` into the slot `i`. -/
def slotUnit (i j : Fin 3) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 (Pi.single i.castSucc (f j.castSucc))
      map_add' := fun f h => by
        ext k
        by_cases hk : k = i.castSucc <;> simp [hk, Pi.single_apply]
      map_smul' := fun r f => by
        ext k
        by_cases hk : k = i.castSucc <;> simp [hk, Pi.single_apply] }

/-- The components of the slot map. -/
theorem slotUnit_apply (i j : Fin 3) (f : PiLp 2 (fun _ : Fin 4 => W)) (k : Fin 4) :
    slotUnit W i j f k = if k = i.castSucc then f j.castSucc else 0 := by
  simp [slotUnit]

/-- The pairing with a slot map. -/
theorem inner_slotUnit (i j : Fin 3) (f h : PiLp 2 (fun _ : Fin 4 => W)) :
    ⟪slotUnit W i j f, h⟫ = ⟪f j.castSucc, h i.castSucc⟫ := by
  simp only [PiLp.inner_apply, slotUnit_apply]
  rw [Finset.sum_eq_single i.castSucc (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- Stretching by a number other than zero as an equivalence. -/
def CircleCalculus.stretchEquiv {F : ℕ → Type*} [∀ k, AddCommGroup (F k)] [∀ k, Module ℝ (F k)]
    (C : CircleCalculus F) {u : ℝ} (hu : u ≠ 0) (k : ℕ) : F (k + 1) ≃ₗ[ℝ] F (k + 1) where
  toLinearMap := C.stretch u k
  invFun := C.stretch u⁻¹ k
  left_inv β := by
    change C.stretch u⁻¹ k (C.stretch u k β) = β
    rw [C.stretch_stretch, inv_mul_cancel₀ hu, C.stretch_one]
  right_inv β := by
    change C.stretch u k (C.stretch u⁻¹ k β) = β
    rw [C.stretch_stretch, mul_inv_cancel₀ hu, C.stretch_one]

/-- The twisted operator of a skew form plus a multiple of a multiplication by symmetric
matrices is regular. -/
theorem regularOperator_pairOp_add_smul [T2Space M] [CompactSpace M]
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hs : Φ ∈ skewCoefficients (𝓡 3) M W) (r : ℝ)
    {Q : Module.End ℝ (pairCharts g₂ o W).SmoothSection}
    {β : M → EuclideanSpace ℝ (Fin 3) →
      PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W)}
    (hβ : ∀ c, ContDiffOn ℝ ∞ (β c) (extChartAt (𝓡 3) c).target)
    (hβs : ∀ c z f h, ⟪β c z f, h⟫ = ⟪f, β c z h⟫)
    (hread : ∀ c p, ∀ z ∈ (extChartAt (𝓡 3) c).target,
      (pairCharts g₂ o W).reading c (Q p).1 z = β c z ((pairCharts g₂ o W).reading c p.1 z)) :
    letI := (pairCharts g₂ o W).normedAddCommGroup volume
    letI := (pairCharts g₂ o W).innerProductSpace volume
    SpectralFlow.RegularOperator (pairOp g₂ o Φ + r • Q) := by
  let _ := (pairCharts g₂ o W).normedAddCommGroup volume
  let _ := (pairCharts g₂ o W).innerProductSpace volume
  have hdir := isDirac_pairOp (g := g₂) (o := o) hs
  have hsym : LinearMap.IsSymmetric Q := fun p q => by
    refine ((pairCharts g₂ o W).sectionInner_eq_mul (pairCharts g₂ o W) volume 1
      fun x => ?_).trans (one_mul _)
    have hx : extChartAt (𝓡 3) x x ∈ (extChartAt (𝓡 3) x).target := mem_extChartAt_target x
    have hl := (extChartAt (𝓡 3) x).left_inv (mem_extChartAt_source x)
    have e1 := hread x p _ hx
    have e2 := hread x q _ hx
    simp only [DiracSystem.SectionCharts.reading] at e1 e2
    rw [hl] at e1 e2
    rw [one_mul, DiracSystem.SectionCharts.innerDensity, DiracSystem.SectionCharts.innerDensity,
      e1, e2, hβs]
  have hdir' : ((pairCharts g₂ o W).readings volume).IsDirac
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (pairOp g₂ o Φ + r • Q)
      (fun c => chartSymbol W (chartTriple g₂ o (c : M)))
      (fun c z => chartZeroOrder g₂ (c : M) Φ (chartTriple g₂ o (c : M)) z + r • β (c : M) z) :=
    { isSymmetric := hdir.isSymmetric.add (hsym.smul rfl)
      contDiffOn_symbol := hdir.contDiffOn_symbol
      contDiffOn_zeroOrder := fun c => (hdir.contDiffOn_zeroOrder c).add
        ((hβ (c : M)).const_smul r)
      read_apply := fun c p x hx => by
        have h1 := hdir.read_apply c p x hx
        have h2 : (pairCharts g₂ o W).readingLinear (c : M) (pairOp g₂ o Φ p + r • Q p) x =
            (pairCharts g₂ o W).readingLinear (c : M) (pairOp g₂ o Φ p) x +
              r • (pairCharts g₂ o W).readingLinear (c : M) (Q p) x := by
          rw [LinearMap.map_add, LinearMap.map_smul, Pi.add_apply, Pi.smul_apply]
        refine h2.trans ((congrArg (· + _) h1).trans ?_)
        rw [add_apply, smul_apply, add_assoc]
        refine congrArg _ (congrArg _ (congrArg (r • ·) ?_))
        exact hread (c : M) p x hx
      exists_gram := hdir.exists_gram }
  exact hdir'.regularOperator

namespace FibreData

variable (D : FibreData g o) {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
  (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x), twistedCurvature Φ x (D.field x) v = 0)
  (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) {ε : ℝ}

variable (g₂ W) in
/-- The curvature part in a chart of the stretched metric. -/
def curvatureSymbol (ε : ℝ) (c : M) (z : EuclideanSpace ℝ (Fin 3)) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  ∑ i : Fin 3, ∑ j : Fin 3, (D.curvature ((extChartAt (𝓡 3) c).symm z) * ε ^ 2 *
    (D.form ((extChartAt (𝓡 3) c).symm z)
        ![chartBasis g₂ o c ((extChartAt (𝓡 3) c).symm z) i] *
      D.form ((extChartAt (𝓡 3) c).symm z)
        ![chartBasis g₂ o c ((extChartAt (𝓡 3) c).symm z) j])) • slotUnit W i j

/-- The curvature symbol is smooth. -/
theorem contDiffOn_curvatureSymbol (ε : ℝ) (c : M) :
    ContDiffOn ℝ ∞ (D.curvatureSymbol g₂ W ε c) (extChartAt (𝓡 3) c).target := by
  have he : ContDiffOn ℝ ∞ (fun z => D.curvature ((extChartAt (𝓡 3) c).symm z))
      (extChartAt (𝓡 3) c).target :=
    contMDiffOn_iff_contDiffOn.mp
      (D.contMDiff_curvature.comp_contMDiffOn (contMDiffOn_extChartAt_symm c))
  have hN : ∀ i, ContDiffOn ℝ ∞ (fun z => D.form ((extChartAt (𝓡 3) c).symm z)
      ![chartBasis g₂ o c ((extChartAt (𝓡 3) c).symm z) i]) (extChartAt (𝓡 3) c).target :=
    fun i => ((isSmoothForm_iff_chartBasis (g := g₂) (o := o) D.form).1 D.isSmoothForm_form c
      ![i]).congr fun z _ => congrArg _ (funext fun j => by fin_cases j; rfl)
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((he.mul contDiffOn_const).mul ((hN i).mul (hN j))).smul contDiffOn_const

/-- The curvature symbol is symmetric. -/
theorem inner_curvatureSymbol (ε : ℝ) (c : M) (z : EuclideanSpace ℝ (Fin 3))
    (f h : PiLp 2 (fun _ : Fin 4 => W)) :
    ⟪D.curvatureSymbol g₂ W ε c z f, h⟫ = ⟪f, D.curvatureSymbol g₂ W ε c z h⟫ := by
  rw [real_inner_comm (D.curvatureSymbol g₂ W ε c z h) f]
  simp only [curvatureSymbol, _root_.sum_apply, smul_apply, sum_inner,
    real_inner_smul_left, inner_slotUnit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (f i.castSucc) (h j.castSucc)]
  ring

/-- The one-form of the curvature part. -/
theorem curvatureOp_fst_apply (p : (pairCharts g o W).SmoothSection) (x : M)
    (v : TangentSpace (𝓡 3) x) :
    ((D.curvatureOp hF hΦ p).1 x).1 ![v] =
      D.curvature x • D.form x ![v] • (p.1 x).1 ![D.field x] := by
  change Manifold.hodgeStar g o 1 (curvForm D 0 (D.contractForm 0 (pairEmbed g o W p).1)) x
    ![v] = _
  simp only [curvForm]
  rw [hodgeStar_fun_smul, hodgeStar_hodgeStar finrank_euclideanSpace_fin 1 2 _ rfl D,
    ContinuousAlternatingMap.smul_apply, wedgeForm, Manifold.wedgeOne_apply_zero,
    contractForm_apply]
  rfl

/-- The stretching of sections as an equivalence. -/
def stretchEquiv (g₂ : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) (hε : ε ≠ 0) :
    (pairCharts g o W).SmoothSection ≃ₗ[ℝ] (pairCharts g₂ o W).SmoothSection :=
  (pairEquiv g o W).trans <|
    (((D.circleCalculus hF hΦ).stretchEquiv hε 0).prodCongr
      ((D.circleCalculus hF hΦ).stretchEquiv hε 2)).trans (pairEquiv g₂ o W).symm

/-- The equivalence is the stretching. -/
theorem stretchEquiv_apply (hε : ε ≠ 0) (p : (pairCharts g o W).SmoothSection) :
    D.stretchEquiv hF hΦ g₂ hε p = D.stretchSection hF hΦ g₂ ε p := rfl

variable (hg : D.IsStretched g₂ ε) (hε : 0 < ε)

/-- The curvature part on the sections for the stretched metric. -/
def stretchedCurvatureOp (g₂ : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) (hε : ε ≠ 0) :
    Module.End ℝ (pairCharts g₂ o W).SmoothSection :=
  (D.stretchEquiv hF hΦ g₂ hε).conj (D.curvatureOp hF hΦ)

include hg in
/-- **The curvature part in a chart.** -/
theorem reading_stretchedCurvatureOp (c : M) (q : (pairCharts g₂ o W).SmoothSection)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    (pairCharts g₂ o W).reading c (D.stretchedCurvatureOp hF hΦ g₂ hε.ne' q).1 z =
      D.curvatureSymbol g₂ W ε c z ((pairCharts g₂ o W).reading c q.1 z) := by
  obtain ⟨p, rfl⟩ := (D.stretchEquiv hF hΦ g₂ hε.ne').surjective q
  rw [stretchedCurvatureOp, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    stretchEquiv_apply, stretchEquiv_apply]
  set x := (extChartAt (𝓡 3) c).symm z
  obtain ⟨-, hB, -⟩ := chartBasis_spec (g := g₂) (o := o) ((extChartAt (𝓡 3) c).map_target hz)
  set B := chartBasis g₂ o c x
  set r := D.stretchSection hF hΦ g₂ ε (D.curvatureOp hF hΦ p)
  set q := D.stretchSection hF hΦ g₂ ε p
  have hR : ((D.curvatureOp hF hΦ p).1 x).1 ![D.field x] =
      D.curvature x • (p.1 x).1 ![D.field x] := by
    rw [curvatureOp_fst_apply, D.form_field, one_smul]
  have hr1 : ∀ v, (r.1 x).1 ![v] = (ε * D.curvature x * D.form x ![v]) • (p.1 x).1 ![D.field x] :=
    fun v => by
      change D.stretchForm ε 0 (fun y => ((D.curvatureOp hF hΦ p).1 y).1) x ![v] = _
      simp only [stretchForm, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, wedgeForm, Manifold.wedgeOne_apply_zero,
        contractForm_apply, ContinuousLinearMap.lsmul_apply, hR, curvatureOp_fst_apply]
      module
  have hq1 : (q.1 x).1 ![D.field x] = ε • (p.1 x).1 ![D.field x] := by
    change D.stretchForm ε 0 (fun y => (p.1 y).1) x ![D.field x] = _
    simp only [stretchForm, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, wedgeForm, Manifold.wedgeOne_apply_zero,
      contractForm_apply, ContinuousLinearMap.lsmul_apply, D.form_field, one_smul]
    module
  have hr2 : (r.1 x).2 = 0 := by
    have h : ((D.circleCalculus hF hΦ).curvaturePart (pairEquiv g o W p)).2 = 0 := by
      refine Subtype.ext ?_
      change curvForm D 1 (D.contractForm 1 (Manifold.hodgeStar g o 2 (pairEmbed g o W p).1)) = 0
      funext y
      simp only [curvForm]
      rw [contractForm_contractForm, map_zero]
      exact smul_zero _
    change ((D.circleCalculus hF hΦ).stretch ε 2
      ((D.circleCalculus hF hΦ).curvaturePart (pairEquiv g o W p)).2).1 x = 0
    rw [h]
    exact congrFun (congrArg Subtype.val
      ((D.circleCalculus hF hΦ).stretch ε 2).map_zero) x
  have hsum : (q.1 x).1 ![D.field x] =
      ∑ j, (ε ^ 2 * D.form x ![B j]) • (q.1 x).1 ![B j] := by
    rw [apply_one_eq_sum B hB (q.1 x).1 (D.field x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg, D.form_field, g.symm, ← D.form_apply]
    ring_nf
  show pairCoord g₂ o c x (r.1 x) =
    D.curvatureSymbol g₂ W ε c z (pairCoord g₂ o c x (q.1 x))
  refine PiLp.ext fun k => ?_
  induction k using Fin.lastCases with
  | last =>
    rw [pairCoord_last, hr2]
    simp [curvatureSymbol, slotUnit_apply, WithLp.ofLp_sum,
      show ∀ i : Fin 3, (3 : Fin 4) ≠ i.castSucc by decide]
  | cast i =>
    have he : ∀ j : Fin 3, pairCoord g₂ o c x (q.1 x) j.castSucc = (q.1 x).1 ![B j] :=
      fun j => pairCoord_castSucc c x _ j
    rw [pairCoord_castSucc, hr1]
    simp only [curvatureSymbol, _root_.sum_apply, smul_apply, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, slotUnit_apply, Fin.castSucc_inj, smul_ite,
      smul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, he]
    have hX : (ε * D.curvature x * D.form x ![B i]) • (p.1 x).1 ![D.field x] =
        (D.curvature x * D.form x ![B i]) • ∑ j, (ε ^ 2 * D.form x ![B j]) • (q.1 x).1 ![B j] := by
      rw [← hsum, hq1, smul_smul]
      ring_nf
    refine hX.trans ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    exact congrArg (· • (q.1 x).1 ![B j])
      (show D.curvature x * D.form x ![B i] * (ε ^ 2 * D.form x ![B j]) =
        D.curvature x * ε ^ 2 * (D.form x ![B i] * D.form x ![B j]) by ring)

variable [T2Space M] [CompactSpace M]

include hg hε in
/-- **Regularity.** The stretched operator of a skew form plus any multiple of the curvature part
is regular on the sections of the metric. -/
theorem regularOperator_stretchedOp_add_smul (hs : Φ ∈ skewCoefficients (𝓡 3) M W) (r : ℝ) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    SpectralFlow.RegularOperator (D.stretchedOp hF hΦ ε + r • D.curvatureOp hF hΦ) := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  let _ := (pairCharts g₂ o W).normedAddCommGroup volume
  let _ := (pairCharts g₂ o W).innerProductSpace volume
  have hreg := regularOperator_pairOp_add_smul hs r
    (Q := D.stretchedCurvatureOp hF hΦ g₂ hε.ne')
    (β := D.curvatureSymbol g₂ W ε) (D.contDiffOn_curvatureSymbol ε)
    (fun c z f h => D.inner_curvatureSymbol ε c z f h)
    fun c p z hz => D.reading_stretchedCurvatureOp hF hΦ hg hε c p hz
  refine hreg.of_similarity (D.stretchEquiv hF hΦ g₂ hε.ne').symm
    (inv_pos.mpr hε) (fun a b => ?_) fun v => ?_
  · obtain ⟨a, rfl⟩ := (D.stretchEquiv hF hΦ g₂ hε.ne').surjective a
    obtain ⟨b, rfl⟩ := (D.stretchEquiv hF hΦ g₂ hε.ne').surjective b
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    change (pairCharts g o W).sectionInner volume a.1 b.1 =
      ε⁻¹ * (pairCharts g₂ o W).sectionInner volume (D.stretchSection hF hΦ g₂ ε a).1
        (D.stretchSection hF hΦ g₂ ε b).1
    rw [D.sectionInner_stretchSection hF hΦ hg hε, inv_mul_cancel_left₀ hε.ne']
  · obtain ⟨v, rfl⟩ := (D.stretchEquiv hF hΦ g₂ hε.ne').surjective v
    refine (congrArg _ ((D.stretchEquiv hF hΦ g₂ hε.ne').symm_apply_apply v)).trans ?_
    refine ((D.stretchEquiv hF hΦ g₂ hε.ne').eq_symm_apply).mpr ?_
    have h1 : pairOp g₂ o Φ (D.stretchEquiv hF hΦ g₂ hε.ne' v) =
        D.stretchEquiv hF hΦ g₂ hε.ne' (D.stretchedOp hF hΦ ε v) :=
      D.pairOp_stretchSection hF hΦ hg hε v
    have h2 : D.stretchedCurvatureOp hF hΦ g₂ hε.ne' (D.stretchEquiv hF hΦ g₂ hε.ne' v) =
        D.stretchEquiv hF hΦ g₂ hε.ne' (D.curvatureOp hF hΦ v) :=
      congrArg (fun q => D.stretchEquiv hF hΦ g₂ hε.ne' (D.curvatureOp hF hΦ q))
        ((D.stretchEquiv hF hΦ g₂ hε.ne').symm_apply_apply v)
    exact (((D.stretchEquiv hF hΦ g₂ hε.ne').map_add _ _).trans
      (congrArg₂ (· + ·) h1.symm (((D.stretchEquiv hF hΦ g₂ hε.ne').map_smul r _).trans
        (congrArg (r • ·) h2.symm))))

end FibreData

end Gauge

end
