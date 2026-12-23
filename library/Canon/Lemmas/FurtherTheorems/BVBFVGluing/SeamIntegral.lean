/-
Fibre integrals over the seam of a glued manifold.
-/
import Canon.Lemmas.Manifold.HodgeStarOrthonormal
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.LeafDifferentialDual
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreLocal
import Canon.FurtherTheorems.BVBFVGluing

/-!
# Fibre integrals over the seam

The forms of a glued manifold that cross the seam are integrals over one seam point.  The fibre
integral of a product of two forms on a product with the seam is the integral of the list of the two
forms at a seam point.  For the representative of a class it is read in a basis of classes.

## Main results

* `FurtherTheorems.BVBFVGluing.fibreIntegral_repA`, `fibreIntegral_repB`, `fibreIntegral_edges`
-/

open MeasureTheory Module Set
open BVBFV QuantisationTheory.BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

section Vectors

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n q : ℕ} (a : (E × F) [⋀^Fin n]→L[ℝ] ℝ) (b : (E × F) [⋀^Fin q]→L[ℝ] ℝ)
  (u : Fin q → E) (w : Fin n → F)

/-- Fixing the first vectors of a product of two forms on a product of spaces. -/
theorem iteratedCurryLeft_wedgeAt_inr :
    ((Manifold.wedgeAt a b).iteratedCurryLeft fun i => (u i, 0)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ E F) w =
      secondSlot (wedgeForm (q + n) [⟨n, a⟩, ⟨q, b⟩]) w u := by
  rw [secondSlot_apply, wedgeForm_apply, wedgeValue_pair a b (Nat.add_comm n q),
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Orientation.iteratedCurryLeft_apply_append]
  rfl

/-- Exchanging the two forms. -/
theorem secondSlot_wedgeForm_swap :
    secondSlot (wedgeForm (q + n) [⟨n, a⟩, ⟨q, b⟩]) w u =
      (-1) ^ (n * q) * secondSlot (wedgeForm (q + n) [⟨q, b⟩, ⟨n, a⟩]) w u := by
  rw [secondSlot_apply, secondSlot_apply, wedgeForm_apply, wedgeForm_apply, wedgeValue_swap]

/-- A product with a combination of forms. -/
theorem secondSlot_wedgeForm_sum {κ : Type*} [Fintype κ] (t : κ → ℝ)
    (b : κ → (E × F) [⋀^Fin q]→L[ℝ] ℝ) :
    secondSlot (wedgeForm (q + n) [⟨n, a⟩, ⟨q, ∑ j, t j • b j⟩]) w u =
      ∑ j, t j * secondSlot (wedgeForm (q + n) [⟨n, a⟩, ⟨q, b j⟩]) w u := by
  simp only [secondSlot_apply, wedgeForm_apply]
  exact (wedgeValue_sum Finset.univ [⟨n, a⟩] [] (fun j => t j • b j) _).trans
    (Finset.sum_congr rfl fun j _ => wedgeValue_smul [⟨n, a⟩] [] (t j) (b j) _)

end Vectors

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

section Integral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

/-- The integrated form on vectors is the integral of a form on the seam. -/
theorem seamFibre_apply_eq_integral {F : G.S → List (HomForm (E × SeamVector n))}
    (hF : ∀ c, ContinuousOn (seamReading q F c) (extChartAt (𝓡 n) c).target) (u : Fin q → E) :
    seamFibre G.seamOrientation q F u =
      Manifold.integral (𝓡 n) G.seamOrientation (seamPointForm F u) := by
  have h := integral_smul_seamPointForm (oS := G.seamOrientation) (F := F) u fun _ => 1
  simp only [one_smul, one_mul] at h
  rw [h, seamFibre_eq_sum, ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_congr rfl fun c _ => (ContinuousLinearMap.integral_comp_comm
    (ContinuousAlternatingMap.apply ℝ E ℝ u) (integrable_seamDensity (hF c))).symm

/-- The integral over the seam of a combination of products. -/
theorem integral_sum_seamPointForm {κ : Type*} (s : Finset κ) (t : κ → ℝ)
    {F : κ → G.S → List (HomForm (E × SeamVector n))}
    (hF : ∀ j c, ContinuousOn (seamReading q (F j) c) (extChartAt (𝓡 n) c).target) (u : Fin q → E) :
    Manifold.ContinuousInCharts (𝓡 n) (fun p => ∑ j ∈ s, t j • seamPointForm (F j) u p) ∧
      Manifold.integral (𝓡 n) G.seamOrientation (fun p => ∑ j ∈ s, t j • seamPointForm (F j) u p) =
        ∑ j ∈ s, t j * seamFibre G.seamOrientation q (F j) u := by
  classical
  have hd : n = finrank ℝ (SeamVector n) := finrank_euclideanSpace_fin.symm
  have hc : ∀ j, Manifold.ContinuousInCharts (𝓡 n) (fun p => t j • seamPointForm (F j) u p) :=
    fun j => continuousInCharts_smul_seamPointForm (hF j) u continuous_const
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun c v => continuousOn_const, (congrArg (Manifold.integral (𝓡 n) G.seamOrientation)
      (zero_smul ℝ _).symm).trans ((Manifold.LocalCohomology.integral_smul_form G.seamOrientation
        0 (0 : (p : G.S) → TangentSpace (𝓡 n) p [⋀^Fin n]→L[ℝ] ℝ) hd).trans (zero_mul _))⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hc i).add _ ih.1, ?_⟩
    rw [Manifold.integral_add_of_continuousInCharts (𝓡 n) G.seamOrientation (hc i) ih.1 hd, ih.2]
    refine congrArg (· + _) ((Manifold.LocalCohomology.integral_smul_form G.seamOrientation (t i)
      (seamPointForm (F i) u) hd).trans ?_)
    rw [seamFibre_apply_eq_integral G (hF i)]

/-- **A fibre integral over the seam** of a form that is a combination of products of lists. -/
theorem fibreIntegral_eq_sum {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type}
    [TopologicalSpace X] [ChartedSpace H X] {κ : Type*} [Fintype κ] (t : κ → ℝ)
    {Θ : (p : X × G.S) → TangentSpace (I.prod (𝓡 n)) p [⋀^Fin (n + q)]→L[ℝ] ℝ} {x : X}
    {F : κ → G.S → List (HomForm (E × SeamVector n))} {u : Fin q → E}
    (hF : ∀ s (w : Fin n → SeamVector n),
      ((show (E × SeamVector n) [⋀^Fin (n + q)]→L[ℝ] ℝ from Θ (x, s)).iteratedCurryLeft
          fun i => (u i, 0)).compContinuousLinearMap
            (ContinuousLinearMap.inr ℝ E (SeamVector n)) w =
        ∑ j, t j * secondSlot (wedgeForm (q + n) (F j s)) w u)
    (hc : ∀ j c, ContinuousOn (seamReading q (F j) c) (extChartAt (𝓡 n) c).target) :
    fibreIntegral I G.seamOrientation Θ x u =
      (-1) ^ (n * q) * ∑ j, t j * seamFibre G.seamOrientation q (F j) u := by
  rw [← (integral_sum_seamPointForm G Finset.univ t hc u).2]
  refine congrArg (fun θ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin n]→L[ℝ] ℝ =>
    (-1) ^ (n * q) * Manifold.integral (𝓡 n) G.seamOrientation θ) (funext fun s =>
      ContinuousAlternatingMap.ext fun w => (hF s w).trans (Eq.trans ?_
        (ContinuousAlternatingMap.sum_apply _ _).symm))
  exact Finset.sum_congr rfl fun j _ => congrArg (t j * ·) (seamPointForm_apply u s w).symm

end Integral

/-- The differential of the seam in the first piece. -/
theorem hasMFDerivAt_seamFst (s : G.S) :
    HasMFDerivAt (𝓡 n) (𝓡∂ (n + 1)) (seamFst G) s (seamTangentFst G s) :=
  ((contMDiff_seamPointFst G s).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The differential of the seam in the second piece. -/
theorem hasMFDerivAt_seamSnd (s : G.S) :
    HasMFDerivAt (𝓡 n) (𝓡∂ (n + 1)) (seamSnd G) s (seamTangentSnd G s) :=
  ((contMDiff_seamPointSnd G s).mdifferentiableAt (by simp)).hasMFDerivAt

/-- Coordinates of a chart at its point do not change tangent vectors. -/
theorem tangentCoordChange_center {Q : PolarisedManifold n} (x : Q.M) :
    tangentCoordChange (𝓡∂ (n + 1)) x ((extChartAt (𝓡∂ (n + 1)) x).symm
      (extChartAt (𝓡∂ (n + 1)) x x)) ((extChartAt (𝓡∂ (n + 1)) x).symm
        (extChartAt (𝓡∂ (n + 1)) x x)) = ContinuousLinearMap.id ℝ (PointVector n) := by
  rw [extChartAt_to_inv]
  exact ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source x)

variable {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂)

/-- The two factors of a representative carried across depend continuously on the seam point. -/
theorem continuousOn_seamReading_crossLeafA (r : c₁.gaugeData.Res) {x : P₂.M}
    (hx : x ∉ range (seamPointSnd G)) (c : G.S) :
    ContinuousOn (seamReading (c₁.gaugeData.deg r) (crossLeafA G c₁ c₂ r x) c)
      (extChartAt (𝓡 n) c).target := by
  have h := (contDiffOn_seamReading_leafReadingA G c₁ c₂ r x c
    (s := {extChartAt (𝓡∂ (n + 1)) x x}) (singleton_subset_iff.2 ⟨mem_extChartAt_target x, by
      rwa [mem_preimage, extChartAt_to_inv]⟩)).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨rfl, hz⟩
  refine h.congr fun z _ => congrArg (fun F => seamReading _ F c z) (funext fun s => ?_)
  rw [leafReadingA, tangentCoordChange_center, extChartAt_to_inv]
  rfl

/-- The two factors of a dual representative carried across depend continuously on the seam
point. -/
theorem continuousOn_seamReading_crossLeafB (r : c₂.gaugeData.Res) {y : P₁.M}
    (hy : y ∉ range (seamPointFst G)) (c : G.S) :
    ContinuousOn (seamReading (n + 1 - c₂.gaugeData.deg r) (crossLeafB G c₁ c₂ r y) c)
      (extChartAt (𝓡 n) c).target := by
  have h := (contDiffOn_seamReading_leafReadingB G c₁ c₂ r y c
    (s := {extChartAt (𝓡∂ (n + 1)) y y}) (singleton_subset_iff.2 ⟨mem_extChartAt_target y, by
      rwa [mem_preimage, extChartAt_to_inv]⟩)).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨rfl, hz⟩
  refine h.congr fun z _ => congrArg (fun F => seamReading _ F c z) (funext fun s => ?_)
  rw [leafReadingB, tangentCoordChange_center, extChartAt_to_inv]
  rfl

/-- The two propagators joined at the seam depend continuously on the seam point. -/
theorem continuousOn_seamReading_crossEdges {x : P₂.M} {y : P₁.M}
    (hx : x ∉ range (seamPointSnd G)) (hy : y ∉ range (seamPointFst G)) (c : G.S) :
    ContinuousOn (seamReading n (crossEdges G c₁ c₂ x y) c) (extChartAt (𝓡 n) c).target := by
  set T := (extChartAt (𝓡 n) c).target
  set ξ := extChartAt (𝓡∂ (n + 1)) x x
  set υ := extChartAt (𝓡∂ (n + 1)) y y
  have hS : ContDiffOn ℝ ∞ (legSnd G c₂ x c) ({ξ} ×ˢ T) := by
    refine contDiffOn_formInChartB_pullback g₂.isPropagator.1
      (contMDiff_id.prodMap (contMDiff_seamPointSnd G)) (x, c) ?_ fun z hz => ?_
    · rw [extChartAt_prod]
      exact prod_mono (singleton_subset_iff.2 (mem_extChartAt_target x)) subset_rfl
    · rw [extChartAt_prod]
      exact fun h => hx ⟨_, (h.symm.trans (congrArg (extChartAt (𝓡∂ (n + 1)) x).symm hz.1)).trans
        (extChartAt_to_inv x)⟩
  have hF : ContDiffOn ℝ ∞ (legFst G c₁ y c) (T ×ˢ {υ}) := by
    refine contDiffOn_formInChartB_pullback g₁.isPropagator.1
      ((contMDiff_seamPointFst G).prodMap contMDiff_id) (c, y) ?_ fun z hz => ?_
    · rw [extChartAt_prod]
      exact prod_mono subset_rfl (singleton_subset_iff.2 (mem_extChartAt_target y))
    · rw [extChartAt_prod]
      exact fun h => hy ⟨_, (h.trans (congrArg (extChartAt (𝓡∂ (n + 1)) y).symm hz.2)).trans
        (extChartAt_to_inv y)⟩
  let a : Bool → SeamVector n →
      ((PointVector n × PointVector n) × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ := fun b z =>
    bif b then (legSnd G c₂ x c (ξ, z)).compContinuousLinearMap pairVectorSnd
    else (legFst G c₁ y c (z, υ)).compContinuousLinearMap pairVectorFst
  have ha : ∀ b ∈ [true, false], ContDiffOn ℝ ∞ (a b) T := by
    intro b _
    cases b
    · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM pairVectorFst).contDiff
        |>.comp_contDiffOn (hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          fun z hz => ⟨hz, rfl⟩)
    · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM pairVectorSnd).contDiff
        |>.comp_contDiffOn (hS.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun z hz => ⟨rfl, hz⟩)
  refine (contDiffOn_wedgeForm (fun _ : Bool => n) a (N := n + n) [true, false]
    ha).continuousOn.congr fun z hz => Eq.trans (congrArg (fun F => seamReading n F c z)
      (funext fun s => ?_)) (seamReading_crossEdgesInChart G c₁ c₂ x y c (ζ := (ξ, υ))
        (mem_extChartAt_target x) (mem_extChartAt_target y) hz)
  rw [crossEdgesInChart, tangentCoordChange_center, tangentCoordChange_center, extChartAt_to_inv,
    extChartAt_to_inv]
  rfl

/-- A combination of forms at a point, on the images of vectors. -/
theorem compContinuousLinearMap_sum_smul {Q : PolarisedManifold n} {q : ℕ} {κ : Type*} [Fintype κ]
    {t : κ → ℝ} {φ : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {χ : κ → (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hφ : φ = ∑ j, t j • χ j) (x : Q.M) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] PointVector n) :
    (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from φ x).compContinuousLinearMap A =
      ∑ j, t j • (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from χ j x).compContinuousLinearMap A := by
  rw [hφ, Finset.sum_apply]
  exact (map_sum (ContinuousAlternatingMap.compContinuousLinearMapCLM A) _ _).trans
    (Finset.sum_congr rfl fun j _ => map_smul
      (ContinuousAlternatingMap.compContinuousLinearMapCLM A) (t j) (χ j x))

/-- A representative in the basis of classes. -/
theorem repA_eq_sum {Q : PolarisedManifold n} {g : GaugeFixing Q} (c : ResidualBases g)
    (p : Fin (n + 2)) (a : Q.cohomologyA p) :
    (g.repA p a).1.1 = ∑ j, (c.basisA p).repr a j • (g.repA p (c.basisA p j)).1.1 := by
  conv_lhs => rw [← (c.basisA p).sum_repr a, map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]

/-- A dual representative in the basis of classes. -/
theorem repB_eq_sum {Q : PolarisedManifold n} {g : GaugeFixing Q} (c : ResidualBases g)
    (p : Fin (n + 2)) (b : Q.cohomologyB (n + 1 - p)) :
    (g.repB _ b).1.1 = ∑ j, (c.basisB p).repr b j • (g.repB _ (c.basisB p j)).1.1 := by
  conv_lhs => rw [← (c.basisB p).sum_repr b, map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]

/-- **A representative carried to the second piece** is a fibre integral over the seam. -/
theorem fibreIntegral_repA (p : Fin (n + 2)) (a : P₁.cohomologyA p) {x : P₂.M}
    (hx : x ∉ range (seamPointSnd G)) (u : Fin p → PointVector n) :
    fibreIntegral (𝓡∂ (n + 1)) G.seamOrientation (Manifold.wedgeForms
        (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (fun z => (z.1, seamSnd G z.2)) g₂.propagator)
        (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) (𝓡∂ (n + 1)) (fun z => seamFst G z.2)
          (g₁.repA p a).1.1)) x u =
      (-1) ^ (n * p) * ∑ j, (c₁.basisA p).repr a j *
        seamFibre G.seamOrientation p (crossLeafA G c₁ c₂ ⟨p, j⟩ x) u := by
  refine fibreIntegral_eq_sum G (𝓡∂ (n + 1)) (fun j => (c₁.basisA p).repr a j) (fun s w => ?_)
    (fun j c => continuousOn_seamReading_crossLeafA G c₁ c₂ ⟨p, j⟩ hx c)
  have h₁ := ((hasMFDerivAt_fst (I := 𝓡∂ (n + 1)) (I' := 𝓡 n) (x, s)).prodMk
    (HasMFDerivAt.comp (x, s) (hasMFDerivAt_seamSnd G s)
      (hasMFDerivAt_snd (I := 𝓡∂ (n + 1)) (x, s)))).mfderiv
  have h₂ := (HasMFDerivAt.comp (x, s) (hasMFDerivAt_seamFst G s)
    (hasMFDerivAt_snd (I := 𝓡∂ (n + 1)) (x, s))).mfderiv
  refine (iteratedCurryLeft_wedgeAt_inr _ _ u w).trans (Eq.trans ?_ (secondSlot_wedgeForm_sum
    (propagatorAt c₂.gaugeData.eta (x, seamPointSnd G s)
      (ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n)) ((seamTangentSnd G s).comp
        (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)))).2 u w
    (fun j => (c₁.basisA p).repr a j) fun j => (representativeAt (c₁.gaugeData.chi ⟨p, j⟩)
      (seamPointFst G s) ((seamTangentFst G s).comp
        (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)))).2))
  refine congrArg₂ (fun α β => secondSlot (wedgeForm (p + n) [(⟨n, α⟩ :
    HomForm (PointVector n × SeamVector n)), ⟨p, β⟩]) w u) ?_ ?_
  · exact congrArg (ContinuousAlternatingMap.compContinuousLinearMap
      (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        g₂.propagator (x, seamPointSnd G s))) h₁
  · refine (congrArg (ContinuousAlternatingMap.compContinuousLinearMap
      (show PointVector n [⋀^Fin p]→L[ℝ] ℝ from (g₁.repA p a).1.1 (seamPointFst G s))) h₂).trans ?_
    exact compContinuousLinearMap_sum_smul (repA_eq_sum c₁ p a) (seamPointFst G s)
      ((seamTangentFst G s).comp (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)))

/-- **A dual representative carried to the first piece** is a fibre integral over the seam. -/
theorem fibreIntegral_repB (p : Fin (n + 2)) (b : P₂.cohomologyB (n + 1 - p)) {y : P₁.M}
    (hy : y ∉ range (seamPointFst G)) (u : Fin (n + 1 - p) → PointVector n) :
    fibreIntegral (𝓡∂ (n + 1)) G.seamOrientation (Manifold.wedgeForms
        (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (fun z => (seamFst G z.2, z.1)) g₁.propagator)
        (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) (𝓡∂ (n + 1)) (fun z => seamSnd G z.2)
          (g₂.repB _ b).1.1)) y u =
      ∑ j, (c₂.basisB p).repr b j *
        seamFibre G.seamOrientation (n + 1 - p) (crossLeafB G c₁ c₂ ⟨p, j⟩ y) u := by
  have hsign : (-1 : ℝ) ^ (n * (n + 1 - (p : ℕ))) * (-1) ^ (n * (n + 1 - (p : ℕ))) = 1 := by
    rw [← mul_pow]
    simp
  refine (fibreIntegral_eq_sum G (𝓡∂ (n + 1)) (fun j => (-1) ^ (n * (n + 1 - (p : ℕ))) *
    (c₂.basisB p).repr b j) (fun s w => ?_)
    (fun j c => continuousOn_seamReading_crossLeafB G c₁ c₂ ⟨p, j⟩ hy c)).trans ?_
  swap
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← mul_assoc, hsign, one_mul]
  have h₁ := ((HasMFDerivAt.comp (y, s) (hasMFDerivAt_seamFst G s)
    (hasMFDerivAt_snd (I := 𝓡∂ (n + 1)) (y, s))).prodMk
      (hasMFDerivAt_fst (I := 𝓡∂ (n + 1)) (I' := 𝓡 n) (y, s))).mfderiv
  have h₂ := (HasMFDerivAt.comp (y, s) (hasMFDerivAt_seamSnd G s)
    (hasMFDerivAt_snd (I := 𝓡∂ (n + 1)) (y, s))).mfderiv
  let α : (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ :=
    (propagatorAt c₁.gaugeData.eta (seamPointFst G s, y) ((seamTangentFst G s).comp
      (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)))
        (ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n))).2
  let β : Fin (c₂.rank p) → (PointVector n × SeamVector n) [⋀^Fin (n + 1 - p)]→L[ℝ] ℝ := fun j =>
    (representativeAt (c₂.gaugeData.chiDual ⟨p, j⟩) (seamPointSnd G s)
      ((seamTangentSnd G s).comp (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)))).2
  refine (iteratedCurryLeft_wedgeAt_inr _ _ u w).trans (Eq.trans ?_ ((secondSlot_wedgeForm_sum
    α u w (fun j => (c₂.basisB p).repr b j) β).trans (Finset.sum_congr rfl fun j _ => ?_)))
  · refine congrArg₂ (fun α β => secondSlot (wedgeForm (n + 1 - p + n) [(⟨n, α⟩ :
      HomForm (PointVector n × SeamVector n)), ⟨n + 1 - p, β⟩]) w u) ?_ ?_
    · exact congrArg (ContinuousAlternatingMap.compContinuousLinearMap
        (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
          g₁.propagator (seamPointFst G s, y))) h₁
    · refine (congrArg (ContinuousAlternatingMap.compContinuousLinearMap
        (show PointVector n [⋀^Fin (n + 1 - p)]→L[ℝ] ℝ from
          (g₂.repB _ b).1.1 (seamPointSnd G s))) h₂).trans ?_
      exact compContinuousLinearMap_sum_smul (repB_eq_sum c₂ p b) (seamPointSnd G s)
        ((seamTangentSnd G s).comp (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)))
  · exact (congrArg (_ * ·) (secondSlot_wedgeForm_swap α (β j) u w)).trans
      ((mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm)

/-- **The propagator between the pieces** is a fibre integral over the seam. -/
theorem fibreIntegral_edges {x : P₂.M} {y : P₁.M} (hx : x ∉ range (seamPointSnd G))
    (hy : y ∉ range (seamPointFst G)) (u : Fin n → PointVector n × PointVector n) :
    fibreIntegral ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) G.seamOrientation (Manifold.wedgeForms
        (Manifold.pullback (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod (𝓡 n))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (fun z : (P₂.M × P₁.M) × G.S => (z.1.1, seamSnd G z.2)) g₂.propagator)
        (Manifold.pullback (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod (𝓡 n))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (fun z : (P₂.M × P₁.M) × G.S => (seamFst G z.2, z.1.2)) g₁.propagator)) (x, y) u =
      (-1) ^ n * seamFibre G.seamOrientation n (crossEdges G c₁ c₂ x y) u := by
  have hpar : (-1 : ℝ) ^ (n * n) = (-1) ^ n := by
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, (h.mul_right n).neg_one_pow]
    · rw [h.neg_one_pow, (h.mul h).neg_one_pow]
  refine (fibreIntegral_eq_sum G ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (κ := Unit) (fun _ => 1)
    (F := fun _ => crossEdges G c₁ c₂ x y) (fun s w => ?_)
    (fun _ c => continuousOn_seamReading_crossEdges G c₁ c₂ hx hy c)).trans (by simp [hpar])
  have h₁ := hasMFDerivAt_fst (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (I' := 𝓡 n)
    (((x, y), s) : (P₂.M × P₁.M) × G.S)
  have h₂ := hasMFDerivAt_snd (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (I' := 𝓡 n)
    (((x, y), s) : (P₂.M × P₁.M) × G.S)
  rw [Fintype.sum_unique, one_mul]
  refine (iteratedCurryLeft_wedgeAt_inr _ _ u w).trans (congrArg₂ (fun α β => secondSlot
    (wedgeForm (n + n) [(⟨n, α⟩ : HomForm ((PointVector n × PointVector n) × SeamVector n)),
      ⟨n, β⟩]) w u) ?_ ?_)
  · exact congrArg (ContinuousAlternatingMap.compContinuousLinearMap
      (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        g₂.propagator (x, seamPointSnd G s)))
      ((HasMFDerivAt.comp ((x, y), s) (hasMFDerivAt_fst (x, y)) h₁).prodMk
        (HasMFDerivAt.comp ((x, y), s) (hasMFDerivAt_seamSnd G s) h₂)).mfderiv
  · exact congrArg (ContinuousAlternatingMap.compContinuousLinearMap
      (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        g₁.propagator (seamPointFst G s, y)))
      ((HasMFDerivAt.comp ((x, y), s) (hasMFDerivAt_seamFst G s) h₂).prodMk
        (HasMFDerivAt.comp ((x, y), s) (hasMFDerivAt_snd (x, y)) h₁)).mfderiv

end FurtherTheorems.BVBFVGluing

end
