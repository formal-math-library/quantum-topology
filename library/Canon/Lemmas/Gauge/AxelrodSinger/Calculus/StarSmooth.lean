/-
The Hodge star of vector valued forms is smooth near a point where the form is.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Forms
import Canon.Lemmas.Manifold.HodgeDecomposition.Operator

/-!
# The Hodge star at a point

The Hodge star commutes with linear maps of the values, so for values in a space of finite
dimension it is smooth in a chart near a point wherever the form is, as is the case for real
forms.

## Main results

* `Manifold.hodgeStar_comp_apply`: the star commutes with linear maps of the values.
* `Manifold.contDiffWithinAt_formInChartB_hodgeStar`: smoothness at a point.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology Bundle

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] {k : ℕ}

/-- The Hodge star commutes with linear maps of the values. -/
theorem hodgeStar_comp_apply (L : V →L[ℝ] V₁)
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] V) (l : ℕ) (x : M) :
    hodgeStar g o l (fun y => L.compContinuousAlternatingMap (η y)) x =
      L.compContinuousAlternatingMap (hodgeStar g o l η x) := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace (𝓡 n) x) = finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  show (o.toFun x).hodgeStar l (L.compContinuousAlternatingMap (η x)) =
    L.compContinuousAlternatingMap ((o.toFun x).hodgeStar l (η x))
  simp only [Orientation.hodgeStar, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · ext v
    simp [map_sum, map_smul]
  · ext v
    simp

variable [NeZero n]

/-- The star of a real form is smooth near a point where the form is. -/
theorem contDiffWithinAt_formInChartB_hodgeStar_real
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (c : M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target)
    (h : ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 n) c η) (extChartAt (𝓡 n) c).target z) (l : ℕ) :
    ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 n) c (hodgeStar g o l η))
      (extChartAt (𝓡 n) c).target z := by
  by_cases hlk : l + k = n
  · subst hlk
    set s : ∀ x : M, FormsAt (l + k) x := fun x => Pi.single k (η x)
    have hc : ContDiffWithinAt ℝ ∞ (chartCoeff c s) (extChartAt (𝓡 (l + k)) c).target z := by
      refine contDiffWithinAt_euclidean.2 fun S => ?_
      have hq : ∀ q, ContDiffWithinAt ℝ ∞
          (formInChartB (𝓡 (l + k)) c fun x => s x q) (extChartAt (𝓡 (l + k)) c).target z := by
        intro q
        rcases eq_or_ne q k with rfl | hS
        · simpa [s] using h
        · simp only [s, Pi.single_eq_of_ne hS]
          exact (contDiffWithinAt_const (c :=
            (0 : EuclideanSpace ℝ (Fin (l + k)) [⋀^Fin q]→L[ℝ] ℝ))).congr
              (fun y _ => congrFun (formInChart_zero (I := 𝓡 (l + k)) (V := ℝ) c) y)
              (congrFun (formInChart_zero (I := 𝓡 (l + k)) (V := ℝ) c) z)
      exact (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin (l + k))) ℝ
        (FormCoeff.stdBasis (l + k) ∘ FormCoeff.enum S)).contDiff.comp_contDiffWithinAt (hq S.card)
    have hr : ContDiffWithinAt ℝ ∞ ((formCharts g o).reading c (totalStar g o s))
        (extChartAt (𝓡 (l + k)) c).target z := by
      refine (FormCoeff.star.contDiff.comp_contDiffWithinAt
        (((FormCoeff.contDiff_pull.comp_contDiffWithinAt
          (contDiffOn_positiveFrameInChart (g := g) (o := o) c z hz))).clm_apply hc)).congr
            (fun y hy => ?_) ?_
      · show _ = FormCoeff.star (FormCoeff.pull _ (chartCoeff c s y))
        rw [reading_totalStar s c hy, reading_formCharts c s hy]
      · show _ = FormCoeff.star (FormCoeff.pull _ (chartCoeff c s z))
        rw [reading_totalStar s c hz, reading_formCharts c s hz]
    have hinv : ContDiffWithinAt ℝ ∞ (chartCoeff c (totalStar g o s))
        (extChartAt (𝓡 (l + k)) c).target z := by
      refine ((FormCoeff.contDiff_pull.comp_contDiffWithinAt (f := fun y =>
        (positiveFrameInChart g o c y).inverse) ?_).clm_apply hr).congr
          (fun y hy => chartCoeff_eq c _ hy) (chartCoeff_eq c _ hz)
      exact (isInvertible_positiveFrameInChart hz).contDiffAt_map_inverse.comp_contDiffWithinAt z
        (contDiffOn_positiveFrameInChart c z hz)
    let R : FormCoeff.Coeff (l + k) →L[ℝ] EuclideanSpace ℝ (Fin (l + k)) [⋀^Fin l]→L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u => FormCoeff.forms (FormCoeff.ofCoeff u) l
          map_add' := fun u v => by simp [map_add]
          map_smul' := fun r v => by simp [map_smul] }
    have hst : (fun x => totalStar g o s x l) = hodgeStar g o l η := by
      funext x
      unfold totalStar pointStar
      rw [show l + k - l = k by omega]
      simp only [s, Pi.single_eq_same]
      rfl
    have hR : ∀ y, formInChartB (𝓡 (l + k)) c (hodgeStar g o l η) y =
        R (chartCoeff c (totalStar g o s) y) := fun y =>
      (congrArg (fun w => formInChartB (𝓡 (l + k)) c w y) hst.symm).trans
        (congrFun (FormCoeff.forms_ofCoeff fun q =>
          formInChartB (𝓡 (l + k)) c (fun x => totalStar g o s x q) y) l).symm
    exact (R.contDiff.comp_contDiffWithinAt hinv).congr (fun y _ => hR y) (hR z)
  · rw [hodgeStar_eq_zero_of_ne hlk, formInChart_zero]
    exact contDiffWithinAt_const

/-- **The Hodge star is smooth near a point where the form is.** -/
theorem contDiffWithinAt_formInChartB_hodgeStar [FiniteDimensional ℝ V]
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] V} (c : M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target)
    (h : ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 n) c η) (extChartAt (𝓡 n) c).target z) (l : ℕ) :
    ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 n) c (hodgeStar g o l η))
      (extChartAt (𝓡 n) c).target z := by
  let b := Module.finBasis ℝ V
  let L : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let C : Fin (finrank ℝ V) → (EuclideanSpace ℝ (Fin n) [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) [⋀^Fin l]→L[ℝ] V) := fun i =>
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin n)) ℝ V (Fin l)
      (ContinuousLinearMap.toSpanSingleton ℝ (b i))
  have hi : ∀ i, ContDiffWithinAt ℝ ∞
      (formInChartB (𝓡 n) c (hodgeStar g o l fun y => (L i).compContinuousAlternatingMap (η y)))
      (extChartAt (𝓡 n) c).target z := fun i => by
    refine contDiffWithinAt_formInChartB_hodgeStar_real c hz ?_ l
    rw [formInChartB_comp_continuousLinearMap]
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin n)) V ℝ
      (Fin k) (L i)).contDiff.comp_contDiffWithinAt h
  have heq : ∀ y, formInChartB (𝓡 n) c (hodgeStar g o l η) y = ∑ i, C i
      (formInChartB (𝓡 n) c (hodgeStar g o l fun x => (L i).compContinuousAlternatingMap (η x))
        y) := fun y => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [ContinuousAlternatingMap.sum_apply]
    refine (b.sum_repr _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [formInChart_apply]
    show _ = (formInChartB (𝓡 n) c
      (hodgeStar g o l fun x => (L i).compContinuousAlternatingMap (η x)) y v) • b i
    rw [formInChart_apply, hodgeStar_comp_apply]
    rfl
  exact (ContDiffWithinAt.sum fun i _ => (C i).contDiff.comp_contDiffWithinAt (hi i)).congr
    (fun y _ => heq y) (heq z)

end Manifold

end
