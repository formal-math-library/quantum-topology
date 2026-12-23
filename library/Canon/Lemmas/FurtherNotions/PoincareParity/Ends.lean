/-
Flat connections of the quotients of the three-sphere at the ends of a path.
-/
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.FurtherNotions.PoincareGrade.RadialPairs
import Canon.Lemmas.FurtherNotions.PoincareParity.Complex

/-!
# The extended Hessian at flat connections

At the trivial connection of the three-sphere the extended Hessian plus `u` times the reflection of
pairs, `0 ≤ u ≤ 1`, has no eigenvalue between zero and one.  So it has none at the flat connections
of a quotient: they are trivial on the three-sphere.

## Main results

* `FurtherNotions.PoincareParity.eq_zero_of_flat`: there are no small positive eigenvalues.
-/

open Set Module InstantonFloer.Closed FarTopology.InstantonClosed GaugeAnalysis Manifold3
  GaugeAnalysis.SphereGrade FurtherNotions.InstantonFloer FurtherNotions.PoincareGrade
open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold (RoundThree)

noncomputable section

namespace FurtherNotions.PoincareParity

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The term of order zero at the trivial connection. -/
theorem radialTerm_zero_apply (p : PairSpace) :
    radialTerm 0 p 0 = 0 ∧ ∀ a : Fin 3, radialTerm 0 p a.succ = -(2 : ℝ) • p a.succ :=
  ⟨by simp [radialTerm_apply_zero], fun a => by simp [radialTerm_apply_succ]⟩

/-- The reflection of pairs on their values. -/
theorem pairVec_reflect (v : Pair RoundThree) (x : RoundThree) :
    pairVec (reflect v) x = -(pairVec v x + radialTerm 0 (pairVec v x)) := by
  obtain ⟨h0, h1⟩ := radialTerm_zero_apply (pairVec v x)
  ext k : 1
  refine Fin.cases ?_ (fun a => ?_) k
  · rw [PiLp.neg_apply, PiLp.add_apply, h0, add_zero]
    rfl
  · rw [PiLp.neg_apply, PiLp.add_apply, h1]
    have h : pairVec (reflect v) x a.succ = pairVec v x a.succ := by fin_cases a <;> rfl
    rw [h]
    module

/-- **The three-sphere**: no eigenvalue lies between zero and one. -/
theorem eq_zero_of_sphere {u δ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    {v : Pair RoundThree} (hv : IsSmoothPair v)
    (h : extendedHessian sphereModel 0 v + u • reflect v = δ • v) : v = 0 := by
  have hform : radialForm 0 = 0 := funext fun a => funext fun x => by simp [radialForm]
  set φ : SphereFields PairSpace :=
    FrameFields.mk _ (pairVec v) (contMDiff_pairVec hv.1 fun a => (hv.2.2 a).1) with hφ
  set C : PairSpace →L[ℝ] PairSpace :=
    (δ + u) • ContinuousLinearMap.id ℝ PairSpace - (1 - u) • radialTerm 0 with hC
  have hCp : ∀ p, C p = (δ + u) • p - (1 - u) • radialTerm 0 p := fun p => rfl
  have hD : dirac φ = onValues C φ := FrameFields.ext' <| funext fun z => by
    have hf := fullHessian_pairVec sphereModel (radialForm 0) hv.1 (fun a => (hv.2.2 a).1) z
    have hz : pairVec (extendedHessian sphereModel 0 v) z =
        δ • pairVec v z - u • pairVec (reflect v) z := by
      rw [eq_sub_of_add_eq h]
      ext k : 1
      fin_cases k <;> simp [pairVec]
    rw [fullHessian, orderZeroAt_radialForm, hform, hz, pairVec_reflect, ← eq_sub_iff_add_eq] at hf
    rw [dirac, LinearMap.sum_apply, onValues_apply, hCp]
    refine Eq.trans ?_ (hf.trans ?_)
    · simp only [Fin.sum_univ_three]
      rfl
    · change _ = (δ + u) • pairVec v z - (1 - u) • radialTerm 0 (pairVec v z)
      module
  have hφ1 : φ ∈ constants PairSpace := by
    refine polynomials_succ_le le_rfl (fun η w hw => ?_) (mem_polynomials_of_dirac_eq (N := 1)
      (C := C) (fun p q => ?_) (c := δ + 1) (by linarith [hδ.1]) (by push_cast; linarith [hδ.2])
      (fun p => ?_) hD)
    · rw [(Submodule.mem_bot ℝ).1 hw, map_zero]
      exact zero_mem _
    · simp only [hCp, inner_sub_left, inner_sub_right, inner_radialTerm, real_inner_smul_left,
        real_inner_smul_right]
    · rw [show C p - p = δ • p - (1 - u) • (p + radialTerm 0 p) by rw [hCp]; module, add_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg hδ.1.le]
      · rw [norm_smul, Real.norm_of_nonneg (by linarith [hu.2])]
        have h1 := norm_add_radialTerm_le le_rfl zero_le_one p
        nlinarith [hu.1, norm_nonneg (p + radialTerm 0 p)]
  obtain ⟨p, hp⟩ := id hφ1
  have hval : ∀ x, pairVec v x = p := fun x =>
    (congrArg (fun w : SphereFields PairSpace => w x) hp).symm
  have hp0 : p = 0 := by
    have x₀ : RoundThree := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hC0 : C p = 0 := by
      have h0 : dirac φ = 0 := by simp [dirac, along_eq_zero hφ1]
      rw [h0, ← hp] at hD
      exact (congrArg (fun w : SphereFields PairSpace => w x₀) hD).symm
    obtain ⟨h0, h1⟩ := radialTerm_zero_apply p
    have hk : ∀ k, (δ + u) • p k - (1 - u) • radialTerm 0 p k = 0 := fun k =>
      congrArg (fun w : PairSpace => w k) hC0
    ext k : 1
    refine Fin.cases ?_ (fun a => ?_) k
    · have h := hk 0
      rw [h0, smul_zero, sub_zero] at h
      exact (smul_eq_zero.1 h).resolve_left (by linarith [hδ.1, hu.1])
    · have h := hk a.succ
      rw [h1, smul_smul, ← sub_smul] at h
      exact (smul_eq_zero.1 h).resolve_left (by linarith [hδ.1, hu.2])
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact congrArg (fun w : PairSpace => w 0) ((hval x).trans hp0)
  · have h1 := congrArg (fun w : PairSpace => w a.succ) ((hval x).trans hp0)
    fin_cases a <;> exact h1

variable {G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)} [Finite G]
  {e : OrientedFrame (SphereQuotient.orientation G)}
  (he : ∀ a x, mfderiv (𝓡 3) (𝓡 3) (sphereCover G) x (sphereModel.toFun a x) =
    e.toFun a (sphereCover G x))

include he in
/-- **Flat connections of a quotient**: no eigenvalue lies between zero and one. -/
theorem eq_zero_of_flat {A : Form (SphereQuotient G)} (hA : IsConnection A)
    (hflat : starCurvature e A = 0) {u δ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    {v : Pair (SphereQuotient G)} (hv : IsSmoothPair v)
    (h : extendedHessian e A v + u • reflect v = δ • v) : v = 0 := by
  have : SimplyConnectedSpace RoundThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨g, hg, hAg⟩ := exists_eq_gaugeTransform_zero_of_simplyConnected (e := sphereModel)
    (isConnection_liftForm hA) (funext fun a => funext fun x => by
      rw [starCurvature_liftForm he hA, hflat]
      rfl)
  have hk := star_mem_gaugeGroup hg
  have hw := isSmoothPair_liftPair hv
  have h0 : gaugeTransform sphereModel (fun x => star (g x)) (liftForm A) = 0 := by
    rw [hAg, ← gaugeTransform_mul sphereModel hg hk]
    funext a x
    simp [gaugeTransform, mul_star_of_mem_gaugeGroup hg,
      FarTopology.InstantonClosed.deriv_const']
  have hc := extendedHessian_gaugeTransform sphereModel hk (liftForm A) hw
  rw [h0, extendedHessian_liftPair he hv, eq_sub_of_add_eq h] at hc
  have hz := eq_zero_of_sphere hu hδ (hw.gaugeConj hk) (by
    rw [hc]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [liftPair, reflect, mul_add, add_mul]
    · simp [liftPair, liftForm, reflect, mul_sub, sub_mul])
  have hinj : ∀ x (q : ℍ[ℝ]), star (star (g x)) * q * star (g x) = 0 → q = 0 := fun x q hq => by
    have hne : g x ≠ 0 := fun h => by simpa [h] using hg.2 x
    simpa [hne] using hq
  exact liftPair_injective (Prod.ext (funext fun x => hinj x _ (congrFun (congrArg Prod.fst hz) x))
    (funext fun a => funext fun x => hinj x _ (congrFun (congrFun (congrArg Prod.snd hz) a) x)))

end FurtherNotions.PoincareParity
