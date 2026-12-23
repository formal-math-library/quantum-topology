/-
Cylinder functions of twin traces as cylinder functions on a bifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebLiftCalculus
import Canon.Lemmas.GaugeAnalysis.WebSpinHolonomy
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Data

/-!
# Twin traces on a bifold

The twin trace of two quaternions is a function of the rotation of the first one and of the second
one.  So cylinder functions of twin traces are cylinder functions on a bifold, in which the second
loop of each pair takes its holonomy in the lift.

## Main definition

* `FurtherProofs.Orbifold.TwinData.datum`: the data on the bifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb TopologicalSpace
open GaugeAnalysis (quaternionPart spinValue_conj)
open InstantonWeb.FlatModel (spin_re spin_imI spin_imJ spin_imK im_re im_imI im_imJ im_imK)

noncomputable section

namespace FurtherProofs.Orbifold

namespace Official

/-- The quaternion part of a map from its trace and its skew part. -/
private theorem quaternionPart_eq_add (S : End3) : quaternionPart S =
    ((LinearMap.trace ℝ _ S.toLinearMap + 1) / 4) • (1 : ℍ[ℝ]) +
      (1 / 2 : ℝ) • spinValue (S - star S) := by
  have h (k l : Fin 3) :
      star S (EuclideanSpace.single k 1) l = S (EuclideanSpace.single l 1) k := by
    have h1 := ContinuousLinearMap.adjoint_inner_right S (EuclideanSpace.single l (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ))
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at h1
    exact (by simpa using h1 : ContinuousLinearMap.adjoint S (EuclideanSpace.single k 1) l = _)
  have h1 : LinearMap.trace ℝ _ S.toLinearMap = ∑ k, S (EuclideanSpace.single k 1) k := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp [EuclideanSpace.inner_single_left]
  rw [h1, Fin.sum_univ_three]
  ext <;> simp [quaternionPart, h, spin_re, spin_imI, spin_imJ, spin_imK, im_re, im_imI, im_imJ,
    im_imK] <;> ring

/-- The quaternion part is smooth. -/
theorem contDiff_quaternionPart : ContDiff ℝ ∞ quaternionPart := by
  have h (k l : Fin 3) : ContDiff ℝ ∞ fun S : End3 => S (EuclideanSpace.single k 1) l :=
    ((EuclideanSpace.proj (𝕜 := ℝ) l).comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single k (1 : ℝ)))).contDiff
  unfold quaternionPart
  fun_prop

/-- The quaternion part of a conjugate. -/
theorem quaternionPart_conj {q : ℍ[ℝ]} {R : End3} (h : LiftsRotation q R) (S : End3) :
    quaternionPart (R * S * star R) = q * quaternionPart S * star q := by
  have h1 : (star R : End3).toLinearMap * R.toLinearMap = 1 := congrArg
    ContinuousLinearMap.toLinearMap (FarTopology.Excision.ParallelFrame.star_mul_self_of_lifts h)
  have h2 : LinearMap.trace ℝ _ (R * S * star R).toLinearMap =
      LinearMap.trace ℝ _ S.toLinearMap := by
    show LinearMap.trace ℝ _ ((R.toLinearMap * S.toLinearMap) * (star R : End3).toLinearMap) = _
    rw [LinearMap.trace_mul_comm, ← mul_assoc, h1, one_mul]
  have h3 : R * S * star R - star (R * S * star R) = R * (S - star S) * star R := by
    rw [star_mul, star_mul, star_star, mul_sub, sub_mul, mul_assoc R (star S)]
  have h4 : star (S - star S) = -(S - star S) := (map_sub ContinuousLinearMap.adjoint S
    (star S)).trans ((congrArg (star S - ·) (star_star S)).trans (neg_sub _ _).symm)
  rw [quaternionPart_eq_add, quaternionPart_eq_add, h2, h3, spinValue_conj h h4, mul_add,
    add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one,
    (FarTopology.Excision.ParallelFrame.unit_mul_star h.1).1]

end Official

namespace TwinData

open RegularPart Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] [T2Space M] {K U w : Set M}
  {A : BifoldAtlas 3 I M K} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {O : Opens (RegularPart (𝓡 3) (Bifold A))} {R : Set O}

include g ho hA in
/-- The regular part of the orbifold is an open part of the manifold. -/
private theorem contMDiffAt_symm (z : O) :
    ContMDiffAt (𝓡 3) I ∞ (fun z : O => ((toRegular A).symm z.1 : M)) z ∧
      Function.Injective (mfderiv (𝓡 3) I (fun z : O => ((toRegular A).symm z.1 : M)) z) := by
  have h := isIsometry_toRegular (I := I) g ho hA
  have h1 : ContMDiffAt (𝓡 3) I ∞ (toRegular A).symm z.1 :=
    h.contMDiffOn_symm.contMDiffAt Filter.univ_mem
  have h2 : ContMDiffAt I (𝓡 3) ∞ (toRegular A) ((toRegular A).symm z.1) :=
    h.contMDiffOn.contMDiffAt Filter.univ_mem
  have h3 : ContMDiffAt (𝓡 3) I ∞ (fun z : O => (toRegular A).symm z.1) z :=
    h1.comp z contMDiff_subtype_val.contMDiffAt
  refine ⟨contMDiff_subtype_val.contMDiffAt.comp z h3, fun v w hvw => ?_⟩
  have h4 := mfderiv_comp z (contMDiff_subtype_val (n := ∞) (I := I)
    |>.contMDiffAt.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))
  have h5 := mfderiv_comp z (h2.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))
  have h6 : (toRegular A) ∘ (fun z : O => (toRegular A).symm z.1) = Subtype.val :=
    funext fun z => (toRegular A).apply_symm_apply z.1
  rw [h6, Manifold.mfderiv_opens_subtype_val] at h5
  rw [Manifold.mfderiv_opens_subtype_val] at h4
  have h7 : mfderiv (𝓡 3) I (fun z : O => (toRegular A).symm z.1) z v =
      mfderiv (𝓡 3) I (fun z : O => (toRegular A).symm z.1) z w :=
    (DFunLike.congr_fun h4 v).symm.trans (hvw.trans (DFunLike.congr_fun h4 w))
  exact (DFunLike.congr_fun h5 v).trans ((congrArg _ h7).trans (DFunLike.congr_fun h5 w).symm)

/-- **The data on the bifold.** -/
def datum (D : TwinData R) (hR : ∀ z ∈ R, ((toRegular A).symm z.1 : M) ∈ U \ w) :
    CylinderDatum A U w where
  l := D.tori.l
  q j t y := (toRegular A).symm (D.tori.q j t y).1
  marked j := decide ((D.pair.symm j).2 = 1)
  h v := D.f fun k => (quaternionPart (v.2 (D.pair (k, 0))) * v.1 (D.pair (k, 1))).re
  μ := D.tori.μ
  contMDiff_q j p := (contMDiffAt_symm g ho hA _).1.comp p (D.tori.contMDiff_q j p)
  periodic_q j y t := congrArg (fun z : O => ((toRegular A).symm z.1 : M)) (D.tori.periodic_q j y t)
  immersion_q j t y hy := by
    have h := contMDiffAt_symm g ho hA (D.tori.q j t y)
    have h1 := mfderiv_comp (t, y) (g := fun z : O => ((toRegular A).symm z.1 : M))
      (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => D.tori.q j p.1 p.2)
      (h.1.mdifferentiableAt (by simp)) ((D.tori.contMDiff_q j _).mdifferentiableAt (by simp))
    exact fun v v' hv => D.tori.immersion_q j t y hy (h.2 ((DFunLike.congr_fun h1 v).symm.trans
      (hv.trans (DFunLike.congr_fun h1 v'))))
  regular_q j t y _ := ((toRegular A).symm (D.tori.q j t y).1).2
  marked_q j t y hj hy := by
    obtain ⟨⟨k, i⟩, rfl⟩ := D.pair.surjective j
    simp only [Equiv.symm_apply_apply, decide_eq_true_eq] at hj
    subst hj
    exact hR _ (D.mem_q k t y hy)
  base_q j j' y hy := by
    obtain ⟨η, hη, h⟩ := D.tori.base_q
    refine Quotient.sound ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_fst.tendsto ((0 : ℝ), y)).eventually (Metric.closedBall_mem_nhds 0 hη))]
      with p hp hp'
    exact congrArg (fun z : O => ((toRegular A).symm z.1 : M))
      (h j j' p.1 p.2 (by simpa using hp') hp)
  contDiff_h := D.contDiff_f.comp (contDiff_pi.2 fun k => by
    have h1 := contDiff_quaternionPart.comp (((contDiff_apply ℝ End3 (D.pair (k, 0))).comp
      (contDiff_snd (E := Fin D.tori.l → ℍ[ℝ]))))
    have h2 := (contDiff_apply (n := ∞) ℝ ℍ[ℝ] (D.pair (k, 1))).comp
      (contDiff_fst (F := Fin D.tori.l → End3))
    simpa [Function.comp_def, FarTopology.InstantonClosed.realPartMap_apply] using
      FarTopology.InstantonClosed.realPartMap.contDiff.comp (h1.mul h2))
  invariant_h q S h u v := congrArg D.f (funext fun k => by
    have h1 : q * quaternionPart (v (D.pair (k, 0))) * star q * (q * u (D.pair (k, 1)) * star q) =
        q * (quaternionPart (v (D.pair (k, 0))) * u (D.pair (k, 1))) * star q := by
      simp only [mul_assoc, ← mul_assoc (star q) q,
        (FarTopology.Excision.ParallelFrame.unit_mul_star h.1).2, one_mul]
    rw [quaternionPart_conj h, h1, InstantonKnot.re_conj_unit h.1])
  contDiff_μ := D.tori.contDiff_μ
  nonneg_μ := D.tori.nonneg_μ
  support_μ := D.tori.support_μ
  integral_μ := D.tori.integral_μ

end TwinData

end FurtherProofs.Orbifold
