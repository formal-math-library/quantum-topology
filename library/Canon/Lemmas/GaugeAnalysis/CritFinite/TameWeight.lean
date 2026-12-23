/-
The covariance of the weights of a cylinder datum under changes of the base frame, and their bounds.
-/
import Canon.Lemmas.GaugeAnalysis.WebLoopPairing
import Canon.Lemmas.GaugeAnalysis.WebLoopWeight
import Canon.Lemmas.GaugeAnalysis.CritFinite.ScaledBounds

/-!
# Weights in another base frame

The function of a cylinder datum is invariant under simultaneous conjugation, so the weights of
its loops at holonomies read in another frame are the conjugates.  Bounded families of holonomies
give bounded families of weights, also for quotients of differences by scalars.

## Main results

* `GaugeAnalysis.loopWeight_conj`: the covariance.
* `GaugeAnalysis.isBoundedFamily_loopWeight`, `GaugeAnalysis.isBoundedFamily_loopWeight_sub`.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

/-- Skew maps with the same inner products with skew maps are equal. -/
theorem eq_of_innerEnd_eq {a b : End3} (ha : star a = -a) (hb : star b = -b)
    (h : ∀ β : End3, star β = -β → innerEnd a β = innerEnd b β) : a = b := by
  rw [eq_sum_soBasis ha, eq_sum_soBasis hb]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [innerEnd_comm (soBasis c) a, innerEnd_comm (soBasis c) b, h _ (star_soBasis c)]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} (D : CylinderDatum A U w)

/-- Simultaneous conjugation of holonomies. -/
def conjHolonomy (q : ℍ[ℝ]) (R : End3) {l : ℕ} :
    ((Fin l → ℍ[ℝ]) × (Fin l → End3)) →L[ℝ] (Fin l → ℍ[ℝ]) × (Fin l → End3) :=
  ((ContinuousLinearMap.pi fun k =>
      (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] q (star q)).comp (ContinuousLinearMap.proj k))).prodMap
    (ContinuousLinearMap.pi fun k =>
      (ContinuousLinearMap.mulLeftRight ℝ End3 R (star R)).comp (ContinuousLinearMap.proj k))

/-- The value of the conjugation. -/
theorem conjHolonomy_apply (q : ℍ[ℝ]) (R : End3) {l : ℕ}
    (p : (Fin l → ℍ[ℝ]) × (Fin l → End3)) :
    conjHolonomy q R p =
      (fun k => q * p.1 k * star q, fun k => R * p.2 k * star R) := by
  simp [conjHolonomy, Prod.map]

/-- **The weights at conjugated holonomies are the conjugates.** -/
theorem loopWeight_conj (k : Fin D.l) {q : ℍ[ℝ]} {R : End3} (h : LiftsRotation q R)
    (p : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)) :
    loopWeight D k (conjHolonomy q R p) = R * loopWeight D k p * star R := by
  obtain ⟨hs, hRR⟩ := ParallelFrame.lifts_star h
  obtain ⟨hq, hq'⟩ := ParallelFrame.unit_mul_star h.1
  have hskew : star (R * loopWeight D k p * star R) = -(R * loopWeight D k p * star R) := by
    simp [star_mul, star_loopWeight, mul_assoc]
  have hinv : (fun x => D.h (conjHolonomy q R x)) = D.h := funext fun x => by
    rw [conjHolonomy_apply]
    exact D.invariant_h q R h x.1 x.2
  have hfd : fderiv ℝ D.h p = (fderiv ℝ D.h (conjHolonomy q R p)).comp (conjHolonomy q R) :=
    ((congrArg (fun f => fderiv ℝ f p) hinv).symm.trans
      (((D.contDiff_h.differentiable (by simp)) _).hasFDerivAt.comp p
        (conjHolonomy q R).hasFDerivAt).fderiv)
  refine eq_of_innerEnd_eq (star_loopWeight D k _) hskew fun β hβ => ?_
  have hβ' : star (star R * β * R) = -(star R * β * R) := by simp [star_mul, hβ, mul_assoc]
  rw [innerEnd_loopWeight D k _ hβ, innerEnd_conj_swap, innerEnd_loopWeight D k p hβ',
    loopFunctional_apply, loopFunctional_apply, hfd, ContinuousLinearMap.comp_apply]
  congr 1
  have hRβ : R * (star R * β * R) * star R = β := by
    simp only [← mul_assoc, hRR, one_mul]
    rw [mul_assoc, hRR, mul_one]
  rw [conjHolonomy_apply q R p, conjHolonomy_apply]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · rcases eq_or_ne j k with rfl | hj
    · simp only [Pi.single_eq_same]
      cases D.marked j
      · simp
      · have e := spinValue_conj h hβ'
        rw [hRβ] at e
        simp only [if_true, e, mul_neg, neg_mul]
        simp only [mul_assoc]
        rw [← mul_assoc (star q) q, hq', one_mul]
    · simp [Pi.single_eq_of_ne hj]
  · rcases eq_or_ne j k with rfl | hj
    · simp only [Pi.single_eq_same, mul_neg, neg_mul]
      rw [show R * p.2 j * star R * β = R * (p.2 j * (star R * β * R)) * star R by
        simp only [mul_assoc, hRR, mul_one]]
    · simp [Pi.single_eq_of_ne hj]

variable {ι : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V} {j : ℕ}
  {p p' : ι → V → (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)}

/-- Bounded holonomies have bounded weights. -/
theorem isBoundedFamily_loopWeight (k : Fin D.l) (hp : IsBoundedFamily j p K) :
    IsBoundedFamily j (fun t x => loopWeight D k (p t x)) K :=
  hp.comp_contDiff (contDiff_loopWeight D k)

/-- Quotients of differences of weights of bounded holonomies are bounded where those of the
holonomies are. -/
theorem isBoundedFamily_loopWeight_sub (k : Fin D.l) (hp : IsBoundedFamily j p K)
    (hp' : IsBoundedFamily j p' K) (c : ι → ℝ)
    (hd : IsBoundedFamily j (fun t x => c t • (p' t x - p t x)) K) :
    IsBoundedFamily j (fun t x => c t • (loopWeight D k (p' t x) - loopWeight D k (p t x))) K := by
  obtain ⟨C, hC0, hC⟩ := hp.exists_norm_le
  obtain ⟨C', hC'0, hC'⟩ := hp'.exists_norm_le
  exact hp.comp_left_sub hp' isOpen_univ (contDiff_loopWeight D k).contDiffOn
    (isCompact_closedBall (0 : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)) (C + C'))
    (convex_closedBall _ _) (subset_univ _)
    (fun t x hx => mem_closedBall_zero_iff.2 ((hC t x hx).trans (le_add_of_nonneg_right hC'0)))
    (fun t x hx => mem_closedBall_zero_iff.2 ((hC' t x hx).trans (le_add_of_nonneg_left hC0))) c hd

end GaugeAnalysis

end
