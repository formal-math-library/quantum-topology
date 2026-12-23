/-
Cylinder functions as averages over systems of loops.
-/
import Canon.Lemmas.GaugeAnalysis.WebEvalDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.HolonomyDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.LoopSystem

/-!
# The loops of a cylinder function

The value of a cylinder datum is near each point of the disc an invariant function of the holonomies
of a system of loops.  Finitely many such systems cover the support of the density.  So the cylinder
function is a finite sum of averages of this function over systems of loops.

## Main result

* `FurtherProofs.InstantonKnot.Official.exists_loopSystems`
-/

open scoped ContDiff Quaternion
open Set Filter InstantonWeb GaugeAnalysis MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

section Function

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K U w : Set M}

/-- The function of unit quaternions of a cylinder datum is smooth. -/
theorem contDiff_quaternionFunction {A : BifoldAtlas n I M (∅ : Set M)} (D : CylinderDatum A U w) :
    ContDiff ℝ ∞ (quaternionFunction D) := by
  refine D.contDiff_h.comp ((contDiff_pi.2 fun k => ?_).prodMk
    (contDiff_pi.2 fun k => contDiff_conjTurn.comp (contDiff_apply ℝ ℍ[ℝ] k)))
  split_ifs
  · exact contDiff_apply ℝ ℍ[ℝ] k
  · exact contDiff_const

/-- Without loops the cylinder function is constant. -/
theorem eval_eq_of_isEmpty {A : BifoldAtlas n I M K} (D : CylinderDatum A U w) [IsEmpty (Fin D.l)]
    {P : BifoldBundle A} (L : SpinLift P (U \ (K ∪ w))) (B B' : FrameOneForm A) :
    D.eval L B = D.eval L B' := by
  have h (y : Plane) : D.value L B y = D.value L B' y := by
    have h : D.IsValue L B y = D.IsValue L B' y := by
      ext v
      simp only [CylinderDatum.IsValue, IsEmpty.forall_iff]
    unfold CylinderDatum.value
    generalize D.IsValue L B y = o at h ⊢
    subst h
    rfl
  simp only [CylinderDatum.eval, h]

end Function

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A} {U w : Set M} (hB : P.IsConnection B) (L : SpinLift P (U \ (∅ ∪ w)))

/-- **A cylinder function** is a finite sum of averages over systems of loops. -/
theorem exists_loopSystems (D : CylinderDatum A U w) (hl : 0 < D.l) :
    ∃ (s : Finset Plane) (S : s → LoopSystem (quaternionBundle (I := I) g ho hA hB) (Fin D.l))
      (ψ : s → Plane → ℝ), (∀ i, (∀ k p, (S i).loop k p = D.q k p.1 p.2) ∧ ContDiff ℝ ∞ (ψ i) ∧
        HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ (S i).core) ∧
      ∀ a, (quaternionBundle (I := I) g ho hA hB).IsConnection a →
        D.eval L (B + ofForm (I := I) g ho hA P a) =
          ∑ i, ∫ y, ψ i y * quaternionFunction D ((S i).holonomy a y) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  choose S hS hloop hval using fun (y : Plane) (hy : y ∈ Metric.closedBall (0 : Plane) r) =>
    exists_loopSystem g ho hA hB D L hl ((mem_closedBall_zero_iff.1 hy).trans_lt hr)
  obtain ⟨s, hsr, hs⟩ := (isCompact_closedBall (0 : Plane) r).elim_nhds_subcover
    (fun y => ⋃ hy, interior (S y hy).core) fun y hy =>
      mem_of_superset (interior_mem_nhds.2 (hS y hy)) (subset_iUnion_of_subset hy subset_rfl)
  obtain ⟨ψ, hψ, hsum⟩ := exists_pieces D.contDiff_μ hμ
    (U := fun y : s => interior (S y (hsr y y.2)).core) (fun _ => isOpen_interior)
      (hs.trans (iUnion₂_subset fun y hy => iUnion_subset fun _ =>
        subset_iUnion (fun y : s => interior (S y (hsr y y.2)).core) ⟨y, hy⟩))
  refine ⟨s, fun y => S y (hsr y y.2), ψ, fun y => ⟨hloop y _, (hψ y).1, (hψ y).2.1,
    (hψ y).2.2.trans interior_subset⟩, fun a ha => ?_⟩
  have hi (y : s) : Integrable fun z =>
      ψ y z * quaternionFunction D ((S y (hsr y y.2)).holonomy a z) :=
    ((hψ y).1.continuous.mul ((contDiff_quaternionFunction D).continuous.comp
      (((S y (hsr y y.2)).contDiff_holonomy ha.path).continuous.comp
        (Continuous.prodMk_right (0 : ℝ))))).integrable_of_hasCompactSupport
          (HasCompactSupport.mul_right (hψ y).2.1)
  rw [← integral_finsetSum _ fun y _ => hi y]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hy : y ∈ tsupport (ψ i)
  · rw [hval i _ a ha y (interior_subset ((hψ i).2.2 hy)), mul_comm]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, mul_zero]

end FurtherProofs.InstantonKnot.Official
