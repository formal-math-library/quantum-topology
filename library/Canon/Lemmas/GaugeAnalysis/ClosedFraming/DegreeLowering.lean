/-
The degree of the differential from the gradings at the ends of trajectories.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Grade
import Canon.Lemmas.GaugeAnalysis.InstantonClosed.GradedHomology
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# The degree of the differential

Where every class has a degree and the gradings at the ends of a trajectory of index one differ by
one, the differential lowers the degree by one.

## Main results

* `FarTopology.InstantonClosed.isIrreducible_gaugeTransform`: irreducibility is gauge invariant.
* `FarTopology.InstantonClosed.map_differential_degreePart_le_of_grades`: the degree of the
  differential.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A gauge transform of an irreducible connection is irreducible. -/
theorem isIrreducible_gaugeTransform {A : Form M} (hirr : IsIrreducible e A) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) : IsIrreducible e (gaugeTransform e g A) := fun h hh heq => by
  have hgs := star_mem_gaugeGroup hg
  have h1 : gaugeTransform e (fun _ => (1 : ℍ[ℝ])) A = A :=
    funext fun a => funext fun x => by
      simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
  have hfix : gaugeTransform e (fun x => g x * h x * star (g x)) A = A := by
    rw [gaugeTransform_mul e (mul_mem_gaugeGroup hg hh) hgs, gaugeTransform_mul e hg hh, heq,
      ← gaugeTransform_mul e hg hgs]
    simp only [mul_star_of_mem_gaugeGroup hg, h1]
  have key : ∀ x, h x = star (g x) * (g x * h x * star (g x)) * g x := fun x => by
    simp only [← mul_assoc, star_mul_of_mem_gaugeGroup hg, one_mul]
    rw [mul_assoc, star_mul_of_mem_gaugeGroup hg, mul_one]
  rcases hirr _ (mul_mem_gaugeGroup (mul_mem_gaugeGroup hg hh) hgs) hfix with hc | hc
  · exact .inl <| funext fun x => by
      rw [key x, show g x * h x * star (g x) = 1 from congrFun hc x, mul_one,
        star_mul_of_mem_gaugeGroup hg, Pi.one_apply]
  · exact .inr <| funext fun x => by
      rw [key x, show g x * h x * star (g x) = -1 from congrFun hc x, mul_neg_one, neg_mul,
        star_mul_of_mem_gaugeGroup hg, Pi.neg_apply, Pi.one_apply]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {P : PerturbationFamily e} {π : P.Element}

omit [T2Space M] in
variable (P π) in
/-- A gauge transform of the representative of a class is an irreducible point of the class. -/
theorem exists_point_gaugeTransform (d : OrientationData P π) (a : IrreducibleCriticalClass P π)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    ∃ B : IrreducibleCriticalPoint P π,
      B.1 = gaugeTransform e g (d.rep a) ∧ IrreducibleCriticalClass.mk B = a := by
  obtain ⟨B, hBA, hB⟩ := (d.representative a).2
  refine ⟨⟨_, gaugeTransform_mem_criticalSet P π hg B.2.1, isIrreducible_gaugeTransform B.2.2 hg⟩,
    by simp only [OrientationData.rep, hBA], Eq.trans (Eq.symm ?_) hB⟩
  exact Subtype.ext (Quot.sound ⟨g, hg, rfl⟩)

variable (P π) in
/-- The degree of a class is a grading of each of its points. -/
theorem isGrade_degree {a : IrreducibleCriticalClass P π} {j : ZMod 8} (ha : HasDegree a j)
    (B : IrreducibleCriticalPoint P π) (hB : IrreducibleCriticalClass.mk B = a) :
    IsGrade P π B.1 j := by
  obtain ⟨i, hi, -⟩ := existsUnique_isGrade P π B.2.1.1
  exact ha.2 B hB i hi ▸ hi

/-- **The differential lowers the degree by one**, if every class has a degree and gradings at the
ends of a trajectory of index one differ by one. -/
theorem map_differential_degreePart_le_of_grades (d : OrientationData P π)
    (hdeg : ∀ a : IrreducibleCriticalClass P π, ∃ j, HasDegree a j)
    (hone : ∀ α ∈ criticalSet P π, IsIrreducible e α → ∀ β ∈ criticalSet P π, IsIrreducible e β →
      ∀ A, IsFlowLine P π α β A → HasIndexOne P π A → ∀ i j : ZMod 8,
        IsGrade P π α i → IsGrade P π β j → i = j + 1) (j : ZMod 8) :
    (degreePart d (j + 1)).map (differential d) ≤ degreePart d j := by
  refine map_differential_degreePart_le d (fun a b hab j ha => ?_) j
  obtain ⟨O, hO⟩ := hab
  obtain ⟨⟨A, g⟩, ⟨hg, hA, hidx⟩, -⟩ := mem_trajectoryOrbits_iff.1 hO
  obtain ⟨Ba, hBa, hBa'⟩ := (d.representative a).2
  obtain ⟨Bb, hBb, hBb'⟩ := exists_point_gaugeTransform _ _ d b hg
  obtain ⟨i, hi⟩ := hdeg b
  have h := hone _ Ba.2.1 Ba.2.2 _ Bb.2.1 Bb.2.2 A
    (by rw [hBa, hBb]; exact hA) hidx _ _
    (isGrade_degree _ _ ha Ba hBa') (isGrade_degree _ _ hi Bb hBb')
  exact add_right_cancel h ▸ hi

end FarTopology.InstantonClosed

end
