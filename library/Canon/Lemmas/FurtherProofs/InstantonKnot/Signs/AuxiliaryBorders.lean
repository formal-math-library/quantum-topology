/-
Auxiliary borders of trajectories in the instanton complex exist.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TangentVectors
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OfficialSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TrajectoryOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldCorners
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.ComplexFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TrajectoryOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Operator

/-!
# Auxiliary borders

In the instanton complex the sign of a trajectory compares two framings.  One frames its linearised
equation by equations which are positive on a basis of the solutions.  The other is a complex
framing of the complex linear operators along the trajectory.  Both exist.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.exists_isComplexFraming`: the complex framing.
* `FurtherProofs.InstantonKnot.FloerSlice.exists_isFraming_isPositiveOn`: the framing which is
  positive on the solutions.
-/

open MeasureTheory Module Set InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime
open scoped Manifold ContDiff NNReal Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {B : FrameOneForm A} (hB : P.IsConnection B) {w : Set M} {π : InstantonWeb.Perturbation A univ w}
  {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}
  (hS : IsTermOf g ho hA π L hB S) {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsTrajectory X Y a) [Nonempty M]

include hS h

/-- **The complex linear operators along a trajectory** have complex framings. -/
theorem exists_isComplexFraming : ∃ b, IsComplexFraming P
    (pathOperator ξ π L (fun t => B + ofForm (I := I) g ho hA P (a t)) fun _ => 1)
    (fun u t => ξ.pairI (u t)) b := by
  obtain ⟨⟨K, hK⟩, hJ⟩ := exists_isSlidingFamily_of_isTrajectory ho hA ξ hB hS h
    (fun q => isConnection_add_ofForm g ho hA hB (h.isConnection_withEnds q))
    fun q => toForm_ofForm_add g ho hA hB (h.isConnection_withEnds q)
  have h1 := hK.exists_isComplexFraming ξ hJ
  rw [switchedOperator_bot_zero] at h1
  exact h1

variable [SecondCountableTopology M] (hS' : S.IsRegular) {C : ℝ≥0}
  (ha : (quaternionBundle (I := I) g ho hA hB).cylinder.IsConnection (pathForm a))
  (hb : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K)
  (hC : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsEmbedded C) {k : ℕ}
  {R : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 (frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume ×
      (Fin k → ℝ)} (hR : corner R = S.line.sliceDeriv ha hb hC 0)
  {J : Fin k → (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.jets}
  {v : Fin k → ℝ × M → ImaginaryForm 4}
  (hJ : ∀ j, (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsJet (J j).1 (v j))
  (hJ0 : ∀ j, (R (J j, 0)).1 = 0)

include hS' hR hJ hJ0

/-- **The linearised equation along a trajectory** has a framing without unknowns which is positive
on given solutions, if equations which are positive there make it invertible over the cylinder. -/
theorem exists_isFraming_isPositiveOn (hR' : R.IsInvertible)
    (hdet : 0 < (Matrix.of fun i j => (R (J j, 0)).2 i).det) :
    (∀ j, pairPath (I := I) g ho hA P (fun p => InstantonKnot.toForm (v j p)) ∈ cylinderSections P ∧
      pathOperator ξ π L (fun t => B + ofForm (I := I) g ho hA P (a t)) (fun _ => 0)
        (pairPath (I := I) g ho hA P fun p => InstantonKnot.toForm (v j p)) = 0) ∧
    ∃ b, b.m = 0 ∧ IsFraming P
        (pathOperator ξ π L (fun t => B + ofForm (I := I) g ho hA P (a t)) fun _ => 0) b ∧
      MonopoleFloer.IsPositiveOn b fun j =>
        pairPath (I := I) g ho hA P fun p => InstantonKnot.toForm (v j p) := by
  obtain ⟨c, d, h₀⟩ := QuaternionBundle.exists_isDirac_hessian
    (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1
  have hT := isDirac_neg h₀
  let D := switchedOperator ξ π L fun q => B + ofForm (I := I) g ho hA P (withEnds X Y a q)
  have e : D ⊤ 0 = pathOperator ξ π L (fun t => B + ofForm (I := I) g ho hA P (a t)) fun _ => 0 :=
    switchedOperator_top_zero ..
  obtain ⟨K, hK, hK'⟩ := exists_isSlidingTerm ho hA ξ hB hT h
  have hD := isPathOperator_switchedOperator ho hA ξ hB hT h hS
    (fun q => isConnection_add_ofForm g ho hA hB (h.isConnection_withEnds q))
    fun q => toForm_ofForm_add g ho hA hB (h.isConnection_withEnds q)
  have h0 : IsSlidingFamily (I := I) g ho hA hB K D := ⟨hT.solvableOperator, _, _, hK, hK', hD⟩
  have h1 : (decayingSpaces g ho hA hB).Realises (D ⊤ 0) (corner R) := by
    rw [hR, e, funext (pathOperator_eq_restrictPair g ξ π L _)]
    exact realises_of_isTrajectory g ho hA hB hS h hS' ha hb hC
  choose u hu hu' hu0 using fun j => exists_eq_pairPath g ho hA hB h1 (J := J j) (hJ0 j) (hJ j)
  simp only [← hu', ← e]
  obtain ⟨b, h2, h3, h4⟩ := h.exists_isFraming_isPositiveOn hT hK
    (isPathSpace_weightedSections g ho hA hB hT) hD (Q₀ := testForms A)
    (fun q hq => isLinearMap_testForms hq) (fun u hu => eq_zero_of_testForms hu) hS'
    (h.exists_orderSize_left_le (by simp)).1 (h.exists_orderSize_right_le (by simp)).1
    (isPathSpace_cylinderSections g ho hA hB hT)
    (fun u hu => mem_weightedSections_of_mem_cylinderSections hu) rfl h1 hR' hu hJ0 hdet
    fun c q hq => Submodule.smul_mem _ c hq
  exact ⟨fun j => ⟨(u j).2, hu0 j⟩, b, h3, (h0.isFraming_iff ⊤ 0).2
    ⟨⟨fun j => (Fin.cast h3 j).elim0, h2.2.1⟩, h2⟩, h4⟩

end Official

namespace FloerSlice

variable {N : FloerSlice} {X Y : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.datum.term.IsTrajectory X Y a)

include h

/-- **A complex framing** of the complex linear operators along a trajectory exists. -/
theorem exists_isComplexFraming : ∃ c, IsComplexFraming N.reference.bundle
    (pathOperator N.orientation.field N.data.perturbation N.reference.spin
      (fun r => N.connection (a r)) fun _ => 1) (fun u t => N.orientation.field.pairI (u t)) c := by
  have : Nonempty N.Space := inferInstanceAs (Nonempty N.datum.Slice)
  let := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  have h' : SliceTerm.IsTrajectory (F := N.bundle) N.exists_term.choose X Y a := h
  exact Official.exists_isComplexFraming N.data.isOriented (fun i => (N.data.isPositive i).1)
    N.orientation.field N.reference.isConnection N.exists_term.choose_spec.2 h'

/-- **A framing of the linearised equation** of a trajectory which is positive on given solutions
exists, if equations which are positive on these solutions make it invertible over the cylinder. -/
theorem exists_isFraming_isPositiveOn {k : ℕ} {b : Fin k → ℝ × N.datum.Slice → ImaginaryForm 4}
    {J : Fin k → N.datum.bundle.cylinder.imaginaryForms.jets}
    (hJ : ∀ j, N.datum.bundle.cylinder.imaginaryForms.IsJet (J j).1 (b j))
    {S : N.datum.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.datum.frame.cylinder.volume × (Fin k → ℝ)}
    (hS : corner S = ((N.datum.family Unit).problem fun _ _ => ()).fieldOperator ((), pathForm a))
    (hS' : S.IsInvertible) (hSJ : ∀ j, (S (J j, 0)).1 = 0)
    (hdet : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det) :
    (∀ j, N.pairPath (fun p => toForm (b j p)) ∈ cylinderSections N.reference.bundle ∧
      pathOperator N.orientation.field N.data.perturbation N.reference.spin
        (fun r => N.connection (a r)) (fun _ => 0) (N.pairPath fun p => toForm (b j p)) = 0) ∧
    ∃ e, e.m = 0 ∧ IsFraming N.reference.bundle (pathOperator N.orientation.field
        N.data.perturbation N.reference.spin (fun r => N.connection (a r)) fun _ => 0) e ∧
      MonopoleFloer.IsPositiveOn e fun j => N.pairPath fun p => toForm (b j p) := by
  have : Nonempty N.Space := inferInstanceAs (Nonempty N.datum.Slice)
  have : SecondCountableTopology N.Space := inferInstanceAs (SecondCountableTopology N.datum.Slice)
  let := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  have h' : SliceTerm.IsTrajectory (F := N.bundle) N.exists_term.choose X Y a := h
  have hf := (N.datum.family Unit).isField_of_isInvertible hS hS'
  obtain ⟨C₀, hC₀⟩ := N.datum.frame.exists_isSobolevPiece_cylinder
  have hC := N.datum.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  exact Official.exists_isFraming_isPositiveOn N.data.isOriented (fun i => (N.data.isPositive i).1)
    N.orientation.field N.reference.isConnection N.exists_term.choose_spec.2 h' N.isRegular hf.1
    hf.2 hC (hS.trans (SliceDatum.operator_eq hf hC)) hJ hSJ hS' hdet

end FloerSlice

end FurtherProofs.InstantonKnot
