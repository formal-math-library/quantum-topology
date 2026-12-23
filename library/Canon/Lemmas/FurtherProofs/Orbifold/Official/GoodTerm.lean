/-
Good slice terms and good perturbations of a bifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebGradientPlane
import Canon.Lemmas.FurtherProofs.Orbifold.Good.NearTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TrajectoryOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OntoAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Regular

/-!
# Good slice terms on a marked bundle

Let the gradient of a perturbation on a marked bundle over a bifold be that of a slice term with
non-degenerate critical connections and regular instantons of small index.  Then the perturbation is
good on this bundle.

## Main result

* `FurtherProofs.Orbifold.Official.isNondegenerate_and_regularUpTo`
-/

open scoped Manifold ContDiff NNReal
open Module InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {K U w : Set M} {A : BifoldAtlas 3 I M K} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (K ∪ w))} (hB : P.IsConnection B)
  {S : SliceTerm (quaternionBundle g ho hA hB)}

/-- **Good slice terms** make a perturbation good on a marked bundle. -/
theorem isNondegenerate_and_regularUpTo [SecondCountableTopology (Bifold A)]
    (hS : IsTermOf g ho hA π L hB S) (hS' : S.IsRegular) {C : ℝ≥0}
    (hC : (quaternionBundle g ho hA hB).cylinder.imaginaryForms.IsEmbedded C) {k : ℤ}
    (h : ∀ D ∈ S.smallInstantons hC k, S.IsRegularWith ∅ D) {α : FrameOneForm A}
    (hα : α ∈ criticalForms g π L) : IsNondegenerate g π L α ∧
      ∀ β ∈ criticalForms g π L, ∀ D, IsFlowLine g π L α β D →
        RegularUpTo k (HasIndex g π L D) (IsRegular g π L D) := by
  have he {γ : FrameOneForm A} (hγ : P.IsConnection γ) :
      B + ofForm g hA P (toForm g hA (γ - B)) = γ := by
    rw [ofForm_toForm g hA (isOneForm_sub hγ hB), add_sub_cancel]
  refine ⟨?_, fun β hβ D hD d hd hi => ?_⟩
  · rw [← he hα.1]
    exact isNondegenerate_add_ofForm g ho hA hB hS hS'
      ((isCritical_toForm_iff g ho hA hB hS hα.1).2 hα)
  · rcases isEmpty_or_nonempty (Bifold A) with hM | hM
    · exact fun v hv => ⟨v, hv, fun _ i => hM.elim (A.chart i 0)⟩
    have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    have h1 := isTrajectory_of_isFlowLine g ho hA hB hS hα.1 hβ.1 hD
    have ha := h1.isInstanton.isConnection
    have hb := h1.exists_norm_le hE
    have h2 := realises_of_isTrajectory g ho hA hB hS h1 hS' ha hb hC
    simp only [he (hD.1 _)] at h2
    have h3 := h1.isFredholm_sliceDeriv hE hS' ha hb hC
    refine (isRegular_iff_surjective h2 h3).2 ((h _ ⟨h1.isInstanton, hb, ?_⟩).surjective_sliceDeriv
      ha hb hC h3)
    exact (hasIndex_unique_of_isConnection g π L hD.1 (hasIndex_of_realises h2 h3) hi).trans_le hd

end FurtherProofs.Orbifold.Official
