/-
The linearised equation is onto at the solutions over a cylinder if all trajectories are regular.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ConjugatedEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ExactLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakComposites
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.GainingPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.OfSolution
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Cylinder

/-!
# Regular solutions over a cylinder

Let all trajectories between critical connections of a three-orbifold be regular.  Then the
linearised equation of anti-self-duality is onto at every solution over the cylinder, because such a
solution is a trajectory after a gauge transformation.  The same holds at the solutions with `k + 1`
square integrable derivatives, between the Sobolev spaces of the orders `k + 1` and `k`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_sub_mem_decayingForms`: solutions tend
  exponentially to their limits after a gauge transformation.
* `FurtherProofs.Orbifold.SliceDatum.surjective_operator_of_isSolutionOn`: smooth solutions.
* `FurtherProofs.Orbifold.SliceDatum.exists_gaugedDeriv_eq`: **solutions of Sobolev class.**
-/

open scoped Manifold Quaternion ENNReal NNReal Topology
open Set MeasureTheory Module Filter
open FurtherProofs.InstantonKnot (ImaginaryForm pathForm toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B c : M → FormSpace} [I.Boundaryless]
  [T2Space M]

/-- The linearised equation at a gauge transform. -/
private theorem surjective_fieldOperator {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (P : Family F Λ) (l : Λ) (hA : F.theory.IsField A)
    (hB : F.theory.IsField B) (h : F.IsGaugeEquivalent A B)
    (hs : Function.Surjective ((P.problem fun _ _ => ()).fieldOperator (l, A))) :
    Function.Surjective ((P.problem fun _ _ => ()).fieldOperator (l, B)) := fun y => by
  obtain ⟨g, rfl⟩ := QuaternionBundle.exists_boundedGaugeGroup hA hB h
  have h1 : (fun x => ((g⁻¹).1.1 x)⁻¹) = g.1.1 := funext fun x => inv_inv _
  obtain ⟨x, hx⟩ := hs ((QuaternionBundle.conjugateLp (g⁻¹).1).symm y)
  have h2 := P.fieldOperator_gaugeTransform g⁻¹ (l, A) x
  rw [h1, hx] at h2
  exact ⟨_, h2.trans ((QuaternionBundle.conjugateLp (g⁻¹).1).apply_symm_apply y)⟩

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} [J'.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J'}
  {ε : κ → ℝ} {W : F.Ends N ε} {b : ∀ k, {b // (N k).term.IsCritical b}}

namespace QuaternionBundle.Ends

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [J'.Boundaryless] in
/-- Connections which are constant far out, with the same limits. -/
theorem sub_mem_decayingForms (hA : A ∈ W.constant b) (hB : B ∈ W.constant b) :
    A - B ∈ W.decayingForms := by
  refine ⟨hA.1.sub hB.1, exists_orderSize_le_exp_of_hasCompactSupport W (hA.1.1.sub hB.1.1) ?_⟩
  obtain ⟨-, R, h⟩ := hA
  obtain ⟨-, R', h'⟩ := hB
  refine .intro (W.isEndSystem.isCompact_le (max (max R R') 0)) fun x hx => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ : (R < W.time x ∧ R' < W.time x) ∧ 0 < W.time x := by
    simpa only [max_lt_iff] using not_le.1 (show ¬W.time x ≤ _ from hx)
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h3
  rw [W.isEndSystem.apply_map k p hp] at h1 h2
  exact sub_eq_zero.2 ((h k p.1 p.2 h1).trans (h' k p.1 p.2 h2).symm)

/-- **Solutions near critical connections** differ from a connection with these limits by a form
which decays exponentially, after a gauge transformation. -/
theorem exists_sub_mem_decayingForms [∀ k, ConnectedSpace (N k).Slice]
    (hN : ∀ k, (N k).term.IsRegular) (hA : A ∈ W.constant b) (hc : F.IsConnection c)
    (hb : c ∈ W.near b) (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter c R) : ∃ g ∈ F.gaugeGroup,
      F.theory.IsField (F.gaugeTransform g c) ∧ F.gaugeTransform g c - A ∈ W.decayingForms := by
  obtain ⟨g, hg, B, hB, hBb, hd⟩ := W.exists_orderSize_sub_le_exp_of_mem_near hN hc hb h
  have hd' : F.gaugeTransform g c - A ∈ W.decayingForms := by
    rw [← sub_add_sub_cancel _ B]
    exact add_mem ⟨(hc.gaugeTransform hg).sub hB, hd⟩ (sub_mem_decayingForms ⟨hB, 1, hBb⟩ hA)
  obtain ⟨h1, δ, hδ, h2⟩ := id hd'
  obtain ⟨-, D, hD⟩ := exists_norm_le_of_exp h1.1 hδ (h2 1).choose_spec
  obtain ⟨K, hK⟩ := (isField_of_mem_constant hA).2
  exact ⟨g, hg, ⟨hc.gaugeTransform hg, D + K, fun x => (norm_le_norm_sub_add _ (A x)).trans
    (add_le_add (hD x) (hK x))⟩, hd'⟩

end QuaternionBundle.Ends

end

namespace SliceDatum

variable {N : SliceDatum (𝓡 3)} {A c : ℝ × N.Slice → FormSpace} [ConnectedSpace N.Slice]
  {X Y : {B // N.term.IsCritical B}} {b : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Regular solutions**: the linearised equation is onto at every solution over the cylinder if
all trajectories are regular. -/
theorem surjective_operator_of_isSolutionOn (hN : N.term.IsRegular)
    (hr : ∀ X Y a (h : N.term.IsTrajectory X Y a),
      N.term.IsOntoAlong h.isFlowLine.isConnectionPath) (hc : N.term.IsSolutionOn univ c)
    (hcb : N.bundle.cylinder.theory.IsField c) {s : N.CriticalClass}
    (hX : c ∈ N.cylinder.withLimits (limits ⟦X⟧ s)) : Function.Surjective (N.operator c) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have : SecondCountableTopology N.Slice :=
    OrbifoldSpace.secondCountableTopology_quotient (𝓡 3) N.Slice
  obtain ⟨Y, a, -, ha, hca⟩ := exists_isTrajectory hE hN hc X hX
  have hA := isField_pathForm hE ha
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have h1 : Function.Surjective (N.operator (pathForm a)) := by
    rw [operator_eq hA (N.bundle.cylinder.imaginaryForms.isEmbedded hC₀)]
    exact (ha.isOntoAlong_iff_surjective hE hN hA.2 _).1 (hr _ _ _ ha)
  exact surjective_fieldOperator (N.family Unit) () hA hcb hca.symm h1

/-- **The linearised equation at solutions of Sobolev class** over the cylinder is onto between the
Sobolev spaces of the orders `k + 1` and `k` if all trajectories are regular. -/
theorem exists_gaugedDeriv_eq (hN : N.term.IsRegular)
    (hr : ∀ X Y a (h : N.term.IsTrajectory X Y a),
      N.term.IsOntoAlong h.isFlowLine.isConnectionPath)
    (hb : N.bundle.IsConnectionPath b) {R : ℝ} (hX : ∀ t ≤ -R, b t = X.1)
    (hY : ∀ t, R ≤ t → b t = Y.1) (hK : ∃ K, ∀ p, ‖pathForm b p‖ ≤ K) {C : ℝ≥0}
    (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C) (hc : N.term.IsSolutionOn univ c)
    (hXY : c ∈ N.cylinder.near fun | .inl _ => X | .inr _ => Y) {k : ℕ} (hk : 2 ≤ k)
    {J : N.bundle.cylinder.imaginaryForms.jets}
    (hJ : J ∈ limitSpace N.cylinder.formJet (N.cylinder.formSize (k + 1))) {u : ℝ × N.Slice → ℍ[ℝ]}
    (hu : N.bundle.cylinder.IsWeakGauge
      (pathForm b + fun p => toForm (N.bundle.cylinder.imaginaryForms.jetValue J p)) c u)
    {y : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}
    (hy : y ∈ limitSpace N.cylinder.valueClass (N.cylinder.valueSize k)) :
    ∃ K ∈ limitSpace N.cylinder.formJet (N.cylinder.formSize (k + 1)),
      N.perturbation.gaugedDeriv hb.isConnection_pathForm hK hC J K = y := by
  have : ∀ k : Fin 1 ⊕ Fin 1, ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k).Slice := by
    rintro (k | k) <;> assumption
  have hN' (k : Fin 1 ⊕ Fin 1) : (Sum.elim (fun _ => N) (fun _ => N) k).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have hbc : pathForm b ∈ N.cylinder.constant fun | .inl _ => X | .inr _ => Y :=
    pathForm_mem_constant hb hX hY
  have hs (k : Fin 1 ⊕ Fin 1) : ∃ R, (N.cylinder.toEnd k).IsSolutionAfter c R := by
    rcases k with k | k
    · exact ⟨0, fun t y _ i => hc.selfDualCurvature_add _ (mem_univ _) y i⟩
    · exact ⟨0, fun t y _ i => hc.selfDualCurvature_add _ (mem_univ _) y i⟩
  have h0 := QuaternionBundle.Ends.exists_sub_mem_decayingForms (W := N.cylinder) hN' hbc
    hc.isConnection hXY hs
  obtain ⟨g, hg, hcg, hd⟩ := h0
  have hcf := QuaternionBundle.Ends.isField_of_mem_near (W := N.cylinder) hc.isConnection hXY
  have hlim : c ∈ N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧) := by
    convert N.cylinder.near_subset _ hXY using 3 with k
    rcases k with k | k <;> rfl
  have h1 : Function.Surjective (N.operator (N.bundle.cylinder.gaugeTransform g c)) :=
    surjective_fieldOperator (N.family Unit) () hcf hcg ⟨g, hg, rfl⟩
      (surjective_operator_of_isSolutionOn hN hr hc hcf hlim)
  have h2 := isGaining_operator hN hcg hb hX hY hd
  have hd₀ : pathForm b - pathForm b ∈ N.cylinder.decayingForms := by
    rw [sub_self]
    exact zero_mem _
  have h3 := isGaining_operator hN ⟨hb.isConnection_pathForm, hK⟩ hb hX hY hd₀
  rw [operator_eq hcg hC] at h1 h2
  rw [operator_eq ⟨hb.isConnection_pathForm, hK⟩ hC] at h3
  obtain ⟨-, R₀, h4⟩ := hbc
  exact QuaternionBundle.Ends.exists_gaugedDeriv_eq (W := N.cylinder) (P := N.perturbation)
    N.bundle.toMetricBundle.cylinder_values hb.isConnection_pathForm
    (QuaternionBundle.Ends.exists_orderSize_le_of_sub_mem hb.isConnection_pathForm h4 hd₀) hK hC h3
      hcg.1 hcg.2 h2 h1
    hd hk hJ (hu.trans (QuaternionBundle.isWeakGauge_gaugeTransform hg)) hy

end SliceDatum

end FurtherProofs.Orbifold
