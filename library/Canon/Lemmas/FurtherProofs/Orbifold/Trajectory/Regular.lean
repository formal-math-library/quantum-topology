/-
Solutions on a cylinder are regular if the trajectories are.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.OfSolution

/-!
# Regular trajectories

A solution on a cylinder with non-degenerate limits is a trajectory after a gauge transformation.
So it is regular if the linearised equation is onto along the trajectory.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.exists_norm_le`: trajectories are bounded.
* `FurtherProofs.Orbifold.SliceDatum.isRegularTo`: **regular solutions** on a cylinder.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal Topology
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm)

open FurtherProofs.InstantonKnot (norm_pathForm pathForm)

open OrbifoldSpace

/-- Without parameters and conditions only the equation matters. -/
private theorem index_eq_of_fst {X Y Λ Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [Subsingleton Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [Subsingleton Φ]
    {L : Λ × X →L[ℝ] Y × Φ} (hL : L.IsFredholm) (e : (Λ × X) ≃L[ℝ] Λ × X)
    (f : (Y × Φ) ≃L[ℝ] Y × Φ) {D : X →L[ℝ] Y} (h : ∀ x, (f (L (e (0, x)))).1 = D x) :
    D.toLinearMap.index = L.toLinearMap.index ∧ (Surjective D → Surjective L) := by
  let _ : Unique Λ := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  let _ : Unique Φ := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  set e' := (ContinuousLinearEquiv.uniqueProd ℝ X Λ).symm.trans e
  set f' := f.trans (ContinuousLinearEquiv.prodUnique ℝ Y Φ)
  have hD : D = (f' : Y × Φ →L[ℝ] Y) ∘L L ∘L (e' : X →L[ℝ] Λ × X) :=
    ContinuousLinearMap.ext fun x => by
      rw [← h, Subsingleton.elim (0 : Λ) default]
      rfl
  refine ⟨hD ▸ (FloerAnalysis.isFredholm_equiv_comp hL e' f').2, fun hs y => ?_⟩
  obtain ⟨x, hx⟩ := hs (f' y)
  rw [hD] at hx
  exact ⟨e' x, f'.injective hx⟩

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [Subsingleton Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [Subsingleton Φ]

omit [SigmaCompactSpace M] in
/-- **Without parameters and conditions** the linearised problem at a connection is onto if the
linearised equation is onto at a gauge equivalent one. -/
private theorem surjective_of_isGaugeEquivalent {P : Family F Λ} {c : Λ → (M → FormSpace) → Φ}
    {l : Λ} {A B : M → FormSpace} (hA : F.theory.IsField A) (hB : F.theory.IsField B)
    (h : F.IsGaugeEquivalent A B)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l, A) L) (hF : L.IsFredholm) {k : ℤ}
    (hk : L.toLinearMap.index ≤ k) {Q : Perturbation F} (hl : ∀ x, (P.metric l).toFun x = 1)
    (hQ : Q.toFun = P.term l) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    (hs : (Q.sliceDeriv hB.1 hB.2 hC 0).toLinearMap.index ≤ k →
      Surjective (Q.sliceDeriv hB.1 hB.2 hC 0)) : Surjective L := by
  obtain ⟨g, rfl⟩ := QuaternionBundle.exists_boundedGaugeGroup hA hB h
  have h1 := hL.gaugeTransform (P.isGaugeInvariant_problem
    (F.theory.isCondition_of_subsingleton c)) hA g⁻¹
  rw [show (fun x => ((g⁻¹).1.1 x)⁻¹) = g.1.1 from funext fun x => inv_inv _] at h1
  obtain ⟨h2, h3⟩ := index_eq_of_fst hF (Problem.conjugateVariation Λ g⁻¹).symm
    (Problem.conjugateValue Φ (g⁻¹).1) (Family.linearization_apply_zero hl hQ hB.1 h1 hB.2 hC)
  exact h3 (hs (h2.trans_le hk))

end Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

/-- **Trajectories are bounded.** -/
theorem SliceTerm.IsTrajectory.exists_norm_le {N : Type*} [TopologicalSpace N]
    [OrbifoldSpace J N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
    {T : MetricFrame J N 3} {F : QuaternionBundle T} {S : SliceTerm F}
    {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : S.IsTrajectory X Y a) (hE : finrank ℝ E = 3) : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K := by
  obtain ⟨hX, -⟩ := h.exists_orderSize_left_le hE
  obtain ⟨δ, hδ, h1⟩ := h.exists_orderSize_sub_left_le hE
  obtain ⟨C, hC⟩ := h1 0
  obtain ⟨K, hK⟩ := (isCompact_range hX.1.1.continuous_norm).bddAbove
  refine ⟨C + K, fun p => ?_⟩
  have h2 : ‖a p.1 p.2 - X p.2‖ₑ ≤ C := (hC p).trans (mul_le_of_le_one_right zero_le (by
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    positivity))
  have h3 : ‖a p.1 p.2 - X p.2‖ ≤ C := by
    rwa [enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm] at h2
  rw [norm_pathForm]
  exact (norm_le_norm_sub_add _ (X p.2)).trans (add_le_add h3 (hK ⟨p.2, rfl⟩))

/-- **Solutions on a cylinder are regular** up to the dimension `k`, if the linearised equation is
onto along the trajectories of index at most `k`. -/
theorem SliceDatum.isRegularTo {N : SliceDatum J} [ConnectedSpace N.Slice] (hE : finrank ℝ E = 3)
    (hN : N.term.IsRegular) {k : ℤ} (h : ∀ {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}, N.term.IsTrajectory X Y a →
        ∀ (hA : N.bundle.cylinder.IsConnection (pathForm a)) (hb : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K)
          {C : ℝ≥0} (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C),
          (N.perturbation.sliceDeriv hA hb hC 0).toLinearMap.index ≤ k →
            Surjective (N.perturbation.sliceDeriv hA hb hC 0))
    (x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass) :
    ((N.family Unit).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} k := by
  rintro ⟨l, A⟩ ⟨hs, hx⟩ L hL hF hk
  have hA := hs.isField.1
  have hA' : N.term.IsSolutionOn univ A := ⟨hA, fun t _ y i =>
    (equation_family_eq_zero_iff hA l (t, y)).1 (congrFun hs.equation_eq_zero _) i⟩
  obtain ⟨X, hX⟩ := Quotient.exists_rep (x (.inl 0))
  have hx' : x = limits ⟦X⟧ (x (.inr 0)) := funext fun i => by
    rcases i with i | i <;> rw [Subsingleton.elim i 0]
    exacts [hX.symm, rfl]
  obtain ⟨Y, a, -, ht, hg⟩ := exists_isTrajectory hE hN hA' X
    (show A ∈ N.cylinder.withLimits (limits ⟦X⟧ (x (.inr 0))) from hx' ▸ hx)
  have hf := ht.isFlowLine.isConnectionPath.isConnection_pathForm
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  exact surjective_of_isGaugeEquivalent hs.isField ⟨hf, ht.exists_norm_le hE⟩ hg hL hF hk
    (fun _ => rfl) (N.perturbation.family_term l).symm
      (N.bundle.cylinder.imaginaryForms.isEmbedded hC₀) (h ht hf _ _)

end FurtherProofs.Orbifold
