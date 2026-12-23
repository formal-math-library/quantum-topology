/-
The dimensions at connections with non-degenerate limits over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Number
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.LocalTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.NearOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FarOut
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.OtherMetrics

/-!
# Dimensions over orbifolds

Let a connection on a four-orbifold with cylindrical ends have non-degenerate limits.  Then the
linearised problem of a family of perturbations is a Fredholm operator there.  Its index is the same
for all connections in one class: it is that of the linearised equation at a connection which is
constant far out, plus the number of parameters and minus the number of conditions.

## Main results

* `FurtherProofs.Orbifold.Problem.HasDimension.of_isGaugeEquivalent`: gauge transforms have
  the same dimension.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.hasDimension`: the dimension.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm isFredholm_of_fst_comp_inr toForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] {T : MetricFrame I X 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {κ : Type*}
  [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {x : ∀ k, (N k).CriticalClass}
  {A A₀ : X → FormSpace} {R : ℝ}

omit [I.Boundaryless] [J.Boundaryless] in
/-- A connection which is constant far out is bounded. -/
theorem IsEndSystem.exists_norm_le_of_isConnection {τ : X → ℝ} {Φ : κ → F.End J}
    (h : IsEndSystem τ fun k => (Φ k).toEnd) (hA : F.IsConnection A)
    {b : ∀ k, (Φ k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : ∀ k, (Φ k).bundle.IsConnection (b k))
    (hAb : ∀ k t y, R < (Φ k).toEnd.sign * t → A ((Φ k).toEnd.map (t, y)) = liftForm (b k y)) :
    ∃ K, ∀ x, ‖A x‖ ≤ K := by
  choose C hC using fun k => (isCompact_range (hb k).1.continuous_norm).bddAbove
  obtain ⟨C', hC'⟩ := (finite_range C).bddAbove
  obtain ⟨D, hD⟩ := (h.isCompact_le (max R 0)).exists_bound_of_continuousOn
    hA.1.continuous_norm.continuousOn
  refine ⟨max C' D, fun y => ?_⟩
  by_cases hy : τ y ≤ max R 0
  · exact ((norm_norm (A y)).symm.trans_le (hD y hy)).trans (le_max_right _ _)
  · obtain ⟨hyR, hy0⟩ := max_lt_iff.1 (not_le.1 hy)
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hy0
    rw [h.apply_map k p hp] at hyR
    have h1 : ‖liftForm (b k p.2)‖ = ‖b k p.2‖ := by
      simp [liftForm, InstantonKnot.liftForm, PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
    exact ((congrArg norm (hAb k p.1 p.2 hyR)).trans h1).trans_le
      ((hC k ⟨p.2, rfl⟩).trans ((hC' ⟨k, rfl⟩).trans (le_max_left _ _)))

omit [I.Boundaryless] in
/-- The same for connections with critical limits. -/
theorem QuaternionBundle.Ends.exists_norm_le (hA : F.IsConnection A)
    (h : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R) : ∃ K, ∀ x, ‖A x‖ ≤ K := by
  choose B _ hB using h
  exact W.isEndSystem.exists_norm_le_of_isConnection (Φ := W.toEnd) hA (fun k => (B k).2.1) hB

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- **Gauge transforms have the same dimension.** -/
theorem Problem.HasDimension.of_isGaugeEquivalent {P : Problem F.theory Λ Φ}
    (hP : P.IsGaugeInvariant) {l : Λ} {A B : X → FormSpace} (hA : F.theory.IsField A)
    (hB : F.theory.IsField B) (h : F.IsGaugeEquivalent A B) {d : ℤ} (hd : P.HasDimension (l, A) d) :
    P.HasDimension (l, B) d := by
  obtain ⟨g, rfl⟩ := QuaternionBundle.exists_boundedGaugeGroup hA hB h
  obtain ⟨L, hL, hi, rfl⟩ := hd
  have h1 := hL.gaugeTransform hP hA g⁻¹
  have h2 : (fun x => ((g⁻¹).1.1 x)⁻¹) = g.1.1 := funext fun x => inv_inv _
  rw [h2] at h1
  obtain ⟨h3, h4⟩ := FloerAnalysis.isFredholm_equiv_comp hi (conjugateVariation Λ g⁻¹).symm
    (conjugateValue Φ (g⁻¹).1)
  exact ⟨_, h1, h3, h4⟩

variable {P : Family F Λ} {C : ℝ≥0}

namespace QuaternionBundle.Ends

variable (hW : P.IsAdapted W) (hN : ∀ k, (N k).term.IsRegular) (hA₀ : F.IsConnection A₀)
  (h : ∀ k, (W.toEnd k).IsConstantAfter A₀ (x k) R)
include hW hN h

/-- **The linearised equation** at a connection near one that is constant far out. -/
theorem isFredholm_sliceDeriv (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hb₀ : ∃ K, ∀ x, ‖A₀ x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) (h' : T.IsNear A A₀) :
    (P.fixedTerm.sliceDeriv hA hb hC 0).IsFredholm ∧
      (P.fixedTerm.sliceDeriv hA hb hC 0).toLinearMap.index =
        (P.fixedTerm.sliceDeriv hA₀ hb₀ hC 0).toLinearMap.index := by
  obtain ⟨R', hR'⟩ := hW
  choose B _ hB using h
  have h1 := W.isEndSystem.isFredholm_sliceDeriv (Φ := W.toEnd) (P := P.fixedTerm)
    (R := max 1 (max R R')) (lt_max_of_lt_left one_pos)
    (fun k A hA t y ht =>
      hR' k A hA t y (((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht))
    hA₀ hC (b := fun k => (B k).1) (fun k => (B k).2.1) hb₀
    (fun k t y ht => hB k t y (((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht))
    fun k v hv => hN k _ (B k).2 v hv
  have h2 := FloerAnalysis.isFredholm_add_compact h1 (Perturbation.isCompactOperator_sliceDeriv_sub
    (P := P.fixedTerm) hA₀ hA hb₀ hb hC h'.memLp_four)
  rwa [add_sub_cancel] at h2

omit hN h [Finite κ] in
/-- The derivative of the perturbation is a term of lower order. -/
private theorem isLowerTerm_jetDeriv (hA : F.IsConnection A) (hC : F.imaginaryForms.IsEmbedded C) :
    F.imaginaryForms.IsLowerTerm (P.fixedTerm.jetDeriv hA hC 0) := by
  obtain ⟨R, hR⟩ := hW
  have h1 := W.isEndSystem.isLayered_valueDeriv (Φ := W.toEnd) (P := P.fixedTerm) (R := max 1 R)
    (lt_max_of_lt_left one_pos)
    (fun k A hA t y ht => hR k A hA t y ((le_max_right _ _).trans_lt ht)) hA hC
  have h2 := F.imaginaryForms.isLowerTerm_comp_jetValue W.isEndSystem.contMDiff
    W.isEndSystem.isCompact_le h1
  rwa [show P.fixedTerm.valueDeriv hA hC ∘L F.imaginaryForms.jetValue =
    P.fixedTerm.jetDeriv hA hC 0 from
      ContinuousLinearMap.ext (Perturbation.valueDeriv_jetValue hA hC)] at h2

/-- The linearised equation for the metric and the perturbation of one parameter. -/
private theorem isFredholm_fieldOperator (hA : F.theory.IsField A) (hn : T.IsNear A A₀)
    (hb₀ : ∃ K, ∀ x, ‖A₀ x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) {l : Λ}
    (hl : ∀ x, IsStraight ((P.metric l).toFun x))
    {D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} {Q R : Perturbation F}
    (hR : R.HasCompactDomain) (hd : ∀ a, Q.deriv A a = P.fixedTerm.deriv A a + R.deriv A a)
    (hD : ∀ (J : F.imaginaryForms.jets) (w : X → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
      ∀ᵐ x ∂T.volume, toForm (D J x) = (F.stretch (P.metric l)).deformation
        ((P.metric l).components A) ((P.metric l).components fun y => toForm (w y)) x +
          Q.deriv A (fun y => toForm (w y)) x) :
    D.IsFredholm ∧ D.toLinearMap.index =
      (P.fixedTerm.sliceDeriv hA₀ hb₀ hC 0).toLinearMap.index := by
  obtain ⟨h3, h4⟩ := W.isFredholm_sliceDeriv hW hN hA₀ h hA.1 hA.2 hb₀ hC hn
  have hRc := hR.isCompactOperator_jetDeriv hA.1 hC
  obtain ⟨h5, h6⟩ := FloerAnalysis.isFredholm_add_compact h3 hRc
  have h7 (Q : Perturbation F) : Q.sliceDeriv hA.1 hA.2 hC 0 =
      F.deformationOperator hA.1 hA.2 + Q.jetDeriv hA.1 hC 0 :=
    ContinuousLinearMap.ext fun J => by simp [Perturbation.sliceDeriv]
  have h8 := Perturbation.sliceDeriv_eq_add hd hA.1 hA.2 hC
  rw [← h8, h7] at h5 h6
  have h9 : F.imaginaryForms.IsLowerTerm (Q.jetDeriv hA.1 hC 0) := by
    rw [h7, h7, add_assoc] at h8
    rw [add_left_cancel h8]
    exact (W.isLowerTerm_jetDeriv hW hA.1 hC).add
      (MetricBundle.isLowerTerm_of_isCompactOperator hRc)
  obtain ⟨h10, h11⟩ := QuaternionBundle.isFredholm_index_eq_of_isStraight P.isCompact_core
    (fun x hx => P.metric_eq_one l hx) hl hA.1 hA.2 h9 (D := D) (fun J w hJ => by
      filter_upwards [hD J w hJ, Perturbation.toForm_valueDeriv (P := Q) hA.1 hC hJ] with x e1 e2
      rw [Perturbation.valueDeriv_jetValue] at e2
      exact e1.trans (congrArg (_ + ·) e2.symm)) h5
  exact ⟨h10, h11.trans (h6.trans h4)⟩

/-- **The dimension at a connection with non-degenerate limits**: the index of the linearised
equation at a connection of the same class which is constant far out, plus the number of parameters
and minus the number of conditions. -/
theorem hasDimension [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]
    (hb₀ : ∃ K, ∀ x, ‖A₀ x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) (hA : F.theory.IsField A)
    (hAA₀ : F.InClass A₀ A) {l : Λ} (hl : ∀ x, IsStraight ((P.metric l).toFun x))
    {c : Λ → (X → FormSpace) → Φ} (hc : F.theory.IsCondition c)
    (hL : ∃ L, (P.problem c).IsLinearization (l, A) L) :
    (P.problem c).HasDimension (l, A) ((P.fixedTerm.sliceDeriv hA₀ hb₀ hC 0).toLinearMap.index +
      finrank ℝ Λ - finrank ℝ Φ) := by
  obtain ⟨u, hu, hn⟩ := hAA₀
  have hA' : F.theory.IsField (F.gaugeTransform u A) := by
    obtain ⟨K, hK⟩ := hb₀
    obtain ⟨K', hK'⟩ := hn.exists_norm_le
    exact ⟨hA.1.gaugeTransform hu, K' + K, fun x =>
      (norm_le_norm_sub_add _ (A₀ x)).trans (add_le_add (hK' x) (hK x))⟩
  have hP := P.isGaugeInvariant_problem hc
  obtain ⟨L', hL'⟩ : ∃ L', (P.problem c).IsLinearization (l, F.gaugeTransform u A) L' := by
    obtain ⟨L, hL⟩ := hL
    obtain ⟨g, hg⟩ := QuaternionBundle.exists_boundedGaugeGroup hA hA' ⟨u, hu, rfl⟩
    have h1 := hL.gaugeTransform hP hA g⁻¹
    have h2 : (fun x => ((g⁻¹).1.1 x)⁻¹) = g.1.1 := funext fun x => inv_inv _
    rw [h2, hg] at h1
    exact ⟨_, h1⟩
  obtain ⟨Q, R, hQ, hR, hd⟩ := P.exists_perturbation l
  obtain ⟨h3, h4⟩ := isFredholm_fieldOperator W hW hN hA₀ h hA' hn hb₀ hC hl hR (hd _)
    (D := .fst ℝ _ Φ ∘L L' ∘L .inr ℝ Λ _)
      fun J w hJ => Family.toForm_linearization hQ hA'.1 hL' hJ
  obtain ⟨h5, h6⟩ := isFredholm_of_fst_comp_inr h3 fun _ => rfl
  rw [h4] at h6
  exact .of_isGaugeEquivalent hP hA' hA (.symm ⟨u, hu, rfl⟩) ⟨L', hL', h5, h6⟩

/-- The dimension at a connection for which the equation holds up to a square-integrable error. -/
theorem hasDimension_of_memLp [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]
    (hb₀ : ∃ K, ∀ x, ‖A₀ x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) (hA : F.theory.IsField A)
    (hAA₀ : F.InClass A₀ A) {l : Λ} (hl : ∀ x, IsStraight ((P.metric l).toFun x))
    {c : Λ → (X → FormSpace) → Φ} (hc : F.theory.IsCondition c)
    (h' : MemLp ((P.problem c).equation (l, A)) 2 T.volume) :
    (P.problem c).HasDimension (l, A) ((P.fixedTerm.sliceDeriv hA₀ hb₀ hC 0).toLinearMap.index +
      finrank ℝ Λ - finrank ℝ Φ) := by
  obtain ⟨S, hS, hS'⟩ := P.exists_isSliceMap (z := (l, A)) hc hA h' hC
  have h1 := Family.isLinearization (z := (l, A)) hA hS' (hS.contDiffAt.differentiableAt (by simp))
  exact hasDimension W hW hN hA₀ h hb₀ hC hA hAA₀ hl hc ⟨_, h1⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
