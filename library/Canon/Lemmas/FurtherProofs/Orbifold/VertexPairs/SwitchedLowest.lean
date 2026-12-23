/-
Solutions of lowest energy on four-orbifolds with ends for other perturbations of the slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LowestAt
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Continuation
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsTerms
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.SwitchedEnergy

/-!
# Solutions of lowest energy for other terms of the slices

A solution of lowest energy on a four-orbifold with ends is given.  The terms of the slices are
changed to terms with the same critical connections, which agree with the old ones to the second
order there.  If the functions of the new terms are not larger, at incoming ends not smaller, then
the equation on the four-orbifold can be changed at late times to one with the new terms, for which
the solution has the lowest energy, too.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.AgreesAtCritical`: terms with the same critical connections.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasLowestAt.exists_withTerm`: **other terms**.
-/

open scoped ContDiff Quaternion
open Set MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm headForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The terms `S` and `S₀` have the same critical connections.  There they have the same functions
and the same derivatives. -/
structure SliceTerm.AgreesAtCritical (S S₀ : SliceTerm F) : Prop where
  isCritical_iff {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : S.IsCritical X ↔ S₀.IsCritical X
  function_eq {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : S₀.IsCritical X →
    S.function X = S₀.function X
  deriv_eq {X a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : S₀.IsCritical X → F.IsConnection a →
    S.deriv X a = S₀.deriv X a

namespace SliceTerm.AgreesAtCritical

variable {S S₀ : SliceTerm F} (h : S.AgreesAtCritical S₀)

theorem refl (S : SliceTerm F) : S.AgreesAtCritical S := ⟨.rfl, fun _ => rfl, fun _ _ => rfl⟩

include h

/-- The gradients at critical connections. -/
theorem toFun_eq {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hX : S₀.IsCritical X) :
    S.toFun X = S₀.toFun X :=
  funext fun y => PiLp.ext fun i =>
    add_left_cancel (((h.isCritical_iff.2 hX).2 i y).trans (hX.2 i y).symm)

variable [I.Boundaryless]

omit h in
/-- The classes of critical connections. -/
def criticalClass (h : S.AgreesAtCritical S₀) : S.CriticalClass → S₀.CriticalClass :=
  Quotient.map (fun X => ⟨X.1, h.isCritical_iff.1 X.2⟩) fun _ _ h => h

/-- Classes of the same connection. -/
theorem criticalClass_eq_iff {x : S.CriticalClass} {B : {X // S₀.IsCritical X}} :
    h.criticalClass x = Quotient.mk _ B ↔ x = Quotient.mk _ ⟨B.1, h.isCritical_iff.2 B.2⟩ := by
  obtain ⟨C, rfl⟩ := Quotient.exists_rep x
  have h1 : S.criticalSetoid C ⟨B.1, h.isCritical_iff.2 B.2⟩ ↔
    S₀.criticalSetoid ⟨C.1, h.isCritical_iff.1 C.2⟩ B := Iff.rfl
  exact Quotient.eq.trans (h1.symm.trans Quotient.eq.symm)

/-- The functions at the classes of critical connections. -/
theorem function_out (x : S.CriticalClass) :
    S.function x.out.1 = S₀.function (h.criticalClass x).out.1 := by
  have h1 := h.criticalClass_eq_iff.1 (h.criticalClass x).out_eq.symm
  obtain ⟨u, hu, h2⟩ := Quotient.exact (s := S.criticalSetoid) (h1.symm.trans x.out_eq.symm)
  rw [← h.function_eq (h.criticalClass x).out.2, ← h2,
    S.function_gaugeTransform (h.criticalClass x).out.2.1 hu]

end SliceTerm.AgreesAtCritical

end Slice

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {S : ∀ k, SliceTerm (N k).bundle} {φ : ℝ → ℝ} {A : M → FormSpace} {P Q : Perturbation F}

namespace QuaternionBundle.Ends

/-- **The limits of connections** for other terms with the same critical connections. -/
theorem mem_withLimits_withTerm_iff (hS : ∀ k, (S k).AgreesAtCritical (N k).term)
    {x : ∀ k, (S k).CriticalClass} : A ∈ (W.withTerm S).withLimits x ↔
      A ∈ W.withLimits fun k => (hS k).criticalClass (x k) := by
  refine exists₂_congr fun A₀ R => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun k => ⟨fun ⟨B, hB, h⟩ => ?_, fun ⟨B, hB, h⟩ => ?_⟩
  · exact ⟨⟨B.1, (hS k).isCritical_iff.1 B.2⟩, congrArg (hS k).criticalClass hB, h⟩
  · exact ⟨⟨B.1, (hS k).isCritical_iff.2 B.2⟩, ((hS k).criticalClass_eq_iff.1 hB.symm).symm, h⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The energy of solutions with given limits for such terms. -/
theorem limitEnergy_withTerm [Fintype κ] (hS : ∀ k, (S k).AgreesAtCritical (N k).term)
    (x : ∀ k, (S k).CriticalClass) (q : ℝ) : (W.withTerm S).limitEnergy x q =
      W.limitEnergy (fun k => (hS k).criticalClass (x k)) q :=
  congrArg (_ - ·) (Finset.sum_congr rfl fun k _ =>
    congrArg (ε k * ·) ((hS k).function_out (x k)))

variable (hS : ∀ k, (S k).AgreesAtCritical (N k).term)
  (hP : W.HasTerms φ (fun k => S k + (-1 : ℝ) • (N k).term) P) (hA : F.IsConnection A)
  (h : ∀ k t, 0 < ε k * t → φ (ε k * t) ≠ 0 → (N k).term.IsCritical ((W.toEnd k).slice A t))
include hS hP hA h

/-- **Differences of such terms** are zero at connections with critical slices. -/
theorem HasTerms.toFun_eq_zero_of_isCritical : P.toFun A = 0 := by
  funext x
  rcases le_or_gt (W.time x) 0 with hx | hx
  · exact hP.toFun_eq_zero hA hx
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
  have ht := ((W.endAt k).mem_source_map p).1 hp
  refine (hP.isWeightedTerm k A hA p.1 ht p.2).trans ?_
  by_cases h0 : φ (ε k * p.1) = 0
  · exact (congrArg (· • _) h0).trans (zero_smul ℝ _)
  have h1 : (S k + (-1 : ℝ) • (N k).term).toFun ((W.toEnd k).slice A p.1) p.2 = 0 := by
    show (S k).toFun ((W.toEnd k).slice A p.1) p.2 +
      (-1 : ℝ) • (N k).term.toFun ((W.toEnd k).slice A p.1) p.2 = 0
    rw [(hS k).toFun_eq (h k p.1 ht h0), neg_one_smul, add_neg_cancel]
  exact (congrArg (fun v => φ (ε k * p.1) • headForm 3 ℍ[ℝ] v) h1).trans
    ((congrArg _ (map_zero (headForm 3 ℍ[ℝ]))).trans (smul_zero _))

variable [I.Boundaryless]

/-- Their derivatives there are zero. -/
theorem HasTerms.hasDerivAt_of_isCritical {a : M → FormSpace} (ha : F.IsConnection a) (x : M) :
    HasDerivAt (fun s : ℝ => P.toFun (A + s • a) x) 0 0 := by
  have hs (s : ℝ) : F.IsConnection (A + s • a) := hA.add (ha.const_smul s)
  rcases le_or_gt (W.time x) 0 with hx | hx
  · exact (hasDerivAt_const 0 0).congr_of_eventuallyEq
      (.of_forall fun s => hP.toFun_eq_zero (hs s) hx)
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
  have ht := ((W.endAt k).mem_source_map p).1 hp
  have h1 (s : ℝ) : P.toFun (A + s • a) ((W.endAt k).map p) = φ (ε k * p.1) • headForm 3 ℍ[ℝ]
      ((S k + (-1 : ℝ) • (N k).term).toFun
        ((W.toEnd k).slice A p.1 + s • (W.toEnd k).slice a p.1) p.2) :=
    hP.isWeightedTerm k _ (hs s) p.1 ht p.2
  by_cases h0 : φ (ε k * p.1) = 0
  · exact (hasDerivAt_const 0 0).congr_of_eventuallyEq
      (.of_forall fun s => (h1 s).trans (by rw [h0, zero_smul]))
  have h2 := h k p.1 ht h0
  have h3 := (W.toEnd k).isConnection_slice ha ht
  have h4 : (S k + (-1 : ℝ) • (N k).term).deriv ((W.toEnd k).slice A p.1)
      ((W.toEnd k).slice a p.1) p.2 = 0 := by
    show (S k).deriv ((W.toEnd k).slice A p.1) ((W.toEnd k).slice a p.1) p.2 +
      (-1 : ℝ) • (N k).term.deriv ((W.toEnd k).slice A p.1) ((W.toEnd k).slice a p.1) p.2 = 0
    rw [(hS k).deriv_eq h2 h3, neg_one_smul, add_neg_cancel]
  have h5 := (((headForm 3 ℍ[ℝ]).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    ((S k + (-1 : ℝ) • (N k).term).hasDerivAt_line h2.1 h3 p.2)).const_smul (φ (ε k * p.1)))
  refine (h5.congr_deriv ?_).congr_of_eventuallyEq (.of_forall h1)
  rw [h4, map_zero, smul_zero]

end QuaternionBundle.Ends

variable [I.Boundaryless]

/-- **The linearised equation** with a further perturbation whose derivative is zero. -/
theorem Perturbation.isLinearization_add {z : Unit × (M → FormSpace)}
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : Q.problem.IsLinearization z L) (h : ∀ a, F.IsConnection a → ∀ x,
      HasDerivAt (fun s : ℝ => P.toFun (z.2 + s • a) x) 0 0) :
    (Q + P).problem.IsLinearization z L := by
  intro l J w hw
  refine ⟨?_, (hL l J w hw).2⟩
  filter_upwards [(hL l J w hw).1] with x hx
  refine ((hx.add (h _ (QuaternionBundle.isConnection_toForm hw.isSmooth) x)).congr_deriv
    (add_zero _)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  have h1 (R : Perturbation F) (y : Unit × (M → FormSpace)) : R.problem.sliceEquation z y x =
      F.theory.equation 1 (z + y).2 x + R.toFun (z + y).2 x + F.theory.fixing 1 z.2 y.2 x := by
    rw [← R.family_term (Λ := Unit) ()]
    rfl
  refine (h1 _ _).trans (Eq.trans ?_ (congrArg (· + _) (h1 _ _)).symm)
  rw [add_right_comm _ _ (P.toFun _ x), add_assoc _ _ (P.toFun _ x)]
  rfl

namespace QuaternionBundle.Ends

variable [T2Space M]

/-- **A solution of lowest energy** stays one if the terms of the slices are changed late. -/
theorem HasLowestAt.withTerm [Fintype κ] [∀ k, ConnectedSpace (N k).Slice]
    (hSN : ∀ k, (S k).AgreesAtCritical (N k).term) {x : ∀ k, (S k).CriticalClass} {a r : ℝ}
    (h : W.HasLowestAt Q.problem 0 fun k => (hSN k).criticalClass (x k))
    (hQ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun a)
    (hE : ∀ A R, F.IsConnection A → 0 < R → (∀ x, W.time x ≤ R → ∀ i : Fin 3,
      F.selfDualCurvature A i x + Q.toFun A x i.succ = 0) → 0 ≤ W.energy A R)
    (hN : ∀ k, (N k).term.IsRegular) (hS : ∀ k, (S k).IsRegular)
    (hle : ∀ k B, (N k).bundle.IsConnection B →
      ε k * (S k).function B ≤ ε k * (N k).term.function B)
    (ha : 1 ≤ a) (har : a + 1 < r) (hφ : Differentiable ℝ φ) (hφ' : Monotone φ)
    (h0 : ∀ t < r, φ t = 0) (h1 : ∀ t, r + 1 < t → φ t = 1)
    (hP : W.HasTerms φ (fun k => S k + (-1 : ℝ) • (N k).term) P) :
    (W.withTerm S).HasLowestAt (Q + P).problem 0 x := by
  have hP0 {A : M → FormSpace} (hA : F.IsConnection A) {x : M} (hx : W.time x < r) :
      P.toFun A x = 0 := by
    rcases le_or_gt (W.time x) 0 with h2 | h2
    · exact hP.toFun_eq_zero hA h2
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h2
    have ht := ((W.endAt k).mem_source_map p).1 hp
    have h3 : W.time ((W.endAt k).map p) = ε k * p.1 := W.time_map k ht
    refine (hP.isWeightedTerm k A hA p.1 ht p.2).trans ?_
    exact (congrArg (· • _) (h0 _ (h3 ▸ hx))).trans (zero_smul ℝ _)
  -- the slices of the solutions of lowest energy are critical
  have key {x A} (hx : A ∈ (W.withTerm S).withLimits x)
      (he : (W.withTerm S).limitEnergy x (F.charge A) ≤ 0)
      (hA : F.IsSolution (Q + P).toFun A ∨ F.IsSolution Q.toFun A) : P.toFun A = 0 ∧
        ∀ b, F.IsConnection b → ∀ x, HasDerivAt (fun s : ℝ => P.toFun (A + s • b) x) 0 0 := by
    have hA' : F.IsConnection A := hA.elim (·.isConnection) (·.isConnection)
    have hcr (k t) (ht0 : 0 < ε k * t) (ht : φ (ε k * t) ≠ 0) :
        (N k).term.IsCritical ((W.toEnd k).slice A t) := by
      have ht' : a + 1 < ε k * t := har.trans_le (not_lt.1 fun h => ht (h0 _ h))
      rcases hA with hA | hA
      · refine isCritical_slice hφ hφ' h0 h1 hS hle hA' hx (a := a + 1) (by linarith) har
          (fun k t ht y i => ?_) (he.trans (hE A (a + 1) hA' (by linarith) fun x hx i => ?_)) ht'
        · refine Eq.trans (congrArg (F.selfDualCurvature A i ((W.endAt k).map (t, y)) + ·) ?_)
            (hA.selfDualCurvature_add i ((W.endAt k).map (t, y)))
          have h2 : (Q + P).toFun A ((W.endAt k).map (t, y)) = _ := congrArg₂ (· + ·)
            (hQ k A hA' t y ((lt_add_one a).trans_le ht))
              (hP.isWeightedTerm k A hA' t (show 0 < ε k * t by linarith) y)
          rw [h2]
          rfl
        · have h2 : (Q + P).toFun A x = _ := congrArg (Q.toFun A x + ·) (hP0 hA' (by linarith))
          have h3 := hA.selfDualCurvature_add i x
          rwa [h2, add_zero] at h3
      · refine isCritical_slice (S := fun k => (N k).term) hφ hφ' h0 h1 hN (fun _ _ _ => le_rfl)
          hA' (x := fun k => (hSN k).criticalClass (x k)) ((mem_withLimits_withTerm_iff hSN).1 hx)
          (a := a + 1) (by linarith) har (fun k t ht y i => ?_)
          (((limitEnergy_withTerm hSN x _).symm.trans_le he).trans
            (hE A (a + 1) hA' (by linarith) fun x _ i => hA.selfDualCurvature_add i x)) ht'
        refine Eq.trans (congrArg (F.selfDualCurvature A i ((W.endAt k).map (t, y)) + ·) ?_)
          (hA.selfDualCurvature_add i ((W.endAt k).map (t, y)))
        have h2 : Q.toFun A ((W.endAt k).map (t, y)) = _ :=
          hQ k A hA' t y ((lt_add_one a).trans_le ht)
        rw [h2]
        show (N k).term.toFun ((W.toEnd k).slice A t) y i + φ (ε k * t) •
          ((N k).term.toFun ((W.toEnd k).slice A t) y i +
            (-1 : ℝ) • (N k).term.toFun ((W.toEnd k).slice A t) y i) =
              (N k).term.toFun ((W.toEnd k).slice A t) y i
        module
    exact ⟨HasTerms.toFun_eq_zero_of_isCritical hSN hP hA' hcr,
      fun b hb x => HasTerms.hasDerivAt_of_isCritical hSN hP hA' hcr hb x⟩
  have hs {A} (hA : F.IsConnection A) (h2 : P.toFun A = 0) :
      (Q + P).problem.equation ((), A) = 0 ↔ Q.problem.equation ((), A) = 0 := by
    have h3 : (Q + P).toFun A = Q.toFun A := (congrArg (Q.toFun A + ·) h2).trans (add_zero _)
    rw [Perturbation.equation_problem_eq_zero_iff hA, Perturbation.equation_problem_eq_zero_iff hA]
    exact ⟨fun h => ⟨hA, fun i x => h3 ▸ h.selfDualCurvature_add i x⟩,
      fun h => ⟨hA, fun i x => h3 ▸ h.selfDualCurvature_add i x⟩⟩
  have hs' {x z} (he : (W.withTerm S).limitEnergy x (F.charge z.2) ≤ 0) :
      z ∈ (Q + P).problem.solutions {z | z.2 ∈ (W.withTerm S).withLimits x} ↔
        z ∈ Q.problem.solutions {z | z.2 ∈ W.withLimits fun k => (hSN k).criticalClass (x k)} := by
    constructor
    · rintro ⟨hz, hx⟩
      have h2 := key hx he (.inl ((Perturbation.equation_problem_eq_zero_iff hz.isField.1).1 hz.2))
      exact ⟨⟨hz.1, (hs hz.isField.1 h2.1).1 hz.2, rfl⟩, (mem_withLimits_withTerm_iff hSN).1 hx⟩
    · rintro ⟨hz, hx⟩
      have hx' := (mem_withLimits_withTerm_iff hSN).2 hx
      have h2 := key hx' he (.inr ((Perturbation.equation_problem_eq_zero_iff hz.isField.1).1 hz.2))
      exact ⟨⟨hz.1, (hs hz.isField.1 h2.1).2 hz.2, rfl⟩, hx'⟩
  refine ⟨fun {y z} hz => ?_, ?_⟩
  · by_contra! he
    exact he.not_ge ((h.le_limitEnergy ((hs' he.le).1 hz)).trans_eq
      (limitEnergy_withTerm hSN y _).symm)
  · obtain ⟨z₀, hz₀, he, ⟨L, hL, hi⟩, hu⟩ := h.exists_isRegular
    have he' := (limitEnergy_withTerm hSN x _).trans_le he
    have hz₀' := (hs' he').2 hz₀
    exact ⟨z₀, hz₀', he', ⟨L, Perturbation.isLinearization_add hL (key hz₀'.2 he' (.inl
      ((Perturbation.equation_problem_eq_zero_iff hz₀'.1.isField.1).1 hz₀'.1.2))).2, hi⟩,
        fun z hz he => hu z ((hs' he).1 hz) ((limitEnergy_withTerm hSN x _).symm.trans_le he)⟩

/-- **Other terms of the slices.**  Let the terms `S k` agree with those of the slices at the
critical connections, and let them not increase the energy.  Then there is an equation which is that
of the terms `S k` far out and has the same solution of lowest energy. -/
theorem HasLowestAt.exists_withTerm {κ : Type} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F.Ends N ε} {S : ∀ k, SliceTerm (N k).bundle} [∀ k, ConnectedSpace (N k).Slice]
    (hSN : ∀ k, (S k).AgreesAtCritical (N k).term) {x : ∀ k, (S k).CriticalClass} {R : ℝ}
    (h : W.HasLowestAt Q.problem 0 fun k => (hSN k).criticalClass (x k))
    (hQ : (Q.family Unit).IsIn W Q (W.continuationData R))
    (hE : ∀ A R, F.IsConnection A → 0 < R → (∀ x, W.time x ≤ R → ∀ i : Fin 3,
      F.selfDualCurvature A i x + Q.toFun A x i.succ = 0) → 0 ≤ W.energy A R)
    (hN : ∀ k, (N k).term.IsRegular) (hS : ∀ k, (S k).IsRegular)
    (hle : ∀ k B, (N k).bundle.IsConnection B →
      ε k * (S k).function B ≤ ε k * (N k).term.function B) :
    ∃ Q' : Perturbation F, (Q'.family Unit).IsIn (W.withTerm S) Q'
      ((W.withTerm S).continuationData R) ∧ (W.withTerm S).HasLowestAt Q'.problem 0 x := by
  obtain ⟨R₀, h0⟩ := hQ.isAdapted
  obtain ⟨R₁, h1, -⟩ := hQ.exists_isLocalOver
  set a := max R₀ 1
  set r := max (a + 2) R
  have har : a + 2 ≤ r := le_max_left _ _
  have ha : 1 ≤ a := le_max_right _ _
  let φ (t : ℝ) : ℝ := Real.smoothTransition (t - r)
  have hφ0 (t : ℝ) (ht : t ≤ r) : φ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hφ1 (t : ℝ) (ht : r + 1 ≤ t) : φ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hr : 0 < r := by linarith
  obtain ⟨P, hP, -, hPl, hPS, -⟩ := W.exists_isWeightedTerm
    (fun k => S k + (-1 : ℝ) • (N k).term) (fun _ => isClosed_univ)
    (fun _ => _root_.dependsOn_univ _) (φ := fun k t => φ (ε k * t))
    (fun _ => hφ.comp (contDiff_const.mul contDiff_id)) hr (fun k t => hφ0 _) fun k t => hφ1 _
  have hPr : ∀ x ∈ P.support, r ≤ W.time x := hP ▸ W.iUnion_image_subset (Z := fun _ => univ)
    (φ := fun k t => φ (ε k * t)) isClosed_Ici (fun t ht => hr.trans_le ht)
      fun k t ht => (not_le.1 (mt (hφ0 _) ht)).le
  have hPT : W.HasTerms φ (fun k => S k + (-1 : ℝ) • (N k).term) P :=
    ⟨hPS, fun _ hx => P.eq_zero fun h => by linarith [hPr _ h]⟩
  refine ⟨Q + P, ⟨⟨⟨hQ.isStraight, ⟨r + 1, fun k A hA t y ht => ?_⟩, R₁, h1.add fun f g x hfg =>
    hPl f g x fun y hy => hfg y (congrArg (max R₁) hy), Empty.rec⟩, rfl, fun _ _ _ =>
      .of_forall fun _ => rfl⟩, fun l => ?_⟩, HasLowestAt.withTerm hSN (a := a) h
        (fun k A hA t y ht => h0 k A hA t y ((le_max_left _ _).trans_lt ht)) hE hN hS hle ha
          (by linarith)
          (hφ.differentiable (by simp))
            (fun s t hst => Real.smoothTransition.monotone (by linarith))
              (fun t ht => hφ0 t ht.le) (fun t ht => hφ1 t ht.le) hPT⟩
  · have ht' : r + 1 < ε k * t := ht
    have hta : a < ε k * t := by linarith
    have h2 : (Q + P).toFun A ((W.endAt k).map (t, y)) = _ := congrArg₂ (· + ·)
      (h0 k A hA t y ((le_max_left R₀ 1).trans_lt hta))
        (hPS k A hA t (show 0 < ε k * t by linarith) y)
    have h3 : (N k).term.toFun ((W.toEnd k).slice A t) y + (S k + (-1 : ℝ) • (N k).term).toFun
        ((W.toEnd k).slice A t) y = (S k).toFun ((W.toEnd k).slice A t) y := by
      show _ + ((S k).toFun ((W.toEnd k).slice A t) y +
        (-1 : ℝ) • (N k).term.toFun ((W.toEnd k).slice A t) y) = _
      module
    refine h2.trans ?_
    beta_reduce
    rw [hφ1 _ ht'.le, one_smul]
    exact (map_add (headForm 3 ℍ[ℝ]) _ _).symm.trans (congrArg (headForm 3 ℍ[ℝ]) h3)
  · show (1, ((Q + P).family Unit).term l) ∈ W.continuationData R
    refine mem_continuationData_add (c := 1) (hQ.mem l) (q := P.toFun) (isLate_of_isWeightedTerm W
      (fun A x hx => P.eq_zero fun h => ?_) fun k => ⟨_, _, hPS k⟩) fun A x => ?_
    · linarith [hPr x h, le_max_right (a + 2) R]
    · rw [Perturbation.family_term, Perturbation.family_term, one_smul]
      rfl

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
