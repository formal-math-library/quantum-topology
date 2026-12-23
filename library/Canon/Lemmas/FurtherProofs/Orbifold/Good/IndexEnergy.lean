/-
Instantons of small index over orbifolds have bounded energy.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.EndIndices
import Canon.Lemmas.FurtherProofs.Orbifold.Good.CriticalSet
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Energies
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Fredholm

/-!
# Index and energy

The index of the linearised equation at an instanton over an orbifold is four times its charge, up
to a number which depends on the limits only.  So instantons of small index have bounded energy.
The bound is the same for all terms which agree near the critical connections, up to the values at
them.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.index_sliceDeriv_eq`: the index at an instanton.
* `FurtherProofs.Orbifold.SliceDatum.exists_index_eq`: the index and the charge,
  also for terms which agree with the given one near the critical connections.
* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_sliceEnergy_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot (ImaginaryForm headForm isFredholm_of_fst_comp_inr timeSlice
  toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : M → FormSpace} {C : ℝ≥0}

/-- Terms with compact domain do not change the index of the linearised equation. -/
private theorem Perturbation.index_sliceDeriv_congr {P P' Q Q' : Perturbation F}
    (hA : F.IsConnection A)
    (h : ∀ a, F.IsConnection a → P'.deriv A a + Q.deriv A a = P.deriv A a + Q'.deriv A a)
    (hQ : Q.HasCompactDomain) (hQ' : Q'.HasCompactDomain) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) (hf : (P.sliceDeriv hA hb hC 0).IsFredholm) :
    (P'.sliceDeriv hA hb hC 0).toLinearMap.index = (P.sliceDeriv hA hb hC 0).toLinearMap.index := by
  have h0 : P'.jetDeriv hA hC 0 + Q.jetDeriv hA hC 0 =
      P.jetDeriv hA hC 0 + Q'.jetDeriv hA hC 0 := by
    refine ContinuousLinearMap.ext fun K => ?_
    refine MetricBundle.jets_induction (P := fun K => P'.jetDeriv hA hC 0 K +
      Q.jetDeriv hA hC 0 K = P.jetDeriv hA hC 0 K + Q'.jetDeriv hA hC 0 K)
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun K v _ hK => Lp.ext ?_) K
    simp only [← valueDeriv_jetValue]
    filter_upwards [toForm_valueDeriv (P := P) hA hC hK, toForm_valueDeriv (P := P') hA hC hK,
      toForm_valueDeriv (P := Q) hA hC hK, toForm_valueDeriv (P := Q') hA hC hK, Lp.coeFn_add
        (P.valueDeriv hA hC (F.imaginaryForms.jetValue K))
        (Q'.valueDeriv hA hC (F.imaginaryForms.jetValue K)), Lp.coeFn_add
        (P'.valueDeriv hA hC (F.imaginaryForms.jetValue K))
        (Q.valueDeriv hA hC (F.imaginaryForms.jetValue K))] with x h1 h2 h3 h4 h5 h6
    refine toForm.injective ?_
    rw [h5, h6, Pi.add_apply, Pi.add_apply, map_add, map_add, h1, h2, h3, h4]
    exact congrFun (h _ (QuaternionBundle.isConnection_toForm hK.isSmooth)) x
  have h1 : P'.sliceDeriv hA hb hC 0 =
      P.sliceDeriv hA hb hC 0 + (Q'.jetDeriv hA hC 0 - Q.jetDeriv hA hC 0) :=
    (congrArg (_ + ·) ((eq_sub_of_add_eq h0).trans (add_sub_assoc _ _ _))).trans
      (add_assoc _ _ _).symm
  rw [h1]
  exact (FloerAnalysis.isFredholm_add_compact hf ((hQ'.isCompactOperator_jetDeriv hA hC).sub
    (hQ.isCompactOperator_jetDeriv hA hC))).2

end Perturbation

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A : ℝ × N → FormSpace} {S S' : SliceTerm F} {C : ℝ≥0}

omit [T2Space N] in
/-- A weight of compact support gives a perturbation which depends on a compact part of the
cylinder. -/
private theorem SliceTerm.hasCompactDomain_perturbation {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ k, ∃ c, ∀ t, ‖iteratedDeriv k φ t‖ ≤ c) (hc : HasCompactSupport φ) :
    (S.perturbation φ hφ hφ').HasCompactDomain :=
  ⟨tsupport φ ×ˢ univ, hc.isCompact.prod isCompact_univ, fun _ _ hfh => funext fun _ =>
    S.majorant_perturbation_congr hφ hφ' fun hp y => hfh ⟨hp, mem_univ y⟩⟩

/-- Terms with the same derivatives at two connections have the same index at a connection on the
cylinder which is constant far out and has these limits. -/
private theorem index_sliceDeriv_congr (hA : F.cylinder.IsConnection A)
    {r : ℝ} (hX : ∀ t y, t < -r → A (t, y) = liftForm (X y))
    (hY : ∀ t y, r < t → A (t, y) = liftForm (Y y))
    (hX' : ∀ a, F.IsConnection a → S'.deriv X a = S.deriv X a)
    (hY' : ∀ a, F.IsConnection a → S'.deriv Y a = S.deriv Y a) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.cylinder.imaginaryForms.IsEmbedded C)
    (hf : (S.line.sliceDeriv hA hb hC 0).IsFredholm) :
    (S'.line.sliceDeriv hA hb hC 0).toLinearMap.index =
      (S.line.sliceDeriv hA hb hC 0).toLinearMap.index := by
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨max r 1, max r 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
  have hχ (k : ℕ) : ∃ c, ∀ t, ‖iteratedDeriv k χ t‖ ≤ c := by
    simp only [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (χ.hasCompactSupport.iteratedFDeriv k).exists_bound_of_continuous
      (χ.contDiff.continuous_iteratedFDeriv (n := ∞) (by exact_mod_cast le_top))
  refine Perturbation.index_sliceDeriv_congr hA (fun a ha => funext fun p => ?_)
    (S.hasCompactDomain_perturbation χ.contDiff hχ χ.hasCompactSupport)
    (S'.hasCompactDomain_perturbation χ.contDiff hχ χ.hasCompactSupport) hb hC hf
  have ha' := ha.isConnectionPath_timeSlice.isConnection p.1
  have hd (S : SliceTerm F) : (S.perturbation χ χ.contDiff hχ).deriv A a p =
      χ p.1 • headForm 3 ℍ[ℝ] (S.deriv (timeSlice A p.1) (timeSlice a p.1) p.2) := rfl
  rw [Pi.add_apply, Pi.add_apply, SliceTerm.line_deriv, SliceTerm.line_deriv, hd, hd]
  rcases le_or_gt |p.1| (max r 1) with hp | hp
  · rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp), one_smul, one_smul, add_comm]
  · have h1 : S'.deriv (timeSlice A p.1) (timeSlice a p.1) =
        S.deriv (timeSlice A p.1) (timeSlice a p.1) := by
      rcases lt_abs.1 ((le_max_left r 1).trans_lt hp) with hp | hp
      · rw [show timeSlice A p.1 = Y from funext fun y => by rw [timeSlice, hY p.1 y hp]; rfl]
        exact hY' _ ha'
      · rw [show timeSlice A p.1 = X from funext fun y => by
          rw [timeSlice, hX p.1 y (by linarith)]; rfl]
        exact hX' _ ha'
    rw [h1]

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

namespace SliceDatum

variable {N : SliceDatum J} [ConnectedSpace N.Slice] {A A₀ : ℝ × N.Slice → FormSpace}
  {s s' : N.CriticalClass} {R : ℝ} {C : ℝ≥0}

/-- **The index at an instanton** is that at a connection of its class which is constant far out. -/
theorem index_sliceDeriv_eq (hN : N.term.IsRegular) (hA : N.term.IsInstanton A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C)
    (hA₀ : N.bundle.cylinder.IsConnection A₀) (hb₀ : ∃ K, ∀ x, ‖A₀ x‖ ≤ K)
    (hn : N.bundle.cylinder.InClass A₀ A)
    (h : ∀ k, (N.cylinder.toEnd k).IsConstantAfter A₀ (limits s s' k) R) :
    (N.perturbation.sliceDeriv hA.isConnection hb hC 0).toLinearMap.index =
      (N.perturbation.sliceDeriv hA₀ hb₀ hC 0).toLinearMap.index := by
  let c : (Fin 0 → ℝ) → (ℝ × N.Slice → FormSpace) → Fin 0 → ℝ := fun _ _ => 0
  have hc := N.bundle.cylinder.theory.isCondition_of_subsingleton c
  have hf : N.bundle.cylinder.theory.IsField A := ⟨hA.isConnection, hb⟩
  have h0 : ((N.family (Fin 0 → ℝ)).problem c).equation (0, A) = 0 := funext fun p =>
    (equation_family_eq_zero_iff hA.isConnection 0 p).2 fun i =>
      hA.selfDualCurvature_add p.1 (mem_univ _) p.2 i
  obtain ⟨L, hL, -, hi⟩ := N.cylinder.hasDimension_of_memLp (N.isAdapted_family _)
    (fun k => by rcases k with k | k <;> exact hN) hA₀ h hb₀ hC hf hn (l := 0)
      (fun _ => .one) hc (by rw [h0]; exact MemLp.zero)
  have h1 := Family.linearization_apply_zero (fun _ => rfl)
    (N.perturbation.family_term (0 : Fin 0 → ℝ)).symm hf.1 hL hf.2 hC
  have h2 : (N.perturbation.sliceDeriv hA.isConnection hb hC 0).IsFredholm :=
    hA.isFredholm_sliceDeriv hN hb hC
  have h3 := (isFredholm_of_fst_comp_inr h2 h1).2.symm.trans hi
  rwa [add_sub_cancel_right, add_sub_cancel_right] at h3

/-- **The index and the charge** of an instanton.  The term may be changed off the critical
connections. -/
theorem exists_index_eq (hN : N.term.IsRegular)
    (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C) {c : N.CriticalClass → N.CriticalClass → ℝ}
    (h : N.cylinder.HasIndices N.perturbation fun z => c (z (.inl 0)) (z (.inr 0)))
    {S : SliceTerm N.bundle} (hS : S.IsRegular) (hc : ∀ X, S.IsCritical X ↔ N.term.IsCritical X)
    (hd : ∀ X, N.term.IsCritical X → ∀ a, N.bundle.IsConnection a →
      S.deriv X a = N.term.deriv X a) (hA : S.IsInstanton A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) :
    ∃ X Y : {b // N.term.IsCritical b}, A ∈ N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧) ∧
      ((S.line.sliceDeriv hA.isConnection hb hC 0).toLinearMap.index : ℝ) =
        4 * N.bundle.cylinder.charge A + c ⟦X⟧ ⟦Y⟧ ∧
      N.bundle.cylinder.charge A = (Real.pi ^ 2)⁻¹ *
        ((∫ t, N.bundle.sliceEnergy A t) + (S.function Y.1 - S.function X.1)) := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  let M : SliceDatum J := { N with term := S }
  obtain ⟨s, s', A₀, R, hA₀, hn, hs⟩ := SliceTerm.IsInstanton.exists_mem_withLimits (N := M) hS hA
  obtain ⟨X, rfl, hX⟩ := hs (.inl 0)
  obtain ⟨Y, rfl, hY⟩ := hs (.inr 0)
  let X' : {b // N.term.IsCritical b} := ⟨X.1, (hc _).1 X.2⟩
  let Y' : {b // N.term.IsCritical b} := ⟨Y.1, (hc _).1 Y.2⟩
  have h1 (k : Fin 1 ⊕ Fin 1) :
      (N.cylinder.toEnd k).IsConstantAfter A₀ (limits ⟦X'⟧ ⟦Y'⟧ k) R := by
    rcases k with k | k
    · exact ⟨X', rfl, hX⟩
    · exact ⟨Y', rfl, hY⟩
  have hb₀ := N.cylinder.exists_norm_le hA₀ h1
  have h3 (t : ℝ) (y : N.Slice) (ht : t < -(R + 1)) : A₀ (t, y) = liftForm (X'.1 y) := by
    have h3 : A₀ (t + 1 + -1, y) = liftForm (X'.1 y) :=
      hX (t + 1) y (show R < -1 * (t + 1) by linarith)
    rwa [add_neg_cancel_right] at h3
  have h4 (t : ℝ) (y : N.Slice) (ht : R + 1 < t) : A₀ (t, y) = liftForm (Y'.1 y) := by
    have h4 : A₀ (t - 1 + 1, y) = liftForm (Y'.1 y) :=
      hY (t - 1) y (show R < 1 * (t - 1) by linarith)
    rwa [sub_add_cancel] at h4
  have h5 := (N.cylinder.isFredholm_sliceDeriv (N.isAdapted_family Unit) hN' hA₀ h1 hA₀ hb₀ hb₀ hC
    (.refl _ A₀)).1
  have hM (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => M) (fun _ => M) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hS
  have hM' (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => M) (fun _ => M) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  have i1 := SliceDatum.index_sliceDeriv_eq (N := M) hS hA hb hC hA₀ hb₀ hn hs
  have i2 := index_sliceDeriv_congr (S := N.term) (S' := S) hA₀ h3 h4 (hd _ X'.2) (hd _ Y'.2) hb₀ hC
    h5
  have e1 : N.bundle.cylinder.charge A = N.bundle.cylinder.charge A₀ :=
    QuaternionBundle.Ends.charge_eq hM hA₀ hn hs hA.isConnection
      (exists_isSolutionAfter (N := M) hA.toIsSolutionOn)
  refine ⟨X', Y', ⟨A₀, R, hA₀, hn, h1⟩, ?_, ?_⟩
  · rw [e1]
    exact (congrArg Int.cast (i1.trans i2)).trans (h hA₀ hb₀ hC h1)
  · exact (SliceDatum.charge_eq_energy (N := M) hS hA ⟨A₀, R, hA₀, hn, hs⟩).trans
      (congrArg (fun z => (Real.pi ^ 2)⁻¹ * ((∫ t, N.bundle.sliceEnergy A t) + z))
        (congrArg₂ (· - ·) (value_mk (N := M) Y) (value_mk (N := M) X)))

/-- Instantons of small index have bounded energy, with one bound for several terms. -/
private theorem exists_sliceEnergy_le (hN : N.term.IsRegular)
    (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C) (k : ℤ) :
    ∃ e : ℝ, ∀ S : SliceTerm N.bundle, S.IsRegular → (∀ X, S.IsCritical X ↔ N.term.IsCritical X) →
      (∀ X, N.term.IsCritical X → ∀ a, N.bundle.IsConnection a → S.deriv X a = N.term.deriv X a) →
      (∀ X Y, N.term.IsCritical X → N.term.IsCritical Y →
        S.function X - S.function Y = N.term.function X - N.term.function Y) →
      ∀ A (hA : S.IsInstanton A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K),
        (S.line.sliceDeriv hA.isConnection hb hC 0).toLinearMap.index ≤ k →
          ∫ t, N.bundle.sliceEnergy A t ≤ e := by
  have := N.term.finite_criticalClass hN
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  obtain ⟨c, h⟩ : ∃ c : N.CriticalClass → N.CriticalClass → ℝ,
      N.cylinder.HasIndices N.perturbation fun z => c (z (.inl 0)) (z (.inr 0)) := by
    obtain ⟨-, c, -, h, -⟩ := N.cylinder.exists_hasIndices (P := N.perturbation)
      (Q := fun k => (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).perturbation)
      hN' (N.isAdapted_family Unit) fun k => SliceDatum.isAdapted_family _ Unit
    exact ⟨c (.inl 0), h (.inl 0)⟩
  obtain ⟨m, hm⟩ := (finite_range fun p : N.CriticalClass × N.CriticalClass =>
    c p.1 p.2).bddBelow
  obtain ⟨v, hv⟩ := (finite_range fun p : N.CriticalClass × N.CriticalClass =>
    N.value p.1 - N.value p.2).bddAbove
  refine ⟨Real.pi ^ 2 * ((k - m) / 4) + v, fun S hS hc hd hf A hA hb hk => ?_⟩
  obtain ⟨X, Y, -, h1, h2⟩ := exists_index_eq hN hC h hS hc hd hA hb
  rw [hf _ _ Y.2 X.2, eq_inv_mul_iff_mul_eq₀ (by positivity)] at h2
  have h3 : ((S.line.sliceDeriv hA.isConnection hb hC 0).toLinearMap.index : ℝ) ≤ k :=
    Int.cast_le.2 hk
  have h4 : m ≤ c ⟦X⟧ ⟦Y⟧ := hm ⟨(⟦X⟧, ⟦Y⟧), rfl⟩
  have h5 : N.value ⟦X⟧ - N.value ⟦Y⟧ ≤ v := hv ⟨(⟦X⟧, ⟦Y⟧), rfl⟩
  rw [value_mk, value_mk] at h5
  have h6 : N.bundle.cylinder.charge A ≤ (k - m) / 4 := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ Real.pi ^ 2)
  linarith

end SliceDatum

variable {N : Type} [TopologicalSpace N] [OrbifoldSpace J N] [IsNearlyDouble J N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  [ConnectedSpace N] {T : MetricFrame J N 3} {F : QuaternionBundle T} {S : SliceTerm F} {C : ℝ≥0}

open SliceTerm

/-- **Instantons of small index have bounded energy**, with one bound for all terms which differ by
directions and have the same critical connections. -/
theorem SliceTerm.IsRegular.exists_sliceEnergy_le (hS : S.IsRegular)
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) (k : ℤ) :
    ∃ e : ℝ, ∀ (n : ℕ) (R : Fin n → SliceTerm F) (c : Fin n → ℝ), (∀ j, S.IsDirection (R j)) →
      (∀ X, (S + combination R c).IsCritical X ↔ S.IsCritical X) →
        ∀ A (hA : (S + combination R c).IsInstanton A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K),
          ((S + combination R c).line.sliceDeriv hA.isConnection hb hC 0).toLinearMap.index ≤ k →
            ∫ t, F.sliceEnergy A t ≤ e := by
  obtain rfl := BorelSpace.measurable_eq (α := N)
  let _ := borel N
  obtain ⟨e, he⟩ := SliceDatum.exists_sliceEnergy_le (N := ⟨N, T, F, S⟩) hS hC k
  refine ⟨e, fun n R c hR hc => he _ (hS.add_combination hR fun X => (hc X).1) hc
    (fun X hX a ha => deriv_add_combination hR c hX ha) fun X Y hX hY => ?_⟩
  have h1 : (combination R c).function X = (combination R c).function Y := by
    simp only [combination_function, (hR _).function_eq X Y hX hY]
  show S.function X + (combination R c).function X - (S.function Y + (combination R c).function Y) =
    S.function X - S.function Y
  rw [h1, add_sub_add_right_eq_sub]

end FurtherProofs.Orbifold
