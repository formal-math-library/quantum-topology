/-
The square of the differential of the instanton complex.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SliceClock
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularDegrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndNumber
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularLevels
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Matrix

/-!
# The square of the differential

The trajectories of dimension two between two generators form curves after a translation in time.
Here the translation is fixed by a clock, which shows when the first generator is left.  The curves
end at pairs of trajectories of dimension one.  So the signed number of these pairs is zero.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.IsCount.finsum_mul_eq_zero`: pairs of trajectories.
* `FurtherProofs.InstantonKnot.FloerSlice.IsOfficial.differential_mul_self`: **the square of the
  differential** of the instanton complex is zero.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle.Ends (lossSign)
open SliceDatum (limits)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : SliceDatum J}

/-- Another limit at one of the ends of a cylinder. -/
private theorem update_limits {_ : DecidableEq (Fin 1 ⊕ Fin 1)} (s t u : N.CriticalClass) :
    update (limits s u) (.inl 0) t = limits t u ∧
      update (limits s u) (.inr 0) t = limits s t := by
  constructor <;> funext k <;> rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0
  · exact update_self ..
  · exact update_of_ne (by simp) _ _
  · exact update_of_ne (by simp) _ _
  · exact update_self ..

/-- The numbers of trajectories at both ends of a cylinder. -/
private def atEnds (n : N.CriticalClass → N.CriticalClass → ℂ) :
    ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass →
      (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass → ℂ
  | .inl _ => n
  | .inr _ => n

/-- The pairs of trajectories of which one is lost at the beginning or at the end. -/
private theorem lossNumber_cylinder {d : ∀ k : Fin 1 ⊕ Fin 1,
      (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass → ZMod 2}
    {n : N.CriticalClass → N.CriticalClass → ℂ}
    {m : (∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass) → ℂ}
    (s u : N.CriticalClass) :
    N.cylinder.lossNumber (fun _ => 0) d (atEnds n) m (limits s u) (.inl 0) =
      ∑ᶠ t, n s t * m (limits t u) ∧
    N.cylinder.lossNumber (fun _ => 0) d (atEnds n) m (limits s u) (.inr 0) =
      ∑ᶠ t, n t u * m (limits s t) := by
  have h (k t) : N.cylinder.changeSign (fun _ => 0) d (limits s u) k t = 1 := by
    simp [QuaternionBundle.Ends.changeSign]
  constructor <;> refine finsum_congr fun t => congrArg₂ (· * ·) ?_ ?_
  · have h1 : ¬(0 : ℝ) < Sum.elim (fun _ : Fin 1 => -1) (fun _ : Fin 1 => 1) (.inl 0) := by simp
    rw [if_neg h1, h, Int.cast_one, one_mul]
    rfl
  · exact congrArg m (update_limits s t u).1
  · have h1 : (0 : ℝ) < Sum.elim (fun _ : Fin 1 => -1) (fun _ : Fin 1 => 1) (.inr 0) := by simp
    rw [if_pos h1, h, Int.cast_one, one_mul]
    rfl
  · exact congrArg m (update_limits s t u).2

/-- **Broken trajectories** with different ends cancel in pairs. -/
theorem SliceDatum.IsCount.finsum_mul_eq_zero [J.Boundaryless] {o : N.Signs}
    {n : N.CriticalClass → N.CriticalClass → ℂ} (hn : IsCount o n) (hn₀ : ∀ s, n s s = 0)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 2) (hS : N.term.IsSmoothTerm)
    (hE : finrank ℝ E = 3) {d : N.CriticalClass → ZMod 2} (ho : IsCoherent d o)
    (hc : ∀ s, ∃ S, N.IsClock S s) {s u : N.CriticalClass} (hsu : s ≠ u) :
    ∑ᶠ t, n s t * n t u = 0 := by
  classical
  have hN' : N.IsMorse := hN.isMorse (.inl 0)
  have hM := N.exists_time_cylinder_pos
  have hE₂ : finrank ℝ (ℝ × E) = 4 := by rw [finrank_prod, finrank_self, hE]
  have (k : Fin 1 ⊕ Fin 1) : Finite (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass :=
    (hN.isMorse k).finite
  obtain ⟨S, hSs⟩ := hc s
  obtain ⟨ρ, hρ⟩ := (hn.outgoing hSs.isIndicator).exists
  -- a regular value of the clock
  have hf := N.cylinder.isCondition_clock (k := .inr 0) S (lt_add_one ρ) Unit
  obtain ⟨c, h1, hcρ⟩ := (Measure.dense_of_ae (ae_all_iff.2 fun x => hN.ae_isRegularTo hf
    (hS.perturbation _ _) hE₂ hM volume (by simp) x)).exists_mem_open
      (isOpen_Ioo (a := ρ - 1) (b := ρ + 1)) (nonempty_Ioo.2 (by linarith))
  simp only [finrank_self, Nat.cast_one, Int.reduceSub] at h1
  let C (_ : Unit) A := N.cylinder.clock (k := .inr 0) S ρ (ρ + 1) A - c
  have hC : N.bundle.cylinder.theory.IsCondition C :=
    hf.comp (f := fun p => p.2 - c) (by fun_prop)
  have hU : {_l : Unit | (-1 : ℝ) < 0} = univ := eq_univ_of_forall fun _ => by norm_num
  have h2 : (N.family Unit).IsRegularOver N.cylinder C {_l | (-1 : ℝ) < 0} 0 := by
    rw [hU]
    exact hN'.isRegularOver (N.isCylindrical_family Unit) (fun x => ⟨x (.inl 0), x (.inr 0),
      congrArg _ (funext fun k => by
        rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0 <;> rfl)⟩) hC
      fun s t z hz L hL hF hi => h1 _ z hz L hL hF (hi.trans zero_le_one)
  have h3 := h2.isRegularOn.breaksAtMostOnce (x := limits s u) (by norm_num) hN.isMorse
    hM hE₂ hE (by simp)
  let Z : Set N.CriticalClass := {s}ᶜ
  have h4 (t v : N.CriticalClass) : (((N.family Unit).problem C).number
      {z | z.2 ∈ N.cylinder.withLimits (limits t v) ∧ z.1 ∈ {_l | (-1 : ℝ) < 0}}
        (o (limits t v)).sgn : ℂ) = (Z.indicator 1 t - Z.indicator 1 v) * n t v := by
    simpa using (hρ c (Ioo_subset_Icc_self hcρ) (ρ + 1) (lt_add_one ρ) t v).2
  have h5 (k : Fin 1 ⊕ Fin 1) :=
    QuaternionBundle.Ends.IsCoherent.hasLoss h2 ho hN.isMorse hM hE₂ hE (by simp) (k := k)
      (n := atEnds n) (by rcases k with k | k <;> exact ho.isInvariant)
      (by rcases k with k | k <;> exact hn) (by rcases k with k | k <;> exact hn₀)
      (limits s u)
  have h6 (k : Fin 1 ⊕ Fin 1) (B)
      (_ : (⟦B⟧ : (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass) = limits s u k) :
      (Sum.elim (fun _ => N) (fun _ => N) k).bundle.IsIrreducible B.1 :=
    fun _ hφ h0 => (hN.isMorse k).isRegular.eq_zero_of_covForm B.2 ⟨hφ, .of_compactSpace _, h0⟩
  have (U : Set Unit) := N.cylinder.isInvariant_ofDimension (P := N.family Unit)
    (limits s u) hC 1 U
  have h7 : {_l : Unit | (-1 : ℝ) ≤ 1} = univ := eq_univ_of_forall fun _ => by norm_num
  have h9 := QuaternionBundle.Ends.number_level_add_sum_eq_zero hC (φ := fun _ : Unit => (-1 : ℝ))
    contDiff_const one_pos (x := limits s u) (o := o _)
    (by rwa [hU, closure_univ, ← h7] at h3) (ho.isInvariant _)
    (fun U hU => Family.hasSlices hC hM h6 hU 1) ((h1 _).mono fun z hz => hz.1)
    (fun k t z hz => by norm_num)
    (fun z hz => absurd (Problem.mem_solutions_level.1 hz).2 (by norm_num))
    (fun k => by rcases k with k | k <;> exact hc _) h5
  have h10 : (((N.family Unit).problem C).level (fun _ _ => (-1 : ℝ)) 0).number
      {z | z.2 ∈ N.cylinder.withLimits (limits s u)} (o (limits s u)).sgn = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun z =>
      absurd (Problem.mem_solutions_level.1 z.out.2).2 (by norm_num)
  rw [h10, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique] at h9
  have h11 := lossNumber_cylinder (n := n) (m := fun y => (((N.family Unit).problem C).number
      {z | z.2 ∈ N.cylinder.withLimits y ∧ z.1 ∈ {_l | (-1 : ℝ) < 0}} (o y).sgn : ℂ))
      (d := fun | .inl _ => d | .inr _ => d) s u
  simp only [h4] at h11
  have h12 := (congrArg₂ (fun a b : ℂ => lossSign Unit ℝ (-1) * a + lossSign Unit ℝ 1 * b)
    h11.1 h11.2).symm.trans ((zero_add _).symm.trans (Int.cast_zero (R := ℂ) ▸ h9))
  have := hN'.finite
  have := Fintype.ofFinite N.CriticalClass
  have h13 : lossSign Unit ℝ (-1) = -productSign ℝ ℝ := by
    rw [lossSign, if_neg (by norm_num), finrank_zero_of_subsingleton, zero_add, pow_one,
      mul_neg_one]
  have h14 : lossSign Unit ℝ 1 = -productSign ℝ ℝ := by
    rw [lossSign, if_pos one_pos, finrank_self, pow_one, mul_neg_one]
  have h15 : ((-productSign ℝ ℝ : ℤ) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.2 (neg_ne_zero.2 (left_ne_zero_of_mul_eq_one productSign_mul_self))
  have hZs : Z.indicator (1 : N.CriticalClass → ℂ) s = 0 := indicator_of_notMem (not_not.2 rfl) _
  have hZu : Z.indicator (1 : N.CriticalClass → ℂ) u = 1 := indicator_of_mem (s := Z) hsu.symm _
  rw [h13, h14, ← mul_add, mul_eq_zero, or_iff_right h15, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, hZs, hZu] at h12
  rw [finsum_eq_sum_of_fintype, ← neg_eq_zero, ← h12, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- **The square of the differential** of the instanton complex is zero. -/
theorem FloerSlice.IsOfficial.differential_mul_self {N : FloerSlice} {o : N.datum.Signs}
    (ho : N.IsOfficial o) : N.differential * N.differential = 0 := by
  obtain ⟨e⟩ := N.nonempty_orientedFrame
  have h0 (s : N.Generator) : N.differential s s = 0 := by
    by_contra h
    exact absurd (FloerSlice.parity_of_differential_ne_zero h) (by simp)
  ext s u
  rw [Matrix.mul_apply, Matrix.zero_apply]
  obtain rfl | hsu := eq_or_ne s u
  · -- the degrees modulo eight
    obtain ⟨-, -, δ, -, -, hδ⟩ := N.isRegularUpTo.exists_isDegree (by simp) (by simp) (by norm_num)
    have h1 {s t : N.Generator} (h : N.differential s t ≠ 0) :
        δ (.inl 0) (N.classEquiv.symm s) - δ (.inl 0) (N.classEquiv.symm t) = 1 := by
      obtain ⟨S, hS⟩ := N.exists_isClock e (N.classEquiv.symm t)
      exact hδ (.inl 0) ho.toIsCount hS (fun hst => h (N.classEquiv.symm.injective hst ▸ h0 s))
        (by simpa)
    refine Finset.sum_eq_zero fun t _ => ?_
    by_contra h
    have h2 := congrArg₂ (· + ·) (h1 (left_ne_zero_of_mul h)) (h1 (right_ne_zero_of_mul h))
    rw [sub_add_sub_cancel, sub_self] at h2
    exact absurd h2 (by decide)
  · have h1 := ho.toIsCount.finsum_mul_eq_zero (fun s => h0 _) (N.isRegularUpTo.mono (by norm_num))
      N.isSmoothTerm_term (by simp) ho.isCoherent (N.exists_isClock e)
      (N.classEquiv.symm.injective.ne hsu)
    simp only [Equiv.apply_symm_apply] at h1
    rw [← finsum_eq_sum_of_fintype, ← h1]
    exact (finsum_comp_equiv N.classEquiv).symm

end FurtherProofs.InstantonKnot
