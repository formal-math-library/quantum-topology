/-
Small perturbations off the instantons of small index make no new ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ChangedSegments
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.RegularFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.IndexEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.LineEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.NearTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Trajectory

/-!
# Instantons of small index for changed perturbations

Let all instantons of index at most `k ≤ 7` be regular, and let directions vanish near all their
slices.  If small multiples of these directions are added to the perturbation, then they vanish also
near the slices of the instantons of the new perturbation whose index is at most `k`.  So these are
the same as before.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.isMorse`: slices whose instantons are regular.
* `FurtherProofs.InstantonKnot.SliceTerm.IsRegular.eventually_near`: the instantons.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open SliceTerm (combination)

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {A : ℝ × N.Slice → FormSpace} {C : ℝ≥0}

/-- Solutions with limits are instantons. -/
theorem isInstanton_of_mem_withLimits (hA : N.term.IsSolutionOn univ A)
    {x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass}
    (hx : A ∈ N.cylinder.withLimits x) : N.term.IsInstanton A where
  toIsSolutionOn := hA
  integrable := by
    have h1 := (QuaternionBundle.Ends.lintegral_endDensity_lt_top hA.isConnection hx
      (exists_isSolutionAfter hA)).ne
    refine (QuaternionBundle.integrable_sliceEnergy_of_le hA.isConnection ENNReal.toReal_nonneg
      ((lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans_eq
        (ENNReal.ofReal_toReal h1).symm)).1
    split_ifs
    · exact le_rfl
    · exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)

variable [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
  (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C)
include hN

/-- **Slices whose instantons are regular.** -/
theorem isMorse (h : ∀ A ∈ N.term.smallInstantons hC 0, N.term.IsRegularWith ∅ A) :
    N.IsMorse where
  connectedSpace := ‹_›
  finite := N.term.finite_criticalClass hN
  isRegular := hN
  isRegularTo s t z hz L hL hF hi := by
    obtain ⟨hz, hx⟩ := hz
    have hA : N.term.IsInstanton z.2 := isInstanton_of_mem_withLimits
      ((equation_family_eq_zero_iff_isSolutionOn hz.isField.1).1 hz.equation_eq_zero) hx
    have h1 := Family.linearization_apply_zero (fun _ => rfl) (N.perturbation.family_term ()).symm
      hz.isField.1 hL hz.isField.2 hC
    have h2 := (isFredholm_of_fst_comp_inr (hA.isFredholm_sliceDeriv hN hz.isField.2 hC) h1).2
    rw [add_sub_cancel_right] at h2
    intro v
    obtain ⟨J, hJ⟩ := hA.surjective_sliceDeriv hN hz.isField.2 hC
      (h z.2 ⟨hA, hz.isField.2, h2.symm.trans_le hi⟩) v.1
    exact ⟨(0, J), Prod.ext ((h1 J).trans hJ) (Subsingleton.elim _ _)⟩

omit hN [ConnectedSpace N.Slice] in
/-- The slices near a limit without bubbles. -/
private theorem IsTrajectoryLimit.eventually_norm_le {ι : Type*} {l : Filter ι}
    {A : ι → ℝ × N.Slice → FormSpace} {T : ι → ℝ} {s s' : N.CriticalClass}
    {B : ℝ × N.Slice → FormSpace} (hB : N.IsTrajectoryLimit l A T s s' B 0) (hT : Tendsto T l atTop)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ n in l, ∃ u ∈ N.bundle.gaugeGroup, ∀ y,
      ‖N.bundle.gaugeTransform u (timeSlice (A n) 0) y - timeSlice B 0 y‖ ≤ r := by
  filter_upwards [hB.exists_isClose rfl (ENNReal.ofReal_pos.2 hr), hT.eventually_ge_atTop 0]
    with n ⟨A', hA', hA'n, g, hg, hgB⟩ h0
  refine ⟨fun y => g (0, y), QuaternionBundle.slice_mem_gaugeGroup hg 0, fun y => ?_⟩
  have h1 : timeSlice (A n) 0 = timeSlice A' 0 := funext fun y => PiLp.ext fun i =>
    congrArg (· i.succ) (hA'n (0, y) (abs_zero.trans_le h0)).symm
  rw [h1, ← timeSlice_gaugeTransform hg.1]
  exact (norm_tailForm_le (N.bundle.cylinder.gaugeTransform g A' (0, y) - B (0, y))).trans
    ((ENNReal.ofReal_le_ofReal_iff hr.le).1 ((ofReal_norm _).trans_le
      (hgB.enorm_le (0, y) (notMem_empty _))))

/-- The limits, the energies and the charges of instantons of small index. -/
private theorem exists_charge_le {κ : ℕ} {R : Fin κ → SliceTerm N.bundle}
    (hR : ∀ j, N.term.IsDirection (R j)) {d : N.CriticalClass → N.CriticalClass → ℝ}
    (hd : N.cylinder.HasIndices N.perturbation fun z => d (z (.inl 0)) (z (.inr 0)))
    {c : Fin κ → ℝ} (hr : (N.term + combination R c).IsRegular)
    (hc : ∀ X, (N.term + combination R c).IsCritical X ↔ N.term.IsCritical X)
    (hA : (N.term + combination R c).IsInstanton A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {k : ℤ}
    (hk : ((N.term + combination R c).line.sliceDeriv hA.isConnection hb hC 0).toLinearMap.index ≤
      k) :
    ∃ s s', A ∈ N.cylinder.withLimits (limits s s') ∧
      (∀ k, ∃ r, (N.cylinder.toEnd k).IsSolutionAfter A r) ∧
        8 * N.bundle.cylinder.charge A + d s s' ≤ k := by
  obtain ⟨X, Y, hx, h1, -⟩ := exists_index_eq hN hC hd hr hc
    (fun X hX a ha => SliceTerm.deriv_add_combination hR c hX ha) hA hb
  refine ⟨⟦X⟧, ⟦Y⟧, hx, fun k => ?_, ?_⟩
  · have hdir (j : Fin κ) : (N.term + combination R c).IsDirection (R j) :=
      ⟨(hR j).1, (hR j).2.imp fun r hr => ⟨hr.1, fun X A hX => hr.2 X A ((hc X).1 hX)⟩,
        fun X Y hX hY => (hR j).3 X Y ((hc X).1 hX) ((hc Y).1 hY)⟩
    choose r hr using fun j => hA.exists_toFun_eq_zero hr (hdir j)
    obtain ⟨r', hr'⟩ := (finite_range r).bddAbove
    have h2 (t : ℝ) (y : N.Slice) (i : Fin 3) (ht : r' ≤ |t|) :
        N.bundle.cylinder.selfDualCurvature A i (t, y) + N.term.toFun (timeSlice A t) y i = 0 := by
      rw [← SliceTerm.add_combination_toFun c fun j => hr j t ((hr' ⟨j, rfl⟩).trans ht)]
      exact hA.selfDualCurvature_add t (mem_univ t) y i
    refine ⟨r', fun t y ht i => ?_⟩
    rcases k with k | k
    · exact h2 (t + -1) y i (by
        have : r' < -1 * t := ht
        exact le_trans (by linarith) (neg_le_abs _))
    · exact h2 (t + 1) y i (by
        have : r' < 1 * t := ht
        exact le_trans (by linarith) (le_abs_self _))
  · rw [← h1]
    exact_mod_cast hk

/-- **Limits of instantons of small index** for small multiples of directions are instantons of
small index. -/
theorem exists_limit (hE : finrank ℝ E = 3) {κ : ℕ} {R : Fin κ → SliceTerm N.bundle}
    (hR : ∀ j, N.term.IsDirection (R j)) {k : ℤ} (hk : k < 8)
    (h : ∀ A ∈ N.term.smallInstantons hC 0, N.term.IsRegularWith ∅ A) {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) {c : ℕ → Fin κ → ℝ} (hc : Tendsto c l (𝓝 0))
    {A : ℕ → ℝ × N.Slice → FormSpace}
    (hA : ∀ n, A n ∈ (N.term + combination R (c n)).smallInstantons hC k) (t : ℕ → ℝ) :
    ∃ B ∈ N.term.smallInstantons hC k, ∀ r > 0, ∀ᶠ n in (l : Filter ℕ), ∃ u ∈ N.bundle.gaugeGroup,
      ∀ x, ‖N.bundle.gaugeTransform u (timeSlice (A n) (t n)) x - timeSlice B 0 x‖ ≤ r := by
  choose hA hb hi using hA
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  -- the dimensions
  obtain ⟨d, hd, hadd⟩ : ∃ d : N.CriticalClass → N.CriticalClass → ℝ,
      (N.cylinder.HasIndices N.perturbation fun z => d (z (.inl 0)) (z (.inr 0))) ∧
        ∀ s t u, d s t + d t u = d s u := by
    obtain ⟨-, d, -, hd, hadd, -⟩ := N.cylinder.exists_hasIndices (P := N.perturbation)
      (Q := fun k => (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).perturbation)
      (by simp [hE]) hE hN' (N.isAdapted_family Unit) fun k => SliceDatum.isAdapted_family _ Unit
    exact ⟨d (.inl 0), hd (.inl 0), hadd (.inl 0)⟩
  have hg := (isMorse hN hC h).isGrading hE hd hadd
  obtain ⟨e, he⟩ := SliceTerm.IsRegular.exists_sliceEnergy_le hE hN hC k
  have := N.term.finite_criticalClass hN
  -- almost all of the instantons have the same limits
  let p (z : N.CriticalClass × N.CriticalClass) (n : ℕ) : Prop :=
    A n ∈ N.cylinder.withLimits (limits z.1 z.2) ∧
      (∀ k, ∃ r, (N.cylinder.toEnd k).IsSolutionAfter (A n) r) ∧
        8 * N.bundle.cylinder.charge (A n) + d z.1 z.2 ≤ k ∧ ∫ t, N.bundle.sliceEnergy (A n) t ≤ e
  obtain ⟨z, hz⟩ : ∃ z, ∀ᶠ n in (l : Filter ℕ), p z n := by
    by_contra! h1
    obtain ⟨n, h2, h3⟩ := ((hc.eventually (hN.eventually_isRegular_add hR)).and
      (eventually_all.2 h1)).exists
    obtain ⟨s, s', h4, h5, h6⟩ := exists_charge_le hN hC hR hd h2.1 h2.2 (hA n) (hb n) (hi n)
    exact h3 (s, s') ⟨h4, h5, h6, he κ R (c n) hR h2.2 (A n) (hA n) (hb n) (hi n)⟩
  obtain ⟨n₀, h0⟩ := hz.exists
  classical
  let φ (n : ℕ) : ℕ := if p z n then n else n₀
  have hφ (n : ℕ) : p z (φ n) := by
    by_cases hn : p z n
    · rwa [show φ n = n from if_pos hn]
    · rwa [show φ n = n₀ from if_neg hn]
  have hφ' : ∀ᶠ n in (l : Filter ℕ), φ n = n := hz.mono fun n hn => if_pos hn
  obtain ⟨T, s, s', B, m, hT, hB, hBk⟩ := exists_isTrajectoryLimit_le (c := fun n => c (φ n))
    (A := fun n => A (φ n)) hN hR hl (hc.congr' (hφ'.mono fun n hn => congrArg c hn.symm)) hg
    (fun n => (hA (φ n)).toIsSolutionOn) (fun n => (hφ n).1) (fun n => (hφ n).2.1) (C := e) (m := k)
    (fun n a b hab => by
      rw [intervalIntegral.integral_of_le hab]
      exact (setIntegral_le_integral (hA (φ n)).integrable (ae_of_all _ fun t =>
        QuaternionBundle.sliceEnergy_nonneg _ t)).trans (hφ n).2.2.2)
    (fun n => (hφ n).2.2.1) fun n => t (φ n)
  have hx := hB.mem_between
  obtain ⟨b, hb, -⟩ := hg.exists_nat hB.isSolutionOn hB.exists_norm_le hx hB.integrable
  rw [between_eq] at hx
  have hB' := isInstanton_of_mem_withLimits hB.isSolutionOn hx
  have hm : (8 * m + b : ℤ) ≤ k := by
    have : (8 * m + b : ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain rfl : m = 0 := by omega
  obtain ⟨X, Y, hX, h1, -⟩ := exists_index_eq hN hC hd hN (fun _ => .rfl)
    (fun _ _ _ _ => rfl) hB' hB.exists_norm_le
  have h2 := QuaternionBundle.Ends.eq_of_mem_withLimits hX hx
  have h3 : d ⟦X⟧ ⟦Y⟧ = d s s' := congrArg₂ d (congrFun h2 (.inl 0)) (congrFun h2 (.inr 0))
  refine ⟨B, ⟨hB', hB.exists_norm_le, ?_⟩, fun r hr => ?_⟩
  · have h4 : ((N.term.line.sliceDeriv hB'.isConnection hB.exists_norm_le hC 0).toLinearMap.index :
        ℝ) ≤ k := by
      rw [h1, h3]
      simpa using hBk
    exact_mod_cast h4
  · filter_upwards [hB.eventually_norm_le hT hr, hφ'] with n hn h3
    have h4 : timeSlice (A (φ n) ∘ translate N.Slice (t (φ n))) 0 = timeSlice (A n) (t n) := by
      rw [h3]
      exact funext fun y => PiLp.ext fun i => congrArg (fun s => A n (s, y) i.succ) (zero_add _)
    rwa [h4] at hn

end SliceDatum

namespace SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  [ConnectedSpace N] {T : MetricFrame J N 3} {F : QuaternionBundle T} {S : SliceTerm F} {C : ℝ≥0}

/-- **Small multiples of directions make no new instantons of small index**, if these directions
vanish near the slices of the given ones: then they vanish near those of the new ones too. -/
theorem IsRegular.eventually_near (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) {k : ℤ} (hk : k < 8)
    (h : ∀ A ∈ S.smallInstantons hC 0, S.IsRegularWith ∅ A) {n : ℕ} {R : Fin n → SliceTerm F}
    (hR : ∀ j, S.IsDirection (R j)) (hR' : ∀ j, ∀ A ∈ S.smallInstantons hC k,
      ∀ᶠ B in F.near (timeSlice A 0), (R j).toFun B = 0) :
    ∀ᶠ c in 𝓝 (0 : Fin n → ℝ), ∀ A ∈ (S + combination R c).smallInstantons hC k,
      ∀ j t, ∀ᶠ B in F.near (timeSlice A t), (R j).toFun B = 0 := by
  obtain rfl := BorelSpace.measurable_eq (α := N)
  let _ := borel N
  by_contra h0
  rw [not_eventually] at h0
  push Not at h0
  obtain ⟨c, hc, h1⟩ := exists_seq_forall_of_frequently h0
  choose A hA j t ht using h1
  obtain ⟨B, hB, h2⟩ := SliceDatum.exists_limit (N := ⟨N, T, F, S⟩) hS hC hE hR hk h
    (Ultrafilter.of_le atTop) (hc.mono_left (Ultrafilter.of_le atTop)) hA t
  choose r hr h3 using fun j => exists_forall_near (hR' j B hB)
  obtain ⟨m, hm⟩ := (eventually_all.2 fun j => h2 (r j) (hr j)).exists
  obtain ⟨u, hu, hm⟩ := hm (j m)
  exact ht m ((h3 (j m) _ u hu hm).mono fun B => not_not_intro)

end SliceTerm

end FurtherProofs.InstantonKnot
