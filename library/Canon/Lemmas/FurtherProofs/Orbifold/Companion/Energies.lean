/-
The energies of solutions of small dimension on bundles which are the same on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.EnergyBound
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.EndConstants
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.WeightedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Directions
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FixedProblem

/-!
# The energies of solutions of small dimension

On bundles over a four-orbifold which are the same on the ends, the dimensions of solutions are
bounded below, and solutions of dimension at most one have bounded energy.  The bounds do not depend
on the perturbation, if it is small in the mean up to some time and that of the slices afterwards.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_lintegral_energyDensity_le`: the
  dimension bounds the energy, for all bundles.
-/

open scoped Manifold ContDiff ENNReal
open Set Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

/-- **The numbers of the bundles** which are the same on the ends are bounded together. -/
private theorem exists_forall_abs_le [Finite κ] (hN : ∀ k, (N k).IsMorse) {C : Set M}
    (hC : IsClosed C) (hW : ∀ x, 0 < W.time x → x ∈ C)
    (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hM : IsSharp I M) (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hI' : ∀ x : M, HasSignChart 4 I x) :
    ∃ K : ℝ, ∀ {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} (h : F'.IsRelative F C)
      (Q : Perturbation F') (c : (∀ k, (N k).CriticalClass) → ℝ),
        (∃ R, ∀ k, ((h.ends W hW).toEnd k).IsSliceTermAfter Q.toFun R) →
          (h.ends W hW).HasIndices Q c → ∀ x, |c x| ≤ K := by
  cases nonempty_fintype κ
  have hN' (k : κ) := (hN k).isRegular
  have (k : κ) := (hN k).connectedSpace
  have (k : κ) := (hN k).finite
  by_contra! hcon
  choose T' F' h Q c hQ hc x hx using fun n : ℕ => hcon n
  -- a family which is that of the slices far out
  obtain ⟨P, -, hP, -, -, -, -, hPC⟩ := W.exists_weightedFamily (fun k => (N k).term)
    (Z := fun _ => univ) (fun _ => isClosed_univ)
    (fun k f g hfg => congrArg _ (funext fun y => hfg y trivial))
    (fun k f g hfg => congrArg _ (funext fun y => hfg y trivial))
    (φ := fun k t => Real.smoothTransition (ε k * t - 1)) (ψ := fun _ _ => 0)
    (fun k => Real.smoothTransition.contDiff.comp (by fun_prop)) (fun _ => contDiff_const)
    one_pos (R' := 2)
    (fun k t ht => ⟨Real.smoothTransition.zero_of_nonpos (by linarith), rfl⟩)
    (fun k t ht => ⟨Real.smoothTransition.one_of_one_le (by linarith), rfl⟩)
  replace hPC := hPC C fun y hy => hW y (one_pos.trans_le (W.region_subset one_pos hy))
  obtain ⟨c₀, hc₀⟩ := hP.exists_hasIndices (l := hyperfilter ℕ) hC hW hM hI hI' hN' hPC hWC h
  obtain ⟨b, hb⟩ := (finite_range fun x => |c₀ x|).bddAbove
  obtain ⟨δ, hδ⟩ := (eventually_all.2 fun k => (N k).eventually_hasGap).exists
  obtain ⟨n, h0, hn⟩ := (hc₀.and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop b).filter_mono
      Nat.hyperfilter_le_atTop)).exists
  have h1 : c n = c₀ := funext fun x => by
    rw [(hc n).eq_innerPart_add hN' (hQ n) hδ, h0.eq_innerPart_add hN'
      (hP.carry_of_isRelative (h n) hC hPC hW).isAdapted hδ]
  exact (hx n).not_ge (h1 ▸ (hb ⟨x n, rfl⟩).trans hn)

/-- **The dimension bounds the energy** of solutions on all bundles which are the same on the ends,
and it is bounded below. -/
theorem exists_forall_lintegral_energyDensity_le [Finite κ] (hN : ∀ k, (N k).IsMorse) {C : Set M}
    (hC : IsClosed C) (hW : ∀ x, 0 < W.time x → x ∈ C)
    (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hM : IsSharp I M) (hI : ∀ x : M, ¬IsClopenOnStrata I {x}) (hI' : ∀ x : M, HasSignChart 4 I x)
    (b : ℝ) : ∃ (K : ℝ) (j₀ : ℤ), ∀ {T' : MetricFrame I M 4} {F' : QuaternionBundle T'}
      (h : F'.IsRelative F C) (Q : Perturbation F') {β : ℝ}, 0 ≤ β →
        (∀ k, ((h.ends W hW).toEnd k).IsSliceTermAfter Q.toFun β) →
          (∀ A, F'.IsConnection A →
            ∫⁻ x in {x | W.time x ≤ β}, ‖Q.toFun A x‖ₑ ^ 2 ∂T.volume ≤ ENNReal.ofReal b) →
            (h.ends W hW).solutionsUpTo Q j₀ = ∅ ∧ ∀ A ∈ (h.ends W hW).solutionsUpTo Q 1,
              ∫⁻ x in {x | W.time x ≤ β}, ENNReal.ofReal (F'.energyDensity A x) ∂T.volume ≤
                ENNReal.ofReal K := by
  cases nonempty_fintype κ
  have hN' (k : κ) := (hN k).isRegular
  have (k : κ) := (hN k).connectedSpace
  obtain ⟨c, hc⟩ := W.exists_forall_abs_le hN hC hW hWC hM hI hI'
  set s := max b 0 + 4 * ∑ k, ((N k).term.bound : ℝ)
  have key {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} (h : F'.IsRelative F C)
      (Q : Perturbation F') {β : ℝ} (hβ : 0 ≤ β)
      (hQ : ∀ k, ((h.ends W hW).toEnd k).IsSliceTermAfter Q.toFun β)
      (hb : ∀ A, F'.IsConnection A →
        ∫⁻ x in {x | W.time x ≤ β}, ‖Q.toFun A x‖ₑ ^ 2 ∂T.volume ≤ ENNReal.ofReal b)
      {j : ℤ} {A : M → FormSpace} (hA : A ∈ (h.ends W hW).solutionsUpTo Q j) :
      -(2 * s / Real.pi ^ 2) - c ≤ j ∧
        ∫⁻ x in {x | W.time x ≤ β}, ENNReal.ofReal (F'.energyDensity A x) ∂T.volume ≤
          ENNReal.ofReal (Real.pi ^ 2 / 2 * (j + c) + s) := by
    obtain ⟨x, d, hd, hz, hx, hAd⟩ := hA
    obtain ⟨c₀, -, h₀, -⟩ := (h.ends W hW).exists_hasIndices hN' ⟨β, hQ⟩
      (Q := fun k => (N k).perturbation) fun k =>
        ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
    have h1 := abs_le.1 (hc h Q c₀ ⟨β, hQ⟩ h₀ x)
    obtain ⟨d', hd', h2⟩ := (show (h.ends W hW).HasIndices (Q.family Unit).fixedTerm c₀ from
      h₀).exists_hasDimension hN' ⟨β, hQ⟩ (F'.theory.isCondition_of_subsingleton fun _ _ => ())
        (fun _ => .one) hz.isField hz.equation_eq_zero hx
    obtain rfl : d = d' := by
      obtain ⟨L, hL, -, rfl⟩ := hAd
      obtain ⟨L', hL', -, rfl⟩ := hd'
      rw [hL.eq hL']
    rw [add_sub_cancel_right] at h2
    -- the ends begin after the time `β`
    have h3 := (Family.isSolution_problem_iff (fun _ _ => ()) fun _ => rfl).1 hz
    rw [Perturbation.family_term] at h3
    have hT : T'.volume = T.volume := h.isIdentification_frame.volume_eq
    have hβ' : {x | ((h.ends W hW).late hβ).time x ≤ 0} = {x | W.time x ≤ β} :=
      Set.ext fun y => show W.time y - β ≤ 0 ↔ W.time y ≤ β from sub_nonpos
    obtain ⟨h4, h5⟩ := ((h.ends W hW).late hβ).lintegral_endDensity_le_of_lintegral hN'
      (fun k A hA t y ht => hQ k A hA (t + ε k * β) y (by
        change β < ε k * (t + ε k * β)
        rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
        exact lt_add_of_pos_left β ht)) h3.1 (le_max_right b 0) (by
          rw [hβ', hT]
          exact (hb A hz.isField.1).trans (ENNReal.ofReal_le_ofReal (le_max_left b 0)))
      (((h.ends W hW).isShift_late hβ).withLimits_eq x ▸ hx)
    have h6 : (d : ℝ) ≤ j := Int.cast_le.2 hd
    have h7 : 2 * Real.pi ^ 2 * F'.charge A = Real.pi ^ 2 / 2 * (d - c₀ x) := by
      rw [h2]
      ring
    rw [h7, add_assoc] at h4 h5
    refine ⟨?_, ?_⟩
    · have h8 : 0 ≤ 2 / Real.pi ^ 2 * (Real.pi ^ 2 / 2 * (d - c₀ x) + s) :=
        mul_nonneg (by positivity) h4
      have h9 : 2 / Real.pi ^ 2 * (Real.pi ^ 2 / 2 * (d - c₀ x) + s) =
          d - c₀ x + 2 * s / Real.pi ^ 2 := by field_simp
      linarith [h1.1]
    · rw [← hT]
      refine (setLIntegral_congr_fun (W.isEndSystem.isCompact_le β).measurableSet
        fun y hy => ?_).trans_le ((setLIntegral_le_lintegral _ _).trans
          (h5.trans (ENNReal.ofReal_le_ofReal ?_)))
      · have hy' : ((h.ends W hW).late hβ).time y ≤ 0 := hβ'.symm.subset hy
        rw [endDensity, if_neg hy'.not_gt]
      · gcongr
        linarith [h1.1]
  refine ⟨Real.pi ^ 2 / 2 * ((1 : ℤ) + c) + s, ⌊-(2 * s / Real.pi ^ 2) - c⌋ - 1,
    fun h Q β hβ hQ hb => ⟨eq_empty_of_forall_notMem fun A hA => ?_,
      fun A hA => (key h Q hβ hQ hb hA).2⟩⟩
  have h1 := (key h Q hβ hQ hb hA).1
  push_cast at h1
  linarith [Int.floor_le (-(2 * s / Real.pi ^ 2) - c)]

end FurtherProofs.Orbifold.QuaternionBundle.Ends
