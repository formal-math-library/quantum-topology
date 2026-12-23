/-
Domains without a jump along some families are domains of the other families.
-/
import Canon.Lemmas.FloerAnalysis.ISO.MultiLift

/-!
# Forgetting families

Let the domain of several families of circles have a lift whose coefficients vanish along some of
them.  With other values on the circles it is a domain of the remaining families.

## Main results

* `FurtherProofs.FloerNaturality.exists_localSplit`: combinations of cut functions are continuous
  near a point up to an integral function that is continuous off the cuts.
* `FurtherProofs.FloerNaturality.exists_forget`: the domain of the remaining families.
-/

open Set Filter Topology FloerAnalysis FloerAnalysis.Isotopy

namespace FurtherProofs.FloerNaturality

variable {X : Type*} [TopologicalSpace X] {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Near every point a combination of cut functions is the sum of a continuous function and an
integral function that is continuous off the cuts. -/
theorem exists_localSplit (F : CutFamily X ι) (n : ι → ℤ) (p : X) :
    ∃ (W : Set X) (E : X → ℝ) (J : X → ℤ), IsOpen W ∧ p ∈ W ∧ ContinuousOn E W ∧
      ContinuousOn J (W \ F.union) ∧ ∀ x ∈ W, F.combo n x = E x + J x := by
  classical
  by_cases hp : p ∈ F.union
  · obtain ⟨i, hi⟩ := F.mem_union.1 hp
    obtain ⟨U, Up, Um, g, hU, hpU, hUN, hUp, hUm, -, -, hdis, hcov, -, -, hg, hgp, hgm⟩ :=
      (F.isCut i).sides p hi _ (F.others_compl_mem_nhds hi)
    refine ⟨U, fun x => n i * g x + F.combo (Function.update n i 0) x,
      fun x => if x ∈ Up then -n i else 0, hU, hpU, ?_, ?_, fun x hx => ?_⟩
    · refine (continuousOn_const.mul hg).add fun x hx => (F.continuousAt_combo _ fun k hk => ?_
        ).continuousWithinAt
      rcases eq_or_ne k i with rfl | hki
      · exact Function.update_self ..
      · exact absurd (mem_iUnion₂.2 ⟨k, hki, hk⟩) (hUN hx)
    · intro x hx
      have hxs : x ∈ Up ∪ Um := hcov ▸ ⟨hx.1, fun h => hx.2 (F.mem_union.2 ⟨i, h⟩)⟩
      rcases hxs with h | h
      · exact (continuousAt_const.congr (f := fun _ => -n i) (by
          filter_upwards [hUp.mem_nhds h] with y hy
          rw [if_pos hy])).continuousWithinAt
      · exact (continuousAt_const.congr (f := fun _ => (0 : ℤ)) (by
          filter_upwards [hUm.mem_nhds h] with y hy
          rw [if_neg (disjoint_right.1 hdis hy)])).continuousWithinAt
    · rw [F.combo_eq_add n i]
      by_cases hxp : x ∈ Up
      · simp only [if_pos hxp, hgp x hxp]
        push_cast
        ring
      · simp only [if_neg hxp, hgm x ⟨hx, hxp⟩]
        push_cast
        ring
  · exact ⟨F.unionᶜ, F.combo n, 0, F.isClosed_union.isOpen_compl, hp,
      fun x hx => (F.continuousAt_combo_of_notMem n hx).continuousWithinAt, continuousOn_const,
      fun x _ => by simp⟩

variable {F : κ → CutFamily X ι} {φ : X → ℤ} {N : κ → ι → ℤ} {L : C(X, ℝ)}

/-- **Forgetting families.**  A domain whose lift has coefficients along the families in `R` only is
split along each of them and the others in `R`, after a change of its values on the circles. -/
theorem exists_forget (hL : ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x)
    {R : Set κ} (hR : ∀ a ∉ R, N a = 0) :
    ∃ φ' : X → ℤ, (∀ x ∉ ⋃ a, (F a).union, φ' x = φ x) ∧
      ∀ a ∈ R, IsSplit (F a).union (⋃ b ∈ {b | b ∈ R ∧ b ≠ a}, (F b).union) φ' := by
  classical
  have hint : ∀ x, ∃ m : ℤ, (m : ℝ) = L x - ∑ a, (F a).combo (N a) x := by
    have h : ∀ x, ((L x : ℝ) : AddCircle (1 : ℝ)) =
        ((∑ a, (F a).combo (N a) x : ℝ) : AddCircle (1 : ℝ)) := by
      refine congrFun (Continuous.ext_on (dense_compl_iUnion (F := F))
        ((AddCircle.continuous_mk' 1).comp L.continuous) ?_ fun z hz => ?_)
      · simp only [← QuotientAddGroup.mk'_apply, map_sum]
        exact continuous_finsetSum _ fun l _ => (F l).continuous_coe_combo (N l)
      · show ((L z : ℝ) : AddCircle (1 : ℝ)) = _
        rw [hL z hz, AddCircle.coe_add, (AddCircle.coe_eq_zero_iff 1).2 ⟨φ z, by simp⟩, zero_add]
    intro x
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1
      (show ((L x - ∑ a, (F a).combo (N a) x : ℝ) : AddCircle (1 : ℝ)) = 0 by
        rw [AddCircle.coe_sub, h x, sub_self])
    exact ⟨m, by simpa using hm⟩
  choose φ' hφ' using hint
  refine ⟨φ', fun x hx => ?_, fun a ha p => ?_⟩
  · have := hφ' x
    rw [hL x hx, add_sub_cancel_right] at this
    exact_mod_cast this
  have hlocal : ∀ b, ∃ (W : Set X) (E : X → ℝ) (J : X → ℤ), IsOpen W ∧ p ∈ W ∧ ContinuousOn E W ∧
      ContinuousOn J (W \ (F b).union) ∧ (∀ x ∈ W, (F b).combo (N b) x = E x + J x) ∧
      (b ∉ R → ContinuousOn J W) := fun b => by
    by_cases hb : b ∈ R
    · obtain ⟨W, E, J, hW, hpW, hE, hJ, h⟩ := exists_localSplit (F b) (N b) p
      exact ⟨W, E, J, hW, hpW, hE, hJ, h, fun h => absurd hb h⟩
    · exact ⟨univ, 0, 0, isOpen_univ, mem_univ _, continuousOn_const, continuousOn_const,
        fun x _ => by simp [hR b hb], fun _ => continuousOn_const⟩
  choose W E J hW hpW hE hJ hEJ hJR using hlocal
  set V : Set X := ⋂ b, W b
  have hV : IsOpen V := isOpen_iInter_of_finite hW
  have hsum : ∀ x ∈ V, ((φ' x + ∑ b, J b x : ℤ) : ℝ) = L x - ∑ b, E b x := fun x hx => by
    push_cast
    rw [hφ', Finset.sum_congr rfl fun b _ => hEJ b x (mem_iInter.1 hx b),
      Finset.sum_add_distrib]
    ring
  have he : ContinuousOn (fun x => φ' x + ∑ b, J b x) V := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff]
    exact (L.continuous.continuousOn.sub (continuousOn_finsetSum _ fun b _ =>
      (hE b).mono (iInter_subset _ _))).congr hsum
  refine ⟨V, hV, mem_iInter.2 hpW, fun x => -J a x,
    fun x => φ' x + ∑ b, J b x - ∑ b ∈ Finset.univ.erase a, J b x,
    ((hJ a).mono fun x hx => ⟨mem_iInter.1 hx.1 a, hx.2⟩).neg,
    (he.mono sdiff_subset).sub (continuousOn_finsetSum _ fun b hb => ?_), fun x _ => ?_⟩
  · by_cases hbR : b ∈ R
    · exact (hJ b).mono fun x hx => ⟨mem_iInter.1 hx.1 b, fun h => hx.2
        (mem_iUnion₂.2 ⟨b, ⟨hbR, (Finset.mem_erase.1 hb).1⟩, h⟩)⟩
    · exact (hJR b hbR).mono fun x hx => mem_iInter.1 hx.1 b
  · show φ' x = -J a x + (φ' x + ∑ b, J b x - ∑ b ∈ Finset.univ.erase a, J b x)
    rw [← Finset.add_sum_erase _ (fun b => J b x) (Finset.mem_univ a)]
    ring

end FurtherProofs.FloerNaturality
