/-
The exchange of the heights of the two ends of an arc.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.StripPush
import Canon.Lemmas.QuantumTrace.SLn.Classical.PairWindow
import Canon.Lemmas.Skein.SLnCut.MixedExchange
import Canon.Lemmas.Skein.SLnCut.PlugCongr

/-!
# The exchange of the ends of an arc

The two ends of an arc, when they lie in one chart at the boundary, exchange their heights at the
cost of arcs with other states.  This is triangular for the order of the states, so the arcs with
increasing states span the same submodule for both orders of the heights.

## Main definitions

* `FurtherTheorems.SLnQuantumTrace.endStates b i j`: the states `i` and `j` on the ends of an arc.

## Main statements

* `FurtherTheorems.SLnQuantumTrace.mk_riseWeb_exchange`: the exchange.
* `FurtherTheorems.SLnQuantumTrace.span_riseWeb_eq`: the span of the arcs with increasing states.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.RiseArcs Skein.WallTangle

noncomputable section

namespace FurtherTheorems.SLnQuantumTrace

section Weights

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ}

/-- The weight of the exchange of two states is a unit. -/
theorem isUnit_negSwap (v : Rˣ) (a b : Fin n) : IsUnit (SLnSkein.negSwap v a b) := by
  unfold SLnSkein.negSwap
  refine (Units.isUnit _).mul ?_
  split_ifs
  exacts [Units.isUnit _, isUnit_one]

/-- **Exchanges of ends keep the span of the arcs with increasing states**: an exchange is
triangular for the order of the second states. -/
theorem span_eq_of_exchange {M : Type*} [AddCommGroup M] [Module R M] {X Y : Fin n → Fin n → M}
    {u : Fin n → R} (h : ∀ i j, X i j = SLnSkein.negSwap v j (Fin.rev i) • Y i j +
      capWeight v i j • ∑ x, (u x * SLnSkein.negStay v j x) • Y (Fin.rev x) x) :
    Submodule.span R {z | ∃ i j, i < j ∧ X i j = z} =
      Submodule.span R {z | ∃ i j, i < j ∧ Y i j = z} := by
  have key : ∀ (N : Submodule R M) (i j : Fin n), i < j → (∀ k l, k < l → j < l → Y k l ∈ N) →
      capWeight v i j • ∑ x, (u x * SLnSkein.negStay v j x) • Y (Fin.rev x) x ∈ N := by
    intro N i j hij hN
    by_cases he : i = Fin.rev j
    · refine N.smul_mem _ (sum_mem fun x _ => ?_)
      by_cases hx : j < x
      · refine N.smul_mem _ (hN _ _ ?_ hx)
        exact (Fin.rev_lt_rev.2 hx).trans (he ▸ hij.trans hx)
      · rw [SLnSkein.negStay, if_neg hx, mul_zero, mul_zero, zero_smul]
        exact N.zero_mem
    · rw [capWeight, if_neg he, zero_smul]
      exact N.zero_mem
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, j, hij, rfl⟩
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, hij, rfl⟩))
      (key _ i j hij fun k l hkl _ => Submodule.subset_span ⟨k, l, hkl, rfl⟩)
  · rintro _ ⟨i, j, hij, rfl⟩
    induction j using WellFoundedGT.induction generalizing i with
    | ind j ih =>
      refine (Submodule.smul_mem_iff_of_isUnit _ (isUnit_negSwap v j (Fin.rev i))).1 ?_
      rw [← add_sub_cancel_right (_ • Y i j), ← h]
      exact sub_mem (Submodule.subset_span ⟨i, j, hij, rfl⟩) (key _ i j hij fun k l hkl hjl =>
        ih l hjl k hkl)

end Weights

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ} {R : Type*} [CommRing R]
  {v : Rˣ}

/-- The states of an arc with the state `j` at the end `b` and the state `i` at the other one. -/
def endStates (b : Bool) (i j : Fin n) (_ : Fin 1) (b' : Bool) : Fin n :=
  if b' = b then j else i

/-- **The exchange of the ends of an arc.**  The two ends of an arc, the higher one at `(0, -1)` and
the lower one at `(0, 1)` of a chart at the boundary, exchange their heights. -/
theorem mk_riseWeb_exchange [T2Space S] {χ : EuclideanHalfSpace 2 → S} (hχ : IsOrientedHalfDisc o χ)
    {c : ℝ → S} (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c) {b : Bool}
    (h0 : c (endTime b) = χ (halfPlanePt 0 (-1))) (h1 : c (endTime !b) = χ (halfPlanePt 0 1))
    (ht0 : IsTransverseEnd c (endTime b)) (ht1 : IsTransverseEnd c (endTime !b)) {η η' : ℝ → ℝ}
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False)
    (hs' : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η') fun _ _ => False)
    (hη : η (endTime !b) < η (endTime b)) (hη' : η' (endTime b) < η' (endTime !b)) (i j : Fin n) :
    StatedSLnSkein.mk o R v (riseWeb hc hs (endStates b i j)) =
      SLnSkein.negSwap v j (Fin.rev i) •
          StatedSLnSkein.mk o R v (riseWeb hc hs' (endStates b i j)) +
        capWeight v i j • ∑ x : Fin n,
          ((((SLnSkein.wallConst v (Fin.rev x))⁻¹ : Rˣ) : R) * SLnSkein.negStay v j x) •
            StatedSLnSkein.mk o R v (riseWeb hc hs' (endStates b (Fin.rev x) x)) := by
  obtain ⟨ψ, κ, hP⟩ := exists_isPairWindow hχ hc (a := (0, b)) (b := (0, !b)) h0 h1 ht0 ht1
  set loc : Fin 2 → Fin 1 × Bool := ![(0, b), (0, !b)] with hloc
  have hall : ∀ p, ∃ i, loc i = p := fun ⟨k, b'⟩ => by
    obtain rfl := Subsingleton.elim k 0
    by_cases h : b' = b
    · exact ⟨0, by rw [h]; rfl⟩
    · exact ⟨1, by rw [show b' = !b by cases b <;> cases b' <;> simp_all]; rfl⟩
  have hout : ∀ {q : Fin 1 × Bool → Prop} p, (∀ i, loc i ≠ p) → q p := fun p hp =>
    absurd (hall p) (not_exists.2 hp)
  -- heights which are `1` and `-1` at the two ends
  let η₁ : ℝ → ℝ := fun t => bif b then 2 * t - 1 else 1 - 2 * t
  have e0 : RiseArcs.endHeight (fun _ : Fin 1 => η₁) (loc 0) = 1 := by
    cases b <;> norm_num [η₁, hloc, RiseArcs.endHeight, endTime]
  have e1 : RiseArcs.endHeight (fun _ : Fin 1 => η₁) (loc 1) = -1 := by
    cases b <;> norm_num [η₁, hloc, RiseArcs.endHeight, endTime]
  have h₁ : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η₁) fun _ _ => False :=
    SLnInjective.isSeparated_single
      (by cases b <;> simp only [η₁, cond_true, cond_false] <;> fun_prop)
      fun _ => by cases b <;> norm_num [η₁]
  have hwidth : ∀ i, |RiseArcs.endHeight (fun _ : Fin 1 => η₁) (loc i) - 0| ≤ 3 := fun i => by
    fin_cases i
    · exact (congrArg (fun x : ℝ => |x - 0|) e0).trans_le (by norm_num)
    · exact (congrArg (fun x : ℝ => |x - 0|) e1).trans_le (by norm_num)
  have hwall : ∀ i, endWall (𝓡∂ 2) (fun _ : Fin 1 => c) (loc i) =
      endWall (𝓡∂ 2) (fun _ : Fin 1 => c) (loc 0) := by
    have hpre : IsPreconnected (range fun s => χ (halfPlanePt 0 s)) :=
      isPreconnected_range (hχ.1.continuous.comp
        (continuous_halfPlanePt.comp (continuous_const.prodMk continuous_id)))
    have hsub : (range fun s => χ (halfPlanePt 0 s)) ⊆ (𝓡∂ 2).boundary S := by
      rintro _ ⟨s, rfl⟩
      exact (hχ.2.2.2 _).2 (by rw [halfPlanePt_val_zero, max_self])
    intro i
    fin_cases i
    · rfl
    · refine connectedComponentIn_eq (hpre.subset_connectedComponentIn ⟨1, h1.symm⟩ hsub
        ⟨-1, h0.symm⟩)
  have hneq : (![1, -1] : Fin 2 → ℝ) 0 ≠ (![1, -1] : Fin 2 → ℝ) 1 := by norm_num
  have hinj : ∀ h : Fin 2 → ℝ, h 0 ≠ h 1 → Function.Injective h := fun h h01 i i' e => by
    fin_cases i <;> fin_cases i'
    exacts [rfl, absurd e h01, absurd e.symm h01, rfl]
  have habs : ∀ i, |(![1, -1] : Fin 2 → ℝ) i| ≤ 3 := fun i => by fin_cases i <;> norm_num
  have hB := hP.isBase (n := n) hc h₁ hwidth hout hwall habs (hinj _ hneq)
  set s₀ : Fin 1 → Bool → Fin n := fun _ _ => i
  have hT : ∀ (h : Fin 2 → ℝ) (st : Fin 2 → Fin n), (∀ i, |h i| ≤ 3) → h 0 ≠ h 1 →
      IsTangle (fun i => (loc i).2) pairLine
        (levelTangle (fun i => (loc i).2) pairLine pairLine h st) := fun h st hh h01 =>
    isTangle_level abs_pairLine injective_pairLine abs_pairLine hh (hinj h h01)
  -- an arc is the web of two level legs
  have key : ∀ (h : Fin 2 → ℝ) (hh : ∀ i, |h i| ≤ 3) (h01 : h 0 ≠ h 1) {η : ℝ → ℝ}
      (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False)
      (_ : η (endTime b) < η (endTime !b) ↔ h 0 < h 1) (st : Fin 2 → Fin n),
      StatedSLnSkein.mk o R v (hB.plug s₀ (hT h st hh h01)) =
        StatedSLnSkein.mk o R v (riseWeb hc hs (endStates b (st 1) (st 0))) := by
    intro h hh h01 η hs hord st
    have hb : (!b) ≠ b := by cases b <;> simp
    obtain ⟨f, v, s⟩ := hB.plug_eq_of_eqOn (s := s₀) (s' := endStates b (st 1) (st 0))
      (hT h st hh h01) (hP.eqOn_plug hB st) (fun i => by
        fin_cases i
        · exact (if_pos rfl).symm
        · exact (if_neg hb).symm) hout
    refine StatedSLnSkein.mk_eq_of_isotopic (isotopic_of_apart hc
      (hP.isApart h₁ hwidth hout hwall hh (hinj h h01)) hs.isApart (fun p q _ => ?_) _ f v s
      rfl rfl rfl)
    obtain ⟨x, rfl⟩ := hall p
    obtain ⟨y, rfl⟩ := hall q
    rw [hP.windowHeight_endTime x, hP.windowHeight_endTime y, add_lt_add_iff_left]
    have hne := hs.end_ne (0, b) (0, !b) (by simp) (hwall 1).symm
    fin_cases x <;> fin_cases y
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · exact hord.symm
    · change h 1 < h 0 ↔ η (endTime !b) < η (endTime b)
      rw [← not_le, ← not_le, h01.le_iff_lt, hne.le_iff_lt]
      exact (not_congr hord).symm
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  have hsw : ∀ i, |((![1, -1] : Fin 2 → ℝ) ∘ Equiv.swap 0 1) i| ≤ 3 := fun i => habs _
  have hsw' : ((![1, -1] : Fin 2 → ℝ) ∘ Equiv.swap 0 1) 0 ≠
      ((![1, -1] : Fin 2 → ℝ) ∘ Equiv.swap 0 1) 1 := by
    norm_num
  have h := hB.mk_plug_level_mixed (R := R) (v := v) s₀ (a := pairLine) (h := ![1, -1])
    (st := ![j, i]) (i := 0) (j := 1) (fun x => by fin_cases x <;> norm_num [pairLine]) abs_pairLine
    habs (by norm_num [pairLine]) (by cases b <;> simp [hloc]) (by norm_num) (hT _ _ habs hneq)
    (fun g => hT _ g hsw hsw')
  have k0 := key _ habs hneq hs (iff_of_false hη.not_gt (by norm_num))
  have k1 := key _ hsw hsw' hs' (iff_of_true hη' (by norm_num))
  simpa only [k0, k1, Function.update_self, Function.update_of_ne zero_ne_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

/-- **The heights of the ends do not matter** for the span of the arcs with increasing states. -/
theorem span_riseWeb_eq [T2Space S] {χ : EuclideanHalfSpace 2 → S} (hχ : IsOrientedHalfDisc o χ)
    {c : ℝ → S} (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c) {b : Bool}
    (h0 : c (endTime b) = χ (halfPlanePt 0 (-1))) (h1 : c (endTime !b) = χ (halfPlanePt 0 1))
    (ht : ∀ b, IsTransverseEnd c (endTime b))
    (hw : connectedComponentIn ((𝓡∂ 2).boundary S) (c (endTime !b)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (c (endTime b))) {η η' : ℝ → ℝ}
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False)
    (hs' : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η') fun _ _ => False) :
    Submodule.span R {z | ∃ i j : Fin n, i < j ∧
        StatedSLnSkein.mk o R v (riseWeb hc hs (endStates b i j)) = z} =
      Submodule.span R {z | ∃ i j : Fin n, i < j ∧
        StatedSLnSkein.mk o R v (riseWeb hc hs' (endStates b i j)) = z} := by
  have hne : ∀ {η : ℝ → ℝ},
      IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) (fun _ _ => False) →
        η (endTime !b) ≠ η (endTime b) := fun hs => hs.end_ne (0, !b) (0, b) (by simp) hw
  have iso : (η (endTime !b) < η (endTime b) ↔ η' (endTime !b) < η' (endTime b)) →
      ∀ s : Fin 1 → Bool → Fin n, StatedSLnSkein.mk o R v (riseWeb hc hs s) =
        StatedSLnSkein.mk o R v (riseWeb hc hs' s) := fun h s => by
    have h' : η (endTime b) < η (endTime !b) ↔ η' (endTime b) < η' (endTime !b) := by
      rw [← not_le, ← not_le, (hne hs).le_iff_lt, (hne hs').le_iff_lt, h]
    refine StatedSLnSkein.mk_eq_of_isotopic
      (isotopic_riseWeb hc hs hs' (fun ⟨_, x⟩ ⟨_, y⟩ _ => ?_) s)
    cases b <;> cases x <;> cases y <;>
      first | exact iff_of_false (lt_irrefl _) (lt_irrefl _) | exact h | exact h'
  rcases (hne hs).lt_or_gt with h | h <;> rcases (hne hs').lt_or_gt with h' | h'
  · simp only [iso (iff_of_true h h')]
  · exact span_eq_of_exchange (mk_riseWeb_exchange hχ hc h0 h1 (ht _) (ht _) hs hs' h h')
  · exact (span_eq_of_exchange (mk_riseWeb_exchange hχ hc h0 h1 (ht _) (ht _) hs' hs h' h)).symm
  · simp only [iso (iff_of_false h.not_gt h'.not_gt)]

end FurtherTheorems.SLnQuantumTrace
