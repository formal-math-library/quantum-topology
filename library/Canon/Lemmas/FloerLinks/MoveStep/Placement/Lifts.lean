/-
Lifting chains of segments to the link they draw.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Radial
import Canon.Lemmas.FloerLinks.MoveStep.Placement.ChainSystem
import Canon.Lemmas.FloerLinks.MovieDegree.DiagramLift

/-!
# Lifted chains

A chain of segments of a diagram drawn on a link lifts to an interval of one component.  Radial
changes of parameters move points along a segment that leaves a circle.

## Main results

* `FloerLinks.MovePlacement.exists_chainLift`: the lifted chain.
* `FloerLinks.MovePlacement.eq_end_of_vertex`: a vertex lies on segments only as an end.
* `FloerLinks.MovePlacement.exists_radialReparam`: the change of parameters.
-/

noncomputable section

open Real Set GlFoam FoamCat
open scoped Manifold ContDiff

namespace FloerLinks.MovePlacement

variable {D : DrawnDiagram} {n : ℕ}

/-- A link repeats itself after a whole number of turns. -/
theorem link_add_int {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (i : Fin n) (x : ℝ) (k : ℤ) : L i (x + k * (2 * π)) = L i x :=
  (L.periodic' i).int_mul k x

/-- **The lifted chain.**  A chain of segments lifted piece by piece is an interval of one
component. -/
theorem exists_chainLift {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}
    (hu : ∀ e, ContinuousOn (u e) (Icc 0 1) ∧ StrictMonoOn (u e) (Icc 0 1))
    (hjoin : ∀ e e', D.tail e' = D.head e → L (comp e') (u e' 0) = L (comp e) (u e 1))
    (C : EdgeChain D) :
    ∃ (i : Fin n) (w : ℝ → ℝ), ContinuousOn w (Icc 0 1) ∧ StrictMonoOn w (Icc 0 1) ∧
      ∀ j < C.length, ∀ τ ∈ Icc (C.lo j) (C.hi j),
        L i (w (C.time j τ)) = L (comp (C.edge j)) (u (C.edge j) τ) := by
  set cl : ℕ → ℝ → ℝ := fun j t => max 0 (min 1 (t * C.length - j)) with hcl
  have hclmem : ∀ j t, cl j t ∈ Icc (0 : ℝ) 1 := fun j t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclmono : ∀ j, Monotone (cl j) := fun j s t h =>
    max_le_max le_rfl (min_le_min le_rfl
      (sub_le_sub_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) _))
  set q : ℕ → ℝ → ℝ := fun j t => C.lo j + cl j t * (C.hi j - C.lo j) with hq
  have hqmem : ∀ j < C.length, ∀ t, q j t ∈ Icc (C.lo j) (C.hi j) := fun j hj t => by
    obtain ⟨-, hlt, -⟩ := C.lo_lt_hi hj
    obtain ⟨h0, h1⟩ := hclmem j t
    simp only [hq]
    constructor <;> nlinarith
  have hqunit : ∀ j < C.length, ∀ t, q j t ∈ Icc (0 : ℝ) 1 := fun j hj t =>
    ⟨(C.lo_lt_hi hj).1.trans (hqmem j hj t).1, (hqmem j hj t).2.trans (C.lo_lt_hi hj).2.2⟩
  set d : ℕ → ℝ → ℝ := fun j t => u (C.edge j) (q j t) - u (C.edge j) (C.lo j) with hd
  set w : ℝ → ℝ := fun t => u (C.edge 0) (C.lo 0) + ∑ j ∈ Finset.range C.length, d j t with hw
  have hlo : ∀ j < C.length, C.lo j ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨(C.lo_lt_hi hj).1, (C.lo_lt_hi hj).2.1.le.trans (C.lo_lt_hi hj).2.2⟩
  have hhi : ∀ j < C.length, C.hi j ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨(C.lo_lt_hi hj).1.trans (C.lo_lt_hi hj).2.1.le, (C.lo_lt_hi hj).2.2⟩
  have hdmono : ∀ j < C.length, Monotone (d j) := fun j hj s t h =>
    sub_le_sub_right ((hu _).2.monotoneOn (hqunit j hj s) (hqunit j hj t) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (hclmono j h) (sub_pos.2 (C.lo_lt_hi hj).2.1).le))) _
  -- the sum at a time on the `j`-th segment
  have hval : ∀ j < C.length, ∀ τ ∈ Icc (C.lo j) (C.hi j), w (C.time j τ) =
      u (C.edge 0) (C.lo 0) + (∑ i ∈ Finset.range j,
        (u (C.edge i) (C.hi i) - u (C.edge i) (C.lo i))) +
        (u (C.edge j) τ - u (C.edge j) (C.lo j)) := by
    intro j hj τ hτ
    obtain ⟨-, hlt, -⟩ := C.lo_lt_hi hj
    set s := (τ - C.lo j) / (C.hi j - C.lo j) with hs
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 hτ.1) (sub_pos.2 hlt).le
    have hs1 : s ≤ 1 := (div_le_one (sub_pos.2 hlt)).2 (by linarith [hτ.2])
    have hmul : C.time j τ * C.length = j + s := by
      rw [EdgeChain.time, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 C.length_pos.ne')]
    have hterm : ∀ i ∈ Finset.range C.length, d i (C.time j τ) =
        (if i < j then u (C.edge i) (C.hi i) - u (C.edge i) (C.lo i) else 0) +
          if i = j then u (C.edge j) τ - u (C.edge j) (C.lo j) else 0 := by
      intro i _
      simp only [hd, hq, hcl, hmul]
      rcases lt_trichotomy i j with h | rfl | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_mul, add_sub_cancel, if_pos h,
          if_neg h.ne, add_zero]
      · rw [add_sub_cancel_left, min_eq_right hs1, max_eq_right hs0, if_neg (lt_irrefl _),
          if_pos rfl, zero_add, hs, div_mul_cancel₀ _ (sub_pos.2 hlt).ne', add_sub_cancel]
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [max_eq_left (min_le_of_right_le (by linarith)), zero_mul, add_zero, sub_self,
          if_neg h.asymm, if_neg h.ne', add_zero]
    have hfilter : (Finset.range C.length).filter (fun i => i < j) = Finset.range j := by
      ext i; simp; omega
    show _ + ∑ i ∈ _, d i _ = _
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.2 hj), ← Finset.sum_filter, hfilter, add_assoc]
  -- one component, the parameters agreeing up to whole turns
  have hoff : ∀ j < C.length, comp (C.edge j) = comp (C.edge 0) ∧ ∃ k : ℤ,
      u (C.edge 0) (C.lo 0) + (∑ i ∈ Finset.range j,
        (u (C.edge i) (C.hi i) - u (C.edge i) (C.lo i))) =
        u (C.edge j) (C.lo j) + k * (2 * π) := by
    intro j hj
    induction j with
    | zero => exact ⟨rfl, 0, by simp⟩
    | succ j ih =>
      obtain ⟨hc, k, hk⟩ := ih (Nat.lt_of_succ_lt hj)
      obtain ⟨-, h₁, h₀⟩ := C.time_next hj
      obtain ⟨he, k', hk'⟩ := L.injective' _ _ _ _ (hjoin _ _ (C.next j hj))
      refine ⟨he.trans hc, k - k', ?_⟩
      rw [Finset.sum_range_succ, ← add_assoc, hk, h₁, h₀]
      push_cast
      linarith
  refine ⟨comp (C.edge 0), w, ?_, fun s hs t ht hst => ?_, fun j hj τ hτ => ?_⟩
  · refine continuousOn_const.add (continuousOn_finsetSum _ fun j hj => ?_)
    refine ((hu _).1.comp ?_ fun t _ => hqunit j (Finset.mem_range.1 hj) t).sub continuousOn_const
    simp only [hq, hcl]
    fun_prop
  · obtain ⟨j, hj, τ, hτ, e⟩ := C.exists_time hs
    obtain ⟨-, hlt, -⟩ := C.lo_lt_hi hj
    rcases eq_or_lt_of_le hτ.2 with rfl | hτlt
    · -- the time at an end of a segment is also that at the start of the next
      rcases Nat.lt_or_ge (j + 1) C.length with hn | hn
      · obtain ⟨e', h₁, h₀⟩ := C.time_next hn
        refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum
          (fun i hi => hdmono i (Finset.mem_range.1 hi) hst.le)
          ⟨j + 1, Finset.mem_range.2 hn, ?_⟩)
        have hsj : s * C.length = ((j + 1 : ℕ) : ℝ) := by
          rw [← e, h₁, e', EdgeChain.time, h₀, sub_self, zero_div, add_zero,
            div_mul_cancel₀ _ (Nat.cast_ne_zero.2 C.length_pos.ne')]
        refine sub_lt_sub_right ((hu _).2 (hqunit _ hn s) (hqunit _ hn t) (add_lt_add_of_le_of_lt
          le_rfl (mul_lt_mul_of_pos_right ?_ (sub_pos.2 (C.lo_lt_hi hn).2.1)))) _
        have hlt' : (0 : ℝ) < t * C.length - ((j + 1 : ℕ) : ℝ) := sub_pos.2
          (hsj ▸ mul_lt_mul_of_pos_right hst (Nat.cast_pos.2 C.length_pos))
        simp only [hcl, hsj, sub_self]
        rw [min_eq_right zero_le_one, max_self]
        exact lt_max_of_lt_right (lt_min one_pos hlt')
      · have : C.time j (C.hi j) = 1 := by
          rw [EdgeChain.time, div_self (sub_pos.2 hlt).ne',
            show C.length = j + 1 by omega]
          push_cast
          exact div_self (by positivity)
        linarith [ht.2]
    refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum
      (fun i hi => hdmono i (Finset.mem_range.1 hi) hst.le) ⟨j, Finset.mem_range.2 hj, ?_⟩)
    refine sub_lt_sub_right ((hu _).2 (hqunit _ hj s) (hqunit _ hj t) (add_lt_add_of_le_of_lt
      le_rfl (mul_lt_mul_of_pos_right ?_ (sub_pos.2 hlt)))) _
    have hsj : s * C.length - j = (τ - C.lo j) / (C.hi j - C.lo j) := by
      rw [← e, EdgeChain.time, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 C.length_pos.ne'),
        add_sub_cancel_left]
    have h0 : 0 ≤ s * C.length - j :=
      hsj ▸ div_nonneg (sub_nonneg.2 hτ.1) (sub_pos.2 hlt).le
    have h1 : s * C.length - j < 1 := hsj ▸ (div_lt_one (sub_pos.2 hlt)).2 (by linarith)
    have hlt' : s * C.length - j < t * C.length - j :=
      sub_lt_sub_right (mul_lt_mul_of_pos_right hst (Nat.cast_pos.2 C.length_pos)) _
    simp only [hcl]
    rw [min_eq_right h1.le, max_eq_right h0]
    exact lt_max_of_lt_right (lt_min h1 hlt')
  · obtain ⟨hc, k, hk⟩ := hoff j hj
    rw [hval j hj τ hτ, hk, show u (C.edge j) (C.lo j) + k * (2 * π) +
      (u (C.edge j) τ - u (C.edge j) (C.lo j)) = u (C.edge j) τ + k * (2 * π) by ring,
      link_add_int, hc]

/-- A vertex of a diagram lies on a segment only as one of its ends. -/
theorem eq_end_of_vertex {y : ℝ × ℝ} (hy : ∃ e, y = D.tail e ∨ y = D.head e) {e : Fin D.numEdges}
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (h : edgePoint D e τ = y) : τ = 0 ∨ τ = 1 := by
  obtain ⟨e', hy⟩ := hy
  have key : y ∈ ({D.tail e, D.head e} : Set (ℝ × ℝ)) → τ = 0 ∨ τ = 1 := by
    rintro (hy | hy) <;> rw [← h] at hy
    exacts [.inl (segmentPoint_injective D e (hy.trans (AffineMap.lineMap_apply_zero _ _).symm)),
      .inr (segmentPoint_injective D e (hy.trans (AffineMap.lineMap_apply_one _ _).symm))]
  refine key ?_
  by_cases hee : e = e'
  · subst hee
    exact hy
  obtain ⟨τ', hτ', h'⟩ : ∃ τ', (τ' = 0 ∨ τ' = 1) ∧ edgePoint D e' τ' = y := by
    rcases hy with rfl | rfl
    exacts [⟨0, .inl rfl, AffineMap.lineMap_apply_zero _ _⟩,
      ⟨1, .inr rfl, AffineMap.lineMap_apply_one _ _⟩]
  by_cases hc : ∀ c, ¬(D.overEdge c = e ∧ D.underEdge c = e') ∧
      ¬(D.overEdge c = e' ∧ D.underEdge c = e)
  · exact (D.meet e e' hee hc ⟨h ▸ segmentPoint_mem D e hτ,
      h' ▸ segmentPoint_mem D e' (by rcases hτ' with rfl | rfl <;> norm_num)⟩).1
  · push Not at hc
    obtain ⟨x, hx⟩ := hc
    exfalso
    by_cases hx' : D.overEdge x = e ∧ D.underEdge x = e'
    · obtain ⟨rfl, rfl⟩ := hx'
      have := (param_mem_Ioo x (h.trans h'.symm)).2
      rcases hτ' with rfl | rfl <;> linarith [this.1, this.2]
    · obtain ⟨rfl, rfl⟩ := hx fun a b => hx' ⟨a, b⟩
      have := (param_mem_Ioo x (h'.trans h.symm)).1
      rcases hτ' with rfl | rfl <;> linarith [this.1, this.2]

/-- **Radial reparametrisation.**  An increasing change of the radius moves the points of a segment
along which the radius grows onto a segment that leaves a circle. -/
theorem exists_radialReparam {c A B P Q : ℝ × ℝ} (hd : 0 ≤ dot2 (P - c) (Q - P)) (hne : P ≠ Q)
    {S : ℝ → ℝ} (hS : Continuous S) (hSmono : StrictMono S)
    (hA : StrictMonoOn (fun s : ℝ => ‖planeVector c (AffineMap.lineMap A B s)‖) (Icc 0 1))
    (hrange : ∀ s ∈ Icc (0 : ℝ) 1, S ‖planeVector c (AffineMap.lineMap A B s)‖ ∈
      Icc ‖planeVector c P‖ ‖planeVector c Q‖) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 1) ∧ StrictMonoOn τ (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc (0 : ℝ) 1 ∧
        ‖planeVector c (AffineMap.lineMap P Q (τ s))‖ =
          S ‖planeVector c (AffineMap.lineMap A B s)‖ := by
  have hnorm : ∀ σ ∈ Icc ‖planeVector c P‖ ‖planeVector c Q‖,
      radialParam c P Q σ ∈ Icc (0 : ℝ) 1 ∧
        ‖planeVector c (AffineMap.lineMap P Q (radialParam c P Q σ))‖ = σ := by
    intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one
      ((continuous_planeVector c).norm.comp AffineMap.lineMap_continuous).continuousOn
      (by simpa using hσ)
    simp only [Function.comp_apply]
    rw [radialParam_norm hd hne hτ]
    exact ⟨hτ, rfl⟩
  refine ⟨fun s => radialParam c P Q (S ‖planeVector c (AffineMap.lineMap A B s)‖), ?_,
    fun s hs t ht hst => ?_, fun s hs => hnorm _ (hrange s hs)⟩
  · have : Continuous (radialParam c P Q) := by
      unfold radialParam
      fun_prop
    exact (this.comp (hS.comp ((continuous_planeVector c).norm.comp
      AffineMap.lineMap_continuous))).continuousOn
  · obtain ⟨h₁, e₁⟩ := hnorm _ (hrange s hs)
    obtain ⟨h₂, e₂⟩ := hnorm _ (hrange t ht)
    refine ((norm_lineMap_strictMono hd hne).lt_iff_lt h₁ h₂).1 ?_
    rw [e₁, e₂]
    exact hSmono (hA hs ht hst)

end FloerLinks.MovePlacement

end
