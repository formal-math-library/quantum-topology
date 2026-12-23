/-
Webs with other flows on the segments of a web, and steps round cycles of segments.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepData

/-!
# Reweighted webs

An integral flow on the segments of a web, conserved at every point, gives a web on the segments
where it is not zero, each directed as the flow runs.  In particular a multiple of a cycle of
segments can be taken off, and the web differs from the new one by a step round the cycle.

* `GlFoam.PlaneWeb.reweight`: the web of a flow.
* `GlFoam.PlaneWeb.netFlow_reweight`: its flows.
* `GlFoam.PlaneWeb.IsSegmentCycle`: a cycle of segments.
* `GlFoam.PlaneWeb.lowerCycle`: a multiple of a cycle taken off.
* `GlFoam.PlaneWeb.isCycleStep_lowerCycle`: the step round the cycle.
-/

namespace GlFoam

namespace PlaneWeb

variable (Γ : PlaneWeb)

open Classical in
/-- A flow on the segments of a web: what comes in at a point goes out of it. -/
def IsFlow (f : Fin Γ.numEdges → ℤ) : Prop :=
  ∀ p, ∑ e, f e * ((if Γ.head e = p then 1 else 0) - if Γ.tail e = p then 1 else 0) = 0

open Classical in
/-- The thicknesses are a flow. -/
theorem isFlow_thickness : Γ.IsFlow fun e => Γ.thickness e := fun p => by
  have h := Γ.flow p
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, sub_eq_zero,
    ← Finset.sum_filter]
  exact_mod_cast h

/-- The segments where a flow is not zero. -/
def flowSupport (f : Fin Γ.numEdges → ℤ) : Finset (Fin Γ.numEdges) :=
  Finset.univ.filter fun e => f e ≠ 0

/-- These segments in their order. -/
def flowAt (f : Fin Γ.numEdges → ℤ) (i : Fin (Γ.flowSupport f).card) : Fin Γ.numEdges :=
  (Γ.flowSupport f).orderEmbOfFin rfl i

variable {Γ} {f : Fin Γ.numEdges → ℤ}

/-- The flow is not zero there. -/
theorem flowAt_ne_zero (i : Fin (Γ.flowSupport f).card) : f (Γ.flowAt f i) ≠ 0 :=
  (Finset.mem_filter.1 ((Γ.flowSupport f).orderEmbOfFin_mem rfl i)).2

/-- Different numbers are different segments. -/
theorem flowAt_injective : Function.Injective (Γ.flowAt f) :=
  ((Γ.flowSupport f).orderEmbOfFin rfl).injective

/-- Every segment with flow has a number. -/
theorem exists_flowAt {e : Fin Γ.numEdges} (he : f e ≠ 0) : ∃ i, Γ.flowAt f i = e := by
  have hm : e ∈ Γ.flowSupport f := by simpa [flowSupport] using he
  obtain ⟨i, hi⟩ : e ∈ Set.range ((Γ.flowSupport f).orderEmbOfFin rfl) := by
    rwa [Finset.range_orderEmbOfFin]
  exact ⟨i, hi⟩

/-- A sum over the segments with flow. -/
theorem sum_flowAt {M : Type*} [AddCommMonoid M] (F : Fin Γ.numEdges → M)
    (hF : ∀ e, f e = 0 → F e = 0) : ∑ i, F (Γ.flowAt f i) = ∑ e, F e :=
  Fintype.sum_of_injective (Γ.flowAt f) flowAt_injective _ _
    (fun e he => hF e (by_contra fun h => he (exists_flowAt h))) fun _ => rfl

variable (Γ)

open Classical in
/-- **The web of a flow.** -/
noncomputable def reweight (hf : Γ.IsFlow f) : PlaneWeb where
  numEdges := (Γ.flowSupport f).card
  tail i := if 0 < f (Γ.flowAt f i) then Γ.tail (Γ.flowAt f i) else Γ.head (Γ.flowAt f i)
  head i := if 0 < f (Γ.flowAt f i) then Γ.head (Γ.flowAt f i) else Γ.tail (Γ.flowAt f i)
  thickness i := (f (Γ.flowAt f i)).natAbs
  thickness_pos i := Int.natAbs_pos.2 (flowAt_ne_zero i)
  tail_ne_head i := by
    split_ifs
    exacts [Γ.tail_ne_head _, (Γ.tail_ne_head _).symm]
  meet i j hij := by
    have h := Γ.meet _ _ (fun e => hij (flowAt_injective e))
    split_ifs
    · exact h
    · rwa [segment_symm ℝ (Γ.head (Γ.flowAt f j)), Set.pair_comm (Γ.head (Γ.flowAt f j))]
    · rwa [segment_symm ℝ (Γ.head (Γ.flowAt f i)), Set.pair_comm (Γ.head (Γ.flowAt f i))]
    · rwa [segment_symm ℝ (Γ.head (Γ.flowAt f i)), Set.pair_comm (Γ.head (Γ.flowAt f i)),
        segment_symm ℝ (Γ.head (Γ.flowAt f j)), Set.pair_comm (Γ.head (Γ.flowAt f j))]
  flow p := by
    classical
    have h := hf p
    rw [← sum_flowAt (f := f) (fun e => f e * ((if Γ.head e = p then (1 : ℤ) else 0) -
      if Γ.tail e = p then 1 else 0)) fun e he => by simp [he]] at h
    simp only [Finset.sum_filter]
    zify
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    conv_rhs => rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (flowAt_ne_zero (f := f) i).lt_or_gt with hs | hs
    · rw [if_neg hs.le.not_gt, if_neg hs.le.not_gt, abs_of_neg hs]
      split_ifs <;> simp
    · rw [if_pos hs, if_pos hs, abs_of_pos hs]
      split_ifs <;> simp
  degree p hp := by
    classical
    have hat : ∀ i, ((if 0 < f (Γ.flowAt f i) then Γ.tail (Γ.flowAt f i)
          else Γ.head (Γ.flowAt f i)) = p ∨ (if 0 < f (Γ.flowAt f i) then Γ.head (Γ.flowAt f i)
          else Γ.tail (Γ.flowAt f i)) = p) ↔
        (Γ.tail (Γ.flowAt f i) = p ∨ Γ.head (Γ.flowAt f i) = p) := fun i => by
      split_ifs <;> tauto
    obtain ⟨i₀, hi₀⟩ : ∃ i, Γ.tail (Γ.flowAt f i) = p ∨ Γ.head (Γ.flowAt f i) = p := by
      rcases hp with ⟨i, hi⟩ | ⟨i, hi⟩
      exacts [⟨i, (hat i).1 (.inl hi)⟩, ⟨i, (hat i).1 (.inr hi)⟩]
    simp only [hat]
    set S := Finset.univ.filter fun i => Γ.tail (Γ.flowAt f i) = p ∨ Γ.head (Γ.flowAt f i) = p
      with hS
    have hle : S.card ≤ 3 := by
      refine le_trans (Finset.card_le_card_of_injOn (t := Finset.univ.filter fun e =>
        Γ.tail e = p ∨ Γ.head e = p) (Γ.flowAt f) (fun i hi => ?_) flowAt_injective.injOn) ?_
      · simpa [hS] using hi
      · have := Γ.degree p (hi₀.elim (fun h => .inl ⟨_, h⟩) fun h => .inr ⟨_, h⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        omega
    have hge : S.card ≠ 1 := by
      intro h1
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
      have h := hf p
      rw [← sum_flowAt (f := f) (fun e => f e * ((if Γ.head e = p then (1 : ℤ) else 0) -
        if Γ.tail e = p then 1 else 0)) fun e he => by simp [he],
        Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)] at h
      · have hmem : i ∈ S := hi ▸ Finset.mem_singleton_self i
        have hne := Γ.tail_ne_head (Γ.flowAt f i)
        rcases (Finset.mem_filter.1 hmem).2 with hp' | hp'
        · simp [hp', show Γ.head (Γ.flowAt f i) ≠ p from fun e => hne (hp'.trans e.symm),
            flowAt_ne_zero] at h
        · simp [hp', show Γ.tail (Γ.flowAt f i) ≠ p from fun e => hne (e.trans hp'.symm),
            flowAt_ne_zero] at h
      · have : j ∉ S := by simp [hi, hj]
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at this
        simp [this.1, this.2]
    have hpos : 0 < S.card := Finset.card_pos.2 ⟨i₀, by simpa [hS] using hi₀⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

open Classical in
/-- Its flows are those of the flow. -/
theorem netFlow_reweight (hf : Γ.IsFlow f) (p q : ℝ × ℝ) :
    (Γ.reweight hf).netFlow p q = ∑ e, f e *
      ((if Γ.tail e = p ∧ Γ.head e = q then (1 : ℤ) else 0) -
        if Γ.tail e = q ∧ Γ.head e = p then 1 else 0) := by
  rw [← sum_flowAt (f := f) (fun e => f e *
    ((if Γ.tail e = p ∧ Γ.head e = q then (1 : ℤ) else 0) -
      if Γ.tail e = q ∧ Γ.head e = p then 1 else 0)) fun e he => by simp [he]]
  simp only [netFlow, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [reweight, Int.natCast_natAbs]
  rcases (flowAt_ne_zero (f := f) i).lt_or_gt with hs | hs
  · simp only [if_neg hs.le.not_gt, abs_of_neg hs,
      and_comm (a := Γ.head (Γ.flowAt f i) = _) (b := Γ.tail (Γ.flowAt f i) = _)]
    split_ifs <;> simp
  · simp only [if_pos hs, abs_of_pos hs]
    split_ifs <;> simp

/-- A segment of the new web is a segment of the old one. -/
theorem exists_segment_reweight (hf : Γ.IsFlow f) (i : Fin (Γ.flowSupport f).card) :
    ∃ e, ({(Γ.reweight hf).tail i, (Γ.reweight hf).head i} : Set (ℝ × ℝ)) =
      {Γ.tail e, Γ.head e} := by
  refine ⟨Γ.flowAt f i, ?_⟩
  simp only [reweight]
  split_ifs
  · rfl
  · exact Set.pair_comm _ _

/-- The cycle of the segments `e 0`, `e 1`, …: each ends where the next starts, at different
points. -/
structure IsSegmentCycle {n : ℕ} [NeZero n] (e : Fin n → Fin Γ.numEdges) : Prop where
  /-- Each ends where the next starts. -/
  chain : ∀ j, Γ.head (e j) = Γ.tail (e (j + 1))
  /-- They start at different points. -/
  injective : Function.Injective fun j => Γ.tail (e j)

variable {Γ} {n : ℕ} [NeZero n] {e : Fin n → Fin Γ.numEdges}

/-- The flow of a web less `m` times a cycle. -/
def lowerFlow (e : Fin n → Fin Γ.numEdges) (m : ℕ) (x : Fin Γ.numEdges) : ℤ :=
  Γ.thickness x - (m : ℤ) * (Finset.univ.filter fun j => e j = x).card

omit [NeZero n] in
/-- A sum against the multiplicities along a cycle is a sum along it. -/
theorem sum_card_mul (e : Fin n → Fin Γ.numEdges) (F : Fin Γ.numEdges → ℤ) :
    ∑ x, ((Finset.univ.filter fun j => e j = x).card : ℤ) * F x = ∑ j, F (e j) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- A multiple of a cycle less is a flow. -/
theorem IsSegmentCycle.isFlow_lowerFlow (h : Γ.IsSegmentCycle e) (m : ℕ) :
    Γ.IsFlow (lowerFlow e m) := by
  classical
  intro p
  simp only [lowerFlow, sub_mul, Finset.sum_sub_distrib, mul_assoc]
  rw [Γ.isFlow_thickness p, ← Finset.mul_sum, sum_card_mul, Finset.sum_sub_distrib, zero_sub,
    neg_eq_zero, mul_eq_zero, sub_eq_zero]
  refine Or.inr ?_
  simp only [h.chain]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin n)) fun j => if Γ.tail (e j) = p then (1 : ℤ) else 0

/-- **A multiple of a cycle taken off.** -/
noncomputable def lowerCycle (h : Γ.IsSegmentCycle e) (m : ℕ) : PlaneWeb :=
  Γ.reweight (h.isFlow_lowerFlow m)

/-- **The step round the cycle.**  The cycle bounds on the side where the other segments at its
points are not. -/
theorem isCycleStep_lowerCycle (h : Γ.IsSegmentCycle e) {m : ℕ} (hm : 0 < m) (hn : 3 ≤ n)
    {left : Bool} (houtside : ∀ j x, (Γ.tail x = Γ.tail (e j) ∨ Γ.head x = Γ.tail (e j)) →
      x ≠ e j → x ≠ e (j - 1) → ∀ q, (q = Γ.tail x ∨ q = Γ.head x) → q ≠ Γ.tail (e j) →
      if left then TurnsLeft (Γ.tail (e (j + 1)) - Γ.tail (e j))
        (Γ.tail (e (j - 1)) - Γ.tail (e j)) (q - Γ.tail (e j))
      else TurnsLeft (Γ.tail (e (j - 1)) - Γ.tail (e j))
        (Γ.tail (e (j + 1)) - Γ.tail (e j)) (q - Γ.tail (e j))) :
    IsCycleStep (Γ.lowerCycle h m) Γ m (fun j => Γ.tail (e j)) left := by
  classical
  set Δ := Γ.lowerCycle h m
  have hsub : ∀ x : Fin Δ.numEdges ⊕ Fin Γ.numEdges, ∃ y,
      ({unionTail Δ Γ x, unionHead Δ Γ x} : Set (ℝ × ℝ)) = {Γ.tail y, Γ.head y} := by
    rintro (i | i)
    exacts [Γ.exists_segment_reweight _ i, ⟨i, rfl⟩]
  refine ⟨hm, hn, h.injective, fun p q => ?_, fun x y => ?_, fun j q hq hq' hjoin => ?_,
    fun p => ?_⟩
  · show Γ.netFlow p q = (Γ.reweight (h.isFlow_lowerFlow m)).netFlow p q + _
    rw [netFlow_reweight]
    simp only [lowerFlow, sub_mul, Finset.sum_sub_distrib, mul_assoc]
    rw [← Finset.mul_sum, sum_card_mul]
    simp only [h.chain, netFlow, Finset.sum_filter, Finset.card_filter, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    push_cast
    ring
  · obtain ⟨x', hx⟩ := hsub x
    obtain ⟨y', hy⟩ := hsub y
    by_cases hxy : x' = y'
    · exact Or.inl (by rw [hx, hy, hxy])
    · refine Or.inr ?_
      rw [← convexHull_pair (𝕜 := ℝ), ← convexHull_pair (𝕜 := ℝ) (unionTail Δ Γ y), hx, hy,
        convexHull_pair, convexHull_pair]
      exact Γ.meet _ _ hxy
  · obtain ⟨x, hx⟩ := exists_union_of_joins hjoin
    obtain ⟨y, hy⟩ := hsub x
    rw [hx] at hy
    have hne : q ≠ Γ.tail (e j) := by
      rcases hjoin with hjoin | hjoin <;> exact hjoin.ne
    have hend : (Γ.tail y = Γ.tail (e j) ∧ Γ.head y = q) ∨
        (Γ.tail y = q ∧ Γ.head y = Γ.tail (e j)) := by
      rcases Set.pair_eq_pair_iff.1 hy with ⟨a, b⟩ | ⟨a, b⟩
      exacts [.inl ⟨a.symm, b.symm⟩, .inr ⟨b.symm, a.symm⟩]
    refine houtside j y (hend.elim (fun a => .inl a.1) fun a => .inr a.2) ?_ ?_ q
      (hend.elim (fun a => .inr a.2.symm) fun a => .inl a.1.symm) hne
    · rintro rfl
      rcases hend with ⟨-, a⟩ | ⟨a, -⟩
      · exact hq (a.symm.trans (h.chain j))
      · exact hne a.symm
    · rintro rfl
      rcases hend with ⟨-, a⟩ | ⟨a, -⟩
      · rw [h.chain, sub_add_cancel] at a
        exact hne a.symm
      · exact hq' a.symm
  · refine le_trans (Set.ncard_le_ncard (t := ((Finset.univ.filter fun x =>
      Γ.tail x = p ∨ Γ.head x = p).image fun x =>
        if Γ.tail x = p then Γ.head x else Γ.tail x : Set (ℝ × ℝ))) ?_ (Finset.finite_toSet _)) ?_
    · rintro q ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hsub x
      simp only [Finset.coe_image, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
      have hne := Γ.tail_ne_head y
      refine ⟨y, ?_⟩
      rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at hy <;>
        rcases Set.pair_eq_pair_iff.1 hy with ⟨c, d⟩ | ⟨c, d⟩ <;> subst c d <;>
          simp [hne, hne.symm]
    · rw [Set.ncard_coe_finset]
      refine Finset.card_image_le.trans ?_
      by_cases hp : p ∈ Set.range Γ.tail ∪ Set.range Γ.head
      · have := Γ.degree p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        omega
      · simp only [Set.mem_union, Set.mem_range, not_or, not_exists] at hp
        simp [hp.1, hp.2]

end PlaneWeb

end GlFoam
