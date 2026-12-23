/-
Splitting broken lines, compact sets and completeness in orthoscheme complexes.
-/
import Canon.Lemmas.Geometry.OrthoschemeComplex.Weights
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Proper orthoscheme complexes

An orthoscheme complex is a length space. If the ranks are injective on every simplex, the
simplices have at most `N + 1` vertices and every vertex is in finitely many of them, then a
closed ball of finite radius is compact and the complex is complete.

## Main results

* `Geometry.OrthoschemeComplex.exists_edist_le_edist_le`: points dividing a distance.
* `Geometry.OrthoschemeComplex.exists_continuous_injective_range_eq`: simplices as images.
* `Geometry.OrthoschemeComplex.exists_finite_support_subset`: balls meet finitely many simplices.
* `Geometry.OrthoschemeComplex.isCompact_closedEBall`: closed balls are compact.
* `Geometry.OrthoschemeComplex.completeSpace`: the complex is complete.
-/

open scoped ENNReal
open Filter Topology

namespace Geometry.OrthoschemeComplex

variable {V : Type*} {K : AbstractSimplicialComplex V} {rank : V → ℤ}

/-- The point that divides the segment from `p` to `q` in a simplex in the ratio `θ` to `1 - θ`
is at those proportions of the distance in coordinates from the ends. -/
theorem exists_segment_point {p q : OrthoschemeComplex K rank} {t : Finset V} (ht : t ∈ K.faces)
    (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∃ m : OrthoschemeComplex K rank, m.weight.support ⊆ t ∧
      coordDist p m = θ * coordDist p q ∧ coordDist m q = (1 - θ) * coordDist p q := by
  classical
  set w := (1 - θ) • p.weight + θ • q.weight with hw
  have hsupp : w.support ⊆ t := Finsupp.support_add.trans
    (Finset.union_subset (Finsupp.support_smul.trans hp) (Finsupp.support_smul.trans hq))
  have hsum : (w.sum fun _ r => r) = 1 := by
    have e1 : ∑ v ∈ t, p.weight v = 1 := (Finsupp.sum_of_support_subset p.weight hp
      (fun _ r => r) (by simp)).symm.trans p.sum_weight
    have e2 : ∑ v ∈ t, q.weight v = 1 := (Finsupp.sum_of_support_subset q.weight hq
      (fun _ r => r) (by simp)).symm.trans q.sum_weight
    rw [Finsupp.sum_of_support_subset w hsupp (fun _ r => r) (by simp)]
    simp [hw, Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2]
  have hne : w.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    simp [h] at hsum
  refine ⟨⟨w, fun v => ?_, hsum, (K.isRelLowerSet_faces ht).2 hsupp hne⟩, hsupp, ?_, ?_⟩
  · simp only [hw, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 h1) (p.weight_nonneg v))
      (mul_nonneg h0 (q.weight_nonneg v))
  all_goals
    set m : OrthoschemeComplex K rank := ⟨w, _, hsum, _⟩
    have hc : ∀ i, coord m i = (1 - θ) * coord p i + θ * coord q i := fun i => by
      rw [coord_eq_sum (p := m) hsupp, coord_eq_sum hp, coord_eq_sum hq, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      show (if i < rank v then w v else 0) = _
      split_ifs <;> simp [hw]
    obtain ⟨lo, hlo⟩ := (t.image rank).bddBelow
    obtain ⟨hi, hhi⟩ := (t.image rank).bddAbove
    have hb : ∀ r : OrthoschemeComplex K rank, r.weight.support ⊆ t →
        ∀ v ∈ r.weight.support, lo ≤ rank v ∧ rank v ≤ hi := fun r hr v hv =>
      ⟨hlo (Finset.mem_image_of_mem _ (hr hv)), hhi (Finset.mem_image_of_mem _ (hr hv))⟩
  · refine (pow_left_inj₀ (Real.sqrt_nonneg _) (mul_nonneg h0 (Real.sqrt_nonneg _))
      two_ne_zero).1 ?_
    rw [mul_pow, ← coordDist, sq_coordDist (hb p hp) (hb m hsupp),
      ← coordDist, sq_coordDist (hb p hp) (hb q hq), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]; ring
  · refine (pow_left_inj₀ (Real.sqrt_nonneg _)
      (mul_nonneg (sub_nonneg.2 h1) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
    rw [mul_pow, ← coordDist, sq_coordDist (hb m hsupp) (hb q hq),
      ← coordDist, sq_coordDist (hb p hp) (hb q hq), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]; ring

/-- A segment longer than `a` has a point at most `a` from the start and at most the rest from
the end. -/
theorem exists_edist_le_of_stepLength_lt {p q : OrthoschemeComplex K rank} {a : ℝ}
    (ha : 0 ≤ a) (hac : ENNReal.ofReal a < stepLength p q)
    (hc : stepLength p q < ⊤) :
    ∃ m, edist p m ≤ ENNReal.ofReal a ∧
      edist m q + ENNReal.ofReal a ≤ stepLength p q := by
  classical
  obtain ⟨t, ht, hp, hq⟩ : ∃ t ∈ K.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t := by
    by_contra h
    rw [stepLength, if_neg h] at hc
    exact hc.false
  rw [stepLength_eq ht hp hq] at hac ⊢
  obtain ⟨hd, hlt⟩ := ENNReal.ofReal_lt_ofReal_iff'.1 hac |>.symm
  obtain ⟨m, hm, h1, h2⟩ := exists_segment_point ht hp hq (div_nonneg ha hd.le)
    ((div_le_one hd).2 hlt.le)
  rw [div_mul_cancel₀ _ hd.ne'] at h1
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne'] at h2
  refine ⟨m, (edist_le_coordDist ht hp hm).trans (by rw [h1]), ?_⟩
  refine (add_le_add (edist_le_coordDist ht hm hq) le_rfl).trans ?_
  rw [h2, ← ENNReal.ofReal_add (sub_nonneg.2 hlt.le) ha, sub_add_cancel]

/-- Two points at distance less than `a + b` have a point at most `a` from the first and at most
`b` from the second: the complex is a length space. -/
theorem exists_edist_le_edist_le {p q : OrthoschemeComplex K rank} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : edist p q < ENNReal.ofReal (a + b)) :
    ∃ m, edist p m ≤ ENNReal.ofReal a ∧ edist m q ≤ ENNReal.ofReal b := by
  obtain ⟨l, hl⟩ := iInf_lt_iff.1 (show ⨅ l, brokenLength p l q < _ from h)
  rw [ENNReal.ofReal_add ha hb] at hl
  induction l generalizing p a with
  | nil =>
    rcases le_or_gt (stepLength p q) (ENNReal.ofReal a) with hpq | hpq
    · exact ⟨q, (iInf_le_of_le [] le_rfl).trans hpq, by simp⟩
    · obtain ⟨m, h1, h2⟩ := exists_edist_le_of_stepLength_lt ha hpq
        (hl.trans_le le_top)
      refine ⟨m, h1, (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := a))).1 ?_⟩
      exact h2.trans (hl.le.trans_eq (add_comm _ _))
  | cons r l ih =>
    rcases le_or_gt (stepLength p r) (ENNReal.ofReal a) with hpr | hpr
    · have hfin : stepLength p r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpr
      have ha' : ENNReal.ofReal a =
          stepLength p r + ENNReal.ofReal (a - (stepLength p r).toReal) := by
        rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
          add_tsub_cancel_of_le hpr]
      have hl' := hl
      rw [brokenLength, ha', add_assoc, ENNReal.add_lt_add_iff_left hfin] at hl'
      have hnn : 0 ≤ a - (stepLength p r).toReal :=
        sub_nonneg.2 (ENNReal.toReal_le_of_le_ofReal ha hpr)
      obtain ⟨m, h1, h2⟩ := ih hnn
        (((iInf_le _ l).trans_lt hl').trans_eq (ENNReal.ofReal_add hnn hb).symm) hl'
      refine ⟨m, ha'.ge.trans' ((edist_triangle p r m).trans (add_le_add ?_ h1)), h2⟩
      exact iInf_le_of_le [] le_rfl
    · obtain ⟨m, h1, h2⟩ := exists_edist_le_of_stepLength_lt ha hpr
        ((le_add_of_nonneg_right bot_le).trans_lt (hl.trans_le le_top))
      refine ⟨m, h1, (edist_triangle m r q).trans
        ((ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := a))).1 ?_)⟩
      rw [add_right_comm]
      refine (add_le_add h2 (iInf_le _ l)).trans (hl.le.trans_eq (add_comm _ _))

/-- The points supported in a simplex are the one-to-one continuous image of a standard
simplex. -/
theorem exists_continuous_injective_range_eq {t : Finset V} (htK : t ∈ K.faces) :
    ∃ F : stdSimplex ℝ t → OrthoschemeComplex K rank, Continuous F ∧ Function.Injective F ∧
      Set.range F = {p | p.weight.support ⊆ t} := by
  classical
  set w : stdSimplex ℝ t → V →₀ ℝ := fun a =>
    Finsupp.onFinset t (fun v => if h : v ∈ t then a.1 ⟨v, h⟩ else 0) fun v hv => by
      by_contra h
      simp [h] at hv
  have hw : ∀ a, (w a).support ⊆ t := fun a => Finsupp.support_onFinset_subset
  have hsum : ∀ a, ((w a).sum fun _ r => r) = 1 := fun a => by
    rw [Finsupp.sum_of_support_subset _ (hw a) (fun _ r => r) (by simp),
      ← Finset.sum_coe_sort]
    simpa [w] using a.2.2
  set F : stdSimplex ℝ t → OrthoschemeComplex K rank := fun a =>
    ⟨w a, fun v => by
        simp only [w, Finsupp.onFinset_apply]
        split_ifs
        exacts [a.2.1 _, le_rfl],
      hsum a, (K.isRelLowerSet_faces htK).2 (hw a) (by
        rw [Finsupp.support_nonempty_iff]
        intro h
        simpa [h] using hsum a)⟩
  have hF : ∀ a, (F a).weight.support ⊆ t := hw
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun a => by
    refine tendsto_iff_edist_tendsto_0.2 ?_
    obtain ⟨lo, hlo⟩ := (t.image rank).bddBelow
    obtain ⟨hi, hhi⟩ := (t.image rank).bddAbove
    have hb : ∀ b, ∀ v ∈ (F b).weight.support, lo ≤ rank v ∧ rank v ≤ hi := fun b v hv =>
      ⟨hlo (Finset.mem_image_of_mem _ (hF b hv)), hhi (Finset.mem_image_of_mem _ (hF b hv))⟩
    have hd : ∀ b, coordDist (F b) (F a) =
        √(∑ i ∈ Finset.Ico lo hi, (coord (F b) i - coord (F a) i) ^ 2) := fun b => by
      rw [← sq_coordDist (hb b) (hb a), Real.sqrt_sq
        (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _)]
    have hcoord : ∀ i, Continuous fun b => coord (F b) i := fun i => by
      simp_rw [coord_eq_sum (hF _)]
      refine continuous_finsetSum _ fun v hv => ?_
      show Continuous fun b => if i < rank v then (w b) v else 0
      simp only [w, Finsupp.onFinset_apply, dif_pos hv]
      split_ifs
      exacts [(continuous_apply (⟨v, hv⟩ : t)).comp continuous_subtype_val, continuous_const]
    have h0 : Tendsto (fun b => ENNReal.ofReal (coordDist (F b) (F a))) (𝓝 a) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.comp (by simp_rw [hd]; fun_prop :
        Continuous fun b => coordDist (F b) (F a))).tendsto a
      simpa [Function.comp_def, coordDist_self] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
      fun b => edist_le_coordDist htK (hF b) (hF a)
  refine ⟨F, hcont, fun a b hab => Subtype.ext (funext fun v => ?_), ?_⟩
  · simpa [F, w] using DFunLike.congr_fun (congrArg OrthoschemeComplex.Point.weight hab) v.1
  ext p
  refine ⟨?_, fun hp => ⟨⟨fun v => p.weight v.1, fun v => p.weight_nonneg _, ?_⟩, ?_⟩⟩
  · rintro ⟨a, rfl⟩
    exact hF a
  · rw [Finset.sum_coe_sort t fun v => p.weight v]
    exact (Finsupp.sum_of_support_subset p.weight hp (fun _ r => r) (by simp)).symm.trans
      p.sum_weight
  · refine OrthoschemeComplex.Point.ext (Finsupp.ext fun v => ?_)
    show (w _) v = p.weight v
    by_cases h : v ∈ t
    · simp [w, h]
    · simp [w, h, Finsupp.notMem_support_iff.1 fun h' => h (hp h')]

/-- The points supported in a finite set of vertices form a compact set. -/
theorem isCompact_setOf_support_subset (A : Finset V) :
    IsCompact {p : OrthoschemeComplex K rank | p.weight.support ⊆ A} := by
  classical
  have hset : {p : OrthoschemeComplex K rank | p.weight.support ⊆ A} =
      ⋃ t ∈ (A.powerset.filter (· ∈ K.faces) : Finset (Finset V)),
        {p : OrthoschemeComplex K rank | p.weight.support ⊆ t} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => ⟨_, ⟨h, p.support_mem⟩, subset_rfl⟩,
      fun ⟨t, ht, hpt⟩ => hpt.trans ht.1⟩
  rw [hset]
  refine Finset.isCompact_biUnion _ fun t ht => ?_
  obtain ⟨F, hF, -, hr⟩ := exists_continuous_injective_range_eq (rank := rank)
    (Finset.mem_filter.1 ht).2
  have : CompactSpace (stdSimplex ℝ t) := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ t)
  exact hr ▸ isCompact_range hF

section LocallyFinite

variable (hinj : ∀ t ∈ K.faces, Set.InjOn rank (t : Set V)) {N : ℕ}
  (hN : ∀ t ∈ K.faces, t.card ≤ N + 1)
  (hfin : ∀ v, {w | ∃ t ∈ K.faces, v ∈ t ∧ w ∈ t}.Finite)
include hinj hN hfin

/-- A ball of finite radius meets only finitely many vertices. -/
theorem exists_finite_support_subset (p : OrthoschemeComplex K rank) {R : ℝ} :
    ∃ A : Finset V, ∀ q, edist p q ≤ ENNReal.ofReal R → q.weight.support ⊆ A := by
  classical
  set δ : ℝ := 1 / (N + 1) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have key : ∀ k : ℕ, ∃ A : Finset V,
      ∀ q, edist p q < ENNReal.ofReal (k * δ) → q.weight.support ⊆ A := by
    intro k
    induction k with
    | zero => exact ⟨∅, fun q hq => by simp at hq⟩
    | succ k ih =>
      obtain ⟨A, hA⟩ := ih
      refine ⟨(A ∪ p.weight.support).biUnion fun v => (hfin v).toFinset, fun q hq u hu => ?_⟩
      obtain ⟨e, he0, he, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hq
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
      push_cast at hlt
      have hk : (0 : ℝ) < k + 1 := by positivity
      have hec : e / (k + 1) < δ := by rw [div_lt_iff₀ hk]; linarith
      have hsum : k * (e / (k + 1)) + e / (k + 1) = e := by field_simp
      obtain ⟨m, hpm, hmq⟩ := exists_edist_le_edist_le (a := k * (e / (k + 1)))
        (b := e / (k + 1)) (by positivity) (by positivity) (by rwa [hsum])
      obtain ⟨v, hv, hvw⟩ := exists_le_weight hN m
      have hvq : v ∈ q.weight.support := mem_support_of_edist_lt hinj <| hmq.trans_lt <|
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 <|
          hec.trans_le (by rw [hδ]; linarith)
      have hvA : v ∈ A ∪ p.weight.support := by
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hpm
          rw [eq_of_edist_eq_zero hinj hpm]
          exact Finset.mem_union_right _ hv
        · refine Finset.mem_union_left _ (hA m (hpm.trans_lt ?_) hv)
          have : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
            (mul_lt_mul_of_pos_left hec this)
      exact Finset.mem_biUnion.2 ⟨v, hvA, (hfin v).mem_toFinset.2 ⟨_, q.support_mem, hvq, hu⟩⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max R 0 / δ)
  obtain ⟨A, hA⟩ := key k
  rw [div_lt_iff₀ hδ0] at hk
  exact ⟨A, fun q hq => hA q (hq.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff ((le_max_right _ _).trans_lt hk)).2
      ((le_max_left _ _).trans_lt hk)))⟩

/-- A closed ball of finite radius is compact. -/
theorem isCompact_closedEBall (p : OrthoschemeComplex K rank) (R : ℝ) :
    IsCompact (Metric.closedEBall p (ENNReal.ofReal R)) := by
  obtain ⟨A, hA⟩ := exists_finite_support_subset hinj hN hfin p (R := R)
  exact (isCompact_setOf_support_subset A).of_isClosed_subset Metric.isClosed_closedEBall
    fun q hq => hA q (by rwa [edist_comm])

/-- The complex is complete. -/
theorem completeSpace : CompleteSpace (OrthoschemeComplex K rank) := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨N₀, hN₀⟩ := EMetric.cauchySeq_iff'.1 hu 1 one_pos
  have hmem : ∀ n, u (n + N₀) ∈ Metric.closedEBall (u N₀) (ENNReal.ofReal 1) := fun n => by
    rw [ENNReal.ofReal_one]
    exact (hN₀ (n + N₀) (Nat.le_add_left _ _)).le
  obtain ⟨x, -, φ, hφ, hx⟩ := (isCompact_closedEBall hinj hN hfin (u N₀) 1).tendsto_subseq hmem
  refine ⟨x, tendsto_nhds_of_cauchySeq_of_subseq hu ?_ hx⟩
  exact tendsto_atTop_mono (fun n => (hφ.id_le n).trans (Nat.le_add_right _ _)) tendsto_id

end LocallyFinite

end Geometry.OrthoschemeComplex
