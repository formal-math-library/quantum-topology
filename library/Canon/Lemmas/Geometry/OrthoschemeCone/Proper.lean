/-
Segments and compactness in orthoscheme cones.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Segments and compact balls in orthoscheme cones

A chamber of the cone is convex in the weights, so the cone has approximate midpoints; the
weights embed it in a finite-dimensional space, so its closed balls are compact.

## Main results

* `Geometry.OrthoschemeCone.exists_dist_le_dist_le`: approximate points on geodesics.
* `Geometry.OrthoschemeCone.properSpace`: closed balls are compact.
-/

open Set Function

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ} {a b : P}

omit [PartialOrder P] in
/-- The tails are affine in the weights. -/
theorem tail_convexCombination (i : ℕ) (t : ℝ) (w w' : P → ℝ) :
    tail r i ((1 - t) • w + t • w') = (1 - t) * tail r i w + t * tail r i w' := by
  simp only [tail, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by
    split_ifs <;> simp

/-- The coordinates are affine in the weights. -/
theorem vec_eq_of_weight_eq {o p q : OrthoschemeCone N r a b} {t : ℝ}
    (h : o.weight = (1 - t) • p.weight + t • q.weight) :
    vec o = (1 - t) • vec p + t • vec q := by
  ext i
  simp only [vec, h, tail_convexCombination, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype P] in
/-- The segment between two points of one chamber stays in it. -/
theorem Joined.exists_between {p q : OrthoschemeCone N r a b} (h : Joined p q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ o, o.weight = (1 - t) • p.weight + t • q.weight ∧ Joined p o ∧ Joined o q := by
  have hsub : support ((1 - t) • p.weight + t • q.weight) ⊆
      support p.weight ∪ support q.weight := fun z hz => by
    by_contra hc
    simp only [mem_union, mem_support, not_or, not_not] at hc
    exact hz (by simp [hc.1, hc.2])
  refine ⟨⟨_, fun z hz => ?_, h.mono hsub, fun z hz => ?_⟩, rfl, ?_, ?_⟩
  · exact (hsub hz).elim (p.mem z) (q.mem z)
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (p.nonneg z hz))
      (mul_nonneg ht.1 (q.nonneg z hz))
  · exact h.mono (union_subset subset_union_left hsub)
  · exact h.mono (union_subset hsub subset_union_right)

/-- Along a broken line of length `L` there is a point at most `s` from the first end and at
most `L - s` from the second. -/
theorem Broken.exists_between {p q : OrthoschemeCone N r a b} {L : ℝ} (h : Broken p q L) :
    ∀ s ∈ Icc 0 L, ∃ o, dist p o ≤ s ∧ dist o q ≤ L - s := by
  induction h with
  | refl =>
    intro s hs
    exact ⟨p, by simpa using hs.1, by rw [dist_self]; exact sub_nonneg.2 hs.2⟩
  | @step x y L hx hj ih =>
    intro s hs
    rcases le_or_gt s L with hsL | hsL
    · obtain ⟨o, ho, ho'⟩ := ih s ⟨hs.1, hsL⟩
      exact ⟨o, ho, by linarith [dist_triangle o x y, (dist_eq_of_joined hj).le]⟩
    · set l := ‖vec x - vec y‖
      have hl : 0 < l := by linarith [hs.2]
      set t := (s - L) / l with ht
      have ht' : t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hl.le, (div_le_one hl).2 (by linarith [hs.2])⟩
      obtain ⟨o, ho, hxo, hoy⟩ := hj.exists_between ht'
      have e := vec_eq_of_weight_eq ho
      have htl : t * l = s - L := div_mul_cancel₀ _ hl.ne'
      refine ⟨o, ?_, ?_⟩
      · rw [show s = L + t * l by rw [htl]; ring]
        refine (dist_triangle p x o).trans (add_le_add (dist_le_of_broken hx) ?_)
        rw [dist_eq_of_joined hxo, e, show vec x - ((1 - t) • vec x + t • vec y) =
          t • (vec x - vec y) by module, norm_smul, Real.norm_of_nonneg ht'.1]
      · rw [dist_eq_of_joined hoy, e, show (1 - t) • vec x + t • vec y - vec y =
          (1 - t) • (vec x - vec y) by module, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.2 ht'.2), sub_mul, one_mul, htl]
        exact le_of_eq (by ring)

/-- The cone has approximate points between any two of its points. -/
theorem exists_dist_le_dist_le (p q : OrthoschemeCone N r a b) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ dist p q) {ε : ℝ} (hε : 0 < ε) :
    ∃ o, dist p o ≤ s ∧ dist o q ≤ dist p q - s + ε := by
  obtain ⟨L, hL, hB⟩ := exists_broken_lt (lt_add_of_pos_right (dist p q) hε)
  obtain ⟨o, ho, ho'⟩ := hB.exists_between s ⟨hs, hs'.trans (dist_le_of_broken hB)⟩
  exact ⟨o, ho, by linarith⟩

/-- The weights depend continuously on the point. -/
theorem continuous_weight (hr : StrictMono r) (hN : ∀ z, r z ≤ N) (z : P) :
    Continuous fun p : OrthoschemeCone N r a b => p.weight z :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun p q => by
    rw [Real.dist_eq]
    exact_mod_cast abs_weight_sub_le_dist hr hN p q z).continuous

/-- The closed balls of the cone are compact. -/
theorem properSpace (hr : StrictMono r) (hN : ∀ z, r z ≤ N) :
    ProperSpace (OrthoschemeCone N r a b) := by
  refine ⟨fun o R => ?_⟩
  set B : (P → ℝ) := fun z => |o.weight z| + 2 * R
  set K : Set P → Set (P → ℝ) := fun T =>
    Set.pi univ (fun z => Icc (-(B z)) (B z)) ∩
      ((⋂ z, {w | z ∈ T ∨ w z = 0}) ∩ ⋂ z, {w | z = b ∨ 0 ≤ w z})
  have hK : ∀ T, IsCompact (K T) := fun T => by
    refine (isCompact_univ_pi fun z => isCompact_Icc).inter_right (IsClosed.inter ?_ ?_) <;>
      refine isClosed_iInter fun z => ?_
    · by_cases hz : z ∈ T
      · simp [hz]
      · simpa [hz] using isClosed_eq (continuous_apply z) continuous_const
    · by_cases hz : z = b
      · simp [hz]
      · simpa [hz] using isClosed_le continuous_const (continuous_apply z)
  set good : Set (Set P) := {T | IsChain (· ≤ ·) T ∧ ∀ z ∈ T, a < z ∧ z ≤ b}
  have hsupp : ∀ {T} {w : P → ℝ}, w ∈ K T → support w ⊆ T := fun {T w} hw z hz =>
    ((mem_iInter.1 hw.2.1 z)).resolve_right hz
  let g : ∀ T : good, K T.1 → OrthoschemeCone N r a b := fun T w =>
    ⟨w.1, fun z hz => T.2.2 z (hsupp w.2 hz), T.2.1.mono (hsupp w.2),
      fun z hz => (mem_iInter.1 w.2.2.2 z).resolve_left hz⟩
  have hg : ∀ T, Continuous (g T) := fun T => by
    refine continuous_iff_continuous_dist.2 ?_
    have e : ∀ u v : K T.1, dist (g T u) (g T v) = ‖vec (g T u) - vec (g T v)‖ := fun u v =>
      dist_eq_of_joined (T.2.1.mono (union_subset (hsupp u.2) (hsupp v.2)))
    simp only [e]
    have hvec : Continuous fun u : K T.1 => vec (g T u) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      split_ifs
      · refine continuous_finsetSum _ fun z _ => ?_
        split_ifs
        · exact (continuous_apply z).comp continuous_subtype_val
        · exact continuous_const
      · exact continuous_const
    exact ((hvec.comp continuous_fst).sub (hvec.comp continuous_snd)).norm
  have hC : IsCompact (⋃ T : good, range (g T)) := isCompact_iUnion fun T => by
    have := isCompact_iff_compactSpace.1 (hK T.1)
    exact isCompact_range (hg T)
  refine hC.of_isClosed_subset Metric.isClosed_closedBall fun p hp => ?_
  refine mem_iUnion.2 ⟨⟨support p.weight, p.chain, p.mem⟩, ⟨p.weight, ?_, ?_, ?_⟩, rfl⟩
  · intro z _
    have := (abs_weight_sub_le_dist hr hN p o z).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hp) zero_le_two)
    rw [mem_Icc, ← abs_le]
    show |p.weight z| ≤ |o.weight z| + 2 * R
    linarith [abs_sub_abs_le_abs_sub (p.weight z) (o.weight z)]
  · refine mem_iInter.2 fun z => ?_
    by_cases hz : p.weight z = 0
    · exact .inr hz
    · exact .inl hz
  · exact mem_iInter.2 fun z => or_iff_not_imp_left.2 (p.nonneg z)

end Geometry.OrthoschemeCone
