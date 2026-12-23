/-
The Euler characteristic of the square roots of a function on a convex set in the plane.
-/
import Canon.Lemmas.SingularHomology.EulerBranchedCover
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Euler characteristic of a double cover of a convex set in the plane

The points `(w, ζ)` with `ζ² = h w`, for a continuous function `h` on a compact convex set with
finitely many zeros, form a double cover branched at these zeros.

## Main results

* `AlgebraicTopology.eulerCharacteristic_squareRoots`.
-/

open Set Filter Topology

noncomputable section

namespace AlgebraicTopology

/-- The square root of `z` nearer to `a`. -/
theorem exists_sq_eq_norm_sub_sq_le (z a : ℂ) : ∃ b, b ^ 2 = z ∧ ‖b - a‖ ^ 2 ≤ ‖z - a ^ 2‖ := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  wlog h : ‖b - a‖ ≤ ‖b + a‖ generalizing b
  · refine this (-b) (by rw [neg_sq, hb]) ?_
    rw [← neg_add', norm_neg, ← sub_eq_neg_add, norm_sub_rev]
    exact (not_le.1 h).le
  · refine ⟨b, hb, ?_⟩
    rw [← hb, sq_sub_sq, norm_mul, pow_two]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

variable {K : Set ℂ} {h : ℂ → ℂ}

/-- The square roots of a function on a set. -/
def squareRoots (K : Set ℂ) (h : ℂ → ℂ) : Set (ℂ × ℂ) := {p | p.1 ∈ K ∧ p.2 ^ 2 = h p.1}

theorem isCompact_squareRoots (hK : IsCompact K) (hh : Continuous h) :
    IsCompact (squareRoots K h) := by
  obtain ⟨M, hM⟩ := (hK.image hh).isBounded.exists_norm_le
  refine (hK.prod (isCompact_closedBall (0 : ℂ) (M + 1))).of_isClosed_subset
    ((hK.isClosed.preimage continuous_fst).inter (isClosed_eq (continuous_snd.pow 2)
      (hh.comp continuous_fst))) fun p hp => ⟨hp.1, mem_closedBall_zero_iff.2 ?_⟩
  have h1 := hM _ (mem_image_of_mem h hp.1)
  rw [← hp.2, norm_pow] at h1
  nlinarith [norm_nonneg p.2]

/-- **The square roots of a function with `n` zeros on a compact convex set in the plane have Euler
characteristic `2 - n`.** -/
theorem eulerCharacteristic_squareRoots (hK : Convex ℝ K) (hKc : IsCompact K) (hne : K.Nonempty)
    (hh : Continuous h) {B : Finset ℂ} (hB : ∀ w, w ∈ B ↔ w ∈ K ∧ h w = 0) :
    eulerCharacteristic (squareRoots K h) = 2 - B.card := by
  have := isCompact_iff_compactSpace.1 (isCompact_squareRoots hKc hh)
  set G : squareRoots K h → K := fun y => ⟨y.1.1, y.2.1⟩
  have hG : Continuous G := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hopen : IsOpenMap G := isOpenMap_iff_nhds_le.2 fun y => by
    refine le_map fun W hW => ?_
    obtain ⟨N, hN, hNW⟩ := (mem_nhds_subtype _ y W).1 hW
    have ht : Tendsto (fun c : K => h c - y.1.2 ^ 2) (𝓝 (G y)) (𝓝 0) := by
      have := ((hh.comp continuous_subtype_val).sub continuous_const).tendsto (G y)
        (f := fun c : K => h c - y.1.2 ^ 2)
      rwa [show h (G y) - y.1.2 ^ 2 = 0 from sub_eq_zero.2 y.2.2.symm] at this
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hN
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
      ht.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε ^ 2 by rw [norm_zero]; positivity))] with c hc hc'
    obtain ⟨b, hb, hba⟩ := exists_sq_eq_norm_sub_sq_le (h c) y.1.2
    refine ⟨⟨(c, b), c.2, hb⟩, hNW (hUV ⟨hc, hεV ?_⟩), rfl⟩
    exact mem_ball_iff_norm.2 (lt_of_pow_lt_pow_left₀ 2 hε.le (hba.trans_lt hc'))
  have hroot : ∀ {w a : ℂ}, w ∈ K → a ^ 2 = h w →
      {y | (G y : ℂ) = w} = Subtype.val ⁻¹' {(w, a), (w, -a)} := fun {w a} hw ha => by
    ext ⟨⟨w', b⟩, hy⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hy.2.trans ha.symm) with e | e
      exacts [.inl (Prod.ext rfl e), .inr (Prod.ext rfl e)]
    · rintro (e | e) <;> exact congrArg Prod.fst e
  have hcard : ∀ {w a : ℂ}, w ∈ K → a ^ 2 = h w →
      {y | (G y : ℂ) = w}.ncard = ({(w, a), (w, -a)} : Set (ℂ × ℂ)).ncard := fun {w a} hw ha => by
    rw [hroot hw ha, ncard_preimage_of_injective_subset_range Subtype.val_injective]
    rw [Subtype.range_coe]
    rintro _ (rfl | rfl)
    exacts [⟨hw, ha⟩, ⟨hw, by rw [neg_sq, ha]⟩]
  rw [eulerCharacteristic_of_branchedCover (B := B) (d := 2) hK hne hG (fun w hw => ((hB w).1 hw).1)
    ((isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2 fun y hy => ?_) (fun w => ?_)
      fun w hw hwB => ?_]
  · rw [Finset.sum_congr rfl fun b hb => ?_, Finset.sum_const, nsmul_one]
    · norm_num
    · obtain ⟨hb, h0⟩ := (hB b).1 hb
      rw [hcard (a := 0) hb (by simp [h0]), neg_zero, pair_eq_singleton, ncard_singleton]
      norm_num
  · have hy0 : y.1.2 ≠ 0 := fun h0 => hy ((hB _).2 ⟨y.2.1, by
      show h y.1.1 = 0
      rw [← y.2.2, h0, zero_pow two_ne_zero]⟩)
    set V : Set (squareRoots K h) := {z | ‖z.1.2 - y.1.2‖ < ‖y.1.2‖}
    have hV : IsOpen V := isOpen_lt (((continuous_snd.comp continuous_subtype_val).sub
      continuous_const).norm) continuous_const
    refine ⟨V, hV.mem_nhds (by simpa [V] using hy0), .of_continuous_injective_isOpenMap
      (hG.comp continuous_subtype_val) (fun a b hab => ?_) (hopen.comp hV.isOpenMap_subtype_val)⟩
    have hab' : a.1.1.1 = b.1.1.1 := congrArg Subtype.val hab
    refine Subtype.ext (Subtype.ext (Prod.ext hab' ((sq_eq_sq_iff_eq_or_eq_neg.1
      (a.1.2.2.trans ((congrArg h hab').trans b.1.2.2.symm))).resolve_right fun e => ?_)))
    have h1 : ‖a.1.1.2 - y.1.2‖ < ‖y.1.2‖ := a.2
    have h2 : ‖b.1.1.2 - y.1.2‖ < ‖y.1.2‖ := b.2
    have h3 := norm_add_le (a.1.1.2 - y.1.2) (b.1.1.2 - y.1.2)
    rw [e, show -b.1.1.2 - y.1.2 + (b.1.1.2 - y.1.2) = -((2 : ℝ) • y.1.2) by
      rw [Complex.real_smul]; push_cast; ring, norm_neg, norm_smul, ← e] at h3
    norm_num at h3
    linarith
  · by_cases hw : w ∈ K
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (h w) two_pos
      rw [hroot hw ha]
      exact (toFinite _).preimage Subtype.val_injective.injOn
    · convert finite_empty
      exact eq_empty_of_forall_notMem fun y hy => hw (hy ▸ (G y).2)
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (h w) two_pos
    rw [hcard hw ha, ncard_pair]
    intro e
    have h0 : a = 0 := self_eq_neg.1 (congrArg Prod.snd e)
    exact hwB ((hB w).2 ⟨hw, by rw [← ha, h0, zero_pow two_ne_zero]⟩)

end AlgebraicTopology

end
