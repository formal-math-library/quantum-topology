/-
A box about a point of the binding that misses the strips of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairBook
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A free box at the binding

The strips of an open book meet the binding in finitely many disjoint closed arcs.  Just beyond the
end of one of them the binding is free, and so is a small box about this point.

## Main results

* `FarFloer.Contact.IsStripSystem.exists_core_ne`: a point of the binding off all strips.
* `FurtherProofs.ContactClass.IsStripBook.exists_roundMap_ne`: a free box about such a point.
-/

open Set Filter Topology FarFloer.Contact
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Contact.IsStripSystem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ}
  {κ : Type*} [TopologicalSpace κ] [DiscreteTopology κ] [Finite κ] {F : κ → ℝ × ℝ → M}

/-- A finite system of strips is a closed embedding of its boxes. -/
theorem isClosedEmbedding (h : IsStripSystem ρ T δ F) :
    IsClosedEmbedding fun q : κ × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) => F q.1 q.2 := by
  have : CompactSpace ↥(Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  refine Continuous.isClosedEmbedding ?_ ?_
  · exact continuous_prod_of_discrete_left.2 fun i =>
      continuousOn_iff_continuous_domRestrict.1 (h.continuousOn i)
  · rintro ⟨i, p⟩ ⟨j, q⟩ he
    obtain ⟨rfl, hp⟩ := h.eq_of_apply_eq p.2 q.2 he
    exact congrArg _ (Subtype.ext hp)

/-- Some point of the binding lies on no strip. -/
theorem exists_core_ne (h : IsStripSystem ρ T δ F) (hn : 0 < n) :
    ∃ (j : Fin n) (t₀ : ℝ), ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ≠ T j (t₀, 0) := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i⟩⟩
  · exact ⟨⟨0, hn⟩, 0, fun i => hκ.elim i⟩
  obtain ⟨j, t, c, k, hc, -, -, hF⟩ := h.exists_end_one i
  have hend : ∀ u ∈ Icc (-1 : ℝ) 1, F i (1, u) = T j (t + c * u, 0) := fun u hu => by
    simpa using hF 1 ⟨sub_le_self _ h.pos.le, le_rfl⟩ u hu
  -- Near the end of the arc no other strip and no other part of this one comes.
  have hU : IsOpen {q : κ × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) |
      q.1 = i ∧ 1 / 2 < q.2.1.1 ∧ c * (1 - q.2.1.2) < 1} :=
    ((isOpen_discrete {i}).preimage continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_fst.comp (continuous_subtype_val.comp
        continuous_snd))).inter (isOpen_lt (continuous_const.mul (continuous_const.sub
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))) continuous_const))
  obtain ⟨V, hV, hVU⟩ := h.isClosedEmbedding.isInducing.isOpen_iff.1 hU
  have hcont : Continuous fun ε : ℝ => T j (t + c + ε, 0) :=
    (T.contMDiff j).continuous.comp (by fun_prop)
  have h1 : T j (t + c + 0, 0) ∈ V := by
    have : ((i, ⟨(1, 1), by simp⟩) : κ × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∈
        (fun q : κ × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) => F q.1 q.2) ⁻¹' V := by
      rw [hVU]; norm_num
    simpa [hend 1 (by simp)] using this
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 (hV.preimage hcont) 0 h1
  refine ⟨j, t + c + min r 1 / 2, fun i' p hp he => ?_⟩
  have hr1 : 0 < min r 1 := lt_min hr one_pos
  have hmem : (i', (⟨p, hp⟩ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) ∈
      (fun q : κ × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) => F q.1 q.2) ⁻¹' V := by
    rw [mem_preimage, he]
    exact hrV (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr1)]
      linarith [min_le_left r 1])
  rw [hVU] at hmem
  obtain ⟨rfl, hp1, hp2⟩ := hmem
  obtain ⟨s, u⟩ := p
  obtain rfl : s = 1 := by
    by_contra hs
    refine (h.mem_page i' (s, u) ⟨⟨lt_of_le_of_lt (by norm_num) hp1, lt_of_le_of_ne hp.1.2 hs⟩,
        hp.2⟩).2 ?_
    rw [he, T.core]
    exact mem_iUnion.2 ⟨j, mem_range_self _⟩
  rw [hend u hp.2] at he
  obtain ⟨-, -, m, hm⟩ := T.injective he
  have hu := mul_nonneg hc.le (sub_nonneg.2 hp.2.2)
  have hm0 : (m : ℝ) < 0 := by
    by_contra hm0
    nlinarith [mul_nonneg (not_lt.1 hm0) Real.two_pi_pos.le]
  have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (Int.cast_lt_zero.1 hm0)
  nlinarith [Real.pi_gt_three, min_le_right r 1]

end FarFloer.Contact.IsStripSystem

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}

/-- A small box about some point of the binding meets no strip of the open book. -/
theorem IsStripBook.exists_roundMap_ne (hB : IsStripBook o T ρ δ F) :
    ∃ (j : Fin n) (t₀ σ : ℝ), 0 < σ ∧ 76 * σ ≤ 1 ∧ ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ ζ θ, |ζ.re| ≤ 36 → -40 ≤ ζ.im → ζ.im ≤ 36 → roundMap T j t₀ σ ζ θ ≠ F i p := by
  obtain ⟨j, t₀, h⟩ := hB.isStripSystem.exists_core_ne hB.pos
  have hopen := hB.isStripSystem.isClosedEmbedding.isClosed_range.isOpen_compl.preimage
    (T.contMDiff j).continuous
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hopen (t₀, 0) (by
    rintro ⟨⟨i, p⟩, hp⟩
    exact h i p p.2 hp)
  have hr1 : 0 < min r 1 := lt_min hr one_pos
  refine ⟨j, t₀, min r 1 / 77, by positivity, by linarith [min_le_right r 1],
    fun i p hp ζ θ hre him him' he => ?_⟩
  refine hrV (?_ : (t₀ + min r 1 / 77 * ζ.re,
    ((min r 1 / 77 * (40 + ζ.im) : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) ∈ _)
    ⟨(i, ⟨p, hp⟩), he.symm⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
    nlinarith [min_le_left r 1, abs_nonneg ζ.re]
  · rw [dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (neg_le_iff_add_nonneg'.1 him))]
    nlinarith [min_le_left r 1]

end FurtherProofs.ContactClass
