import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reduction
import Canon.Lemmas.Links2.Proofs.FockGoncharov.PlainCurve

/-!
# Spanning by canonical functions

The proof of the duality of Fock and Goncharov says that a positive multiple of every good Laurent
polynomial is an integral combination of canonical functions.  In the terms of Mathlib the good
Laurent polynomials lie in the vector space over the rational numbers that is spanned by the
canonical functions.

## Main results

* `Published2.Links.RationalSpan.hasSpanX_iff`: the functions on the `X`-space.
* `Published2.Links.RationalSpan.hasSpanA_iff`: the functions of a given degree on the `A`-space.
-/

open FockGoncharov ConjectureProofs.FGDuality

namespace Published2.Links.RationalSpan

/-- An element of a field of characteristic zero lies in the vector space over the rational numbers
that some elements span exactly when a positive multiple of it is an integral combination of
them. -/
theorem mem_span_rat_iff {ι K : Type*} [Field K] [CharZero K] {v : ι → K} {s : Set ι} {f : K} :
    f ∈ Submodule.span ℚ (v '' s) ↔ ∃ N : ℕ, 0 < N ∧ ∃ c : ι →₀ ℤ, (∀ i ∈ c.support, i ∈ s) ∧
      Finsupp.linearCombination ℤ v c = N * f := by
  classical
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      refine ⟨1, one_pos, Finsupp.single i 1, fun j hj => ?_, by simp⟩
      rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
    | zero => exact ⟨1, one_pos, 0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, hN, c, hc, hcx⟩ := hx
      obtain ⟨M, hM, d, hd, hdy⟩ := hy
      refine ⟨N * M, Nat.mul_pos hN hM, (M : ℤ) • c + (N : ℤ) • d, fun i hi => ?_, ?_⟩
      · rcases Finset.mem_union.1 (Finsupp.support_add hi) with h | h
        exacts [hc i (Finsupp.support_smul h), hd i (Finsupp.support_smul h)]
      · rw [map_add, map_smul, map_smul, hcx, hdy, zsmul_eq_mul, zsmul_eq_mul]
        push_cast
        ring
    | smul q x _ hx =>
      obtain ⟨N, hN, c, hc, hcx⟩ := hx
      refine ⟨N * q.den, Nat.mul_pos hN q.den_pos, q.num • c,
        fun i hi => hc i (Finsupp.support_smul hi), ?_⟩
      have h : (q.num : K) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
      rw [map_smul, hcx, zsmul_eq_mul, Rat.smul_def, h]
      push_cast
      ring
  · rintro ⟨N, hN, c, hc, h⟩
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hN.ne' : (N : ℚ) ≠ 0)).1 ?_
    rw [Rat.smul_def, Rat.cast_natCast, ← h, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun i hi =>
      zsmul_mem (Submodule.subset_span (Set.mem_image_of_mem v (hc i hi))) _

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- **The `X`-space.**  The spanning statement of the proof says that the good Laurent polynomials
of the `X`-space lie in the span of the canonical functions over the rational numbers. -/
theorem hasSpanX_iff : HasSpanX Γ ↔ ∀ f ∈ goodLaurent (xAtlas Γ),
    f ∈ Submodule.span ℚ (Set.range (canonicalA Γ)) := by
  refine forall₂_congr fun f _ => ?_
  rw [← Set.image_univ, mem_span_rat_iff]
  simp

/-- **The `A`-space.**  For a non-negative degree the spanning statement of the proof says that the
good Laurent polynomials of this degree lie in the span, over the rational numbers, of the canonical
functions of the points with these sums around the holes. -/
theorem hasSpanA_iff {D : Γ.Hole → ℤ} (hD : ∀ p, 0 ≤ D p) :
    HasSpanA Γ D ↔ ∀ g ∈ goodLaurent (aAtlas Γ), IsGraded Γ D g →
      g ∈ Submodule.span ℚ (canonicalX Γ '' {l | l.holeSum = D}) := by
  have h : canonicalX Γ '' {l | l.holeSum = D} = plainCurve Γ '' {x | coordHoleSum Γ x = D} := by
    have key : ∀ l : XTropicalPoint Γ, l.holeSum = D → plainCurve Γ l.coord = canonicalX Γ l :=
      fun l hl => (FockGoncharov.plainCurve_eq_canonicalX_iff l).2 (hl ▸ hD)
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨l, hl, rfl⟩
      exact ⟨l.coord, (coordHoleSum_coord Γ l).trans hl, key l hl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨.ofCoord x, hx, (key _ hx).symm⟩
  rw [h]
  exact forall₃_congr fun g _ _ => mem_span_rat_iff.symm

end Published2.Links.RationalSpan
