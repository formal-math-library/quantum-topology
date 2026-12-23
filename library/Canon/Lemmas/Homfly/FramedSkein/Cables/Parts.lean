/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.Cables.Freeness
import Canon.Lemmas.Homfly.FramedSkein.Spanning.PolynomialParts

/-!
# The two halves of `C` at generic parameters

At generic `s` and `v` a curve `A_m` of one sense is neither a polynomial in the curves of the
other sense nor a multiple of the empty link, and the flip exchanges the halves.

## Main results

* `Homfly.FramedAnnulus.windingClosure_notMem_positiveSubalgebra`, and the same for the negative
  half.
* `Homfly.FramedAnnulus.map_flipAlgHom_positiveSubalgebra`: the flip exchanges the halves.
-/

open MvPolynomial
open EllipticHall.Difference (Coeff)

noncomputable section

namespace Homfly.FramedAnnulus

variable {K : Type*} [Field K] {v s : Kˣ}

/-- A variable outside the image of a renaming is not a renamed polynomial. -/
theorem X_ne_rename {σ τ : Type*} (f : σ → τ) {x : τ} (hx : ∀ i, f i ≠ x) (q : MvPolynomial σ K) :
    (X x : MvPolynomial τ K) ≠ rename f q := by
  classical
  intro h
  have hmem : x ∈ (rename f q).vars := by
    rw [← h, vars_X]
    exact Finset.mem_singleton_self x
  obtain ⟨i, -, e⟩ := Finset.mem_image.1 (vars_rename f q hmem)
  exact hx i e

/-- The flip carries `C⁺` onto `C⁻`. -/
theorem map_flipAlgHom_positiveSubalgebra :
    (positiveSubalgebra v s).map flipAlgHom = negativeSubalgebra v s := by
  rw [positiveSubalgebra_eq_adjoin, negativeSubalgebra_eq_adjoin, AlgHom.map_adjoin,
    ← Set.range_comp]
  refine congrArg _ (congrArg Set.range (funext fun j => ?_))
  rw [Function.comp_apply, flipAlgHom_apply, Cables.flip_windingClosure v s (by omega)]

variable [CharZero K] [Algebra Coeff K] [IsFractionRing Coeff K]
  (hs : (s : K) = algebraMap Coeff K (X 0)) (hv : (v : K) = algebraMap Coeff K (X 1))

include hs hv in
/-- No curve `A_m`, `m < 0`, lies in `C⁺`. -/
theorem windingClosure_notMem_positiveSubalgebra {m : ℤ} (hm : m < 0) :
    windingClosure v s m ∉ positiveSubalgebra v s := by
  obtain ⟨Θ, hΘ, -⟩ := exists_algHom_windingClosure v s
  have hinj := injective_of_apply_X_windingClosure hs hv hΘ
  rw [← (range_comp_rename hΘ).1, AlgHom.mem_range]
  rintro ⟨q, hq⟩
  refine X_ne_rename (signedIndex true) (x := ⟨m, hm.ne⟩) (fun i h => ?_) q (hinj ?_)
  · have := congrArg Subtype.val h
    simp [signedIndex] at this
    omega
  · rw [hΘ, ← hq]
    rfl

include hs hv in
/-- No curve `A_m`, `m > 0`, lies in `C⁻`. -/
theorem windingClosure_notMem_negativeSubalgebra {m : ℤ} (hm : 0 < m) :
    windingClosure v s m ∉ negativeSubalgebra v s := by
  rw [← map_flipAlgHom_positiveSubalgebra, Subalgebra.mem_map]
  rintro ⟨y, hy, he⟩
  refine windingClosure_notMem_positiveSubalgebra hs hv (neg_lt_zero.2 hm) ?_
  rwa [← Cables.flip_windingClosure v s hm.ne', ← he, flipAlgHom_apply, Cables.flip_flip]

include hs hv in
/-- No curve `A_m`, `m ≠ 0`, is a multiple of the empty link. -/
theorem windingClosure_ne_smul_one {m : ℤ} (hm : m ≠ 0) (c : K) :
    windingClosure v s m ≠ c • (1 : AnnulusAlgebra v s) := by
  intro h
  rcases lt_or_gt_of_ne hm with h0 | h0
  · exact windingClosure_notMem_positiveSubalgebra hs hv h0
      (h ▸ (positiveSubalgebra v s).smul_mem (one_mem _) c)
  · exact windingClosure_notMem_negativeSubalgebra hs hv h0
      (h ▸ (negativeSubalgebra v s).smul_mem (one_mem _) c)

end Homfly.FramedAnnulus
