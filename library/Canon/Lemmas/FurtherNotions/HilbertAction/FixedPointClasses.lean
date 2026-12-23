/-
The classes of the tangent spaces and of the bundles at the fixed points of the Hilbert schemes.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.NestedTangent
import Canon.Lemmas.FurtherNotions.HilbertAction.TangentClass

/-!
# Classes at the fixed points

The classes of the tangent spaces of the Hilbert schemes and of the nested ones at the fixed points
are products over the boxes of the diagrams, and those of the tautological bundles are sums over the
boxes.

## Main results

* `FurtherNotions.HilbertAction.exteriorClass_homPart`: the tangent spaces of the Hilbert schemes.
* `FurtherNotions.HilbertAction.exteriorClass_nestedPart`: those of the nested Hilbert schemes.
* `FurtherNotions.HilbertAction.adamsClass_quotientPart`: the tautological bundles.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open Finset MvPolynomial YoungDiagram

/-! ### The tautological bundles -/

/-- The functions of a degree in one ideal modulo a smaller one. -/
theorem finrank_quotientPart (ν μ : YoungDiagram) (w : ℤ × ℤ) :
    Module.finrank ℂ (quotientPart (fixedIdeal ν) (fixedIdeal μ) w) =
      ((μ.cells \ ν.cells).val.map fun b => ((b.2 : ℤ), (b.1 : ℤ))).count w := by
  have hinj : Function.Injective fun b : ℕ × ℕ => ((b.2 : ℤ), (b.1 : ℤ)) := fun a b e => by
    rw [Prod.mk.injEq, Nat.cast_inj, Nat.cast_inj] at e
    exact Prod.ext e.2 e.1
  by_cases hw : w.1 < 0 ∨ w.2 < 0
  · rw [quotientPart_eq_bot _ _ hw, finrank_bot, Multiset.count_eq_zero_of_notMem]
    intro h
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 h
    simp only at hw
    omega
  obtain ⟨i, j, rfl⟩ := exists_natCast hw
  rw [show ((i : ℤ), (j : ℤ)) = (fun b : ℕ × ℕ => ((b.2 : ℤ), (b.1 : ℤ))) (j, i) from rfl,
    Multiset.count_map_eq_count' _ _ hinj, Multiset.count_eq_of_nodup (nodup _)]
  show Module.finrank ℂ (quotientPart (fixedIdeal ν) (fixedIdeal μ) ((i : ℤ), (j : ℤ))) = _
  split_ifs with h
  · obtain ⟨hμ, hν⟩ := mem_sdiff.1 h
    rw [mem_cells, mem_iff_lt_rowLen] at hμ hν
    have h1 : quotientPart (fixedIdeal ν) (fixedIdeal μ) ((i : ℤ), (j : ℤ)) =
        Submodule.span ℂ {Ideal.Quotient.mk _ (X 0 ^ i * X 1 ^ j)} := by
      refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨_,
        ⟨monomial_mem_fixedIdeal.2 (not_lt.1 hν), isWeightedHomogeneous_monomial_pow i j⟩, rfl⟩)
      rw [← quotientPart_natCast]
      exact Submodule.map_mono (inf_le_inf_right _ le_top)
    rw [h1, finrank_span_singleton fun h0 => ?_]
    exact absurd (monomial_mem_fixedIdeal.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)) (not_le.2 hμ)
  · have h1 : quotientPart (fixedIdeal ν) (fixedIdeal μ) ((i : ℤ), (j : ℤ)) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨g, ⟨hν, hg⟩, rfl⟩
      obtain ⟨c, rfl⟩ := isWeightedHomogeneous_iff.1 hg
      by_cases hc : c = 0
      · rw [hc, zero_smul, map_zero]
      have hν' : ν.rowLen j ≤ i := monomial_mem_fixedIdeal.1 (by
        have := Submodule.smul_of_tower_mem (fixedIdeal ν) c⁻¹ hν
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this)
      have hμ : μ.rowLen j ≤ i := not_lt.1 fun hμ => h (mem_sdiff.2
        ⟨(mem_cells _).2 (mem_iff_lt_rowLen.2 hμ), fun hν => absurd
          (mem_iff_lt_rowLen.1 ((mem_cells _).1 hν)) (not_lt.2 hν')⟩)
      rw [map_smul]
      exact (congrArg (c • ·) (mk_monomial_eq_zero hμ)).trans (smul_zero c)
    rw [h1, finrank_bot]

theorem fixedIdeal_bot : fixedIdeal ⊥ = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_fixedIdeal.2 fun _ _ => not_lt.1 fun h =>
    notMem_bot _ (mem_iff_lt_rowLen.2 h)

variable {K : Type*} [Field K] {q t : K}

theorem adamsClass_quotientPart (ν μ : YoungDiagram) (k : ℤ) :
    adamsClass q t (quotientPart (fixedIdeal ν) (fixedIdeal μ)) k =
      ∑ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1) ^ k := by
  rw [adamsClass_eq_sum q t (finrank_quotientPart ν μ), Multiset.map_map]
  simp only [Function.comp_def, zpow_natCast]
  rfl

theorem adamsClass_top (μ : YoungDiagram) (k : ℤ) :
    adamsClass q t (quotientPart ⊤ (fixedIdeal μ)) k = ∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1) ^ k := by
  rw [← fixedIdeal_bot, adamsClass_quotientPart, cells_bot, sdiff_empty]

/-! ### The tangent spaces -/

theorem prod_homDegrees (ν μ : YoungDiagram) :
    ((homDegrees ν μ).map fun w => 1 - q ^ w.1 * t ^ w.2).prod = cotangentFactor q t ν μ := by
  rw [homDegrees, Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map,
    cotangentFactor, prod_mul_distrib]
  simp only [Function.comp_def, zpow_natCast, zpow_neg, inv_pow]
  rfl

/-- **The class of the tangent space** of the Hilbert scheme at a fixed point. -/
theorem exteriorClass_homPart (μ : YoungDiagram) :
    exteriorClass q t (homPart (fixedIdeal μ) (fixedIdeal μ)) = tangentClass q t μ := by
  rw [exteriorClass_eq_prod q t fun w => finrank_homPart le_rfl fun a b _ j =>
    (μ.rowLen_anti _ _ (Nat.le_add_right j b)).trans (Nat.le_add_right _ _), prod_homDegrees]
  rfl

/-- **The class of the tangent space** of the nested Hilbert scheme at a fixed point. -/
theorem exteriorClass_nestedPart {ν μ : YoungDiagram} (h : ν ⋖ μ) :
    exteriorClass q t (nestedPart (fixedIdeal ν) (fixedIdeal μ)) = nestedTangentClass q t ν μ := by
  rw [exteriorClass_eq_prod q t (finrank_nestedPart h), Multiset.map_add, Multiset.prod_add,
    prod_homDegrees]
  simp [nestedTangentClass]

end FurtherNotions.HilbertAction

end
