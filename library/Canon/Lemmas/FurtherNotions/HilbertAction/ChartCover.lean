/-
Every flag of ideals lies in a chart with a Young diagram of each size.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartLocalisation
import Canon.FurtherNotions.HilbertAction.KTheory
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Charts of Young diagrams cover

Over a field the monomials that are not combinations of lexicographically smaller ones modulo an
ideal of finite colength are the cells of a Young diagram and a basis of the quotient.  So the
charts given by Young diagrams cover the spaces of flags of ideals.

## Main results

* `Supplements.HilbertKTheory.exists_hasMonomialBasis_cells`: a basis of the cells of a diagram.
* `Supplements.HilbertKTheory.span_eq_top_of_isUnit_res`: functions that are invertible on the
  charts of the diagrams of one size generate the unit ideal.
* `Supplements.HilbertKTheory.span_range_eq_top`: so do functions that are invertible on the
  charts of the fixed points.
-/

noncomputable section

open MvPolynomial

namespace Supplements.HilbertKTheory

open Functions

section LinearOrder

variable {ι K V : Type*} [LinearOrder ι] [Field K] [AddCommGroup V] [Module K V] {v : ι → V}

/-- The vectors that are no combinations of earlier ones are independent. -/
theorem linearIndepOn_notMem_span :
    LinearIndepOn K v {i | v i ∉ Submodule.span K (v '' Set.Iio i)} := by
  rw [linearIndepOn_iff]
  intro f hf h0
  by_contra hne
  have hs : f.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  have hi := f.support.max'_mem hs
  set i := f.support.max' hs
  refine hf hi ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.add_sum_erase _ _ hi] at h0
  rw [← Submodule.smul_mem_iff _ (Finsupp.mem_support_iff.1 hi), eq_neg_of_add_eq_zero_left h0]
  refine neg_mem (sum_mem fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_, rfl⟩))
  obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
  exact lt_of_le_of_ne (f.support.le_max' j hj) hji

/-- The vectors that are no combinations of earlier ones span. -/
theorem mem_span_notMem_span [WellFoundedLT ι] (i : ι) :
    v i ∈ Submodule.span K (v '' {i | v i ∉ Submodule.span K (v '' Set.Iio i)}) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : v i ∈ Submodule.span K (v '' Set.Iio i)
    · exact Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact ih j hj) hi
    · exact Submodule.subset_span ⟨i, hi, rfl⟩

end LinearOrder

section Field

variable {κ : Type*} [Field κ] {B : Finset (ℕ × ℕ)} {I J : Ideal (MvPolynomial (Fin 2) κ)}

/-- The monomials that are no combinations of lexicographically smaller ones modulo the ideal. -/
def standardMonomials (I : Ideal (MvPolynomial (Fin 2) κ)) : Set (ℕ × ℕ) :=
  {m | ∀ p ∈ Submodule.span κ (mon κ ∘ ofLex '' Set.Iio (toLex m)), mon κ m - p ∉ I}

/-- A larger ideal has fewer standard monomials. -/
theorem standardMonomials_anti (h : I ≤ J) : standardMonomials J ⊆ standardMonomials I :=
  fun _ hm p hp hI => hm p hp (h hI)

/-- The standard monomials modulo an ideal of finite colength are the cells of a Young diagram and
a basis. -/
theorem exists_hasMonomialBasis_cells (hI : HasMonomialBasis B I) :
    ∃ μ : YoungDiagram, μ.card = B.card ∧ HasMonomialBasis μ.cells I ∧
      (μ.cells : Set (ℕ × ℕ)) = standardMonomials I := by
  obtain ⟨nf, h0, h1, h2⟩ := hI.exists_normalForm
  let v : ℕ ×ₗ ℕ → B → κ := fun m => nf (mon κ (ofLex m))
  let S : Set (ℕ ×ₗ ℕ) := {m | v m ∉ Submodule.span κ (v '' Set.Iio m)}
  have hS' : toLex ⁻¹' S = standardMonomials I := by
    ext m
    have h3 : Submodule.span κ (v '' Set.Iio (toLex m)) =
        (Submodule.span κ (mon κ ∘ ofLex '' Set.Iio (toLex m))).map nf := by
      rw [Submodule.map_span, ← Set.image_comp]
      rfl
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, h3, Submodule.mem_map, not_exists, not_and,
      standardMonomials, ← h0, map_sub, sub_eq_zero]
    exact forall₂_congr fun p _ => not_congr eq_comm
  have htop : ⊤ ≤ Submodule.span κ (Set.range fun m : S => v m) := fun w _ => by
    rw [← Finset.univ_sum_single w]
    refine sum_mem fun b _ => ?_
    have h3 : Pi.single b (w b) = w b • v (toLex b) := by
      simp [v, h2, ← Pi.single_smul]
    rw [h3, ← Set.image_eq_range]
    exact Submodule.smul_mem _ _ (mem_span_notMem_span _)
  let β : Module.Basis S κ (B → κ) := .mk linearIndepOn_notMem_span htop
  have hS : S.Finite := Set.finite_coe_iff.1 (Module.Finite.finite_basis β)
  have hlower : IsLowerSet (toLex ⁻¹' S) := by
    rw [hS']
    intro m e he hm p hp hpe
    obtain ⟨k, rfl⟩ := exists_add_of_le he
    refine hm (mon κ k * p) ?_ (by
      rw [add_comm, mon_add, ← mul_sub]
      exact I.mul_mem_left _ hpe)
    refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span κ (mon κ ∘ ofLex ''
      Set.Iio (toLex (e + k)))).comap (LinearMap.mulLeft κ (mon κ k))) hp
    rintro _ ⟨l, hl, rfl⟩
    have h5 : toLex k + l < toLex (e + k) := by
      rw [add_comm e]
      exact add_lt_add_right (Set.mem_Iio.1 hl) (toLex k)
    exact Submodule.subset_span ⟨toLex k + l, h5, mon_add k (ofLex l)⟩
  let μ : YoungDiagram := ⟨(hS.preimage toLex.injective.injOn).toFinset, by simpa using hlower⟩
  let e : μ.cells ≃ S := toLex.subtypeEquiv fun m => by simp [μ]
  have hβ : ∀ b : μ.cells, β.reindex e.symm b = nf (mon κ b) := fun b => by
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.mk_apply _ htop _
  refine ⟨μ, ?_, fun f => ⟨(β.reindex e.symm).equivFun (nf f), ?_, fun d hd => ?_⟩, ?_⟩
  · have h3 := Module.finrank_eq_card_basis (β.reindex e.symm)
    rw [Module.finrank_fintype_fun_eq_card] at h3
    simpa using h3.symm
  · beta_reduce
    rw [← h0, map_sub, map_sum, sub_eq_zero]
    simp only [map_smul, ← hβ]
    exact ((β.reindex e.symm).sum_equivFun _).symm
  · beta_reduce at hd
    rw [← h0, map_sub, map_sum, sub_eq_zero] at hd
    simp only [map_smul, ← hβ] at hd
    rw [hd, ← (β.reindex e.symm).equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  · rw [← hS']
    simp [μ]

end Field

/-- The charts with a Young diagram of a given size cover: functions that are invertible on these
charts generate the unit ideal. -/
theorem span_eq_top_of_isUnit_res {M : Finset (Finset (ℕ × ℕ))} {n : ℕ}
    (hn : n ∈ M.image Finset.card) {u : YoungDiagram → Functions M}
    (hu : ∀ μ : YoungDiagram, μ.card = n → IsUnit (res (Finset.subset_insert μ.cells M) (u μ))) :
    Ideal.span (u '' {μ | μ.card = n}) = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  let _ := Ideal.Quotient.field 𝔪
  obtain ⟨I, hI, hI', hmem⟩ := exists_ideals_of_algHom (Ideal.Quotient.mkₐ ℂ 𝔪)
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨μ, hμ, hμI, -⟩ := exists_hasMonomialBasis_cells (hI ⟨C, hC⟩)
  obtain ⟨g, hg⟩ := exists_extension (Finset.subset_insert μ.cells M) hI hI' hmem fun B => by
    rcases Finset.mem_insert.1 B.2 with hB | hB
    · exact ⟨⟨C, hC⟩, by rw [hB]; exact hμ.symm, by rw [hB]; exact hμI⟩
    · exact ⟨⟨B, hB⟩, rfl, hI ⟨B, hB⟩⟩
  have h1 := (hu μ hμ).map g
  rw [← AlgHom.comp_apply, hg] at h1
  exact h1.ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨μ, hμ, rfl⟩)))

/-- **The charts of the fixed points cover**: functions that are invertible on these charts generate
the unit ideal. -/
theorem span_range_eq_top {s : Finset ℕ} {M : Finset (Finset (ℕ × ℕ))}
    (hs : M.image Finset.card = s) {u : FixedFlag s → Functions M}
    (hu : ∀ c, IsUnit (res (Finset.subset_union_left (s₂ := c.frames)) (u c))) :
    Ideal.span (Set.range u) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  let _ := Ideal.Quotient.field 𝔪
  obtain ⟨I, hI, hI', hmem⟩ := exists_ideals_of_algHom (Ideal.Quotient.mkₐ ℂ 𝔪)
  have hex := fun B => exists_hasMonomialBasis_cells (hI B)
  choose μ hμ hμI hμS using hex
  let c : FixedFlag s := ⟨Finset.univ.image μ, by
    have h1 : ∀ B B' : M, B'.1.card ≤ B.1.card → μ B' ≤ μ B := fun B B' h => by
      have h2 := standardMonomials_anti (hI' B B' h)
      rw [← hμS, ← hμS] at h2
      exact Finset.coe_subset.1 h2
    rintro x hx y hy -
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨B, rfl⟩ := hx
    obtain ⟨B', rfl⟩ := hy
    exact (le_total B.1.card B'.1.card).imp (h1 _ _) (h1 _ _), by
    rw [Finset.image_image, ← hs]
    ext n
    simp [hμ]⟩
  obtain ⟨g, hg⟩ := exists_extension (Finset.subset_union_left (s₂ := c.frames)) hI hI' hmem
    fun B => by
      rcases Finset.mem_union.1 B.2 with hB | hB
      · exact ⟨⟨B, hB⟩, rfl, hI ⟨B, hB⟩⟩
      · obtain ⟨ν, hν, hνB⟩ := Finset.mem_image.1 hB
        obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hν
        exact ⟨C, by rw [← hνB]; exact (hμ C).symm, by rw [← hνB]; exact hμI C⟩
  have h1 := (hu c).map g
  rw [← AlgHom.comp_apply, hg] at h1
  exact h1.ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨c, rfl⟩)))

end Supplements.HilbertKTheory

end
