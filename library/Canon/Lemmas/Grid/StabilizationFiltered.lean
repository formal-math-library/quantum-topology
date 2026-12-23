/-
A stabilization next to an `X` gives a filtered quasi-isomorphism of the grid complexes.
-/
import Canon.Lemmas.Grid.GradedQuasiIso
import Canon.Lemmas.Grid.StabilizationFilteredDegree
import Canon.Lemmas.Grid.StabilizationFilteredMaps
import Canon.Lemmas.Grid.StabilizationGradedMaps
import Canon.Lemmas.Grid.StabilizationThrough

/-!
# Stabilization next to an `X`: the filtered quasi-isomorphism type

Let `G'` arise from `G` by a stabilization next to an `X` (`Grid.Diagram.StabX`), with new column
`p`, so that the column `c` of `G` is the column `p.succAbove c` of `G'`.

## Main results

* `Grid.Diagram.StabX.gradedQuasiIso`: a graded quasi-isomorphism in one of the two directions.
* `Grid.Diagram.StabX.filteredEquiv`: for signs of `G` that are given by the signs of `G'` along
  the insertion of the centre of the block, for the rectangles off the centre
  (`Grid.IsSignRestriction`) and for those through it (`Grid.IsSignRestrictionThrough`,
  `Grid.IsSignRestrictionThrough'`), the grid complexes of `G` and `G'` are related by
  `Grid.Diagram.FilteredEquiv`.

The proof applies the criterion `Grid.Diagram.filteredEquiv_of_gradedQuasiIso` to the filtered
stabilization maps: in the first pattern of the block to `Grid.Diagram.filteredStabProj`, from
`G'` to `G`, whose part preserving the Alexander gradings is the signed count of the rectangles
through the `X` of the new column followed by the projection; in the second pattern to
`Grid.Diagram.filteredStabEmbed`, from `G` to `G'`, whose part preserving the Alexander gradings
is the inclusion.
-/

namespace Grid

namespace Diagram

open MonomialGenerators

variable {n l : ℕ} {k : Type*} [CommRing k] {G : Diagram n} {G' : Diagram (n + 1)}
  {j : Fin n} {p rO rX : Fin (n + 1)}

/-- A stabilization next to an `X` gives a graded quasi-isomorphism from the stabilized diagram
in the first pattern of the block and to it in the second, for signs of the original diagram
that are given by the signs of the stabilized diagram along the insertion of the centre of the
block: the column `c` of `G` is the column `p.succAbove c` of `G'`. -/
theorem StabX.exists_isGradedQuasiIso (h : G.StabX G' j p rO rX) {m : Fin l → Fin n}
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (p.succAbove c)) = e (G.comp c))
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS' : IsSignFunction k S') (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S')
    (hS₁ : IsSignRestrictionThrough (G.X.symm j).succ j.succ S S')
    (hS₂ : IsSignRestrictionThrough' (G.X.symm j).succ j.succ S S') :
    (G'.BlockOne p (G.X.symm j) j ∧ ∃ φ,
      G'.IsGradedQuasiIso k G (p.succAbove ∘ m) m e' e S' S φ
        (stabProj k p (G.X.symm j) j (G.O.symm j) ∘ₗ G'.signedCountOp k S' {p} (Pi.single p 1))
        (-1)) ∨
      G'.BlockTwo p (G.X.symm j) j ∧ ∃ φ,
        G.IsGradedQuasiIso k G' m (p.succAbove ∘ m) e e' S S' φ
          (stabEmbed k p (G.X.symm j) j) 1 := by
  have hpq : p ≠ p.succAbove (G.X.symm j) := (Fin.succAbove_ne p _).symm
  have hq : G'.X (p.succAbove (G.X.symm j)) = G'.O p := h.X_succAbove_symm.trans h.O_new.symm
  rcases h.blockOne_or_blockTwo with hB | hB
  · obtain ⟨M, hM⟩ := G'.exists_pow_comp_stabOp_eq_zero (k := k) S' hpq hq
      (o := 1) (xp := 1) (xq := 0) (e := 0) (o' := 0) (xp' := 0) (xq' := 1) (e' := 1)
      (by decide) (by decide)
    replace hM : (G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 1, 1) ∘ₗ
        G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 1, 0, 0)) ^ (M + 1) = 0 := by
      rw [pow_succ, hM, zero_mul]
    refine Or.inl
      ⟨hB, G'.filteredStabProj k S' p (G.X.symm j) j (G.O.symm j) (M + 1), ?_, ?_, h.stabProj_signedCountOp_single_mem_supported_of_blockOne hB S' e e' hee',
        h.sub_single_mem_supported_of_blockOne hB S' e e' hee' M.succ_ne_zero,
        h.stabProj_comp_comp_blockedBoundary hB hS' hSS',
        h.mem_range_of_stabProj_mem_range hB hS' hSS',
        h.exists_sub_stabProj_mem_range hB hS' hSS'⟩
    · refine LinearMap.ext fun z => ?_
      rw [LinearMap.comp_apply, h.filteredStabProj_rectOp hB hS' hM
        (h.stabOp_comp_stabEmbed_of_blockOne hB hSS' hS₁ hS₂), LinearMap.smul_apply,
        LinearMap.comp_apply]
      simp
    · intro i
      refine LinearMap.ext fun z => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Function.comp_apply,
        filteredStabProj_mulVar]
  · obtain ⟨M, hM⟩ := G'.exists_pow_comp_stabOp_eq_zero (k := k) S' hpq hq
      (o := 0) (xp := 0) (xq := 1) (e := 1) (o' := 1) (xp' := 1) (xq' := 0) (e' := 0)
      (by decide) (by decide)
    have hsub : G'.filteredStabEmbed k S' p (G.X.symm j) j M - stabEmbed k p (G.X.symm j) j =
        -(G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 0, 1, 0) ∘ₗ
          (∑ i ∈ Finset.range M, (G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 1, 0, 0) ∘ₗ
            G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 1, 1)) ^ i) ∘ₗ
          G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 1, 0, 0) ∘ₗ
          stabEmbed k p (G.X.symm j) j) := by
      refine LinearMap.ext fun z => ?_
      rw [filteredStabEmbed, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        Module.End.one_apply, sub_sub_cancel_left]
      rfl
    refine Or.inr
      ⟨hB, G'.filteredStabEmbed k S' p (G.X.symm j) j M, ?_, ?_,
        h.stabEmbed_single_mem_supported_of_blockTwo hB e e' hee',
        fun g => by
          rw [hsub]
          exact h.neg_single_mem_supported_of_blockTwo hB S' e e' hee' M g,
        h.stabEmbed_comp_blockedBoundary hB hS' hSS',
        fun c _ hc => h.mem_range_of_stabEmbed_mem_range hB hS' hSS' c hc,
        h.exists_sub_stabEmbed_mem_range hB hS' hSS'⟩
    · refine LinearMap.ext fun z => ?_
      rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        hB.rectOp_filteredStabEmbed hS' hM (h.stabOp_comp_stabEmbed_of_blockTwo hB hSS' hS₁ hS₂)]
      simp
    · intro i
      refine LinearMap.ext fun z => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Function.comp_apply,
        filteredStabEmbed_mulVar]

/-- A stabilization next to an `X` gives a graded quasi-isomorphism in one of the two
directions. -/
theorem StabX.gradedQuasiIso (h : G.StabX G' j p rO rX) {m : Fin l → Fin n}
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (p.succAbove c)) = e (G.comp c))
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS' : IsSignFunction k S') (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S')
    (hS₁ : IsSignRestrictionThrough (G.X.symm j).succ j.succ S S')
    (hS₂ : IsSignRestrictionThrough' (G.X.symm j).succ j.succ S S') :
    G'.GradedQuasiIso k G (p.succAbove ∘ m) m e' e S' S ∨
      G.GradedQuasiIso k G' m (p.succAbove ∘ m) e e' S S' := by
  rcases h.exists_isGradedQuasiIso (m := m) e e' hee' hS' hSS' hS₁ hS₂ with ⟨-, φ, hq⟩ | ⟨-, φ, hq⟩
  · exact Or.inl ⟨_, _, _, hq⟩
  · exact Or.inr ⟨_, _, _, hq⟩

/-- A stabilization next to an `X` does not change the filtered quasi-isomorphism type of the
grid complex, for signs of the original diagram that are given by the signs of the stabilized
diagram along the insertion of the centre of the block: the column `c` of `G` is the column
`p.succAbove c` of `G'`. -/
theorem StabX.filteredEquiv (h : G.StabX G' j p rO rX) {m : Fin l → Fin n}
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (p.succAbove c)) = e (G.comp c))
    (hme : ∀ i, e (G.comp (m i)) = i)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S')
    (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S')
    (hS₁ : IsSignRestrictionThrough (G.X.symm j).succ j.succ S S')
    (hS₂ : IsSignRestrictionThrough' (G.X.symm j).succ j.succ S S') :
    G.FilteredEquiv k G' m (p.succAbove ∘ m) e e' S S' := by
  have hme' : ∀ a, e' (G'.comp ((p.succAbove ∘ m) a)) = a := fun a => by
    rw [Function.comp_apply, hee', hme]
  rcases h.gradedQuasiIso (m := m) e e' hee' hS' hSS' hS₁ hS₂ with hq | hq
  · exact (hq.filteredEquiv hme' hS' hS).symm
  · exact hq.filteredEquiv hme hS hS'

end Diagram

end Grid
