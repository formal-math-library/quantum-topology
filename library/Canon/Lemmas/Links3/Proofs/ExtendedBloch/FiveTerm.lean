/-
Functions with the five-term relation are functions on the pre-Bloch group.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.PreBlochValue

/-!
# Functions with the five-term relation

A function on a field has the five-term relation if its alternating sum over the cross-ratios of
five distinct points vanishes. For the complex numbers this says that the function kills the
official five-term relations, so that it is a homomorphism on the pre-Bloch group.

## Main result

* `Published3.Links.FiveTerm.fiveTermZero_iff`
-/

open CrossRatioCocycle DecoratedSimplex

namespace Published3.Links.FiveTerm

/-- **A function on the complex numbers has the five-term relation** if and only if it kills the
official five-term relations. -/
theorem fiveTermZero_iff {A : Type*} [AddCommGroup A] {f : ℂ → A} :
    FiveTermZero f ↔ PreBloch.fiveTermRelations ≤
      (Finsupp.liftAddHom fun z : PreBloch.Shape => zmultiplesHom A (f z)).ker := by
  constructor
  · refine fun hf => (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have h : ∀ i j, i ≠ j → area (PreBloch.coord (x i)) (PreBloch.coord (x j)) ≠ 0 :=
      fun i j hij h0 => hij (hx ((PreBloch.det_eq_zero_iff _ _).1 h0))
    have := hf (PreBloch.coord (x 0)) (PreBloch.coord (x 1)) (PreBloch.coord (x 2))
      (PreBloch.coord (x 3)) (PreBloch.coord (x 4))
      ⟨h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide),
        h _ _ (by decide), h _ _ (by decide)⟩
      ⟨h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide),
        h _ _ (by decide), h _ _ (by decide)⟩ (h _ _ (by decide))
    simp only [← crossRatio_eq_ratio] at this
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum]
    simp only [map_zsmul, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
    change ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • f (PreBloch.crossRatio (x (i.succAbove 0))
      (x (i.succAbove 1)) (x (i.succAbove 2)) (x (i.succAbove 3))) = 0
    rw [← this, Fin.sum_univ_five]
    simp [Fin.succAbove]
    abel
  · intro hf a b c d e h h' hde
    have key : ∀ {u v w x : ℂ × ℂ}, Distinct u v w x →
        QuotientAddGroup.lift _ _ hf (symbolOrZero (ratio u v w x)) = f (ratio u v w x) :=
      fun h => by
        rw [symbolOrZero, dif_pos ⟨ratio_ne_zero h, ratio_ne_one h⟩]
        simp [PreBloch.Group.symbol]
    have := congrArg (QuotientAddGroup.lift _ _ hf) (fiveTermZero_symbolOrZero a b c d e h h' hde)
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h
    obtain ⟨-, -, hae, -, hbe, hce⟩ := h'
    rwa [map_add, map_sub, map_add, map_sub, map_zero, key ⟨hbc, hbd, hbe, hcd, hce, hde⟩,
      key ⟨hac, had, hae, hcd, hce, hde⟩, key ⟨hab, had, hae, hbd, hbe, hde⟩,
      key ⟨hab, hac, hae, hbc, hbe, hce⟩, key ⟨hab, hac, had, hbc, hbd, hcd⟩] at this

end Published3.Links.FiveTerm
