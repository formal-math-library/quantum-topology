import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators
import Canon.Lemmas.HigherFusion.Ribbon.Strata.UnzippedSimplex

/-!
# Operators of the simplex and of the unzipped simplex

The map of the cubes over the strata that is given by an operator of the simplex lies over the map
of the simplices.

## Main results

* `HigherFusion.Region.simplexPoint_unzipMap`
-/

open Set

noncomputable section

namespace HigherFusion.Region

/-- The masses before the vertex `j` are products of coordinates. -/
theorem mass_eq_prod {j l : ℕ} (h : l ≤ j) (u : Fin j → ℝ) :
    mass u l = ∏ a : Fin j, if (a : ℕ) < l then u a else 1 := by
  refine (Finset.prod_range _).trans (Fintype.prod_of_injective (Fin.castLE h)
    (Fin.castLE_injective h) _ _ (fun a ha => if_neg fun hl => ha ⟨⟨a, hl⟩, rfl⟩) fun a => ?_)
  exact (dif_pos (a.2.trans_le h)).trans (if_pos a.2).symm

variable {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))

/-- The vertices that an operator takes to the first `i` ones are the first ones. -/
theorem exists_lt_iff (i : ℕ) : ∃ l ≤ m + 1, ∀ a : Fin (m + 1), (θ a : ℕ) < i ↔ (a : ℕ) < l := by
  by_cases h : ∀ a, (θ a : ℕ) < i
  · exact ⟨m + 1, le_rfl, fun a => iff_of_true (h a) a.2⟩
  · simp only [not_forall, not_lt] at h
    obtain ⟨b, hb, hm⟩ := WellFounded.has_min (r := ((· < ·) : Fin (m + 1) → Fin (m + 1) → Prop))
      wellFounded_lt {a | i ≤ (θ a : ℕ)} h
    refine ⟨b, b.2.le, fun a => ⟨fun ha => not_le.1 fun hba => ha.not_ge ?_,
      fun ha => not_le.1 fun hi => hm a hi ha⟩⟩
    exact hb.trans (θ.monotone hba)

/-- The map of the cubes of an operator lies over its map of the simplices. -/
theorem simplexPoint_unzipMap (j : Fin (m + 1)) (u : {u : Fin j → ℝ // ∀ i, u i ∈ Icc 0 1}) :
    simplexPoint (θ j) ⟨unzipMap θ j u, unzipMap_mem θ j u.2⟩ =
      stdSimplex.map θ (simplexPoint j u) := by
  have key : ∀ i ≤ n + 1, mass (unzipMap θ j u) i =
      tailMass (stdSimplex.map θ (simplexPoint j u)) i := by
    intro i hi
    obtain ⟨l, hl, h⟩ := exists_lt_iff θ i
    have h1 (k : Fin (n + 1)) : (stdSimplex.map θ (simplexPoint j u)).1 k =
        ∑ a with θ a = k, (simplexPoint j u).1 a := FunOnFinite.linearMap_apply_apply ..
    have h1 : tailMass (stdSimplex.map θ (simplexPoint j u)) i = tailMass (simplexPoint j u) l := by
      rw [tailMass, tailMass, ← Finset.sum_fiberwise _ θ]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rw [h1]
        refine Finset.sum_congr rfl fun a ha => (if_pos ?_).symm
        obtain rfl := (Finset.mem_filter.1 ha).2
        exact not_lt.1 fun h' => ((h a).2 h').not_ge hk
      · refine (Finset.sum_eq_zero fun a ha => if_neg ?_).symm
        obtain rfl := (Finset.mem_filter.1 ha).2
        exact not_le.2 ((h a).1 (not_le.1 hk))
    rw [h1, tailMass_simplexPoint u hl]
    rcases le_or_gt i (θ j) with hj | hj
    · rw [mass_eq_prod hj, mass_eq_prod (not_lt.1 fun hj' => ((h j).2 hj').not_ge hj)]
      have h2 (b : Fin (θ j)) : (if (b : ℕ) < i then unzipMap θ j u b else 1) = ∏ a : Fin j,
          if (b : ℕ) < i ∧ (θ ⟨a, a.2.trans j.2⟩ : ℕ) = b then u.1 a else 1 := by
        by_cases hb : (b : ℕ) < i <;> simp [hb, unzipMap]
      simp only [h2]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun a _ => ?_
      have ha := h ⟨a, a.2.trans j.2⟩
      split_ifs with hl
      · refine (Fintype.prod_eq_single ⟨_, (ha.2 hl).trans_le hj⟩ fun b hb => if_neg fun hb' =>
          hb (Fin.ext hb'.2.symm)).trans (if_pos ⟨ha.2 hl, rfl⟩)
      · exact Finset.prod_eq_one fun b _ => if_neg fun hb => hl (ha.1 (hb.2.trans_lt hb.1))
    · rw [mass_of_lt _ hj, mass_of_lt _ ((h j).1 hj)]
  refine Subtype.ext (funext fun k => ?_)
  have h := tailMass_eq (stdSimplex.map θ (simplexPoint j u)) k
  have h1 := key k k.2.le
  have h2 := key (k + 1) k.2
  change mass (unzipMap θ j u) k - mass (unzipMap θ j u) (k + 1) = _
  rw [h1, h2, h, add_sub_cancel_right]

end HigherFusion.Region

end
