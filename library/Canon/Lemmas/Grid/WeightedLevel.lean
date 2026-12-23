/-
Lemmas only: weighted Alexander functions of a link diagram and their levels in the tilde complex.
-/
import Canon.Lemmas.Grid.Skein.Coefficient
import Canon.Lemmas.Grid.Skein.ExactWithin

/-!
# Weighted Alexander levels

For weights on the components of the link of a grid diagram the weighted Alexander function is the
sum of the Alexander functions times the weights (`Grid.Diagram.weightedAlexander`).  It is constant
along the rectangles of the tilde complex, which therefore splits over its level sets
(`Grid.Diagram.levelStates`); a level is exact exactly when the tilde homology vanishes in all the
multigradings of that weight (`Grid.Diagram.isExactWithin_levelStates_iff`).
-/

open Finsupp

namespace Grid.Diagram

variable {n : ℕ} (G : Diagram n) {k : Type*} [CommRing k] {S : EmptyRectB n → ℤˣ}

/-- The weighted sum of the Alexander functions of the components. -/
def weightedAlexander (w : G.Component → ℤ) (x : Equiv.Perm (Fin n)) : ℚ :=
  ∑ c, (w c : ℚ) * G.alexander x c

/-- The states of weighted Alexander grading `s`. -/
def levelStates (w : G.Component → ℤ) (s : ℚ) : Set (Equiv.Perm (Fin n)) :=
  {x | G.weightedAlexander w x = s}

/-- A level is closed under the rectangles avoiding the decorations. -/
theorem isClosedUnder_levelStates {Q : Set (Fin n × Fin n)} (hQ : G.ContainsMarks Q)
    (w : G.Component → ℤ) (s : ℚ) : IsClosedUnder Q (G.levelStates w s) := by
  intro r hr
  simp only [levelStates, weightedAlexander, Set.mem_ofPred_eq, (hQ.grading_tgt r hr).2]

/-- The states of one multigrading are closed under the rectangles avoiding the decorations. -/
theorem isClosedUnder_alexander {Q : Set (Fin n × Fin n)} (hQ : G.ContainsMarks Q)
    (a : G.Component → ℚ) : IsClosedUnder Q {x | G.alexander x = a} := by
  intro r hr
  simp only [Set.mem_ofPred_eq, (hQ.grading_tgt r hr).2]

open Classical in
/-- **Levels and homology.** The tilde complex is exact within a level exactly when the tilde
homology vanishes in every multigrading of that weight and every Maslov grading. -/
theorem isExactWithin_levelStates_iff (hS : IsSignFunction k S) (w : G.Component → ℤ) (s : ℚ) :
    IsExactWithin (avoidingBoundary k S G.markCells) (G.levelStates w s) ↔
      ∀ a : G.Component → ℚ, ∑ c, (w c : ℚ) * a c = s →
        ∀ d, Subsingleton (G.gridHomology k S Finset.univ d a) := by
  have hQ := G.containsMarks_markCells
  have hdeg := fun (y : Equiv.Perm (Fin n)) (r : EmptyRectB n)
      (hr : r.rect.Avoids G.markCells) (h : r.tgt = y) => h ▸ hQ.grading_tgt r hr
  simp only [G.subsingleton_gridHomology_univ_iff hS, IsExactAt]
  constructor
  · intro h a ha d z hz hDz
    have hsub : G.degreePart {x | G.alexander x = a} d ⊆ G.levelStates w s := fun x hx => by
      simp [levelStates, weightedAlexander, show G.alexander x = a from hx.1, ha]
    obtain ⟨u, hu, huz⟩ := h z (supported_mono hsub hz) fun x _ => by simp [hDz]
    refine ⟨u.filter (· ∈ G.degreePart {x | G.alexander x = a} (d + 1)),
      (mem_supported k _).2 fun x hx => ?_, ?_⟩
    · rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hx
      exact hx.2
    ext x
    by_cases hx : x ∈ G.degreePart {x | G.alexander x = a} d
    · rw [← huz x (hsub hx)]
      have hrest : avoidingBoundary k S G.markCells
          (u.filter fun y => ¬ y ∈ G.degreePart {x | G.alexander x = a} (d + 1)) x = 0 := by
        refine avoidingBoundary_apply_eq_zero (A := (G.degreePart {x | G.alexander x = a} (d + 1))ᶜ)
          ((mem_supported k _).2 fun y hy => ?_) fun r hs ht hr => hs ?_
        · rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hy
          exact hy.2
        · obtain ⟨hm, hA⟩ := hdeg x r hr ht
          have hxd : G.maslov x = d := hx.2
          exact ⟨show G.alexander r.src = a from (hA.symm).trans hx.1,
            by omega⟩
      conv_rhs => rw [← filter_add_filter_not u (· ∈ G.degreePart {x | G.alexander x = a} (d + 1))]
      rw [map_add, Finsupp.add_apply, hrest, add_zero]
    · rw [apply_eq_zero_of_mem_supported hz hx]
      refine avoidingBoundary_apply_eq_zero (A := G.degreePart {x | G.alexander x = a} (d + 1))
        ((mem_supported k _).2 fun y hy => ?_) fun r hs ht hr => hx ?_
      · rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hy
        exact hy.2
      · obtain ⟨hm, hA⟩ := hdeg x r hr ht
        exact ⟨show G.alexander x = a from hA.trans hs.1, by have := hs.2; omega⟩
  · intro h z hz hDz
    have hD : avoidingBoundary k S G.markCells z = 0 := by
      ext x
      by_cases hx : x ∈ G.levelStates w s
      · exact hDz x hx
      · exact apply_eq_zero_of_mem_supported
          (avoidingBoundary_mem_supported (G.isClosedUnder_levelStates hQ w s) hz) hx
    let key : Equiv.Perm (Fin n) → (G.Component → ℚ) × ℤ := fun x => (G.alexander x, G.maslov x)
    suffices hk : ∀ q : (G.Component → ℚ) × ℤ, ∃ u ∈ supported k k (G.levelStates w s),
        avoidingBoundary k S G.markCells u = z.filter (fun x => key x = q) by
      choose u hu huz using hk
      refine ⟨∑ q ∈ z.support.image key, u q, Submodule.sum_mem _ fun q _ => hu q, fun x _ => ?_⟩
      simp only [map_sum, huz, Finsupp.finsetSum_apply, filter_apply]
      rw [Finset.sum_ite_eq]
      split_ifs with hx
      · rfl
      · exact (notMem_support_iff.1 fun h' => hx (Finset.mem_image_of_mem key h')).symm
    rintro ⟨a, d⟩
    by_cases ha : ∑ c, (w c : ℚ) * a c = s
    · have hcyc : avoidingBoundary k S G.markCells (z.filter fun y => key y = (a, d)) = 0 := by
        ext x
        by_cases hx : key x = (a, d - 1)
        · have hrest : avoidingBoundary k S G.markCells
              (z.filter fun y => ¬ key y = (a, d)) x = 0 := by
            refine avoidingBoundary_apply_eq_zero (A := {y | ¬ key y = (a, d)})
              ((mem_supported k _).2 fun y hy => ?_) fun r hs ht hr => hs ?_
            · rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hy
              exact hy.2
            · obtain ⟨hm, hA⟩ := hdeg x r hr ht
              have h2 : G.maslov x = d - 1 := congrArg Prod.snd hx
              exact Prod.ext (hA.symm.trans (congrArg Prod.fst hx)) (by simp only [key]; omega)
          have := congrArg (avoidingBoundary k S G.markCells · x)
            (filter_add_filter_not z fun y => key y = (a, d))
          simp only [map_add, Finsupp.add_apply, hrest, add_zero, hD] at this
          exact this
        · refine avoidingBoundary_apply_eq_zero (A := {y | key y = (a, d)})
            ((mem_supported k _).2 fun y hy => ?_) fun r hs ht hr => hx ?_
          · rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hy
            exact hy.2
          · obtain ⟨hm, hA⟩ := hdeg x r hr ht
            have h1 : G.alexander r.src = a := congrArg Prod.fst hs
            have h2 : G.maslov r.src = d := congrArg Prod.snd hs
            exact Prod.ext (hA.trans h1) (by simp only [key]; omega)
      obtain ⟨u, hu, huz⟩ := h a ha d (z.filter fun x => key x = (a, d))
        ((mem_supported k _).2 fun y hy => by
          rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hy
          exact ⟨congrArg Prod.fst hy.2, congrArg Prod.snd hy.2⟩) hcyc
      exact ⟨u, supported_mono (fun x hx => by
        simp [levelStates, weightedAlexander, show G.alexander x = a from hx.1, ha]) hu, huz⟩
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, eq_comm, filter_eq_zero_iff]
      intro x hx
      refine apply_eq_zero_of_mem_supported hz fun hxs => ha ?_
      rw [show a = G.alexander x from (congrArg Prod.fst hx).symm]
      exact hxs

end Grid.Diagram
