import Canon.Lemmas.Hecke.Seminormal.Module
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-!
# Existence of standard fillings

Every finite set of cells has a standard filling: sort the cells by any injective key that is
monotone for the order of the cells (`HeckeAlgebraB.Seminormal.exists_isStd_of_key`). With a
suitable key, a cell `a` and a cell `b` that covers it within the set are carried by two
consecutive entries (`HeckeAlgebraB.Seminormal.exists_isStd_consecutive`).
-/

namespace HeckeAlgebraB

namespace Seminormal

/-- A finite set of cells has a standard filling in which the cells follow each other in the
order of a given injective key that is monotone for the order of the cells. -/
theorem exists_isStd_of_key {L : Type*} [LinearOrder L] (D : Finset (ℕ × ℕ)) (κ : ℕ × ℕ → L)
    (hinj : Set.InjOn κ (D : Set (ℕ × ℕ))) (hmono : ∀ x ∈ D, ∀ y ∈ D, x ≤ y → κ x ≤ κ y) :
    ∃ t : Fin D.card → ℕ × ℕ, IsStd D t ∧ ∀ i j, κ (t i) ≤ κ (t j) ↔ i ≤ j := by
  classical
  have hs : (D.image κ).card = D.card := Finset.card_image_of_injOn hinj
  let e := (D.image κ).orderIsoOfFin hs
  have hmem : ∀ i, ∃ x, x ∈ D ∧ κ x = e i := fun i => by
    have := (e i).2
    rw [Finset.mem_image] at this
    exact this
  choose t ht using hmem
  have hkey : ∀ i j, κ (t i) ≤ κ (t j) ↔ i ≤ j := fun i j => by
    rw [(ht i).2, (ht j).2, Subtype.coe_le_coe, e.le_iff_le]
  have hinj' : Function.Injective t := fun i j hij => by
    have h1 : κ (t i) = κ (t j) := by rw [hij]
    exact le_antisymm ((hkey i j).1 h1.le) ((hkey j i).1 h1.ge)
  refine ⟨t, ⟨⟨hinj', fun c => ⟨fun hc => ?_, ?_⟩⟩, fun i j hij => ?_⟩, hkey⟩
  · have hc' : κ c ∈ D.image κ := Finset.mem_image_of_mem κ hc
    refine ⟨e.symm ⟨κ c, hc'⟩, hinj (ht _).1 hc ?_⟩
    rw [(ht _).2, OrderIso.apply_symm_apply]
  · rintro ⟨i, rfl⟩
    exact (ht i).1
  · exact (hkey i j).1 (hmono _ (ht i).1 _ (ht j).1 hij)

/-- If the cell `b` covers the cell `a` within a finite set of cells, the set has a standard
filling in which `b` comes directly after `a`. -/
theorem exists_isStd_consecutive (D : Finset (ℕ × ℕ)) {a b : ℕ × ℕ} (ha : a ∈ D) (hb : b ∈ D)
    (hab : a < b) (hcov : ∀ y ∈ D, a ≤ y → y ≤ b → y = a ∨ y = b) :
    ∃ (t : Fin D.card → ℕ × ℕ) (i j : Fin D.card),
      IsStd D t ∧ j.val = i.val + 1 ∧ t i = a ∧ t j = b := by
  classical
  have hne : a ≠ b := hab.ne
  let cl : ℕ × ℕ → ℕ := fun x => if x = a then 1 else if x = b then 2 else if x ≤ b then 0 else 3
  have cl_a : cl a = 1 := by simp [cl]
  have cl_b : cl b = 2 := by simp [cl, hne.symm]
  have cl_low : ∀ x, x ≠ a → x ≠ b → x ≤ b → cl x = 0 := fun x h1 h2 h3 => by simp [cl, h1, h2, h3]
  have cl_high : ∀ x, x ≠ a → x ≠ b → ¬ x ≤ b → cl x = 3 := fun x h1 h2 h3 => by
    simp [cl, h1, h2, h3]
  have cl_mono : ∀ x ∈ D, ∀ y ∈ D, x ≤ y → cl x ≤ cl y := by
    intro x hx y hy hxy
    by_cases hya : y = a
    · rw [hya] at hxy
      by_cases hxa : x = a
      · rw [hya, hxa]
      · have hxb : x ≠ b := fun h => by
          rw [h] at hxy
          exact absurd hab (not_lt_of_ge hxy)
        rw [cl_low x hxa hxb (hxy.trans hab.le)]
        exact Nat.zero_le _
    · by_cases hyb : y = b
      · rw [hyb] at hxy
        by_cases hxa : x = a
        · rw [hxa, hyb, cl_a, cl_b]
          norm_num
        · by_cases hxb : x = b
          · rw [hxb, hyb]
          · rw [cl_low x hxa hxb hxy]
            exact Nat.zero_le _
      · by_cases hyle : y ≤ b
        · have hxa : x ≠ a := fun h => by
            rw [h] at hxy
            rcases hcov y hy hxy hyle with h' | h'
            · exact hya h'
            · exact hyb h'
          have hxb : x ≠ b := fun h => by
            rw [h] at hxy
            exact hyb (le_antisymm hyle hxy)
          rw [cl_low x hxa hxb (hxy.trans hyle)]
          exact Nat.zero_le _
        · rw [cl_high y hya hyb hyle]
          simp only [cl]
          split_ifs <;> norm_num
  let κ : ℕ × ℕ → ℕ ×ₗ ℕ ×ₗ ℕ := fun x => toLex (cl x, toLex (x.1, x.2))
  obtain ⟨t, ht, hkey⟩ := exists_isStd_of_key D κ
    (fun x _ y _ h => by
      have h1 := congrArg (fun z : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex (ofLex z).2).1) h
      have h2 := congrArg (fun z : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex (ofLex z).2).2) h
      exact Prod.ext h1 h2)
    (fun x hx y hy h => by
      obtain ⟨h1, h2⟩ := Prod.le_def.1 h
      rw [Prod.Lex.toLex_le_toLex]
      rcases Nat.lt_or_ge (cl x) (cl y) with h3 | h3
      · exact Or.inl h3
      · refine Or.inr ⟨le_antisymm (cl_mono x hx y hy h) h3, ?_⟩
        rw [Prod.Lex.toLex_le_toLex]
        rcases Nat.lt_or_ge x.1 y.1 with h4 | h4
        · exact Or.inl h4
        · exact Or.inr ⟨le_antisymm h1 h4, h2⟩)
  obtain ⟨i, hi⟩ := (ht.mem_iff a).1 ha
  obtain ⟨j, hj⟩ := (ht.mem_iff b).1 hb
  have hκab : κ a < κ b := by
    rw [Prod.Lex.toLex_lt_toLex]
    left
    show cl a < cl b
    rw [cl_a, cl_b]
    norm_num
  have hij : i < j := by
    by_contra hcon
    have := (hkey j i).2 (not_lt.1 hcon)
    rw [hi, hj] at this
    exact absurd hκab (not_lt_of_ge this)
  refine ⟨t, i, j, ht, ?_, hi, hj⟩
  by_contra hcon
  have hlt : i.val + 1 < j.val := by
    rw [Fin.lt_def] at hij
    omega
  let l : Fin D.card := ⟨i.val + 1, by omega⟩
  have hil : ¬ l ≤ i := by
    rw [Fin.le_def]
    simp only [l]
    omega
  have hlj : ¬ j ≤ l := by
    rw [Fin.le_def]
    simp only [l]
    omega
  have h1 : κ a < κ (t l) := by
    rw [← hi]
    exact not_le.1 fun h => hil ((hkey l i).1 h)
  have h2 : κ (t l) < κ b := by
    rw [← hj]
    exact not_le.1 fun h => hlj ((hkey j l).1 h)
  have hla : t l ≠ a := fun h => by
    rw [← hi] at h
    exact hil (ht.injective h).le
  have hlb : t l ≠ b := fun h => by
    rw [← hj] at h
    exact hlj (ht.injective h).ge
  rw [Prod.Lex.toLex_lt_toLex] at h1 h2
  have h1' : cl a ≤ cl (t l) := by
    rcases h1 with h | h
    · exact h.le
    · exact h.1.le
  have h2' : cl (t l) ≤ cl b := by
    rcases h2 with h | h
    · exact h.le
    · exact h.1.le
  rw [cl_a] at h1'
  rw [cl_b] at h2'
  by_cases hle : t l ≤ b
  · rw [cl_low _ hla hlb hle] at h1'
    omega
  · rw [cl_high _ hla hlb hle] at h2'
    omega

end Seminormal

end HeckeAlgebraB
