/-
First lemmas on grid diagrams and the components of their links.
-/
import Canon.Grid.Diagram

/-!
# First lemmas on grid diagrams

Extensionality, the permutation `Grid.Diagram.next` of the columns, the description of the
components of a grid diagram as the cycles of this permutation, and the correspondence between the
components of a diagram and those of the diagram obtained by splitting a row and inserting a
column, as a stabilization does.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- Two grid diagrams with the same decorations are equal. -/
@[ext] theorem ext {G H : Diagram n} (hO : G.O = H.O) (hX : G.X = H.X) : G = H := by
  cases G; cases H; simp_all

/-- The column reached along the link from the `O` of column `i` is the column of the `X` in the
row of that `O`. -/
theorem next_apply (G : Diagram n) (i : Fin n) : G.next i = G.X.symm (G.O i) := rfl

/-- The link never returns to the column it has just left. -/
theorem next_ne (G : Diagram n) (i : Fin n) : G.next i ≠ i := by
  intro h
  apply G.O_ne_X i
  have := congrArg G.X h
  simpa [next_apply] using this

/-- Two columns lie on the same component exactly when they lie in the same cycle of
`Grid.Diagram.next`. -/
theorem comp_eq_comp_iff (G : Diagram n) {i j : Fin n} :
    G.comp i = G.comp j ↔ G.next.SameCycle i j :=
  Quotient.eq (r := Equiv.Perm.SameCycle.setoid G.next)

/-- Consecutive columns along the link lie on the same component. -/
theorem comp_next (G : Diagram n) (i : Fin n) : G.comp (G.next i) = G.comp i :=
  G.comp_eq_comp_iff.2 (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)

/-- The `X` and the `O` of a row lie on the same component of the link. -/
theorem comp_X_symm (G : Diagram n) (r : Fin n) : G.comp (G.X.symm r) = G.comp (G.O.symm r) := by
  have h := G.comp_next (G.O.symm r)
  rwa [next_apply, Equiv.apply_symm_apply] at h

/-- Every component passes through the decorations of some column. -/
theorem comp_surjective (G : Diagram n) : Function.Surjective G.comp :=
  Quotient.mk_surjective

/-- A column belongs to the columns of a component exactly when its decorations lie on it. -/
theorem mem_columns (G : Diagram n) {c : G.Component} {i : Fin n} :
    i ∈ G.columns c ↔ G.comp i = c := by
  simp [columns]

/-! ### Choosing a column on every component -/

/-- If `u` chooses one column on every component, then `n_c - 1` of the columns that are not
chosen lie on the component `c`, where `n_c` is the number of `O`s on `c`. -/
theorem card_filter_comp_compl_image (G : Diagram n) (u : G.Component → Fin n)
    (hu : ∀ c, G.comp (u c) = c) (c : G.Component) :
    (((Finset.univ.image u)ᶜ).filter fun i => G.comp i = c).card = G.numO c - 1 := by
  have h : ((Finset.univ.image u)ᶜ).filter (fun i => G.comp i = c) =
      (G.columns c).erase (u c) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_erase, columns, not_exists]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 c h.symm, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun c' hc' => h1 ?_, h2⟩
      have : c' = c := by rw [← hu c', hc', h2]
      rw [← hc', this]
  rw [h, Finset.card_erase_of_mem, numO]
  simp [columns, hu c]

/-- The columns that a choice `u` of one column on every component does not choose correspond to
the pairs of a component `c` and a number below `n_c - 1`, a column on the component `c` going
to a pair with first entry `c`. -/
theorem exists_equiv_sigma_fin_of_comp (G : Diagram n) (u : G.Component → Fin n)
    (hu : ∀ c, G.comp (u c) = c) :
    ∃ e : {i // i ∈ (Finset.univ.image u)ᶜ} ≃ (Σ c : G.Component, Fin (G.numO c - 1)),
      ∀ w, (e w).1 = G.comp w.1 := by
  have hequiv : ∀ c : G.Component,
      {w : {i // i ∈ (Finset.univ.image u)ᶜ} // G.comp w.1 = c} ≃ Fin (G.numO c - 1) :=
    fun c => Equiv.trans
      { toFun := fun w => (⟨w.1.1, Finset.mem_filter.2 ⟨w.1.2, w.2⟩⟩ :
          {i // i ∈ ((Finset.univ.image u)ᶜ).filter fun i => G.comp i = c})
        invFun := fun i => ⟨⟨i.1, (Finset.mem_filter.1 i.2).1⟩, (Finset.mem_filter.1 i.2).2⟩
        left_inv := fun w => rfl
        right_inv := fun i => rfl }
      (Finset.equivFinOfCardEq (G.card_filter_comp_compl_image u hu c))
  exact ⟨(Equiv.sigmaFiberEquiv
      (fun w : {i // i ∈ (Finset.univ.image u)ᶜ} => G.comp w.1)).symm.trans
    (Equiv.sigmaCongrRight hequiv), fun w => rfl⟩

/-! ### Inserting a column -/

open Equiv

/-- Inserting a point into a cycle, forwards: let `τ` arise from the permutation `σ` by inserting
the new point `p` between `c` and `σ c`, the old points being renamed along `f`.  Then points in
one cycle of `σ` are renamed to points in one cycle of `τ`. -/
theorem sameCycle_map_of_insert {α β : Type*} [Finite α] {σ : Perm α} {τ : Perm β} {f : α → β}
    {p : β} {c : α} (h1 : ∀ i, i ≠ c → τ (f i) = f (σ i)) (h2 : τ (f c) = p)
    (h3 : τ p = f (σ c)) {a b : α} (h : σ.SameCycle a b) : τ.SameCycle (f a) (f b) := by
  have step : ∀ x, τ.SameCycle (f x) (f (σ x)) := by
    intro x
    by_cases hx : x = c
    · subst hx
      exact ⟨2, by rw [zpow_ofNat, pow_two, Perm.mul_apply, h2, h3]⟩
    · exact ⟨1, by rw [zpow_one, h1 x hx]⟩
  have key : ∀ k : ℕ, τ.SameCycle (f a) (f ((σ ^ k) a)) := by
    intro k
    induction k with
    | zero => exact Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (step _)
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact key k

/-- Inserting a point into a cycle, backwards: let `τ` arise from the permutation `σ` by inserting
the new point `p` between `c` and `σ c`, the old points being renamed along the injective map
`f`, which misses `p` only.  Then two old points whose new names lie in one cycle of `τ` lie in one
cycle of `σ`. -/
theorem sameCycle_of_sameCycle_map_of_insert {α β : Type*} [Finite β] {σ : Perm α} {τ : Perm β}
    {f : α → β} (hf : Function.Injective f) {p : β} (hp : ∀ y, y ≠ p → ∃ x, f x = y)
    (hfp : ∀ x, f x ≠ p) {c : α} (h1 : ∀ i, i ≠ c → τ (f i) = f (σ i)) (h2 : τ (f c) = p)
    (h3 : τ p = f (σ c)) {a b : α} (h : τ.SameCycle (f a) (f b)) : σ.SameCycle a b := by
  classical
  -- the map collapsing the new point onto the successor of `c`
  obtain ⟨g, hg, hgp⟩ : ∃ g : β → α, (∀ x, g (f x) = x) ∧ g p = σ c := by
    refine ⟨fun y => if h : ∃ x, f x = y then h.choose else σ c, fun x => ?_, ?_⟩
    · have h : ∃ x', f x' = f x := ⟨x, rfl⟩
      simp only [h, ↓reduceDIte]
      exact hf h.choose_spec
    · have h : ¬ ∃ x, f x = p := fun ⟨x, hx⟩ => hfp x hx
      simp only [h, ↓reduceDIte]
  have step : ∀ y, σ.SameCycle (g y) (g (τ y)) := by
    intro y
    by_cases hy : y = p
    · subst hy
      rw [h3, hg, hgp]
    · obtain ⟨x, rfl⟩ := hp y hy
      by_cases hx : x = c
      · subst hx
        rw [h2, hg, hgp]
        exact ⟨1, by rw [zpow_one]⟩
      · rw [h1 x hx, hg, hg]
        exact ⟨1, by rw [zpow_one]⟩
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have key : ∀ k : ℕ, σ.SameCycle (g (f a)) (g ((τ ^ k) (f a))) := by
    intro k
    induction k with
    | zero => exact Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (step _)
  have := key k
  rwa [hk, hg, hg] at this

/-- Inserting a column into a component: if the link of the diagram `G'` of grid number `n + 1`
runs through the columns as the link of `G` does, renamed along `p.succAbove`, except that it
visits the new column `p` between the columns `c` and `G.next c`, then the components of `G`
correspond to those of `G'`, the component of a column going to the component of the renamed
column, and the component of `c` to the component of the new column. -/
theorem exists_equiv_component_of_next_succAbove {G : Diagram n} {G' : Diagram (n + 1)}
    {p : Fin (n + 1)} {c : Fin n}
    (h1 : ∀ i, i ≠ c → G'.next (p.succAbove i) = p.succAbove (G.next i))
    (h2 : G'.next (p.succAbove c) = p) (h3 : G'.next p = p.succAbove (G.next c)) :
    ∃ e : G.Component ≃ G'.Component,
      (∀ i, e (G.comp i) = G'.comp (p.succAbove i)) ∧ e (G.comp c) = G'.comp p := by
  have hmap : ∀ a b, (Perm.SameCycle.setoid G.next).r a b →
      (Perm.SameCycle.setoid G'.next).r (p.succAbove a) (p.succAbove b) :=
    fun a b h => sameCycle_map_of_insert h1 h2 h3 h
  have hinj : Function.Injective (Quotient.map p.succAbove hmap) := by
    intro x y
    induction x using Quotient.inductionOn with | _ a => ?_
    induction y using Quotient.inductionOn with | _ b => ?_
    intro hxy
    rw [Quotient.map_mk, Quotient.map_mk] at hxy
    refine Quotient.sound ?_
    exact sameCycle_of_sameCycle_map_of_insert Fin.succAbove_right_injective
      (fun y hy => Fin.exists_succAbove_eq hy) (fun x => Fin.succAbove_ne p x) h1 h2 h3
      (Quotient.exact hxy)
  have hpc : G'.comp p = G'.comp (p.succAbove c) := by
    have h := G'.comp_next (p.succAbove c)
    rwa [h2] at h
  have hsurj : Function.Surjective (Quotient.map p.succAbove hmap) := by
    intro y
    induction y using Quotient.inductionOn with | _ b => ?_
    by_cases hb : b = p
    · subst hb
      exact ⟨G.comp c, hpc.symm⟩
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hb
      exact ⟨G.comp a, rfl⟩
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun i => rfl, hpc.symm⟩

/-- Splitting a row: let the diagram `G'` of grid number `n + 1` arise from `G` by inserting a
column at the position `p` and moving the decorations to new rows, those of the row `j` to the
rows `rO` (the `O`) and `rX` (the `X`) and every other one according to its row alone, along `s`,
and let the new column have its `O` in the row `rX` and its `X` in the row `rO`.  Then the
components of `G` correspond to those of `G'`, compatibly with the renaming of the columns. -/
theorem exists_equiv_component_of_splitRow {G : Diagram n} {G' : Diagram (n + 1)}
    (p : Fin (n + 1)) (j : Fin n) (rO rX : Fin (n + 1)) (s : Fin n → Fin (n + 1))
    (hO : ∀ i, G'.O (p.succAbove i) = if G.O i = j then rO else s (G.O i))
    (hX : ∀ i, G'.X (p.succAbove i) = if G.X i = j then rX else s (G.X i))
    (hOp : G'.O p = rX) (hXp : G'.X p = rO) :
    ∃ e : G.Component ≃ G'.Component, ∀ i, e (G.comp i) = G'.comp (p.succAbove i) := by
  have hnext : ∀ x y, G'.next x = y ↔ G'.O x = G'.X y := fun x y => by
    rw [next_apply, Equiv.symm_apply_eq]
  have h1 : ∀ i, i ≠ G.O.symm j → G'.next (p.succAbove i) = p.succAbove (G.next i) := by
    intro i hi
    have hij : G.O i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    rw [hnext, hO, hX, if_neg hij, next_apply, Equiv.apply_symm_apply, if_neg hij]
  have h2 : G'.next (p.succAbove (G.O.symm j)) = p := by
    rw [hnext, hO, hXp, Equiv.apply_symm_apply, if_pos rfl]
  have h3 : G'.next p = p.succAbove (G.next (G.O.symm j)) := by
    rw [hnext, hOp, hX, next_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, if_pos rfl]
  obtain ⟨e, he, -⟩ := exists_equiv_component_of_next_succAbove h1 h2 h3
  exact ⟨e, he⟩

end Diagram

end Grid
