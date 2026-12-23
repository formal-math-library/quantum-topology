/-
Lemmas only: two orientations of one component can put the top of tilde homology in one slice.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Engine.TopGrading

/-!
# The top grading in an extreme slice

Two diagrams have the same decorated cells.  The Alexander grading of one component of the first
is `h - δ` with `δ ≥ 0`, and the total grading of the second is the total grading of the first
plus `2 δ - w`.  If the component has two columns and the tops of tilde homology of the two
diagrams differ by at least `w - 2`, the top of the first is reached in the slice `δ = 0`: hat
homology with `δ > 0` would give tilde homology of the second above its top.

## Main results

* `FloerLinks.GrigsbyNi.not_isExactOn_topSlice`
* `FloerLinks.GrigsbyNi.isExactOn_of_top_lt`
-/

open Finset Grid FloerLinks.Detection

namespace FloerLinks.GrigsbyNi

variable {n : ℕ} {k : Type*} [Field k] {S : SignAssignment n}

/-- The weighted matrix of the complex of the decorations. -/
noncomputable abbrev tildeMatrix (S : SignAssignment n) (G : Grid.Diagram n) (k : Type*) [Field k] :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) k :=
  weightedMatrix S (forbidWeight G.markCells (1 : Fin n × Fin n → k))

variable {G : Grid.Diagram n}

/-- A set of states that is a union of Alexander levels is closed. -/
theorem isClosedUnder_of_alexander {C : Set (Equiv.Perm (Fin n))}
    (hC : ∀ x y, G.alexander x = G.alexander y → x ∈ C → y ∈ C) :
    IsClosedUnder G.markCells C := fun r hr => by
  have h := (G.containsMarks_markCells.grading_tgt r hr).2
  exact ⟨hC _ _ h.symm, hC _ _ h⟩

/-- Above the top every slice is exact. -/
theorem isExactOn_of_top_lt {g : ℤ}
    (hg : G.IsTopTotalGrading k S.sign Finset.univ g) {C : Set (Equiv.Perm (Fin n))}
    (hC : ∀ x y, G.alexander x = G.alexander y → x ∈ C → y ∈ C)
    (hlt : ∀ x ∈ C, g < G.totalAlexander x) : IsExactOn (tildeMatrix S G k) C :=
  isExactOn_of_isExactAt G.containsMarks_markCells hC fun x hx d =>
    (G.subsingleton_gridHomology_univ_iff (S.isSignFunction k) d _).1 <| hg.1 d _ <| by
      rw [← Diagram.totalAlexander_cast, Int.cast_lt]
      exact hlt x hx

/-- An Alexander level that is exact as a part of the decorated complex has no tilde homology. -/
theorem subsingleton_of_isExactOn_level (s : G.Component → ℚ)
    (h : IsExactOn (tildeMatrix S G k) {x | G.alexander x = s}) (d : ℤ) :
    Subsingleton (G.gridHomology k S.sign Finset.univ d s) :=
  (G.subsingleton_gridHomology_univ_iff (S.isSignFunction k) d s).2
    (isExactAt_of_isExactOn G.containsMarks_markCells
      (isClosedUnder_of_alexander fun _ _ e hx => e.symm.trans hx) h d)

/-- Tilde homology that is not zero sits on some state. -/
theorem exists_alexander_eq_of_nontrivial {s : G.Component → ℚ} {d : ℤ}
    (h : Nontrivial (G.gridHomology k S.sign Finset.univ d s)) : ∃ x, G.alexander x = s := by
  by_contra hne
  refine not_subsingleton_iff_nontrivial.2 h (subsingleton_of_isExactOn_level s
    (fun z _ _ => ⟨0, by simp, fun y hy => absurd ⟨y, hy⟩ hne⟩) d)

/-- A class of hat homology gives tilde homology one step lower at each component of two
columns. -/
theorem nontrivial_sub_single (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c) {j : Fin n}
    (hj : j ∉ Finset.univ.image u) {d : ℤ} {s : G.Component → ℚ}
    (h : Nontrivial (G.gridHomology k S.sign (Finset.univ.image u) d s)) :
    Nontrivial (G.gridHomology k S.sign Finset.univ (d - 1)
      (s - Pi.single (G.comp j) 1)) := by
  classical
  obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction k
    (S.isSignFunction k) u hu (d - 1) (s - Pi.single (G.comp j) 1)
  refine not_subsingleton_iff_nontrivial.1 fun hsub => not_subsingleton_iff_nontrivial.2 h ?_
  have := subsingleton_factor e.symm.toEquiv.subsingleton
    ⟨{j}, by simpa using hj⟩
  simpa using this

/-- **The top lies in the extreme slice.** -/
theorem not_isExactOn_topSlice {G' : Grid.Diagram n} (hQ : G'.markCells = G.markCells)
    (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c) {j : Fin n}
    (hj : j ∉ Finset.univ.image u) {δ : Equiv.Perm (Fin n) → ℕ} {h : ℚ}
    (hδ : ∀ x, G.alexander x (G.comp j) = h - δ x) {w : ℤ}
    (hw : ∀ x, G'.totalAlexander x = G.totalAlexander x + 2 * δ x - w) {g g' : ℤ}
    (hg : G.IsTopTotalGrading k S.sign Finset.univ g)
    (hg' : G'.IsTopTotalGrading k S.sign Finset.univ g') (hgap : g' + (w - 2) ≤ g) :
    ¬ IsExactOn (tildeMatrix S G k) {x | δ x = 0 ∧ G.totalAlexander x = g} := by
  classical
  intro hex
  -- a class of hat homology at the top
  obtain ⟨-, d, s, hs, hne⟩ := (Diagram.isTopTotalGrading_univ_iff (S.isSignFunction k) u hu).1 hg
  have hne₁ : Nontrivial (G.gridHomology k S.sign Finset.univ d s) := by
    obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction k
      (S.isSignFunction k) u hu d s
    refine not_subsingleton_iff_nontrivial.1 fun hsub => not_subsingleton_iff_nontrivial.2 hne ?_
    simpa using subsingleton_factor e.symm.toEquiv.subsingleton ⟨∅, Finset.empty_subset _⟩
  obtain ⟨x₀, hx₀⟩ := exists_alexander_eq_of_nontrivial hne₁
  have hlev : ∀ x, G.alexander x = s → δ x = δ x₀ ∧ G.totalAlexander x = g := fun x hx => by
    refine ⟨?_, Int.cast_injective (α := ℚ) ?_⟩
    · have := hδ x
      rw [hx, ← hx₀, hδ x₀] at this
      exact_mod_cast (sub_right_inj.1 this).symm
    · rw [Diagram.totalAlexander_cast, hx, hs]
  rcases Nat.eq_zero_or_pos (δ x₀) with h0 | h0
  · refine not_subsingleton_iff_nontrivial.2 hne₁ (subsingleton_of_isExactOn_level s
      (hex.of_summand (fun x hx => ⟨(hlev x hx).1.trans h0, (hlev x hx).2⟩) ?_) d)
    exact fun x _ y _ hxy => mem_iff_of_weightedMatrix_ne_zero S
      (isClosedUnder_of_alexander fun _ _ e hx => e.symm.trans hx) hxy
  -- the class one step lower
  have hne₂ := nontrivial_sub_single u hu hj hne
  set s' : G.Component → ℚ := s - Pi.single (G.comp j) 1 with hs'
  have hclosed : IsClosedUnder G.markCells {x | G.alexander x = s'} :=
    isClosedUnder_of_alexander fun _ _ e hx => e.symm.trans hx
  have hval : ∀ x, G.alexander x = s' →
      δ x = δ x₀ + 1 ∧ g' < G'.totalAlexander x := fun x hx => by
    have hd : δ x = δ x₀ + 1 := by
      have h1 := hδ x
      rw [hx, hs', Pi.sub_apply, Pi.single_eq_same, ← hx₀, hδ x₀] at h1
      exact_mod_cast (show (δ x : ℚ) = δ x₀ + 1 by linarith)
    have ht : G.totalAlexander x = g - 1 := Int.cast_injective (α := ℚ) (by
      rw [Diagram.totalAlexander_cast, hx, hs']
      simp [Finset.sum_sub_distrib, hs])
    refine ⟨hd, ?_⟩
    rw [hw x, ht, hd]
    push_cast
    omega
  refine not_subsingleton_iff_nontrivial.2 hne₂ (subsingleton_of_isExactOn_level s' ?_ (d - 1))
  have habove : IsExactOn (tildeMatrix S G' k) {x | g' < G'.totalAlexander x} :=
    isExactOn_of_top_lt hg' (fun x y e hx => by
      have : G'.totalAlexander y = G'.totalAlexander x := Int.cast_injective (α := ℚ) (by
        rw [Diagram.totalAlexander_cast, Diagram.totalAlexander_cast, e])
      simpa [this] using hx) fun _ hx => hx
  refine IsExactOn.of_summand (t := {x | g' < G'.totalAlexander x}) ?_
    (fun x hx => (hval x hx).2) ?_
  · unfold tildeMatrix at habove ⊢
    rwa [hQ] at habove
  exact fun x _ y _ hxy => mem_iff_of_weightedMatrix_ne_zero S hclosed hxy

end FloerLinks.GrigsbyNi
