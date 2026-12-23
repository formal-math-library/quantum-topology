/-
Flat steps whatever lies outside the disc.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Maps

/-!
# Flat steps in other surroundings

Whether two diagrams differ by a flat step, and its degree, depend only on their segments in the
disc, once they agree outside.

* `FloerLinks.edgeFlow_split`: the flow inside and outside.
* `FloerLinks.IsFlatStep.transfer`: the same step in other surroundings.
* `FloerLinks.degree_birth`, `FloerLinks.degree_death`, `FloerLinks.degree_saddle`: the
  degrees of the three kinds of steps round quadrilaterals.
-/

namespace FloerLinks

open GlFoam FoamCat

variable {n : ℕ} [NeZero n] {D D' E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {P : Fin n → ℝ × ℝ}
  {C : ℝ × ℝ}

open Classical in
/-- The flow of a diagram is that of its segments inside and outside a set. -/
theorem edgeFlow_split (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (p q : ℝ × ℝ) :
    edgeFlow D p q =
      (∑ᶠ s ∈ discSegments D U,
        ((if s.1 = p ∧ s.2 = q then 1 else 0) - if s.1 = q ∧ s.2 = p then (1 : ℤ) else 0)) +
      ∑ᶠ s ∈ {x | ∃ e, ¬InDisc D U e ∧ x = (D.tail e, D.head e)},
        ((if s.1 = p ∧ s.2 = q then 1 else 0) - if s.1 = q ∧ s.2 = p then (1 : ℤ) else 0) := by
  have hinj : Function.Injective fun e => (D.tail e, D.head e) := fun e e' h =>
    D.tail_injective (congrArg Prod.fst h)
  have hfin : ∀ S : Set (Fin D.numEdges),
      ((fun e => (D.tail e, D.head e)) '' S).Finite := fun S => S.toFinite.image _
  have h₁ : discSegments D U = (fun e => (D.tail e, D.head e)) '' {e | InDisc D U e} :=
    Set.ext fun x => exists_congr fun e => and_congr Iff.rfl ⟨Eq.symm, Eq.symm⟩
  have h₂ : {x | ∃ e, ¬InDisc D U e ∧ x = (D.tail e, D.head e)} =
      (fun e => (D.tail e, D.head e)) '' {e | ¬InDisc D U e} :=
    Set.ext fun x => exists_congr fun e => and_congr Iff.rfl ⟨Eq.symm, Eq.symm⟩
  rw [h₁, h₂, finsum_mem_image hinj.injOn, finsum_mem_image hinj.injOn,
    ← finsum_mem_union (by simp [Set.disjoint_left]) (Set.toFinite _) (Set.toFinite _),
    show {e | InDisc D U e} ∪ {e | ¬InDisc D U e} = Set.univ from Set.union_compl_self _,
    finsum_mem_univ, finsum_eq_sum_of_fintype, edgeFlow]

/-- Over interior points only the segments in the disc flow. -/
theorem edgeFlow_eq_of_discSegments (hD : ∀ e, InDisc D U e ∨
      segment ℝ (D.tail e) (D.head e) ∩ interior U = ∅)
    (hE : ∀ e, InDisc E U e ∨ segment ℝ (E.tail e) (E.head e) ∩ interior U = ∅)
    (hDE : discSegments D U = discSegments E U) {p q : ℝ × ℝ} (hp : p ∈ interior U) :
    edgeFlow D p q = edgeFlow E p q := by
  classical
  have zero : ∀ {F : DrawnDiagram}, (∀ e, InDisc F U e ∨
      segment ℝ (F.tail e) (F.head e) ∩ interior U = ∅) →
      ∀ s ∈ {x | ∃ e, ¬InDisc F U e ∧ x = (F.tail e, F.head e)},
        ((if s.1 = p ∧ s.2 = q then 1 else 0) - if s.1 = q ∧ s.2 = p then (1 : ℤ) else 0) = 0 := by
    rintro F hF _ ⟨e, he, rfl⟩
    have h := Set.eq_empty_iff_forall_notMem.1 ((hF e).resolve_left he) p
    rw [if_neg fun a : F.tail e = p ∧ F.head e = q => h ⟨a.1 ▸ left_mem_segment ℝ _ _, hp⟩,
      if_neg fun a : F.tail e = q ∧ F.head e = p => h ⟨a.2 ▸ right_mem_segment ℝ _ _, hp⟩,
      sub_zero]
  rw [edgeFlow_split D U, edgeFlow_split E U, finsum_mem_congr rfl (zero hD),
    finsum_mem_congr rfl (zero hE), hDE, finsum_mem_zero, finsum_mem_zero]

namespace IsFlatStep

/-- **The same step in other surroundings.** -/
theorem transfer (h : IsFlatStep D D' U P C) (hA : AgreeOutside E E' U E.numCrossings)
    (hcard : E'.numCrossings = E.numCrossings) (hE : discSegments D U = discSegments E U)
    (hE' : discSegments D' U = discSegments E' U) : IsFlatStep E E' U P C := by
  have eD : ∀ {p q}, p ∈ interior U → edgeFlow E p q = edgeFlow D p q := fun hp =>
    edgeFlow_eq_of_discSegments hA.2.2.2.2.2.1.2.1 h.agree.2.2.2.2.2.1.2.1 hE.symm hp
  have eD' : ∀ {p q}, p ∈ interior U → edgeFlow E' p q = edgeFlow D' p q := fun hp =>
    edgeFlow_eq_of_discSegments hA.2.2.2.2.2.2.1.2.1 h.agree.2.2.2.2.2.2.1.2.1 hE'.symm hp
  refine ⟨hA, hcard, h.corner_mem, h.centre_mem, h.convex, fun p q => ?_, ?_, ?_, ?_, ?_,
    h.exit_first.imp fun j hj => by rwa [eD (h.corner_mem j)],
    h.exit_second.imp fun j hj => by rwa [eD' (h.corner_mem j)],
    h.exit_both.imp fun j hj => by rwa [eD (h.corner_mem j), eD' (h.corner_mem j)]⟩
  · have k := h.step p q
    rw [edgeFlow_split D U, edgeFlow_split D' U, hE, hE',
      h.agree.2.2.2.2.2.2.2.1] at k
    rw [edgeFlow_split E U, edgeFlow_split E' U, hA.2.2.2.2.2.2.2.1]
    linarith
  · rw [← hE, ← hE']; exact h.meet
  · rw [← hE, ← hE']; exact h.polygon
  · rw [← hE, ← hE']; exact h.valence
  · rw [← hE, ← hE']; exact h.rim

end IsFlatStep

variable {N : ℕ} {Q : Fin 4 → ℝ × ℝ}

/-- A birth has degree `1 - N`. -/
theorem degree_birth (h : ∀ j, edgeFlow D (Q j) (Q (j + 1)) = 0) :
    2 * (1 - (N : ℤ)) = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow D (Q (i - 1)) (Q i))
      (edgeFlow D (Q i) (Q (i + 1))) := by
  have h' : ∀ i, edgeFlow D (Q (i - 1)) (Q i) = 0 := fun i => by
    simpa using h (i - 1)
  simp [h, h', legWeight]
  ring

/-- A death has degree `1 - N`. -/
theorem degree_death (h : ∀ j, edgeFlow D (Q j) (Q (j + 1)) = -1) :
    2 * (1 - (N : ℤ)) = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow D (Q (i - 1)) (Q i))
      (edgeFlow D (Q i) (Q (i + 1))) := by
  have h' : ∀ i, edgeFlow D (Q (i - 1)) (Q i) = -1 := fun i => by
    simpa using h (i - 1)
  simp [h, h', legWeight]
  ring

/-- A saddle has degree `N - 1`. -/
theorem degree_saddle (h₀ : edgeFlow D (Q 0) (Q 1) = -1) (h₁ : edgeFlow D (Q 1) (Q 2) = 0)
    (h₂ : edgeFlow D (Q 2) (Q 3) = -1) (h₃ : edgeFlow D (Q 3) (Q 0) = 0) :
    2 * ((N : ℤ) - 1) = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow D (Q (i - 1)) (Q i))
      (edgeFlow D (Q i) (Q (i + 1))) := by
  simp [Fin.sum_univ_four, h₀, h₁, h₂, h₃, legWeight, show (-1 : Fin 4) = 3 from rfl]
  ring

end FloerLinks
