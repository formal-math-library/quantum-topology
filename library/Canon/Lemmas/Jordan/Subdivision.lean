/-
Subdivisions of the closed cell of a Jordan curve by crosscuts.
-/
import Canon.Lemmas.Jordan.Theta

/-!
# Subdivisions of Jordan cells by crosscuts

The closed cell `Jordan.cell J` of a Jordan curve `J` in the plane is the inside of `J` together
with `J`.  A crosscut (`Jordan.IsCut`) divides the cell into two cells, by the theta-curve theorem;
repeating this gives finite decompositions of the cell into cells.

## Main definitions and results

* `Jordan.cell J`: the inside of `J` together with `J`.
* `Jordan.IsCut J J₁ J₂ L p q`: the arc `L` is a crosscut of the Jordan curve `J` between `p` and
  `q`, and `J₁`, `J₂` are the two arcs of `J` between these points.
* `Jordan.Divisible Φ J`: the cell of `J` can be cut by successive crosscuts into cells whose
  boundary curves satisfy `Φ`.
* `Jordan.IsCellDecomposition J l`: the list `l` of Jordan curves bounds cells that cover the cell
  of `J` and overlap only along their boundary curves.
* `Jordan.IsCellDecomposition.cut`: cutting one cell of a decomposition along a crosscut gives a
  decomposition.
-/

open Set Metric

namespace Jordan

/-- The closed cell of a subset `J` of the plane (meant for a Jordan curve): the inside of `J`
together with `J`. -/
def cell (J : Set ℂ) : Set ℂ := inside J ∪ J

variable {J J₁ J₂ L : Set ℂ} {p q : ℂ}

theorem subset_cell (J : Set ℂ) : J ⊆ cell J := subset_union_right

theorem inside_subset_cell (J : Set ℂ) : inside J ⊆ cell J := subset_union_left

theorem IsJordanCurve.cell_eq_closure (hJ : IsJordanCurve J) : cell J = closure (inside J) :=
  hJ.closure_inside.symm

theorem IsJordanCurve.isCompact_cell (hJ : IsJordanCurve J) : IsCompact (cell J) := by
  rw [hJ.cell_eq_closure]
  exact (isBounded_inside hJ.isCompact).isCompact_closure

theorem IsJordanCurve.nonempty (hJ : IsJordanCurve J) : J.Nonempty := by
  obtain ⟨γ, -, -, rfl⟩ := hJ
  exact range_nonempty γ

/-- The cell of a Jordan curve does not meet its outside. -/
theorem disjoint_cell_outside (J : Set ℂ) : Disjoint (cell J) (outside J) :=
  disjoint_union_left.2 ⟨disjoint_inside_outside J, (disjoint_outside J).symm⟩

/-- The interior of the cell of a Jordan curve is its inside. -/
theorem IsJordanCurve.interior_cell (hJ : IsJordanCurve J) : interior (cell J) = inside J := by
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal (inside_subset_cell J) hJ.isOpen_inside)
  rcases interior_subset hx with h | h
  · exact h
  · exfalso
    have hx' : x ∈ closure (outside J) := by
      rw [← hJ.frontier_outside] at h
      exact frontier_subset_closure h
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx' _ isOpen_interior hx
    exact (disjoint_cell_outside J).le_bot ⟨interior_subset hy, hy'⟩

/-- An open subset of the cell of a Jordan curve lies inside the curve. -/
theorem IsJordanCurve.subset_inside_of_isOpen (hJ : IsJordanCurve J) {S : Set ℂ} (hS : IsOpen S)
    (h : S ⊆ cell J) : S ⊆ inside J := by
  rw [← hJ.interior_cell]
  exact interior_maximal h hS

/-! ### Crosscuts -/

/-- The arc `L` is a crosscut of the Jordan curve `J` between the points `p` and `q` of `J`, and
`J₁`, `J₂` are the two arcs of `J` between `p` and `q`. -/
structure IsCut (J J₁ J₂ L : Set ℂ) (p q : ℂ) : Prop where
  isJordanCurve : IsJordanCurve J
  left : IsArc J₁ p q
  right : IsArc J₂ p q
  union_eq : J₁ ∪ J₂ = J
  inter_eq : J₁ ∩ J₂ = {p, q}
  arc : IsArc L p q
  subset : L ⊆ inside J ∪ {p, q}

namespace IsCut

theorem symm (h : IsCut J J₁ J₂ L p q) : IsCut J J₂ J₁ L p q :=
  ⟨h.isJordanCurve, h.right, h.left, by rw [union_comm]; exact h.union_eq,
    by rw [inter_comm]; exact h.inter_eq, h.arc, h.subset⟩

theorem isJordanCurve_left (h : IsCut J J₁ J₂ L p q) : IsJordanCurve (J₁ ∪ L) :=
  (inside_eq_union_of_crosscut h.isJordanCurve h.left h.right h.union_eq h.inter_eq h.arc
    h.subset).1

theorem isJordanCurve_right (h : IsCut J J₁ J₂ L p q) : IsJordanCurve (J₂ ∪ L) :=
  h.symm.isJordanCurve_left

theorem disjoint_inside (h : IsCut J J₁ J₂ L p q) :
    Disjoint (inside (J₁ ∪ L)) (inside (J₂ ∪ L)) :=
  (inside_eq_union_of_crosscut h.isJordanCurve h.left h.right h.union_eq h.inter_eq h.arc
    h.subset).2.2.1

theorem inside_eq (h : IsCut J J₁ J₂ L p q) :
    inside J = inside (J₁ ∪ L) ∪ inside (J₂ ∪ L) ∪ (L \ {p, q}) :=
  (inside_eq_union_of_crosscut h.isJordanCurve h.left h.right h.union_eq h.inter_eq h.arc
    h.subset).2.2.2

theorem left_subset (h : IsCut J J₁ J₂ L p q) : J₁ ⊆ J := h.union_eq ▸ subset_union_left

theorem right_subset (h : IsCut J J₁ J₂ L p q) : J₂ ⊆ J := h.union_eq ▸ subset_union_right

theorem left_mem (h : IsCut J J₁ J₂ L p q) : p ∈ J := h.left_subset h.left.left_mem

theorem right_mem (h : IsCut J J₁ J₂ L p q) : q ∈ J := h.left_subset h.left.right_mem

theorem inside_left_subset (h : IsCut J J₁ J₂ L p q) : inside (J₁ ∪ L) ⊆ inside J := by
  rw [h.inside_eq]
  exact subset_union_left.trans subset_union_left

theorem inside_right_subset (h : IsCut J J₁ J₂ L p q) : inside (J₂ ∪ L) ⊆ inside J :=
  h.symm.inside_left_subset

theorem arc_subset_cell (h : IsCut J J₁ J₂ L p q) : L ⊆ cell J := by
  intro x hx
  rcases h.subset hx with hx | hx
  · exact Or.inl hx
  · rcases hx with rfl | rfl
    · exact Or.inr h.left_mem
    · exact Or.inr h.right_mem

/-- The open crosscut lies inside the curve. -/
theorem arc_diff_subset (h : IsCut J J₁ J₂ L p q) : L \ {p, q} ⊆ inside J := by
  rintro x ⟨hx, hx'⟩
  rcases h.subset hx with hx | hx
  · exact hx
  · exact absurd hx hx'

theorem cell_left_subset (h : IsCut J J₁ J₂ L p q) : cell (J₁ ∪ L) ⊆ cell J := by
  rintro x (hx | hx | hx)
  · exact Or.inl (h.inside_left_subset hx)
  · exact Or.inr (h.left_subset hx)
  · exact h.arc_subset_cell hx

theorem cell_right_subset (h : IsCut J J₁ J₂ L p q) : cell (J₂ ∪ L) ⊆ cell J :=
  h.symm.cell_left_subset

/-- The two cells cut off by a crosscut cover the cell. -/
theorem cell_union (h : IsCut J J₁ J₂ L p q) : cell (J₁ ∪ L) ∪ cell (J₂ ∪ L) = cell J := by
  refine Subset.antisymm (union_subset h.cell_left_subset h.cell_right_subset) ?_
  rintro x (hx | hx)
  · rw [h.inside_eq] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hx)
    · exact Or.inl (Or.inr (Or.inr hx.1))
  · rw [← h.union_eq] at hx
    rcases hx with hx | hx
    · exact Or.inl (Or.inr (Or.inl hx))
    · exact Or.inr (Or.inr (Or.inl hx))

/-- The inside of one of the two cells does not meet the other cell. -/
theorem disjoint_inside_cell (h : IsCut J J₁ J₂ L p q) :
    Disjoint (inside (J₁ ∪ L)) (cell (J₂ ∪ L)) := by
  rw [disjoint_left]
  rintro x hx (hx' | hx' | hx')
  · exact h.disjoint_inside.le_bot ⟨hx, hx'⟩
  · exact (Jordan.disjoint_inside J).le_bot ⟨h.inside_left_subset hx, h.right_subset hx'⟩
  · exact (Jordan.disjoint_inside (J₁ ∪ L)).le_bot ⟨hx, Or.inr hx'⟩

end IsCut

/-! ### Divisibility -/

/-- The cell of the Jordan curve `J` can be cut by successive crosscuts into cells whose boundary
curves satisfy `Φ`. -/
inductive Divisible (Φ : Set ℂ → Prop) : Set ℂ → Prop
  | leaf {J : Set ℂ} : IsJordanCurve J → Φ J → Divisible Φ J
  | cut {J J₁ J₂ L : Set ℂ} {p q : ℂ} : IsCut J J₁ J₂ L p q → Divisible Φ (J₁ ∪ L) →
      Divisible Φ (J₂ ∪ L) → Divisible Φ J

theorem Divisible.isJordanCurve {Φ : Set ℂ → Prop} (h : Divisible Φ J) : IsJordanCurve J := by
  cases h with
  | leaf hJ _ => exact hJ
  | cut hc _ _ => exact hc.isJordanCurve

/-- Cells of a subdivision may be subdivided further. -/
theorem Divisible.bind {Φ Ψ : Set ℂ → Prop} (h : Divisible Φ J)
    (hΦ : ∀ K, IsJordanCurve K → cell K ⊆ cell J → Φ K → Divisible Ψ K) : Divisible Ψ J := by
  induction h with
  | leaf hJ hΦJ => exact hΦ _ hJ Subset.rfl hΦJ
  | cut hc _ _ ih₁ ih₂ =>
    exact Divisible.cut hc
      (ih₁ fun K hK hsub hΦK => hΦ K hK (hsub.trans hc.cell_left_subset) hΦK)
      (ih₂ fun K hK hsub hΦK => hΦ K hK (hsub.trans hc.cell_right_subset) hΦK)

/-- The property of the final cells may be weakened, using that they lie in the original cell. -/
theorem Divisible.mono {Φ Ψ : Set ℂ → Prop} (h : Divisible Φ J)
    (hΦ : ∀ K, IsJordanCurve K → cell K ⊆ cell J → Φ K → Ψ K) : Divisible Ψ J :=
  h.bind fun K hK hsub hΦK => Divisible.leaf hK (hΦ K hK hsub hΦK)

/-! ### Decompositions into cells -/

/-- The Jordan curves of the list `l` bound cells that cover the cell of `J`, and the inside of
each does not meet the cell of any other. -/
def IsCellDecomposition (J : Set ℂ) (l : List (Set ℂ)) : Prop :=
  (∀ K ∈ l, IsJordanCurve K) ∧ ⋃ K ∈ l, cell K = cell J ∧
    l.Pairwise fun K K' => Disjoint (inside K) (cell K') ∧ Disjoint (inside K') (cell K)

theorem isCellDecomposition_singleton (hJ : IsJordanCurve J) : IsCellDecomposition J [J] := by
  refine ⟨fun K hK => ?_, ?_, List.pairwise_singleton _ _⟩
  · rw [List.mem_singleton] at hK
    exact hK ▸ hJ
  · simp

theorem IsCellDecomposition.cell_subset {l : List (Set ℂ)} (h : IsCellDecomposition J l)
    {K : Set ℂ} (hK : K ∈ l) : cell K ⊆ cell J := by
  rw [← h.2.1]
  exact subset_biUnion_of_mem (u := fun K : Set ℂ => cell K) hK

/-- Cutting one cell of a decomposition along a crosscut gives a decomposition. -/
theorem IsCellDecomposition.cut {l₁ l₂ : List (Set ℂ)} {K K₁ K₂ : Set ℂ}
    (h : IsCellDecomposition J (l₁ ++ K :: l₂)) (hc : IsCut K K₁ K₂ L p q) :
    IsCellDecomposition J (l₁ ++ (K₁ ∪ L) :: (K₂ ∪ L) :: l₂) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun K' hK' => ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons] at hK' h1
    rcases hK' with hK' | rfl | rfl | hK'
    · exact h1 K' (Or.inl hK')
    · exact hc.isJordanCurve_left
    · exact hc.isJordanCurve_right
    · exact h1 K' (Or.inr (Or.inr hK'))
  · rw [← h2]
    ext x
    simp only [List.mem_append, List.mem_cons, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨K', hK' | rfl | rfl | hK', hx⟩
      · exact ⟨K', Or.inl hK', hx⟩
      · exact ⟨K, Or.inr (Or.inl rfl), hc.cell_left_subset hx⟩
      · exact ⟨K, Or.inr (Or.inl rfl), hc.cell_right_subset hx⟩
      · exact ⟨K', Or.inr (Or.inr hK'), hx⟩
    · rintro ⟨K', hK' | rfl | hK', hx⟩
      · exact ⟨K', Or.inl hK', hx⟩
      · rw [← hc.cell_union] at hx
        rcases hx with hx | hx
        · exact ⟨_, Or.inr (Or.inl rfl), hx⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hx⟩
      · exact ⟨K', Or.inr (Or.inr (Or.inr hK')), hx⟩
  · rw [List.pairwise_append] at h3 ⊢
    obtain ⟨h31, h32, h33⟩ := h3
    rw [List.pairwise_cons] at h32
    obtain ⟨h321, h322⟩ := h32
    refine ⟨h31, ?_, ?_⟩
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ⟨fun K' hK' => ?_, h322⟩⟩
      · intro K' hK'
        rw [List.mem_cons] at hK'
        rcases hK' with rfl | hK'
        · exact ⟨hc.disjoint_inside_cell, hc.symm.disjoint_inside_cell⟩
        · exact ⟨(h321 K' hK').1.mono_left hc.inside_left_subset,
            (h321 K' hK').2.mono_right hc.cell_left_subset⟩
      · exact ⟨(h321 K' hK').1.mono_left hc.inside_right_subset,
          (h321 K' hK').2.mono_right hc.cell_right_subset⟩
    · intro A hA B hB
      simp only [List.mem_cons] at hB
      rcases hB with rfl | rfl | hB
      · exact ⟨(h33 A hA K (List.mem_cons_self ..)).1.mono_right hc.cell_left_subset,
          (h33 A hA K (List.mem_cons_self ..)).2.mono_left hc.inside_left_subset⟩
      · exact ⟨(h33 A hA K (List.mem_cons_self ..)).1.mono_right hc.cell_right_subset,
          (h33 A hA K (List.mem_cons_self ..)).2.mono_left hc.inside_right_subset⟩
      · exact h33 A hA B (List.mem_cons_of_mem _ hB)

end Jordan
