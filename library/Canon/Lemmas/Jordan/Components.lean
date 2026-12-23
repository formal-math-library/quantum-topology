/-
The inside and the outside of a compact subset of the plane.
-/
import Canon.Lemmas.Jordan.Eilenberg

/-!
# Inside and outside of a compact plane set

For a compact set `K` in the plane, `Jordan.outside K` is the set of points whose connected
component in the complement of `K` is unbounded, and `Jordan.inside K` is the set of points
outside `K` whose component is bounded.  The outside is the unique unbounded component of the
complement; the inside is a bounded open set.
-/

open Set Metric

namespace Jordan

/-- The points of the complement of `K` whose connected component in the complement is
unbounded. -/
def outside (K : Set ℂ) : Set ℂ :=
  {a | a ∉ K ∧ ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a)}

/-- The points of the complement of `K` whose connected component in the complement is
bounded. -/
def inside (K : Set ℂ) : Set ℂ :=
  {a | a ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ a)}

variable {K : Set ℂ}

theorem inside_subset_compl : inside K ⊆ Kᶜ := fun _ h => h.1

theorem outside_subset_compl : outside K ⊆ Kᶜ := fun _ h => h.1

theorem inside_union_outside (K : Set ℂ) : inside K ∪ outside K = Kᶜ := by
  ext a
  simp only [inside, outside, mem_union, mem_ofPred_eq, mem_compl_iff]
  tauto

theorem disjoint_inside_outside (K : Set ℂ) : Disjoint (inside K) (outside K) :=
  disjoint_left.2 fun _ h1 h2 => h2.2 h1.2

theorem disjoint_inside (K : Set ℂ) : Disjoint (inside K) K :=
  disjoint_left.2 fun _ h1 h2 => h1.1 h2

theorem disjoint_outside (K : Set ℂ) : Disjoint (outside K) K :=
  disjoint_left.2 fun _ h1 h2 => h1.1 h2

theorem mem_inside_or_mem_outside {a : ℂ} (ha : a ∉ K) : a ∈ inside K ∨ a ∈ outside K := by
  by_cases h : Bornology.IsBounded (connectedComponentIn Kᶜ a)
  · exact Or.inl ⟨ha, h⟩
  · exact Or.inr ⟨ha, h⟩

/-- The component of a point of the inside is contained in the inside. -/
theorem connectedComponentIn_subset_inside {a : ℂ} (ha : a ∈ inside K) :
    connectedComponentIn Kᶜ a ⊆ inside K := fun b hb =>
  ⟨connectedComponentIn_subset _ _ hb, by rw [← connectedComponentIn_eq hb]; exact ha.2⟩

/-- The component of a point of the outside is contained in the outside. -/
theorem connectedComponentIn_subset_outside {a : ℂ} (ha : a ∈ outside K) :
    connectedComponentIn Kᶜ a ⊆ outside K := fun b hb =>
  ⟨connectedComponentIn_subset _ _ hb, by rw [← connectedComponentIn_eq hb]; exact ha.2⟩

theorem isOpen_inside (hK : IsClosed K) : IsOpen (inside K) := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  exact Filter.mem_of_superset
    ((isOpen_connectedComponentIn_compl hK a).mem_nhds (mem_connectedComponentIn ha.1))
    (connectedComponentIn_subset_inside ha)

theorem isOpen_outside (hK : IsClosed K) : IsOpen (outside K) := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  exact Filter.mem_of_superset
    ((isOpen_connectedComponentIn_compl hK a).mem_nhds (mem_connectedComponentIn ha.1))
    (connectedComponentIn_subset_outside ha)

/-- The outside of a compact set is a single component of the complement. -/
theorem outside_eq_connectedComponentIn (hK : IsCompact K) {a : ℂ} (ha : a ∈ outside K) :
    outside K = connectedComponentIn Kᶜ a :=
  Subset.antisymm (fun _ hb => mem_connectedComponentIn_of_not_isBounded hK ha.2 hb.2)
    (connectedComponentIn_subset_outside ha)

theorem isPreconnected_outside (hK : IsCompact K) : IsPreconnected (outside K) := by
  rcases (outside K).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h]; exact isPreconnected_empty
  · rw [outside_eq_connectedComponentIn hK ha]
    exact isPreconnected_connectedComponentIn

/-- The complement of a closed disc containing `K` lies in the outside of `K`. -/
theorem compl_closedBall_subset_outside {c : ℂ} {R : ℝ} (hR : K ⊆ closedBall c R) :
    (closedBall c R)ᶜ ⊆ outside K := by
  intro a ha
  have haK : a ∉ K := fun h => ha (hR h)
  refine ⟨haK, fun hb => ?_⟩
  have hsub : (closedBall c R)ᶜ ⊆ connectedComponentIn Kᶜ a :=
    (isPreconnected_compl_closedBall c R).subset_connectedComponentIn ha
      (compl_subset_compl.2 hR)
  have hb' : Bornology.IsBounded (closedBall c R)ᶜ := hb.subset hsub
  have huniv : Bornology.IsBounded (univ : Set ℂ) := by
    rw [← union_compl_self (closedBall c R)]
    exact isBounded_closedBall.union hb'
  exact (NormedSpace.unbounded_univ ℝ ℂ) huniv

/-- The complement of a closed disc is nonempty. -/
theorem nonempty_compl_closedBall (c : ℂ) (R : ℝ) : ((closedBall c R)ᶜ).Nonempty := by
  refine ⟨c + ((|R| + 1 : ℝ) : ℂ), ?_⟩
  simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
    not_le]
  rw [Real.norm_of_nonneg (by positivity)]
  linarith [le_abs_self R]

theorem isBounded_inside (hK : IsCompact K) : Bornology.IsBounded (inside K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun a ha => ?_
  by_contra hcon
  exact (compl_closedBall_subset_outside hR hcon).2 ha.2

theorem outside_nonempty (hK : IsCompact K) : (outside K).Nonempty := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨((|R| + 1 : ℝ) : ℂ), compl_closedBall_subset_outside hR ?_⟩
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, Complex.norm_real, not_le]
  rw [Real.norm_of_nonneg (by positivity)]
  linarith [le_abs_self R]

theorem not_isBounded_outside (hK : IsCompact K) : ¬ Bornology.IsBounded (outside K) := by
  obtain ⟨a, ha⟩ := outside_nonempty hK
  rw [outside_eq_connectedComponentIn hK ha]
  exact ha.2

theorem frontier_outside_subset (hK : IsCompact K) : frontier (outside K) ⊆ K := by
  obtain ⟨a, ha⟩ := outside_nonempty hK
  rw [outside_eq_connectedComponentIn hK ha]
  exact frontier_connectedComponentIn_compl_subset hK.isClosed a

/-- The frontier of the inside of a closed set `K` lies in `K`. -/
theorem frontier_inside_subset (hK : IsClosed K) : frontier (inside K) ⊆ K := by
  intro z hz
  by_contra hzK
  rcases mem_inside_or_mem_outside hzK with h | h
  · exact hz.2 (by rwa [(isOpen_inside hK).interior_eq])
  · have hcl : z ∈ closure (inside K) := frontier_subset_closure hz
    obtain ⟨w, hwo, hwi⟩ := mem_closure_iff.1 hcl _ (isOpen_outside hK) h
    exact (disjoint_inside_outside K).le_bot ⟨hwi, hwo⟩

/-- If the complement of the compact set `K` is not preconnected, its inside is nonempty. -/
theorem inside_nonempty_of_not_isPreconnected (hK : IsCompact K) (h : ¬ IsPreconnected Kᶜ) :
    (inside K).Nonempty := by
  by_contra hne
  apply h
  rw [← inside_union_outside K, not_nonempty_iff_eq_empty.1 hne, empty_union]
  exact isPreconnected_outside hK

end Jordan
