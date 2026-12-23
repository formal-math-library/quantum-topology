import Canon.Lemmas.InfinityCat.Descent.Band

/-!
# The cylinder of the right ends of intervals

In the subdivided `Δ[k + 1]` the chains of intervals none of which has the new vertex `0` as its
right end make the mapping cylinder of the map that sends an interval of `⦋k⦌` to its right end:
the intervals with left end `0` are the indices of `⦋k⦌`, each above the intervals that end at or
before it.  The chains that either avoid these indices or leave out a vertex other than `0` are
left anodyne in it.  So a family on the intervals descends along their right ends.

## Main definitions and results

* `SSet.Intervals.cylinder`, `SSet.Intervals.cylinderStart`.
* `SSet.Intervals.leftAnodyne_cylinderStart`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.Intervals

variable {k : ℕ}

/-- The chains of intervals of `⦋k + 1⦌` with no right end `0`. -/
def cylinder (k : ℕ) : (edgewiseSubdivision.obj (Δ[k + 1] : SSet.{u})).Subcomplex where
  obj d := {z | ∀ i, high (d := d.unop.len) z i ≠ 0}
  map θ z hz i := (high_map θ.unop z i).symm ▸ hz _

/-- The chains that avoid the left end `0` or leave out a vertex other than `0`. -/
def cylinderStart (k : ℕ) : (cylinder.{u} k : SSet.{u}).Subcomplex where
  obj d := {z | (∀ i, low (d := d.unop.len) z.1 i ≠ 0) ∨
    ∃ j, j ≠ 0 ∧ ∀ i, low (d := d.unop.len) z.1 i ≠ j ∧ high (d := d.unop.len) z.1 i ≠ j}
  map θ z hz := by
    rcases hz with h | ⟨j, hj, h⟩
    · exact Or.inl fun i => (low_map θ.unop z.1 i).symm ▸ h _
    · exact Or.inr ⟨j, hj, fun i => ⟨(low_map θ.unop z.1 i).symm ▸ (h _).1,
        (high_map θ.unop z.1 i).symm ▸ (h _).2⟩⟩

/-- The smallest right end of an interval with left end `0`. -/
def firstIndex (s : Finset (Fin (top (k + 1) + 1))) : Fin (k + 2) :=
  (s.filter fun p => lo p = 0).inf hi

/-- The smallest left end of an interval that ends before the first index, or that index. -/
def cylinderCorner (s : Finset (Fin (top (k + 1) + 1))) : Fin (k + 2) :=
  firstIndex s ⊓ (s.filter fun p => hi p < firstIndex s).inf lo

/-- The sets of positions of the cylinder outside its start. -/
def IsMissingCylinder (s : Finset (Fin (top (k + 1) + 1))) : Prop :=
  IsChainOfIntervals s ∧ (∀ p ∈ s, hi p ≠ 0) ∧ (∀ j, j ≠ 0 → ∃ p ∈ s, lo p = j ∨ hi p = j) ∧
    ∃ p ∈ s, lo p = 0

/-- The toggled position. -/
def cylinderPivot (s : Finset (Fin (top (k + 1) + 1))) : Fin (top (k + 1) + 1) :=
  code (cylinderCorner s) (firstIndex s)

theorem exists_firstIndex {s : Finset (Fin (top (k + 1) + 1))} (hs : IsMissingCylinder s) :
    ∃ w ∈ s, lo w = 0 ∧ hi w = firstIndex s := by
  obtain ⟨p, hp, h⟩ := hs.2.2.2
  obtain ⟨w, hw, e⟩ := Finset.exists_mem_eq_inf (s.filter fun p => lo p = 0)
    ⟨p, Finset.mem_filter.2 ⟨hp, h⟩⟩ hi
  exact ⟨w, (Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2, e.symm⟩

/-- The corner is the first index or a left end. -/
theorem cylinderCorner_cases (s : Finset (Fin (top (k + 1) + 1))) :
    cylinderCorner s = firstIndex s ∨
      ∃ q ∈ s, hi q < firstIndex s ∧ cylinderCorner s = lo q := by
  rcases le_total (firstIndex s) ((s.filter fun p => hi p < firstIndex s).inf lo) with h | h
  · exact Or.inl (inf_eq_left.2 h)
  rcases (s.filter fun p => hi p < firstIndex s).eq_empty_or_nonempty with he | hne
  · exact Or.inl (inf_eq_left.2 (by rw [he, Finset.inf_empty]; exact le_top))
  obtain ⟨q, hq, e⟩ := Finset.exists_mem_eq_inf _ hne lo
  exact Or.inr ⟨q, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2,
    (inf_eq_right.2 h).trans e⟩

theorem cylinderPivot_spec {s : Finset (Fin (top (k + 1) + 1))} (hs : IsMissingCylinder s) :
    cylinderCorner s ≠ 0 ∧ cylinderCorner s ≤ firstIndex s ∧ firstIndex s ≠ 0 ∧
      ∀ p ∈ s, (lo p ≤ cylinderCorner s ∧ firstIndex s ≤ hi p) ∨
        (cylinderCorner s ≤ lo p ∧ hi p ≤ firstIndex s) := by
  obtain ⟨w, hw, hw₀, hw₁⟩ := exists_firstIndex hs
  have hne : firstIndex s ≠ 0 := hw₁ ▸ hs.2.1 w hw
  have hplus : ∀ p ∈ s, lo p = 0 → firstIndex s ≤ hi p := fun p hp h =>
    Finset.inf_le (Finset.mem_filter.2 ⟨hp, h⟩)
  refine ⟨?_, inf_le_left, hne, fun p hp => ?_⟩
  · rcases cylinderCorner_cases s with h | ⟨q, hq, hqy, h⟩
    · exact h ▸ hne
    · exact h ▸ fun h₀ => not_lt.2 (hplus q hq h₀) hqy
  by_cases h₀ : lo p = 0
  · exact Or.inl ⟨h₀ ▸ Fin.zero_le _, hplus p hp h₀⟩
  by_cases hlt : hi p < firstIndex s
  · exact Or.inr ⟨inf_le_right.trans (Finset.inf_le (Finset.mem_filter.2 ⟨hp, hlt⟩)), hlt.le⟩
  refine Or.inl ⟨le_inf ?_ (Finset.le_inf fun q hq => ?_), not_lt.1 hlt⟩
  · rcases hs.1.2 p hp w hw with h | h
    · exact (hs.1.1 p hp).trans (h.2.trans hw₁.le)
    · exact absurd (le_antisymm (h.1.trans hw₀.le) (Fin.zero_le _)) h₀
  · obtain ⟨hq, hq'⟩ := Finset.mem_filter.1 hq
    rcases hs.1.2 p hp q hq with h | h
    · exact absurd hq' (not_lt.2 ((not_lt.1 hlt).trans h.2))
    · exact h.1

/-- Toggling the pivot changes neither the first index nor the corner. -/
theorem firstIndex_corner_eq {s t : Finset (Fin (top (k + 1) + 1))} {x : Fin (top (k + 1) + 1)}
    (hst : ∀ p, p ≠ x → (p ∈ t ↔ p ∈ s)) (hlo : lo x ≠ 0) (hhi : hi x = firstIndex s) :
    firstIndex t = firstIndex s ∧ cylinderCorner t = cylinderCorner s := by
  have hfil : (t.filter fun p => lo p = 0) = s.filter fun p => lo p = 0 := by
    ext p
    simp only [Finset.mem_filter]
    by_cases hpx : p = x
    · subst hpx
      simp [hlo]
    · rw [hst p hpx]
  have h₁ : firstIndex t = firstIndex s := by rw [firstIndex, hfil, firstIndex]
  refine ⟨h₁, ?_⟩
  have hfil' : (t.filter fun p => hi p < firstIndex t) =
      s.filter fun p => hi p < firstIndex s := by
    ext p
    simp only [Finset.mem_filter, h₁]
    by_cases hpx : p = x
    · subst hpx
      simp [hhi]
    · rw [hst p hpx]
  rw [cylinderCorner, hfil', h₁, cylinderCorner]

theorem isMissingCylinder_insert {s : Finset (Fin (top (k + 1) + 1))} (hs : IsMissingCylinder s) :
    IsMissingCylinder (insert (cylinderPivot s) s) ∧
      cylinderPivot (insert (cylinderPivot s) s) = cylinderPivot s := by
  obtain ⟨hc, hle, hy, hcomp⟩ := cylinderPivot_spec hs
  refine ⟨⟨⟨fun p hp => ?_, fun p hp r hr => ?_⟩, fun p hp => ?_, fun j hj => ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · simpa [cylinderPivot] using hle
    · exact hs.1.1 p hp
  · rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hr with rfl | hr
    · exact Or.inl ⟨le_rfl, le_rfl⟩
    · simpa [cylinderPivot] using hcomp r hr
    · simpa [cylinderPivot] using (hcomp p hp).symm
    · exact hs.1.2 p hp r hr
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · simpa [cylinderPivot] using hy
    · exact hs.2.1 p hp
  · obtain ⟨p, hp, h⟩ := hs.2.2.1 j hj
    exact ⟨p, Finset.mem_insert_of_mem hp, h⟩
  · obtain ⟨p, hp, h⟩ := hs.2.2.2
    exact ⟨p, Finset.mem_insert_of_mem hp, h⟩
  · obtain ⟨h₁, h₂⟩ := firstIndex_corner_eq (s := s) (t := insert (cylinderPivot s) s)
      (x := cylinderPivot s)
      (fun p hp => ⟨fun h => (Finset.mem_insert.1 h).resolve_left hp, Finset.mem_insert_of_mem⟩)
      (by simpa [cylinderPivot] using hc) (by simp [cylinderPivot])
    rw [cylinderPivot, h₁, h₂, cylinderPivot]

theorem isMissingCylinder_erase {s : Finset (Fin (top (k + 1) + 1))} (hs : IsMissingCylinder s) :
    IsMissingCylinder (s.erase (cylinderPivot s)) ∧
      cylinderPivot (s.erase (cylinderPivot s)) = cylinderPivot s := by
  obtain ⟨hc, -, -, -⟩ := cylinderPivot_spec hs
  obtain ⟨w, hw, hw₀, hw₁⟩ := exists_firstIndex hs
  have hwne : w ≠ cylinderPivot s := fun h => hc (by simpa [h, cylinderPivot] using hw₀)
  refine ⟨⟨⟨fun p hp => hs.1.1 p (Finset.mem_of_mem_erase hp), fun p hp r hr =>
    hs.1.2 p (Finset.mem_of_mem_erase hp) r (Finset.mem_of_mem_erase hr)⟩,
    fun p hp => hs.2.1 p (Finset.mem_of_mem_erase hp), fun j hj => ?_,
    w, Finset.mem_erase.2 ⟨hwne, hw⟩, hw₀⟩, ?_⟩
  · obtain ⟨p, hp, h⟩ := hs.2.2.1 j hj
    by_cases hpx : p = cylinderPivot s
    · subst hpx
      rcases h with h | h
      · rcases cylinderCorner_cases s with e | ⟨q, hq, hqy, e⟩
        · exact ⟨w, Finset.mem_erase.2 ⟨hwne, hw⟩,
            Or.inr (by simpa [cylinderPivot, hw₁, e] using h)⟩
        · exact ⟨q, Finset.mem_erase.2 ⟨fun hq' => by simp [hq', cylinderPivot] at hqy, hq⟩,
            Or.inl (by simpa [cylinderPivot, e] using h)⟩
      · exact ⟨w, Finset.mem_erase.2 ⟨hwne, hw⟩, Or.inr (by simpa [cylinderPivot, hw₁] using h)⟩
    · exact ⟨p, Finset.mem_erase.2 ⟨hpx, hp⟩, h⟩
  · obtain ⟨h₁, h₂⟩ := firstIndex_corner_eq (s := s) (t := s.erase (cylinderPivot s))
      (x := cylinderPivot s)
      (fun p hp => ⟨Finset.mem_of_mem_erase, fun h => Finset.mem_erase.2 ⟨hp, h⟩⟩)
      (by simpa [cylinderPivot] using hc) (by simp [cylinderPivot])
    rw [cylinderPivot, h₁, h₂, cylinderPivot]

/-- The rank of a set of positions. -/
def cylinderRank (s : Finset (Fin (top (k + 1) + 1))) : ℕ :=
  ((firstIndex s).rev : ℕ) * (k + 2) + (cylinderCorner s).rev

theorem cylinderRank_lt {s t : Finset (Fin (top (k + 1) + 1))} (ht : IsMissingCylinder t)
    (hps : cylinderPivot s ∉ s) (hne : s ≠ t) (hcard : s.card = t.card)
    (hsub : s ⊆ insert (cylinderPivot t) t) : cylinderRank s < cylinderRank t := by
  have hmem : cylinderPivot t ∈ s := by
    by_contra h
    refine hne (Finset.eq_of_subset_of_card_le (fun j hj => ?_) hcard.symm.le)
    exact (Finset.mem_insert.1 (hsub hj)).resolve_left fun e => h (e ▸ hj)
  obtain ⟨hc, -, -, -⟩ := cylinderPivot_spec ht
  have hy : firstIndex t ≤ firstIndex s := Finset.le_inf fun p hp => by
    obtain ⟨hp, hp₀⟩ := Finset.mem_filter.1 hp
    rcases Finset.mem_insert.1 (hsub hp) with rfl | hp'
    · exact absurd (by simpa [cylinderPivot] using hp₀) hc
    · exact Finset.inf_le (Finset.mem_filter.2 ⟨hp', hp₀⟩)
  have h₁ := (cylinderCorner s).rev.isLt
  have h₃ := (cylinderCorner t).rev.isLt
  rcases hy.lt_or_eq with hlt | heq
  · have h₂ : ((firstIndex s).rev : ℕ) + 1 ≤ (firstIndex t).rev := Fin.rev_lt_rev.2 hlt
    unfold cylinderRank
    nlinarith
  · have hcle : cylinderCorner t ≤ cylinderCorner s := le_inf (inf_le_left.trans heq.le)
      (Finset.le_inf fun p hp => by
        obtain ⟨hp, hp'⟩ := Finset.mem_filter.1 hp
        rcases Finset.mem_insert.1 (hsub hp) with rfl | hp''
        · simp [cylinderPivot, heq] at hp'
        · exact inf_le_right.trans
            (Finset.inf_le (Finset.mem_filter.2 ⟨hp'', heq.symm ▸ hp'⟩)))
    have hclt : cylinderCorner t < cylinderCorner s := lt_of_le_of_ne hcle fun e => hps (by
      rw [cylinderPivot, ← e, ← heq]
      exact hmem)
    unfold cylinderRank
    rw [heq]
    exact Nat.add_lt_add_left (Fin.rev_lt_rev.2 hclt) _

/-- The toggle data. -/
noncomputable def cylinderToggle (k : ℕ) :
    LeftToggle ((cylinder.{u} k).ι ≫ toPositions (k + 1)) (cylinderStart k) where
  Missing := IsMissingCylinder
  pivot := cylinderPivot
  rank := cylinderRank
  missing_iff {d} y _ := by
    obtain ⟨z, hz⟩ := y
    have hmem : ∀ p, p ∈ imageVertexSet ((cylinder.{u} k).ι ≫ toPositions (k + 1))
        (⟨z, hz⟩ : (cylinder k : SSet.{u}) _⦋d⦌) ↔ ∃ i, code (low z i) (high z i) = p :=
      fun p => stdSimplex.mem_vertexSet
    constructor
    · rintro ⟨-, -, hcov, p₀, hp₀, h₀⟩ (h | ⟨j, hj, h⟩)
      · obtain ⟨i, rfl⟩ := (hmem p₀).1 hp₀
        exact h i (by simpa using h₀)
      · obtain ⟨p, hp, e⟩ := hcov j hj
        obtain ⟨i, rfl⟩ := (hmem p).1 hp
        rcases e with e | e
        · exact (h i).1 (by simpa using e)
        · exact (h i).2 (by simpa using e)
    · intro h
      refine ⟨isChainOfIntervals_image z, fun p hp => ?_, fun j hj => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := (hmem p).1 hp
        simpa using hz i
      · by_contra h'
        refine h (Or.inr ⟨j, hj, fun i =>
          ⟨fun e => h' ⟨_, (hmem _).2 ⟨i, rfl⟩, Or.inl (by simpa using e)⟩,
            fun e => h' ⟨_, (hmem _).2 ⟨i, rfl⟩, Or.inr (by simpa using e)⟩⟩⟩)
      · by_contra h'
        exact h (Or.inl fun i e => h' ⟨_, (hmem _).2 ⟨i, rfl⟩, by simpa using e⟩)
  exists_simplex {s} hs {d} hd := by
    obtain ⟨z, hz, e⟩ := exists_simplex hs.1 hd
    have hzmem : z ∈ (cylinder k).obj (op ⦋d⦌) := fun i hi₀ => by
      refine hs.2.1 ((toPositions (k + 1)).app _ z i) ?_ ?_
      · rw [← e]
        exact stdSimplex.mem_vertexSet.2 ⟨i, rfl⟩
      · rw [toPositions_apply, hi_code]
        exact hi₀
    exact ⟨⟨z, hzmem⟩, (Subcomplex.mem_nonDegenerate_iff _ _).2 hz, e⟩
  insert_mem hs _ := isMissingCylinder_insert hs
  erase_mem hs _ := isMissingCylinder_erase hs
  exists_gt {s} hs := by
    obtain ⟨hc, -, -, -⟩ := cylinderPivot_spec hs
    obtain ⟨w, hw, hw₀, hw₁⟩ := exists_firstIndex hs
    refine ⟨w, hw, lt_of_le_of_ne ?_ fun e => hc (by simpa [← e, cylinderPivot] using hw₀)⟩
    rw [← code_lo_hi w, cylinderPivot, hw₀, hw₁]
    exact code_le_code (Fin.zero_le _) le_rfl
  rank_lt _ ht hps _ hne hcard hsub := cylinderRank_lt ht hps hne hcard hsub

/-- The start of the cylinder is left anodyne in it. -/
theorem leftAnodyne_cylinderStart (k : ℕ) : leftAnodyne (cylinderStart.{u} k).ι :=
  (cylinderToggle k).leftAnodyne

end SSet.Intervals
