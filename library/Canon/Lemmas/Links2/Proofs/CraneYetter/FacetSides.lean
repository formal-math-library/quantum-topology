/-
The two sides of an elementary move are the two sides of an oriented Pachner move.
-/
import Canon.Bridge.Proofs.CraneYetter.Moves.Exchange
import Canon.Lemmas.Checks.DualStratification.BoundaryOrientation

/-!
# Sides of a 5-simplex

The proofs describe the two sides of an elementary move by the quintuples
`CraneYetter.Bridge.Facets.oldSide` and `CraneYetter.Bridge.Facets.newSide`.  The official notions
are the part `DefectTQFT.simplexBoundaryBall` of the boundary of a simplex and the orientation
`DefectTQFT.simplexBoundaryOrientation` of that boundary.  The quintuples of the new side are the
listings of the facets in its part on which the orientation is positive, those of the old side
the listings of the facets in the other part on which it is negative.

## Main definitions and results

* `Published2.Links.FacetSides.positiveListings`: the positive listings of the facets in a part.
* `Published2.Links.FacetSides.coe_newSide`, `Published2.Links.FacetSides.coe_oldSide`: the two
  sides of a move.
* `Published2.Links.FacetSides.coe_side`: facets with any signs.
* `Published2.Links.FacetSides.mem_newSide_iff`, `Published2.Links.FacetSides.mem_oldSide_iff`: the
  sides in terms of the orderings of all six vertices.
-/

open Finset DefectTQFT CraneYetter.Bridge.Facets

namespace Published2.Links.FacetSides

/-- The ordering of all vertices of a simplex that starts with the vertex opposite to a facet and
goes on with an ordering of the facet. -/
theorem exists_perm_succAbove {n : ℕ} (i : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    ∃ f : Equiv.Perm (Fin (n + 1)), f 0 = i ∧ f ∘ Fin.succ = i.succAbove ∘ e ∧
      Equiv.Perm.sign f = (-1) ^ (i : ℕ) * Equiv.Perm.sign e :=
  ⟨i.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, e), by simp, by ext; simp, by simp⟩

/-- Every ordering of all vertices of a simplex arises in this way. -/
theorem exists_succAbove_comp_eq {n : ℕ} (f : Equiv.Perm (Fin (n + 1))) :
    ∃ e : Equiv.Perm (Fin n), f ∘ Fin.succ = (f 0).succAbove ∘ e ∧
      Equiv.Perm.sign f = (-1) ^ (f 0 : ℕ) * Equiv.Perm.sign e := by
  obtain ⟨⟨p, e⟩, he⟩ := Equiv.Perm.decomposeFin.symm.surjective ((f 0).cycleRange * f)
  obtain rfl : p = 0 := by simpa using DFunLike.congr_fun he 0
  have hf : f = (f 0).cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, e) := by
    rw [he]
    ext
    simp
  refine ⟨e, ?_, ?_⟩
  · conv_lhs => rw [hf]
    ext
    simp
  · conv_lhs => rw [hf]
    simp

/-- The listings of the facets in the part `S` of the boundary of the 5-simplex on which the
orientation that the sign `ε` induces is positive. -/
def positiveListings (S : Finset (Fin 6)) (ε : ℤˣ) : Set (Fin 5 → Fin 6) :=
  {l | Function.Injective l ∧ univ.image l ∈ (simplexBoundaryBall 4 S).faces ∧
    simplexBoundaryOrientation 4 ε (List.ofFn l) = 1}

/-- The positive listings of the facets are the tails of the orderings of all vertices with the
given sign that start with the opposite vertex. -/
theorem mem_positiveListings {S : Finset (Fin 6)} {ε : ℤˣ} {l : Fin 5 → Fin 6} :
    l ∈ positiveListings S ε ↔
      ∃ f : Equiv.Perm (Fin 6), f 0 ∈ S ∧ Equiv.Perm.sign f = ε ∧ f ∘ Fin.succ = l := by
  constructor
  · rintro ⟨hl, ⟨-, i, hi, hil⟩, hε⟩
    let f : Equiv.Perm (Fin 6) := Equiv.ofBijective (Fin.cons i l) (Finite.injective_iff_bijective.1
      (Fin.cons_injective_iff.2 ⟨fun ⟨k, hk⟩ => hil (hk ▸ mem_image_of_mem l (mem_univ k)), hl⟩))
    have hf : f ∘ Fin.succ = l := funext fun k => by simp [f]
    refine ⟨f, by simpa [f] using hi, ?_, hf⟩
    have h := (Checks.BoundaryOrientation.simplexBoundaryOrientation_ofFn_succ 4 ε f).symm.trans
      ((congrArg (fun l => simplexBoundaryOrientation 4 ε (List.ofFn l)) hf).trans hε)
    exact (eq_inv_of_mul_eq_one_right h).trans (Int.units_inv_eq_self ε)
  · rintro ⟨f, hf, rfl, rfl⟩
    refine ⟨f.injective.comp (Fin.succ_injective _), ⟨univ_nonempty.image _, f 0, hf, ?_⟩, ?_⟩
    · simp [Fin.succ_ne_zero]
    · exact (Checks.BoundaryOrientation.simplexBoundaryOrientation_ofFn_succ 4 _ f).trans
        (Int.units_mul_self _)

variable {V : Type*} [DecidableEq V] (w : Fin 6 → V) (S : Finset (Fin 6)) (σ : Fin 6 → ℤˣ)

/-- The members of a side in terms of the orderings of all six vertices. -/
theorem mem_side_iff {t : Fin 5 → V} :
    t ∈ side w S σ ↔ ∃ f : Equiv.Perm (Fin 6), f 0 ∈ S ∧
      Equiv.Perm.sign f = (-1) ^ (f 0 : ℕ) * σ (f 0) ∧ w ∘ f ∘ Fin.succ = t := by
  rw [mem_side]
  constructor
  · rintro ⟨i, hi, e, he, rfl⟩
    obtain ⟨f, rfl, hf, hs⟩ := exists_perm_succAbove i e
    exact ⟨f, hi, he ▸ hs, congrArg (w ∘ ·) hf⟩
  · rintro ⟨f, hf, hs, rfl⟩
    obtain ⟨e, he, hs'⟩ := exists_succAbove_comp_eq f
    exact ⟨f 0, hf, e, mul_left_cancel (hs'.symm.trans hs), congrArg (w ∘ ·) he.symm⟩

/-- A side with signs `σ i` consists of the facets at its positions, each with the orientation of
the boundary of the simplex that has there the sign `σ i`. -/
theorem coe_side : (side w S σ : Set (Fin 5 → V)) =
    ⋃ i ∈ S, (w ∘ ·) '' positiveListings {i} ((-1) ^ (i : ℕ) * σ i) := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_image, mem_positiveListings, mem_coe, mem_side_iff,
    mem_singleton]
  constructor
  · rintro ⟨f, hf, hs, rfl⟩
    exact ⟨f 0, hf, _, ⟨f, rfl, hs, rfl⟩, rfl⟩
  · rintro ⟨i, hi, _, ⟨f, rfl, hs, rfl⟩, rfl⟩
    exact ⟨f, hi, hs, rfl⟩

variable {w S}

/-- The members of the new side in terms of the orderings of all six vertices. -/
theorem mem_newSide_iff {t : Fin 5 → V} :
    t ∈ newSide w S ↔ ∃ f : Equiv.Perm (Fin 6), f 0 ∈ S ∧ Equiv.Perm.sign f = 1 ∧
      w ∘ f ∘ Fin.succ = t := by
  simp_rw [newSide, mem_side_iff, Int.units_mul_self]

/-- The members of the old side in terms of the orderings of all six vertices. -/
theorem mem_oldSide_iff {t : Fin 5 → V} :
    t ∈ oldSide w S ↔ ∃ f : Equiv.Perm (Fin 6), f 0 ∉ S ∧ Equiv.Perm.sign f = -1 ∧
      w ∘ f ∘ Fin.succ = t := by
  simp_rw [oldSide, mem_side_iff, pow_succ, ← mul_assoc, Int.units_mul_self, one_mul, mem_compl]

variable (w S)

/-- **The new side of an elementary move** consists of the listings of the facets in the part `S`
of the boundary of the 5-simplex on which the orientation of the boundary is positive. -/
theorem coe_newSide : (newSide w S : Set (Fin 5 → V)) = (w ∘ ·) '' positiveListings S 1 := by
  ext t
  simp only [Set.mem_image, mem_positiveListings, mem_coe, mem_newSide_iff]
  constructor
  · rintro ⟨f, hf, hs, rfl⟩
    exact ⟨_, ⟨f, hf, hs, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨f, hf, hs, rfl⟩, rfl⟩
    exact ⟨f, hf, hs, rfl⟩

/-- **The old side of an elementary move** consists of the listings of the facets in the other part
of the boundary of the 5-simplex on which the opposite orientation of the boundary is positive. -/
theorem coe_oldSide : (oldSide w S : Set (Fin 5 → V)) = (w ∘ ·) '' positiveListings Sᶜ (-1) := by
  ext t
  simp only [Set.mem_image, mem_positiveListings, mem_coe, mem_oldSide_iff, mem_compl]
  constructor
  · rintro ⟨f, hf, hs, rfl⟩
    exact ⟨_, ⟨f, hf, hs, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨f, hf, hs, rfl⟩, rfl⟩
    exact ⟨f, hf, hs, rfl⟩

end Published2.Links.FacetSides
