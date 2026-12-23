import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.ComponentPoints

/-!
# The points of a nodal curve with two branches

The branches of a curve at a point are the places of its components with centre at the point. A
proper curve with at most nodes has finitely many points with two branches: each of them is a node
of a component or lies on two components.

## Main definitions and results

* `GromovWitten.branchesAt`: the branches at a point.
* `GromovWitten.finite_setOf_encard_branchesAt`: finitely many points have two branches.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet FurtherNotions.StableMap

noncomputable section

namespace GromovWitten

variable {C : Scheme.{0}} {E : irreducibleComponents C → Scheme.{0}} [∀ Z, IsIntegral (E Z)]

/-- The branches of a curve at a point: the places of its components with centre at the point. -/
def branchesAt (p : C ⟶ Spec (.of ℂ)) (i : ∀ Z, E Z ⟶ C) (x : C) :
    letI := fun Z => functionFieldAlgebra (i Z ≫ p)
    Set (Σ Z, Place ℂ (E Z).functionField) :=
  letI := fun Z => functionFieldAlgebra (i Z ≫ p)
  {b | ∃ y, i b.1 y = x ∧ b.2 ∈ placesAt (i b.1 ≫ p) y}

/-- A point with two branches is a node of a component or lies on two components. -/
theorem exists_mem_nodes_or_mem_specialPoints (p : C ⟶ Spec (.of ℂ)) (i : ∀ Z, E Z ⟶ C)
    [∀ Z, IsClosedImmersion (i Z)] (hi : ∀ Z, Set.range (i Z) = Z) {x : C}
    (hx : (branchesAt p i x).encard = 2) :
    ∃ Z, ∃ y ∈ nodes (i Z ≫ p) ∪ specialPoints (i Z), i Z y = x := by
  let := fun Z => functionFieldAlgebra (i Z ≫ p)
  obtain ⟨⟨Z, v⟩, ⟨Z', v'⟩, hne, hb⟩ := Set.encard_eq_two.1 hx
  obtain ⟨y, rfl, hy⟩ : (⟨Z, v⟩ : Σ Z, Place ℂ (E Z).functionField) ∈ branchesAt p i x := by
    simp [hb]
  obtain ⟨y', hyy', hy'⟩ : (⟨Z', v'⟩ : Σ Z, Place ℂ (E Z).functionField) ∈
      branchesAt p i (i Z y) := by simp [hb]
  refine ⟨Z, y, ?_, rfl⟩
  by_cases h : Z = Z'
  · subst h
    obtain rfl := (i Z).isClosedEmbedding.injective hyy'
    let e (u : Place ℂ (E Z).functionField) : Σ Z, Place ℂ (E Z).functionField := ⟨Z, u⟩
    have he : Function.Injective e := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    have h₁ : e '' placesAt (i Z ≫ p) y' ⊆ branchesAt p i (i Z y') :=
      Set.image_subset_iff.2 fun w hw => ⟨y', rfl, hw⟩
    refine Or.inl (le_antisymm ?_ ?_)
    · exact (he.encard_image _).symm.le.trans ((Set.encard_le_encard h₁).trans hx.le)
    · exact (Set.encard_pair fun h : v = v' => hne (h ▸ rfl)).symm.le.trans
        (Set.encard_le_encard (Set.pair_subset hy hy'))
  · exact Or.inr ⟨Z', Z'.2, fun h' => h (Subtype.ext (h'.trans (hi Z)).symm),
      (hi Z').le ⟨y', hyy'⟩⟩

/-- **Finitely many points of a proper nodal curve have two branches.** -/
theorem finite_setOf_encard_branchesAt {p : C ⟶ Spec (.of ℂ)} [IsProper p]
    (hp : ∀ x, HasAxesChart p x) (i : ∀ Z, E Z ⟶ C) [∀ Z, IsClosedImmersion (i Z)]
    (hi : ∀ Z, Set.range (i Z) = Z) : {x | (branchesAt p i x).encard = 2}.Finite := by
  have := noetherianSpace_of_isProper p
  have : Finite (irreducibleComponents C) := NoetherianSpace.finite_irreducibleComponents
  refine (Set.finite_iUnion fun Z => ((finite_nodes_of_component (i Z) hp).union
    (finite_specialPoints (i Z) hp (hi Z ▸ Z.2))).image (i Z)).subset fun x hx => ?_
  obtain ⟨Z, y, hy, rfl⟩ := exists_mem_nodes_or_mem_specialPoints p i hi hx
  exact Set.mem_iUnion.2 ⟨Z, y, hy, rfl⟩

end GromovWitten
