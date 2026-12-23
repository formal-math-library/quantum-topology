import Canon.Garside.Basic

/-!
# The super summit set is an invariant of the conjugacy class

Conjugate elements have the same conjugates, hence the same super summit set.
-/

namespace Garside

variable {G : Type*} [Group G]

/-- Conjugate elements have the same super summit set. -/
theorem superSummitSet_eq_of_isConj (S : Set G) (Δ : G) {W W' : G} (h : IsConj W W') :
    superSummitSet S Δ W' = superSummitSet S Δ W := by
  have key : ∀ V : G, IsConj W' V ↔ IsConj W V :=
    fun V => ⟨fun hV => h.trans hV, fun hV => h.symm.trans hV⟩
  ext V
  simp only [superSummitSet, Set.mem_ofPred_eq, key]

/-- An element of a super summit set is conjugate to the element that the set belongs to. -/
theorem isConj_of_mem_superSummitSet {S : Set G} {Δ : G} {W V : G}
    (h : V ∈ superSummitSet S Δ W) : IsConj W V :=
  h.1

/-- The super summit set of an element of a super summit set is that set. -/
theorem superSummitSet_eq_of_mem {S : Set G} {Δ : G} {W V : G}
    (h : V ∈ superSummitSet S Δ W) : superSummitSet S Δ V = superSummitSet S Δ W :=
  superSummitSet_eq_of_isConj S Δ h.1

end Garside
