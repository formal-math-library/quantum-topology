/-
Numbers of chords in disjoint unions of chord diagrams.
-/
import Canon.Published2.ChordUnion.Space

/-!
# The disjoint union of chord diagrams adds numbers of chords

On classes of diagrams the union is the class of the disjoint union, so that the union of elements
of degree `m` and `n` of the spaces of chord diagrams has degree `m + n`, with and without framing.
-/

namespace Published2.ChordUnion

open ChordDiagram

variable {R : Type*} [CommRing R] {a b : ℕ}

/-- A disjoint union has the chords of both diagrams. -/
theorem order_diagram (D : OnCircles a) (E : OnCircles b) :
    (diagram D E).order = D.order + E.order := by
  obtain ⟨u, hu, rfl⟩ := D.exists_mk
  obtain ⟨v, hv, rfl⟩ := E.exists_mk
  rw [diagram_mk, order_mk_words]

/-- On classes of diagrams the union is the class of the disjoint union. -/
theorem union_of (D : OnCircles a) (E : OnCircles b) :
    union R a b (Space.of R D) (Space.of R E) = Space.of R (diagram D E) := by
  refine (LinearMap.liftQ₂_mk _ _ _ _).trans ?_
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul, LinearMap.id_apply]

/-- On classes of unframed diagrams the union is the class of the disjoint union. -/
theorem reducedUnion_of (D : OnCircles a) (E : OnCircles b) :
    reducedUnion R a b (ReducedSpace.of R D) (ReducedSpace.of R E) =
      ReducedSpace.of R (diagram D E) := by
  refine (LinearMap.liftQ₂_mk _ _ _ _).trans ?_
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul, Space.toReduced_of]

/-- The union of an element of degree `m` and an element of degree `n` has degree `m + n`. -/
theorem union_mem_degree {m n : ℕ} {x : Space R a} {y : Space R b} (hx : x ∈ Space.degree R a m)
    (hy : y ∈ Space.degree R b n) : union R a b x y ∈ Space.degree R (a + b) (m + n) := by
  have h := Submodule.apply_mem_map₂ (union R a b) hx hy
  rw [Space.degree, Space.degree, Submodule.map₂_span_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨D, rfl, rfl⟩, _, ⟨E, rfl, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨diagram D E, order_diagram D E, (union_of D E).symm⟩

/-- The union of unframed elements of degree `m` and `n` has degree `m + n`. -/
theorem reducedUnion_mem_degree {m n : ℕ} {x : ReducedSpace R a} {y : ReducedSpace R b}
    (hx : x ∈ ReducedSpace.degree R a m) (hy : y ∈ ReducedSpace.degree R b n) :
    reducedUnion R a b x y ∈ ReducedSpace.degree R (a + b) (m + n) := by
  have h := Submodule.apply_mem_map₂ (reducedUnion R a b) hx hy
  rw [ReducedSpace.degree, ReducedSpace.degree, Submodule.map₂_span_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨D, rfl, rfl⟩, _, ⟨E, rfl, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨diagram D E, order_diagram D E, (reducedUnion_of D E).symm⟩

end Published2.ChordUnion
