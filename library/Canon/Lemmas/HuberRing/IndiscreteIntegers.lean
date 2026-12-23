import Canon.Topology.Algebra.HuberRing

/-!
# The integers with the indiscrete topology

The ring `ℤ` with the indiscrete topology is a topological ring in which every filter tends to
every point. It is a Huber ring, with itself as ring of definition and the unit ideal as ideal of
definition; it is Tate, with the topologically nilpotent unit `1`; every element of it is
power-bounded and every subset of it is bounded, so it is uniform. It is not Hausdorff.

This is the input for the example of a ring that has every property of a perfectoid Tate ring
except separatedness.
-/

open Filter Topology

/-- The ring of integers, to be given the indiscrete topology. -/
def IndiscreteIntegers : Type := ℤ

namespace IndiscreteIntegers

/-- The ring structure of `IndiscreteIntegers` is that of the integers. -/
instance : CommRing IndiscreteIntegers := inferInstanceAs (CommRing ℤ)

/-- The ring `IndiscreteIntegers` is nontrivial. -/
instance : Nontrivial IndiscreteIntegers := inferInstanceAs (Nontrivial ℤ)

/-- The indiscrete topology on `IndiscreteIntegers`. -/
instance : TopologicalSpace IndiscreteIntegers := ⊤

/-- Every neighbourhood filter of the indiscrete topology is the trivial filter. -/
theorem nhds_eq_top (x : IndiscreteIntegers) : 𝓝 x = ⊤ := nhds_top

/-- With the indiscrete topology, `IndiscreteIntegers` is a topological ring. -/
instance : IsTopologicalRing IndiscreteIntegers where
  continuous_add := continuous_top
  continuous_mul := continuous_top
  continuous_neg := continuous_top

/-- Every filter on the indiscrete integers tends to every point. -/
theorem le_nhds (F : Filter IndiscreteIntegers) (x : IndiscreteIntegers) : F ≤ 𝓝 x := by
  rw [nhds_eq_top]
  exact le_top

/-- The only neighbourhood of a point is the whole ring. -/
theorem eq_univ_of_mem_nhds {x : IndiscreteIntegers} {U : Set IndiscreteIntegers}
    (hU : U ∈ 𝓝 x) : U = Set.univ := by
  rwa [nhds_eq_top, Filter.mem_top] at hU

/-- Every subset of the indiscrete integers is bounded. -/
theorem isBounded (S : Set IndiscreteIntegers) : TopologicalRing.IsBounded S := fun U hU =>
  ⟨U, hU, fun v _ s _ => by rw [eq_univ_of_mem_nhds hU]; exact Set.mem_univ _⟩

/-- Every element of the indiscrete integers is power-bounded. -/
theorem mem_powerBounded (x : IndiscreteIntegers) : x ∈ powerBounded IndiscreteIntegers :=
  isBounded _

/-- The indiscrete integers are a Huber ring: the whole ring is a ring of definition, with the
unit ideal as ideal of definition. -/
theorem isHuberRing : IsHuberRing IndiscreteIntegers := by
  refine ⟨⟨⊤, isOpen_univ, ⊤, ⟨{1}, by simp⟩, ?_⟩⟩
  rw [isAdic_iff]
  refine ⟨fun n => by rw [Ideal.top_pow]; exact isOpen_univ, fun s hs => ⟨0, ?_⟩⟩
  have h𝓝 : 𝓝 (0 : (⊤ : Subring IndiscreteIntegers)) = ⊤ := by
    rw [nhds_induced, nhds_eq_top, Filter.comap_top]
  rw [h𝓝, Filter.mem_top] at hs
  simp [hs]

/-- In the indiscrete integers `1` is a pseudo-uniformizer: a unit, and topologically nilpotent
since every sequence tends to `0`. -/
theorem isPseudoUniformizer_one : IsPseudoUniformizer (1 : IndiscreteIntegers) :=
  ⟨isUnit_one, le_nhds _ _⟩

/-- The indiscrete integers are a Tate ring. -/
theorem isTateRing : IsTateRing IndiscreteIntegers :=
  { isHuberRing with exists_isPseudoUniformizer := ⟨1, isPseudoUniformizer_one⟩ }

/-- The indiscrete integers are a uniform Huber ring. -/
theorem isUniformHuberRing : IsUniformHuberRing IndiscreteIntegers :=
  { isHuberRing with isBounded_powerBounded := isBounded _ }

/-- The indiscrete integers are not Hausdorff: `0` and `1` have no disjoint neighbourhoods. -/
theorem not_t2Space : ¬ T2Space IndiscreteIntegers := by
  intro h
  obtain ⟨u, v, hu, hv, h0, h1, huv⟩ :=
    t2_separation (zero_ne_one : (0 : IndiscreteIntegers) ≠ 1)
  have hu' := eq_univ_of_mem_nhds (hu.mem_nhds h0)
  exact Set.disjoint_left.1 huv (by rw [hu']; exact Set.mem_univ _) h1

end IndiscreteIntegers
