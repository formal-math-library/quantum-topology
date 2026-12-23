/-
The components of the even roots and the projected orbits of the odd roots of length zero are
root sets with small orbits.
-/
import Canon.Lemmas.LieSuper.Kac.RootOrbits
import Canon.Lemmas.LieSuper.Kac.SmallOrbit

/-!
# Components and projected orbits as root sets with small orbits

A component of the even roots of a root datum of a Lie superalgebra is a reduced irreducible root
set on whose span the pairing is non-degenerate, and the orbit of the projection of an odd root
of length zero to this span is a small orbit of it: two different members differ by a root or
are opposite.  These are the hypotheses of the classification of small orbits.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.isRootSet_componentFinset` (proved with the pairing on the
  span of a component, in `Kac/RootComponentForm.lean`): a component is a root set.
* `LieSuperalgebraB.SuperRootDatum.isSmallOrbit_projOrbit`: the orbit of the projection of an
  odd root of length zero is small.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
  (D : SuperRootDatum K V) {e a : V}

/-- For an odd root `a`, the finite set `projOrbit e a` is the orbit of the projection of `a`
under the reflections of the component of `e`. -/
theorem mem_projOrbit_iff (he : e ∈ D.even) (ha : a ∈ D.odd) {y : V} :
    y ∈ D.projOrbit e a ↔ y ∈ D.orbit (D.component e) (D.proj e a) := by
  rw [mem_projOrbit]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨b, hb, rfl⟩ := D.exists_mem_orbit_proj_eq he h
  exact ⟨b, D.mem_odd_of_mem_orbit (D.component_subset e) ha hb, rfl⟩

/-- **The projected orbit of an odd root of length zero is small.** Let `a` be an odd root of
length zero whose projection to the span of a component of the even roots is not zero.  The
orbit of this projection under the reflections of the component consists of non-zero vectors of
the span with integral Cartan numbers, and two different members of it differ by a root of the
component or are opposite. -/
theorem isSmallOrbit_projOrbit (he : e ∈ D.even) (ha : a ∈ D.odd) (haa : D.form a a = 0)
    (hx : D.proj e a ≠ 0) :
    SmallOrbit.IsSmallOrbit D.form (D.componentFinset e) (D.projOrbit e a) where
  nonempty := ⟨D.proj e a, (D.mem_projOrbit_iff he ha).mpr (D.self_mem_orbit _ _)⟩
  mem_span y hy := by
    rw [coe_componentFinset]
    exact D.mem_span_of_mem_orbit_proj he ((D.mem_projOrbit_iff he ha).mp hy)
  ne_zero y hy :=
    D.ne_zero_of_mem_orbit (D.component_subset e) hx ((D.mem_projOrbit_iff he ha).mp hy)
  integral y hy g hg :=
    D.exists_int_cartan_of_mem_orbit_proj he ha ((D.mem_projOrbit_iff he ha).mp hy)
      (D.mem_componentFinset.mp hg)
  refl_mem y hy g hg :=
    (D.mem_projOrbit_iff he ha).mpr
      (D.reflect_mem_orbit ((D.mem_projOrbit_iff he ha).mp hy) (D.mem_componentFinset.mp hg))
  transitive S hS h y hy := by
    obtain ⟨x, hx', hxS⟩ := hS
    rw [mem_projOrbit_iff D he ha] at hx' hy
    have hl : Relation.ReflTransGen (fun u v => ∃ g ∈ D.component e, v = D.reflect g u) x y :=
      D.mem_orbit_trans (D.mem_orbit_symm (D.component_subset e) hx') hy
    clear hy
    have key : y ∈ D.orbit (D.component e) (D.proj e a) ∧ y ∈ S := by
      induction hl with
      | refl => exact ⟨hx', hxS⟩
      | @tail u v _ h₂ ih =>
        obtain ⟨g, hg, rfl⟩ := h₂
        exact ⟨D.reflect_mem_orbit ih.1 hg,
          h u ((D.mem_projOrbit_iff he ha).mpr ih.1) ih.2 g (D.mem_componentFinset.mpr hg)⟩
    exact key.2
  small y hy z hz hne := by
    rw [mem_projOrbit_iff D he ha] at hy hz
    rw [mem_componentFinset]
    exact D.sub_mem_component_or_add_eq_zero he ha haa hy hz hne

end SuperRootDatum

end LieSuperalgebraB
