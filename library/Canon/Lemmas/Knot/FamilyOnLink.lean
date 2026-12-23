/-
A continuous family of links that stays on a fixed link keeps every component in its place.
-/
import Canon.Lemmas.Knot.Isotopy

/-!
# Families of links that stay on a link

Let `Φ t` be a family of links, continuous in the time and the parameter together, which begins
at a link `L` and all of whose points, at the times from `0` to `1`, lie on `L`.  Then no
component moves to another one: the closed curves of `L` are pairwise disjoint closed sets, and
the path of a point of the family is connected.

## Main results

* `Knot.Link.apply_mem_range_of_carrier_subset`: the points of the component `i` of `Φ t` lie on
  the component `i` of `L`.
* `Knot.Link.range_eq_of_carrier_eq`: if the links `Φ t` have the points of `L`, the component `i`
  of `Φ 1` is the closed curve of the component `i` of `L`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ}

/-- A continuous family of links that begins at the link `L` and stays on `L` keeps every
component on itself: at every time from `0` to `1` the points of its component `i` lie on the
component `i` of `L`. -/
theorem apply_mem_range_of_carrier_subset (L : Link I M n) (Φ : ℝ → Link I M n)
    (hc : ∀ i, Continuous fun p : ℝ × ℝ => Φ p.1 i p.2) (h0 : Φ 0 = L)
    (hsub : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Φ t).carrier ⊆ L.carrier) (i : Fin n) (θ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Φ t i θ ∈ Set.range (L i) := by
  have hpath : Continuous fun t : ℝ => Φ t i θ :=
    (hc i).comp (continuous_id.prodMk continuous_const)
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨j, hj⟩ := L.exists_subset_range_of_subset_carrier
    (S := (fun t : ℝ => Φ t i θ) '' Set.Icc (0 : ℝ) 1)
    (isPreconnected_Icc.image _ hpath.continuousOn) ⟨_, 0, h0mem, rfl⟩
    (by
      rintro x ⟨t', ht', rfl⟩
      exact hsub t' ht' ((Φ t').apply_mem_carrier i θ))
  obtain ⟨s, hs⟩ := hj ⟨0, h0mem, rfl⟩
  have hs' : L j s = L i θ := by
    rw [hs]
    show Φ 0 i θ = L i θ
    rw [h0]
  obtain rfl : j = i := (L.injective hs').1
  exact hj ⟨t, ht, rfl⟩

/-- A continuous family of links that begins at the link `L` and whose links, at the times from
`0` to `1`, have the points of `L` ends at the closed curves of `L` with their numbers: the
component `i` of `Φ 1` and the component `i` of `L` have the same image. -/
theorem range_eq_of_carrier_eq (L : Link I M n) (Φ : ℝ → Link I M n)
    (hc : ∀ i, Continuous fun p : ℝ × ℝ => Φ p.1 i p.2) (h0 : Φ 0 = L)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Φ t).carrier = L.carrier) (i : Fin n) :
    Set.range (Φ 1 i) = Set.range (L i) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key : ∀ (k : Fin n) (θ : ℝ), Φ 1 k θ ∈ Set.range (L k) := fun k θ =>
    L.apply_mem_range_of_carrier_subset Φ hc h0 (fun t ht => (heq t ht).le) k θ h1
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨θ, rfl⟩
    exact key i θ
  · rintro x ⟨s, rfl⟩
    have hx : L i s ∈ (Φ 1).carrier := by
      rw [heq 1 h1]
      exact L.apply_mem_carrier i s
    obtain ⟨k, θ, hk⟩ := mem_carrier.1 hx
    obtain ⟨s', hs'⟩ := key k θ
    obtain rfl : k = i := (L.injective (hs'.trans hk)).1
    exact ⟨θ, hk⟩

end Link

end Knot
