/-
The complex of a coloured crossing is unique up to isomorphism.
-/
import Canon.Lemmas.FoamCategories.CrossingLine.Independence

/-!
# The complex of a crossing is unique

The maps of a complex of a coloured crossing are determined one by one up to homotopy and a nonzero
scalar.  The states of the crossing form a chain, so the scalars can be moved into the terms: any
two complexes of the crossing are isomorphic in the homotopy category.

## Main results

* `FoamCat.CrossingMaps.exists_units`: the isomorphism.
-/

namespace FoamCat.CrossingMaps

variable {k : Type} [Field k] [CharZero k] {N a b : ℕ} {positive : Bool}

/-- **The complex of a crossing is unique up to isomorphism.**  For any two complexes `C` and `D` of
a crossing there are nonzero scalars `u t` such that multiplication by `u t` on each resolution `t`
commutes with the maps of `C` and `D` up to homotopy. -/
theorem exists_units (C D : CrossingMaps k N a b positive) :
    ∃ u : CrossingState a b → kˣ, ∀ t t',
      MarkedWeb.IsNullHomotopic N ((u t' : k) • C.map t t' - (u t : k) • D.map t t') 1 := by
  have h (n : ℕ) : ∃ r : kˣ, ∀ t t', CrossingStep positive t t' → min (t.1 : ℕ) t'.1 = n →
      MarkedWeb.IsNullHomotopic N (C.map t t' - (r : k) • D.map t t') 1 := by
    by_cases h : ∃ t t', CrossingStep (a := a) (b := b) positive t t' ∧ min (t.1 : ℕ) t'.1 = n
    · obtain ⟨t, t', hs, hn⟩ := h
      obtain ⟨c, hc⟩ := exists_unit_sub_smul_isNullHomotopic_of_isMorphism hs
        (C.isMorphism t t' hs) (D.isMorphism t t' hs) (C.not_isNullHomotopic t t' hs)
        (D.not_isNullHomotopic t t' hs)
      refine ⟨c, fun s s' hs' hn' => ?_⟩
      obtain ⟨rfl, rfl⟩ : s = t ∧ s' = t' := by
        cases positive <;> simp only [CrossingStep, if_true, Bool.false_eq_true, if_false] at hs hs'
        all_goals exact ⟨Subtype.ext (Fin.ext (by omega)), Subtype.ext (Fin.ext (by omega))⟩
      exact hc
    · exact ⟨1, fun t t' hs hn => (h ⟨t, t', hs, hn⟩).elim⟩
  choose r hr using h
  let u (t : CrossingState a b) : kˣ :=
    ∏ i ∈ Finset.range t.1, if positive then r i else (r i)⁻¹
  refine ⟨u, fun t t' => ?_⟩
  by_cases hs : CrossingStep positive t t'
  · have hu : u t = u t' * r (min (t.1 : ℕ) t'.1) := by
      cases positive <;>
        simp only [CrossingStep, if_true, Bool.false_eq_true, if_false] at hs <;>
        simp [u, ← hs, Finset.prod_range_succ]
    convert (hr _ t t' hs rfl).smul (u t' : k) using 1
    exact LinearMap.ext fun x => by simp [hu, smul_sub, mul_smul]
  · convert MarkedWeb.isNullHomotopic_zero using 1
    exact LinearMap.ext fun x => by simp [C.map_eq_zero t t' hs, D.map_eq_zero t t' hs]

end FoamCat.CrossingMaps
