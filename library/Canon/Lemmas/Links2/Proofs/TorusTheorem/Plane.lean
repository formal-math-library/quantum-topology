import Canon.Lemmas.Links2.Proofs.TorusTheorem.Cut
import Canon.Lemmas.TorusTheorem.Plane
import Canon.Published2.AlmostInvariant.Nontrivial

/-!
# Planes in the proof of the torus theorem

The proof of the torus theorem calls a cut for a free abelian subgroup `A` of rank two a plane when
it is neither empty nor everything. Officially a cut is an `A`-almost invariant set, and it is
nontrivial when neither of its sides is `A`-finite. The nontrivial `A`-almost invariant sets are
those planes without an `A`-finite side. Some planes have such a side, for instance `A` itself as a
subset of a larger group.

## Main results

* `Published2.Links.TorusTheorem.isNontrivial_iff_isPlane`: the nontrivial almost invariant sets are
  the planes for which no side is finite.
* `Published2.Links.TorusTheorem.isPlane_coe`, `Published2.Links.TorusTheorem.not_isNontrivial_coe`:
  a proper subgroup is a plane for itself and is not nontrivial.
-/

open Set
open scoped Pointwise

namespace Published2.Links.TorusTheorem

open AlmostInvariant RelativeEnds

variable {G W : Type*} [Group G] [MulAction G W] {A : Subgroup G} {Z : Set W}

/-- A set covered by two sets that lie in finitely many cosets lies in finitely many cosets. -/
private theorem isHFinite_union {S T U : Set G} (hS : IsHFinite A S) (hT : IsHFinite A T)
    (h : U ⊆ S ∪ T) : IsHFinite A U := by
  obtain ⟨E, hE, hSE⟩ := hS
  obtain ⟨F, hF, hTF⟩ := hT
  exact ⟨E ∪ F, hE.union hF, h.trans (by rw [mul_union]; exact union_subset_union hSE hTF)⟩

/-- **Planes.** For a free abelian subgroup `A` of rank two and a point `x`: a set `Z` is nontrivial
`A`-almost invariant exactly when it is a plane for `A` and neither the elements that move `x` into
`Z` nor those that move it outside lie in finitely many cosets of `A`. -/
theorem isNontrivial_iff_isPlane (e : A ≃* Multiplicative (ℤ × ℤ)) (x : W) :
    IsNontrivial A Z ↔ _root_.TorusTheorem.IsPlane A Z ∧ ¬ IsHFinite A {g : G | g • x ∈ Z} ∧
      ¬ IsHFinite A {g : G | g • x ∉ Z} := by
  constructor
  · rintro ⟨hZ, y, hy, hy'⟩
    have h0 : IsHFinite A (∅ : Set G) := ⟨∅, finite_empty, empty_subset _⟩
    refine ⟨⟨_root_.TorusTheorem.nonempty_frame e, (isCut_iff A Z).2 hZ, ?_, ?_⟩, ?_, ?_⟩
    · rw [nonempty_iff_ne_empty]
      rintro rfl
      exact hy h0
    · rintro rfl
      exact hy' (by simpa using h0)
    · exact fun h => hy (isHFinite_union h (hZ.isHFinite y x) fun g hg => by
        by_cases hx : g • x ∈ Z
        exacts [.inl hx, .inr ⟨hg, hx⟩])
    · exact fun h => hy' (isHFinite_union h (hZ.isHFinite x y) fun g hg => by
        by_cases hx : g • x ∈ Z
        exacts [.inr ⟨hx, hg⟩, .inl hx])
  · exact fun h => ⟨(isCut_iff A Z).1 h.1.isCut, x, h.2⟩

/-- A free abelian subgroup of rank two that is not the whole group is a plane for itself. -/
theorem isPlane_coe (e : A ≃* Multiplicative (ℤ × ℤ)) (hA : A ≠ ⊤) :
    _root_.TorusTheorem.IsPlane A (A : Set G) := by
  refine ⟨_root_.TorusTheorem.nonempty_frame e, ⟨fun h hh g => A.mul_mem_cancel_left hh,
    fun g g' => ?_⟩, ⟨1, A.one_mem⟩, fun h => hA (SetLike.coe_injective h)⟩
  classical
  refine ⟨{g⁻¹, g'⁻¹}, fun f hf => ?_⟩
  by_cases h : f • g ∈ (A : Set G)
  · exact ⟨g⁻¹, by simp, by simpa using h⟩
  · exact ⟨g'⁻¹, by simp, by simpa using (not_iff.1 hf).1 h⟩

/-- A subgroup is not nontrivial as an almost invariant set for itself. -/
theorem not_isNontrivial_coe (A : Subgroup G) : ¬ IsNontrivial A (A : Set G) := fun h => by
  obtain ⟨g, hg, -⟩ := h.exists_not_isHFinite
  exact hg ⟨{g⁻¹}, finite_singleton _, fun f hf => ⟨f * g, hf, g⁻¹, rfl, mul_inv_cancel_right f g⟩⟩

end Published2.Links.TorusTheorem
