/-
Straightening arcs across a convex polygon.
-/
import Canon.Lemmas.Jordan.ChordStraightening

/-!
# Straightening arcs across a convex polygon

A convex polygon is cut out by half planes.  Disjoint arcs across it, none of which has both ends
on one of its sides, are carried onto chords by a homeomorphism of the plane that moves nothing
off the interior, so nothing on a side.

## Main results

* `Jordan.exists_homeomorph_straighten_polygon`
-/

open Set

namespace Jordan

variable {κ : Type*} [Finite κ]

omit [Finite κ] in
/-- The convex polygon to the left of finitely many lines is convex. -/
theorem convex_polygon (a b : κ → ℂ) :
    Convex ℝ {z : ℂ | ∀ k, 0 ≤ chordSide (a k) (b k) z} := by
  intro x hx y hy u v hu hv huv k
  rw [chordSide_combination _ _ x y huv]
  exact add_nonneg (mul_nonneg hu (hx k)) (mul_nonneg hv (hy k))

/-- A point strictly to the left of all the lines is an interior point of the polygon. -/
theorem mem_interior_polygon {a b : κ → ℂ} {z : ℂ}
    (hz : ∀ k, 0 < chordSide (a k) (b k) z) :
    z ∈ interior {z : ℂ | ∀ k, 0 ≤ chordSide (a k) (b k) z} := by
  have hsub : (⋂ k, {w | 0 < chordSide (a k) (b k) w}) ⊆
      {w : ℂ | ∀ k, 0 ≤ chordSide (a k) (b k) w} := fun w hw k => by
    have h : 0 < chordSide (a k) (b k) w := mem_iInter.1 hw k
    exact h.le
  refine interior_maximal hsub ?_ (mem_iInter.2 hz)
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_chordSide _ _)

/-- **Straightening in a polygon.**  Finitely many disjoint arcs across a compact convex polygon,
none with both ends on one side, are the images of their chords under one homeomorphism of the
plane which fixes every point off the interior of the polygon. -/
theorem exists_homeomorph_straighten_polygon {a b : κ → ℂ}
    (hc : IsCompact {z : ℂ | ∀ k, 0 ≤ chordSide (a k) (b k) z}) {ι : Type*} (s : Finset ι)
    {p q : ι → ℂ} {L : ι → Set ℂ} (hL : ∀ i ∈ s, IsArc (L i) (p i) (q i))
    (hsub : ∀ i ∈ s, L i ⊆ interior {z : ℂ | ∀ k, 0 ≤ chordSide (a k) (b k) z} ∪ {p i, q i})
    (hmem : ∀ i ∈ s, (∀ k, 0 ≤ chordSide (a k) (b k) (p i)) ∧
      ∀ k, 0 ≤ chordSide (a k) (b k) (q i))
    (hend : ∀ i ∈ s, p i ∉ interior {z : ℂ | ∀ k, 0 ≤ chordSide (a k) (b k) z} ∧
      q i ∉ interior {z : ℂ | ∀ k, 0 ≤ chordSide (a k) (b k) z})
    (hret : ∀ i ∈ s, ∀ k, chordSide (a k) (b k) (p i) = 0 → chordSide (a k) (b k) (q i) ≠ 0)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L i) (L j)) :
    ∃ g : ℂ ≃ₜ ℂ,
      (∀ z, z ∉ interior {z : ℂ | ∀ k, 0 ≤ chordSide (a k) (b k) z} → g z = z) ∧
        ∀ i ∈ s, g '' segment ℝ (p i) (q i) = L i := by
  refine exists_homeomorph_straighten_chords s p q L (convex_polygon a b) hc (fun i hi => ?_)
    (fun i hi j hj hij z _ hzi hzj => disjoint_left.1 (hdisj i hi j hj hij) hzi hzj)
    fun i hi j hj hij he => ?_
  · refine ⟨hL i hi, (hmem i hi).1, (hmem i hi).2, (hend i hi).1, (hend i hi).2, hsub i hi, ?_⟩
    rintro _ ⟨u, v, hu, hv, huv, rfl⟩
    refine mem_interior_polygon fun k => ?_
    rw [chordSide_combination _ _ _ _ huv]
    rcases ((hmem i hi).1 k).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos hu h) (mul_nonneg hv.le ((hmem i hi).2 k))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le ((hmem i hi).1 k))
        (mul_pos hv (((hmem i hi).2 k).lt_of_ne (hret i hi k h.symm).symm))
  · exact disjoint_left.1 (hdisj i hi j hj hij) (hL i hi).left_mem
      (by rcases (he ▸ mem_insert (p i) _ : p i ∈ ({p j, q j} : Set ℂ)) with h | h
          · exact h ▸ (hL j hj).left_mem
          · exact h ▸ (hL j hj).right_mem)

end Jordan
