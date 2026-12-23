/-
The Reeb chords of the conormal torus and a fibre sphere as binormal chords.
-/
import Canon.KnotContact.LinkChord

/-!
# Reeb chords and binormal chords

The Reeb flow moves the points of three-space along straight lines.  So the Reeb chords of the link
of the unit conormal torus of a knot `K` and the fibre sphere over a point `p` are the binormal
chords of `K ∪ {p}`: the oriented segments between two different points that are perpendicular to
`K` at every end on `K`.

## Main results

* `KnotContact.LinkChord.bijOn_ends`
-/

open Set
open scoped RealInnerProductSpace

namespace KnotContact

variable (K : SpaceKnot) (p : Space)

/-- **The Reeb chords of the link are the binormal chords** of the knot and the point: the segments
from `q.1` to `q.2` of which every end is the point `p` or a point of the knot where the segment is
perpendicular to the knot. -/
theorem LinkChord.bijOn_ends : BijOn (fun c : LinkChord K p => (c.start.1, c.finish.1)) univ
    {q | q.1 ≠ q.2 ∧ ∀ x ∈ ({q.1, q.2} : Set Space),
      x = p ∨ ∃ s, K 0 s = x ∧ ⟪q.2 - q.1, deriv (K 0) s⟫ = 0} := by
  have h1 (c : LinkChord K p) : ‖c.start.2‖ = 1 :=
    c.start_mem.elim (fun ⟨_, _, h, _⟩ => h) fun h => h.2
  have h2 (c : LinkChord K p) : c.finish.1 - c.start.1 = c.length • c.start.2 :=
    add_sub_cancel_left _ _
  refine ⟨fun c _ => ⟨fun h => ?_, ?_⟩, fun c _ c' _ h => ?_, fun q ⟨h, hq⟩ => ?_⟩
  · have h3 := (h2 c).symm.trans (sub_eq_zero.2 (Eq.symm h))
    rw [smul_eq_zero, ← norm_eq_zero (a := c.start.2), h1] at h3
    exact h3.elim c.length_pos.ne' one_ne_zero
  · have h3 {x : Phase} (hx : x ∈ unitConormal K ∪ unitFibre p) (h : x.2 = c.start.2) :
        x.1 = p ∨ ∃ s, K 0 s = x.1 ∧ ⟪c.finish.1 - c.start.1, deriv (K 0) s⟫ = 0 := by
      refine hx.symm.imp (·.1) fun ⟨s, hs, _, h0⟩ => ⟨s, hs, ?_⟩
      rw [h2, real_inner_smul_left, ← h, h0, mul_zero]
    rintro _ (rfl | rfl)
    exacts [h3 (x := c.start) c.start_mem rfl, h3 (x := c.finish) c.finish_mem rfl]
  · obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
    dsimp only at ha hb
    have h3 := h2 c
    rw [ha, hb, h2] at h3
    have h4 := congrArg norm h3
    rw [norm_smul, norm_smul, h1, h1, mul_one, mul_one, Real.norm_of_nonneg c.length_pos.le,
      Real.norm_of_nonneg c'.length_pos.le] at h4
    rw [h4] at h3
    exact LinkChord.ext (Prod.ext ha (smul_right_injective _ c.length_pos.ne' h3).symm) h4.symm
  · have h0 : 0 < ‖q.2 - q.1‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
    have h3 (x) (hx : x ∈ ({q.1, q.2} : Set Space)) :
        (x, ‖q.2 - q.1‖⁻¹ • (q.2 - q.1)) ∈ unitConormal K ∪ unitFibre p := by
      have h4 : ‖‖q.2 - q.1‖⁻¹ • (q.2 - q.1)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      refine (hq x hx).symm.imp (fun ⟨s, hs, h⟩ => ⟨s, hs, h4, ?_⟩) fun h => ⟨h, h4⟩
      rw [real_inner_smul_left, h, mul_zero]
    have h4 : reebFlow ‖q.2 - q.1‖ (q.1, ‖q.2 - q.1‖⁻¹ • (q.2 - q.1)) =
        (q.2, ‖q.2 - q.1‖⁻¹ • (q.2 - q.1)) := by
      rw [reebFlow, smul_inv_smul₀ h0.ne', add_sub_cancel]
    exact ⟨⟨_, _, h0, h3 _ (.inl rfl), h4 ▸ h3 _ (.inr rfl)⟩, mem_univ _,
      Prod.ext rfl (congrArg Prod.fst h4)⟩

end KnotContact
