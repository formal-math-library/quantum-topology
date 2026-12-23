/-
Words of slabs with the same picture are drawn by tangles with the same framed strands.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.Orientation
import Canon.Lemmas.Tangle.Ribbon.StackingTangles

/-!
# Words with the same picture

When the directions of the strands are forgotten, two words of slabs may become equal.  Then the
tangles that they draw have the same framed curves and differ only in the directions.

## Main definitions

* `FurtherTheory.CylinderValues.slabPicture`: a slab without the directions of its strands.

## Main results

* `FurtherTheory.CylinderValues.hasSameFraming_wordClass`.
-/

open TangleB TangleB.RibbonCat TangleB.FramedHom
open Autonomous.WordCat (Slab Gen IsPath)

noncomputable section

namespace FurtherTheory.CylinderValues

/-- The picture of a slab without the directions of the strands. -/
def slabPicture (s : Slab sig) : ℕ × (Bool ⊕ Bool) × ℕ :=
  (s.left.length, match s.gen with
    | .box (p, _, _) => .inl p
    | .cup _ => .inr true
    | .cap _ => .inr false, s.right.length)

/-- Slabs with the same picture have the same framed curves. -/
theorem hasSameFraming_slabClass {s s' : Slab sig} (h : slabPicture s = slabPicture s') :
    HasSameFraming (stacking.slabClass s) (stacking.slabClass s') := by
  obtain ⟨l, g, r⟩ := s
  obtain ⟨l', g', r'⟩ := s'
  obtain ⟨hl, hg, hr⟩ : l.length = l'.length ∧ _ ∧ r.length = r'.length := by
    simpa only [slabPicture, Prod.mk.injEq] using h
  refine (hasSameFraming_strands hl).tensor (HasSameFraming.tensor ?_ (hasSameFraming_strands hr))
  rcases g with ⟨p, s, t⟩ | s | s <;> rcases g' with ⟨p', s', t'⟩ | s' | s' <;>
    simp at hg
  · subst hg
    exact hasSameFraming_crossing _ _ _ _ _
  · exact hasSameFraming_cup _ _
  · exact hasSameFraming_cap _ _

/-- Slabs with the same picture have as many strands above. -/
theorem length_tgt_eq {s s' : Slab sig} (h : slabPicture s = slabPicture s') :
    s.tgt.length = s'.tgt.length := by
  obtain ⟨l, g, r⟩ := s
  obtain ⟨l', g', r'⟩ := s'
  obtain ⟨hl, hg, hr⟩ : l.length = l'.length ∧ _ ∧ r.length = r'.length := by
    simpa only [slabPicture, Prod.mk.injEq] using h
  rcases g with ⟨p, s, t⟩ | s | s <;> rcases g' with ⟨p', s', t'⟩ | s' | s' <;>
    simp at hg <;> simp [Slab.tgt, Gen.cod, hl, hr]

/-- **Words with the same picture** are drawn with the same framed curves. -/
theorem hasSameFraming_wordClass {W W' : List (Slab sig)}
    (h : W.map slabPicture = W'.map slabPicture) {v v' w w' : List Bool}
    (hv : v.length = v'.length) (hW : IsPath v W w) (hW' : IsPath v' W' w') :
    HasSameFraming (stacking.wordClass W hW) (stacking.wordClass W' hW') := by
  induction W generalizing W' v v' with
  | nil =>
    obtain rfl : W' = [] := by simpa using h.symm
    obtain rfl : v = w := hW
    obtain rfl : v' = w' := hW'
    exact hasSameFraming_strands hv
  | cons s W ih =>
    cases W' with
    | nil => simp at h
    | cons s' W' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := hW
      obtain ⟨rfl, h2'⟩ := hW'
      refine (hasSameFraming_slabClass h.1).comp (ih h.2 (length_tgt_eq h.1) h2 h2')

end FurtherTheory.CylinderValues

end
