/-
Parts which are the whole piece.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn

/-!
# Inverses of surjective parts

## Main result

* `FurtherProofs.PropertyP.Piece.IsPart.exists_symm`: the inverse of a part.
-/

open scoped Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The inverse of a part which is the whole piece. -/
theorem Piece.IsPart.exists_symm {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y}
    (hf : Piece.IsPart f) (hfs : Surjective f) :
    ∃ g : Y → X, Piece.IsPart g ∧ LeftInverse g f ∧ RightInverse g f := by
  rcases isEmpty_or_nonempty X with h0 | h0
  · have : IsEmpty Y := ⟨fun y => h0.elim (hfs y).choose⟩
    exact ⟨isEmptyElim, ⟨fun y => isEmptyElim y, fun y => isEmptyElim y, fun _ y => isEmptyElim y,
      fun y => isEmptyElim y⟩, fun x => isEmptyElim x, fun y => isEmptyElim y⟩
  obtain ⟨g, hg, hgf⟩ := (Piece.isPartOn_univ.2 hf).exists_inverse
  rw [image_univ, hfs.range_eq] at hg
  refine ⟨g, Piece.isPartOn_univ.1 hg, fun x => hgf x trivial, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hfs y
  rw [hgf x trivial]

end FurtherProofs.PropertyP
