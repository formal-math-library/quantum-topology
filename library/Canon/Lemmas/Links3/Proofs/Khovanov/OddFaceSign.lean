/-
The signs prescribed for the faces of the odd Khovanov cube.
-/
import Canon.Lemmas.Links3.Proofs.Khovanov.OddSigns
import Canon.Published3.Khovanov.OddFaceSign

/-!
# Signs prescribed for faces

The proofs of invariance of odd Khovanov homology prescribe the product of the signs around a square
of the cube of resolutions by `KhovanovOdd.pointSquare`.  Their cube lives in the exterior algebra
on the arcs, and its signs differ from the official ones by a factor on every edge,
`Published3.Links.OddSigns.correction`.  So the prescribed products differ from the official ones,
`Published3.oddFaceSign`, by the product of this factor around the face.

* `Published3.Links.OddSigns.pointSquare_eq_mul_oddFaceSign`: the prescribed products agree.
* `Published3.Links.OddSigns.pointSquare_comm`: they do not depend on the order of the crossings.
-/

open Diagram Function KhovanovOdd OddKhovanov

namespace Published3.Links.OddSigns

variable {D : PD}

/-- **Prescribed signs.**  For the official arrows and either convention on the faces with vanishing
composites, the product that the proofs prescribe around a face is the official one, multiplied by
the product of the factor between the two kinds of signs. -/
theorem pointSquare_eq_mul_oddFaceSign (a : Arrows D) (ty : Bool) (f : Face D) :
    pointSquare D (underTail a) ty f.source f.fst f.snd =
      ((f.sign correction * oddFaceSign a (!ty) f : ℤˣ) : ℤ) := by
  have hsquare : squareSign D (underTail a) (!ty) f.source f.fst f.snd =
      (oddFaceSign a (!ty) f : ℤˣ) := by
    unfold oddFaceSign
    by_cases h : IsTypeA a f ∨ (if (!ty) = true then IsTypeY a f else IsTypeX a f)
    · rw [if_pos h, squareSign_eq_one_of a _ f h, Units.val_one]
    · rw [if_neg h, squareSign_eq_neg_one_of a _ f ?_, Units.val_neg, Units.val_one]
      have := (face_type a f).1
      cases ty <;> simp_all
  rw [Units.val_mul, ← hsquare, ← parityCorrection_mul_squareSign (isOver_underTail a) ty
    f.fst_ne_snd f.source_fst f.source_snd]
  simp only [Face.sign, Units.val_mul, val_correction]
  rfl

/-- The prescribed product does not depend on the order of the two crossings. -/
theorem pointSquare_comm {k : D.Crossing → ZMod 4} (hk : ∀ c, D.isOver (c, k c) = false) (ty : Bool)
    {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (ha : s a = false) (hb : s b = false) :
    pointSquare D k ty s a b = pointSquare D k ty s b a := by
  obtain ⟨ε, hε⟩ := exists_isPointSign D k hk ty
  rw [← hε s a b hab ha hb, ← hε s b a hab.symm hb ha, mul_comm]

end Published3.Links.OddSigns
