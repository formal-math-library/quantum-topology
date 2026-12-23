import Canon.Lemmas.Links2.SurfaceWord.Twists
import Canon.Published2.SurfaceWord.SymplecticRep

/-!
# Values of the symplectic representation

* `Published2.SurfaceWord.symplecticRep_single`: the columns of the matrix of a mapping class.
* `Published2.SurfaceWord.symplecticRep_mulVec`: the classes of loops and of their images.
* `Published2.SurfaceWord.symplecticRep_eq_one`: mapping classes that act trivially.
* `Published2.SurfaceWord.symplecticRep_boundingTwist`: the twists about separating curves do so.
-/

namespace Published2.SurfaceWord

open FreeGroup (of)
open Matrix Published2.SurfaceGroup

variable {g : ℕ}

/-- The column of a generator is the class of its image. -/
theorem symplecticRep_single (φ : stabilizer g) (x : Fin g ⊕ Fin g) :
    (symplecticRep g φ).1 *ᵥ Pi.single x 1 =
      (homologyClass ℤ g (PresentedGroup.mk _ (φ.1 (of x)))).toAdd :=
  mulVec_single_one _ x

/-- The matrix of a mapping class sends the class of a loop to the class of its image. -/
theorem symplecticRep_mulVec (φ : stabilizer g) (w : FreeGroup (Fin g ⊕ Fin g)) :
    (symplecticRep g φ).1 *ᵥ (homologyClass ℤ g (PresentedGroup.mk _ w)).toAdd =
      (homologyClass ℤ g (PresentedGroup.mk _ (φ.1 w))).toAdd :=
  homologyMatrix_mulVec ℤ (toClosed g φ).toMonoidHom _

/-- A mapping class acts trivially on homology if it fixes the classes of the generators. -/
theorem symplecticRep_eq_one {φ : stabilizer g}
    (h : ∀ x, homologyClass ℤ g (PresentedGroup.mk _ (φ.1 (of x))) =
      homologyClass ℤ g (PresentedGroup.of x)) : symplecticRep g φ = 1 := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun x => ?_)
  refine (symplecticRep_single φ x).trans ?_
  rw [h, homologyClass_of]
  exact (one_mulVec _).symm

/-- The twist about a curve round some handles acts trivially on homology. -/
theorem symplecticRep_boundingTwist {p k : ℕ} (h : p + k ≤ g) :
    symplecticRep g (boundingTwist h) = 1 := by
  refine symplecticRep_eq_one fun x => ?_
  let c : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (Fin g ⊕ Fin g → ℤ) :=
    (homologyClass ℤ g).comp (PresentedGroup.mk _)
  change c _ = c (of x)
  have hx (i : Fin g) (hi : ¬ (i.1 < p ∨ p + k ≤ i.1)) :
      ∃ j : Fin k, handles h (.inl j) = .inl i ∧ handles h (.inr j) = .inr i :=
    ⟨⟨i.1 - p, by omega⟩, congrArg Sum.inl (Fin.ext (Nat.add_sub_of_le (by omega))),
      congrArg Sum.inr (Fin.ext (Nat.add_sub_of_le (by omega)))⟩
  rcases x with i | i <;> by_cases hi : i.1 < p ∨ p + k ≤ i.1
  · rw [(boundingTwist_of_outside h hi).1]
  · obtain ⟨j, hj, -⟩ := hx i hi
    rw [← hj, boundingTwist_of, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  · rw [(boundingTwist_of_outside h hi).2]
  · obtain ⟨j, -, hj⟩ := hx i hi
    rw [← hj, boundingTwist_of, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

end Published2.SurfaceWord
