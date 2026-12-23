import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Homology
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Checking products on reduced words

The image of a word under a product of automorphisms is found by substituting, factor by factor
from the right, the reduced images of the generators and reducing.  So an identity between two
products of given elements in a fixed genus is a finite computation.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel.prod_eq_prod`: equal computed
  images give equal products. -/

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut)

variable {g : ℕ}

/-- The reduced image of a word under one element. -/
def substWord (φ : wordStabilizer g) (w : List ((Fin g ⊕ Fin g) × Bool)) :
    List ((Fin g ⊕ Fin g) × Bool) :=
  FreeGroup.reduce (w.flatMap fun p => cond p.2 ((φ : Aut g) (FreeGroup.of p.1)).toWord
    (FreeGroup.invRev ((φ : Aut g) (FreeGroup.of p.1)).toWord))

/-- The computed image of a word represents its image. -/
theorem mk_substWord (φ : wordStabilizer g) (w : List ((Fin g ⊕ Fin g) × Bool)) :
    FreeGroup.mk (substWord φ w) = (φ : Aut g) (FreeGroup.mk w) := by
  rw [substWord, FreeGroup.reduce.self]
  induction w with
  | nil => exact (map_one (φ : Aut g)).symm
  | cons p w ih =>
    rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih,
      show FreeGroup.mk (p :: w) = FreeGroup.mk [p] * FreeGroup.mk w from rfl, map_mul]
    congr 1
    obtain ⟨a, b⟩ := p
    cases b
    · rw [show FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ from rfl, map_inv]
      show FreeGroup.mk (FreeGroup.invRev _) = _
      rw [← FreeGroup.inv_mk, FreeGroup.mk_toWord]
    · exact FreeGroup.mk_toWord

/-- The computed image of a generator under the product of a list. -/
def imageWord (l : List (wordStabilizer g)) (a : Fin g ⊕ Fin g) :
    List ((Fin g ⊕ Fin g) × Bool) :=
  l.foldr substWord [(a, true)]

/-- The computed image represents the image under the product. -/
theorem mk_imageWord (l : List (wordStabilizer g)) (a : Fin g ⊕ Fin g) :
    FreeGroup.mk (imageWord l a) = ((l.prod : wordStabilizer g) : Aut g) (FreeGroup.of a) := by
  induction l with
  | nil => rfl
  | cons φ l ih =>
    rw [imageWord, List.foldr_cons, mk_substWord, ← imageWord, ih, List.prod_cons,
      Subgroup.coe_mul, MulAut.mul_apply]

/-- **Products with equal computed images are equal.** -/
theorem prod_eq_prod {l r : List (wordStabilizer g)}
    (h : ∀ a, imageWord l a = imageWord r a) : l.prod = r.prod := by
  refine Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom ((l.prod : wordStabilizer g) : Aut g).toMonoidHom
      ((r.prod : wordStabilizer g) : Aut g).toMonoidHom fun a => ?_) x)
  show ((l.prod : wordStabilizer g) : Aut g) (FreeGroup.of a) =
    ((r.prod : wordStabilizer g) : Aut g) (FreeGroup.of a)
  rw [← mk_imageWord, ← mk_imageWord, h]

end FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel
