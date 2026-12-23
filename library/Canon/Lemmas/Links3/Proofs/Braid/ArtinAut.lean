import Canon.Braid.ArtinEndomorphism
import Canon.Other.Proofs.Lemmas.Braid.Artin.Action

/-!
# Artin's automorphism and Artin's endomorphism

`Canon.BraidGroup.artinAut i`, from which the action of the braid group on a free group is built,
is an automorphism of the free group of rank `n`. Its underlying endomorphism is the official
`Braid.artinEndomorphism i`.

## Main results

* `Published3.Links.artinAut_eq_artinEndomorphism`: the two endomorphisms are equal.
-/

namespace Published3.Links

variable {n : ℕ}

/-- The automorphism `Canon.BraidGroup.artinAut i` is the endomorphism `Braid.artinEndomorphism i`
of the free group of rank `n`. -/
theorem artinAut_eq_artinEndomorphism (i : Fin (n - 1)) :
    (Canon.BraidGroup.artinAut i).toMonoidHom = Braid.artinEndomorphism i :=
  FreeGroup.ext_hom _ _ fun c => by
    have h : Canon.BraidGroup.artinImage i c = Braid.artinEndomorphism i (FreeGroup.of c) := by
      simp only [Braid.artinEndomorphism, FreeGroup.artinHom, FreeGroup.artinFun,
        Canon.BraidGroup.artinImage, Canon.BraidGroup.left, Canon.BraidGroup.right,
        FreeGroup.lift_apply_of]
      congr
    exact (Canon.BraidGroup.artinAut_of i c).trans h

end Published3.Links
