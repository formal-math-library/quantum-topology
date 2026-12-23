/-
The mirror image of braids: the homomorphism of the proofs is the official automorphism.
-/
import Canon.Lemmas.Braid.MirrorHom
import Canon.Published3.Braid.Mirror

/-!
# The mirror image of braids

The proofs use the mirror image of braids as a homomorphism, `Braid.BraidGroup.mirror`.  It is the
official automorphism of the braid group, `Published3.Braid.mirror`.
-/

namespace Published3.Links.MirrorAutomorphism

/-- The two mirror images agree, for every number of strands. -/
theorem toMonoidHom_mirror (n : ℕ) :
    (Published3.Braid.mirror n).toMonoidHom = _root_.Braid.BraidGroup.mirror n :=
  rfl

end Published3.Links.MirrorAutomorphism
