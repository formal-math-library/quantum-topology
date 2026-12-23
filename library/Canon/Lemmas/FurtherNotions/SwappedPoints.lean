import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# A scheme with an automorphism

Two copies of `Spec ℤ` are exchanged by an automorphism over `Spec ℤ` that is not the identity.
-/

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FurtherNotions.SwappedPoints

/-- Two copies of `Spec ℤ`. -/
def twoCopies : Over (Spec (CommRingCat.of ℤ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (ℤ × ℤ))))

/-- The exchange of the copies. -/
def swap : twoCopies ⟶ twoCopies :=
  Over.homMk (Spec.map (CommRingCat.ofHom (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom))
    ((Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _))))

/-- The exchange is not the identity. -/
theorem swap_ne_id : swap ≠ 𝟙 twoCopies := fun h => by
  have h₁ : Spec.map (CommRingCat.ofHom (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom) =
      Spec.map (𝟙 _) := (congrArg Over.Hom.left h).trans (Spec.map_id _).symm
  have h₂ := congrArg (fun f : CommRingCat.of (ℤ × ℤ) ⟶ CommRingCat.of (ℤ × ℤ) =>
    (f.hom (1, 0)).1) (Spec.map_injective h₁)
  exact zero_ne_one h₂

end FurtherNotions.SwappedPoints

end
