import Canon.Lemmas.Links2.SurfaceWord.Twists
import Canon.Lemmas.Surface.SurfaceGroupInvolved.Prym

/-!
# Shears of the last handle

The shears of the proofs are automorphisms of the group of the closed surface.  They come from Dehn
twists of the surface with one boundary circle.

## Main results

* `Published2.Links.SurfaceWord.shearA_eq`, `Published2.Links.SurfaceWord.shearB_eq`
-/

open Surface.surfaceGroup Published2.SurfaceWord

namespace Published2.Links.SurfaceWord

variable {m : ℕ}

private theorem toClosed_genA (φ : stabilizer (m + 1)) (i : Fin (m + 1)) :
    toClosed (m + 1) φ (genA i) = PresentedGroup.mk _ (φ.1 (a i)) :=
  rfl

private theorem toClosed_genB (φ : stabilizer (m + 1)) (i : Fin (m + 1)) :
    toClosed (m + 1) φ (genB i) = PresentedGroup.mk _ (φ.1 (b i)) :=
  rfl

/-- **The shear `A ↦ A B` of the last handle is the twist** about the second curve of this
handle. -/
theorem shearA_eq : shearA = toClosed (m + 1) (twist (Fin.last m)) := by
  refine MulEquiv.toMonoidHom_injective (hom_ext (fun i => ?_) fun i => ?_)
  · refine Eq.trans ?_ (toClosed_genA _ i).symm
    rw [twist_a]
    by_cases h : i = Fin.last m
    · simp [shearA, shearAHom, h]
      rfl
    · simp [shearA, shearAHom, h]
      rfl
  · refine Eq.trans ?_ (toClosed_genB _ i).symm
    rw [twist_b]
    simp [shearA, shearAHom]
    rfl

/-- **The shear `B ↦ B A` of the last handle is the inverse of the twist** about the first curve
of this handle. -/
theorem shearB_eq : shearB = (toClosed (m + 1) (twistA (Fin.last m)))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (MulEquiv.toMonoidHom_injective
    (hom_ext (fun i => ?_) fun i => ?_))
  · change shearB (toClosed (m + 1) (twistA (Fin.last m)) (genA i)) = genA i
    rw [toClosed_genA, twistA_a]
    refine Eq.trans (b := shearB (genA i)) rfl ?_
    simp [shearB, shearBHom]
  · change shearB (toClosed (m + 1) (twistA (Fin.last m)) (genB i)) = genB i
    rw [toClosed_genB, twistA_b]
    by_cases h : i = Fin.last m
    · rw [if_pos h]
      refine Eq.trans (b := shearB (genB i * (genA i)⁻¹)) rfl ?_
      simp [shearB, shearBHom, h]
    · rw [if_neg h]
      refine Eq.trans (b := shearB (genB i)) rfl ?_
      simp [shearB, shearBHom, h]

end Published2.Links.SurfaceWord
