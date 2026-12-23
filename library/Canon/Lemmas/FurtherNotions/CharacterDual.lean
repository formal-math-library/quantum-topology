import Canon.ClassicalLanglands.Representation.Character
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonFrame
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedTorsor
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The line of the opposite of a character

For a torsor of a split torus the line of the opposite of a character is the dual of its line.

## Main results

* `AlgebraicGeometry.SchemeTorsor.nonempty_character_neg_iso`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct ClassicalLanglands

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {X : Type u} [AddCommGroup X] {Y : Over (Spec (CommRingCat.of k))}

/-- The line of `-χ` is the dual of the line of `χ`. -/
theorem nonempty_character_neg_iso
    (F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver
      (Spec (CommRingCat.of k))) Y) (χ : X) :
    Nonempty (F.associatedBundle (FDComod.character k (-χ)) ≅
      Scheme.Modules.dual (F.associatedBundle (FDComod.character k χ))) := by
  have hB (v' v : k) : SquareRoot.pairTensor (LinearMap.mul k k) (AddMonoidAlgebra k X)
      (AddMonoidAlgebra.single (-χ) 1 ⊗ₜ[k] v') (AddMonoidAlgebra.single χ 1 ⊗ₜ[k] v) =
        algebraMap k (AddMonoidAlgebra k X) (v' * v) := by
    rw [SquareRoot.pairTensor_tmul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
    exact one_mul _
  have hperf : Function.Bijective (LinearMap.mul k k) :=
    ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
      fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
  exact ⟨@asIso _ _ _ _ _ (F.isTorsorAction.isIso_toDual (V := FDComod.character k χ)
    (V' := FDComod.character k (-χ)) (LinearMap.mul k k) hB hperf)⟩

end AlgebraicGeometry.SchemeTorsor

end
