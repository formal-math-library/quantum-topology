/-
The Killing form on the Lie algebra of a torus.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.Legs
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.WeylGroup

/-!
# The Killing form of a torus

The Killing form of a group is nondegenerate on the Lie algebra of a torus with a root
decomposition, and invariant under the Weyl group.  So every character of the torus has a vector
that represents its differential.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.torusKilling φ`: the form.
* `FurtherTheory.GinzburgKazhdan.weightVector F m`: the vector of the character `m`.

## Main results

* `FurtherTheory.GinzburgKazhdan.torusKilling_separatingLeft`: it is nondegenerate.
* `FurtherTheory.GinzburgKazhdan.torusKilling_smul_smul`: it is invariant.
-/

noncomputable section

open HopfAlgebra Module LieAlgebra

universe u

namespace FurtherTheory.GinzburgKazhdan

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (φ : H →ₐc[k] AddMonoidAlgebra k X)

/-- The Killing form on the Lie algebra of a torus. -/
def torusKilling : LinearMap.BilinForm k (PointDerivation k (AddMonoidAlgebra k X)) :=
  (killingForm k (PointDerivation k H)).comp (PointDerivation.map φ).toLinearMap
    (PointDerivation.map φ).toLinearMap

/-- Its values. -/
theorem torusKilling_apply (x y : PointDerivation k (AddMonoidAlgebra k X)) :
    torusKilling φ x y = killingForm k _ (PointDerivation.map φ x) (PointDerivation.map φ y) := rfl

variable {φ}

/-- The Killing form is invariant under the Weyl group. -/
theorem torusKilling_smul_smul [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [Module.Free ℤ X] [Module.Finite ℤ X] (w : torusWeylGroup φ) (x y) :
    torusKilling φ (w • x) (w • y) = torusKilling φ x y := by
  obtain ⟨g, -, hg⟩ := exists_adjointRepresentation_of_mem_torusWeylGroup w.2
  have hg' (z) : PointDerivation.map φ (w • z) = _ := hg z
  rw [torusKilling_apply, hg', hg', killingForm_adjoint_apply, adjointRepresentation_inv_self,
    torusKilling_apply]

variable [CharZero k] [IsKilling k (PointDerivation k H)] {ι Y : Type*} [AddCommGroup Y]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R)

include F

/-- **The Killing form is nondegenerate on the torus.** -/
theorem torusKilling_separatingLeft : (torusKilling φ).SeparatingLeft := fun x hx ↦ by
  have h0 (i) : killingForm k _ (PointDerivation.map φ x) (F.rootVec i) = 0 := by
    have h := LieModule.traceForm_apply_lie_apply k (PointDerivation k H) (PointDerivation k H)
      (PointDerivation.map φ x) (PointDerivation.map φ (torusVector k X (corootMap k R i)))
      (F.rootVec i)
    obtain ⟨l, rfl⟩ := exists_torusVector_eq x
    rw [F.lie_map_rootVec, characterDifferential_root_coroot, map_smul, map_torusVector,
      map_torusVector, lie_torusLie_torusLie, map_zero, LinearMap.zero_apply, smul_eq_mul] at h
    rw [map_torusVector]
    exact (mul_eq_zero.1 h.symm).resolve_left two_ne_zero
  refine (injective_iff_map_eq_zero (PointDerivation.map φ)).1
    (map_injective_of_surjective F.surjective) x
    ((IsKilling.killingForm_nondegenerate k (PointDerivation k H)).1 _ fun z ↦ ?_)
  have hz : LinearMap.range (torusLieHom φ) ⊔ Submodule.span k (Set.range F.rootVec) ≤
      LinearMap.ker (killingForm k _ (PointDerivation.map φ x)) := by
    rw [range_torusLieHom]
    refine sup_le ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨y, rfl⟩
      exact hx y
    · rintro _ ⟨i, rfl⟩
      exact h0 i
  exact hz (F.span_eq_top ▸ Submodule.mem_top)

/-- Every linear form on the Lie algebra of the torus is represented by a vector. -/
theorem exists_torusKilling_eq [Module.Free ℤ X] [Module.Finite ℤ X]
    (l : Dual k (PointDerivation k (AddMonoidAlgebra k X))) : ∃ v, torusKilling φ v = l :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1
    (LinearMap.ker_eq_bot.1 ((torusKilling φ).separatingLeft_iff_ker_eq_bot.1
      (torusKilling_separatingLeft F))) l

/-- The vector that represents the differential of a character. -/
def weightVector [Module.Free ℤ X] [Module.Finite ℤ X] (m : X) :
    PointDerivation k (AddMonoidAlgebra k X) :=
  (exists_torusKilling_eq F (characterDifferential m)).choose

/-- It represents the differential. -/
@[simp]
theorem torusKilling_weightVector [Module.Free ℤ X] [Module.Finite ℤ X] (m : X) :
    torusKilling φ (weightVector F m) = characterDifferential m :=
  (exists_torusKilling_eq F (characterDifferential m)).choose_spec

end FurtherTheory.GinzburgKazhdan
