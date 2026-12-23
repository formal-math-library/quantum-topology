/-
Weight vectors of type 1 modules, and the symmetry of the form on weights.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.Restrict
import Canon.Lemmas.GarsideBaxter.Transfer.CartanPairing

/-!
# Weight vectors of type 1 modules

A type 1 module over the quantum loop algebra is the direct sum of its weight spaces, so a linear
map out of it is determined by the weight vectors, and any family of scalars on the weight spaces
comes from an operator.

## Main statements

* `QuantumAffine.weightPairing_comm`: the form on weights is symmetric.
* `QuantumAffine.TypeOneModule.hom_ext`: maps that agree on weight vectors are equal.
* `QuantumAffine.TypeOneModule.finsum_componentProjection_apply`: operators that are scalars on the
  weight spaces.
* `QuantumAffine.x_smul_mem_weightSpace_add`: the generators `x^±_{j,r}` shift weights by `±α_j`.
-/

open Module

namespace QuantumGroup.QuantumAffine

variable {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ}

/-- The form on weights is symmetric. -/
theorem weightPairing_comm [DecidableEq I] (y z : I → ℤ) :
    weightPairing C y z = weightPairing C z y := by
  let A : Matrix I I ℚ := C.cartan.map (Int.castRingHom ℚ)
  have hw : ∀ y z : I → ℤ, weightPairing C y z =
      ∑ i, (C.d i : ℚ) * A⁻¹.mulVec (fun l => (y l : ℚ)) i * (z i : ℚ) := fun _ _ => rfl
  by_cases hA : IsUnit A.det
  · have h : ∀ y z : I → ℤ, weightPairing C y z =
        ∑ i, ∑ j, (C.d i : ℚ) * A i j * (A⁻¹.mulVec (fun l => (y l : ℚ)) i *
          A⁻¹.mulVec (fun l => (z l : ℚ)) j) := fun y z => by
      refine (hw y z).trans (Finset.sum_congr rfl fun i _ => ?_)
      have hz : (z i : ℚ) = ∑ j, A i j * A⁻¹.mulVec (fun l => (z l : ℚ)) j := by
        change _ = A.mulVec (A⁻¹.mulVec fun l => (z l : ℚ)) i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
      rw [hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h, h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hs : (C.d j : ℚ) * A j i = C.d i * A i j := by
      simpa [A] using congrArg (Int.cast : ℤ → ℚ) (C.symm j i)
    rw [hs, mul_comm (A⁻¹.mulVec _ j)]
  · simp [hw, Matrix.nonsing_inv_apply_not_isUnit _ hA]

/-- The generators `x^±_{j,r}` shift weights by `±α_j`. -/
theorem x_smul_mem_weightSpace_add [DecidableEq I] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] {z : I → ℤ} {v : V}
    (hv : v ∈ weightSpace C q V z) (s : ℤˣ) (j : I) (r : ℤ) :
    x C q s j r • v ∈ weightSpace C q V (z + C.toWeight (Pi.single j (s : ℤ))) := by
  intro i
  rw [← mul_smul, k_mul_x, smul_assoc, mul_smul, hv i, smul_comm (x C q s j r), smul_smul,
    ← Units.val_mul, ← zpow_add, Pi.add_apply, C.toWeight_apply,
    Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same, add_comm]

namespace TypeOneModule

variable {W : TypeOneModule C q} {M : Type*} [AddCommGroup M] [Module ℂ M]

omit [Fintype I] in
/-- Linear maps that agree on the weight vectors of a type 1 module are equal. -/
theorem hom_ext {f g : W →ₗ[ℂ] M} (h : ∀ z, ∀ w ∈ weightSpace C q W z, f w = g w) : f = g :=
  LinearMap.eqLocus_eq_top.1 (top_le_iff.1 (W.typeOne.2 ▸ iSup_le h))

omit [Fintype I] in
/-- A sum of multiples of the projections to the weight spaces is a scalar on each weight vector. -/
theorem finsum_componentProjection_apply (hq : ¬ IsOfFinOrder q) (c : (I → ℤ) → ℂ) {z : I → ℤ}
    {w : W} (hw : w ∈ weightSpace C q W z) :
    (∑ᶠ x, c x • ((weightSpace C q W x).subtype ∘ₗ componentProjection (weightSpace C q W) x)) w =
      c z • w := by
  have hind : iSupIndep (weightSpace C q W) :=
    iSupIndep_weightSpace fun i h => hq (h.of_pow (C.d_pos i).ne')
  have hcompl : ∀ x, IsCompl (weightSpace C q W x) (⨆ j ≠ x, weightSpace C q W j) := fun x =>
    ⟨hind x, codisjoint_iff.2 ((iSup_split_single _ x).symm.trans W.typeOne.2)⟩
  have hfin : (Function.support fun x => c x • ((weightSpace C q W x).subtype ∘ₗ
      componentProjection (weightSpace C q W) x)).Finite := by
    refine (WellFoundedGT.finite_ne_bot_of_iSupIndep hind).subset fun x hx hbot => hx ?_
    refine LinearMap.ext fun u => ?_
    simp [(Submodule.eq_bot_iff _).1 hbot _ (componentProjection (weightSpace C q W) x u).2]
  rw [← LinearMap.applyₗ_apply_apply w, map_finsum _ hfin, finsum_eq_single _ z fun x hx => ?_]
  · rw [componentProjection, dif_pos (hcompl z)]
    exact congrArg (c z • ·) (congrArg Subtype.val (Submodule.projectionOnto_apply_left _ ⟨w, hw⟩))
  · rw [componentProjection, dif_pos (hcompl x), LinearMap.applyₗ_apply_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, (Submodule.projectionOnto_apply_eq_zero_iff _).2
        (Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hx.symm hw)), map_zero, smul_zero]

end TypeOneModule

end QuantumGroup.QuantumAffine
