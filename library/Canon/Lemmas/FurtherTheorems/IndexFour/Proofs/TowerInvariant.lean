import Canon.Lemmas.VonNeumann.TraceStarEquiv
import Canon.Subfactor.Witnesses.DualStandardInvariant
import Canon.Subfactor.Witnesses.StandardInvariantExistence

/-!
# Standard invariants from towers of star-algebras

An algebraic tower of basic constructions whose first two levels are the algebras of an inclusion of
factors of type II₁ is a Jones tower of it, since its trace is the only one. Two inclusions with
towers that have isomorphic lattices have isomorphic standard invariants.

## Main results

* `FurtherTheorems.IndexFour.isJonesTower_of_starAlgEquiv`
* `FurtherTheorems.IndexFour.haveIsomorphicStandardInvariants_of_lattice`
-/

universe u v

open Subfactor
open VonNeumannAlgebra (jonesIndex)
open scoped ComplexOrder

namespace FurtherTheorems.IndexFour

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- An algebraic tower with the first two levels of an inclusion is a Jones tower of it. -/
theorem isJonesTower_of_starAlgEquiv {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hidx : jonesIndex N M ≠ ⊤)
    (ha : IsAlgebraicJonesTower T e tr) (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1)
    (hι : ∀ x : M.toStarSubalgebra, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N) :
    IsJonesTower N M T e tr := by
  refine isJonesTower_of_isAlgebraicJonesTower hN hM hNM hidx ha ⟨ι, hι, fun τ hτ x => ?_⟩
  have h := hτ.eq_smul_of_star_mul_self_nonneg hM.1
    { toFun := fun x => tr (ι x)
      map_add' := fun x y => by rw [map_add, AddMemClass.coe_add, map_add]
      map_smul' := fun c x => by rw [map_smul, SetLike.val_smul, map_smul, RingHom.id_apply] }
    (fun x y => ?_) (fun x => ?_) x
  · show tr (ι x) = τ x
    have h' : tr (ι x) = tr (ι 1) * τ x := h
    rw [h', map_one, OneMemClass.coe_one, ha.tr_one, one_mul]
  · show tr (ι (x * y)) = tr (ι (y * x))
    rw [map_mul, map_mul, MulMemClass.coe_mul, MulMemClass.coe_mul,
      ha.tr_mul_comm 1 _ (ι x).2 _ (ι y).2]
  · show 0 ≤ tr (ι (star x * x))
    rw [map_mul, map_star, MulMemClass.coe_mul, StarMemClass.coe_star]
    by_cases hx : (ι x : B) = 0
    · rw [hx, mul_zero, map_zero]
    · obtain ⟨r, hr, h⟩ := ha.tr_star_mul_self_pos 1 _ (ι x).2 hx
      rw [h]
      exact_mod_cast hr.le

/-- Inclusions whose towers have isomorphic lattices have isomorphic standard invariants. -/
theorem haveIsomorphicStandardInvariants_of_lattice {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P Q : VonNeumannAlgebra K} {B : Type u} [Ring B]
    [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ} {B' : Type v} [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
    {T' : ℕ → StarSubalgebra ℂ B'} {e' : ℕ → B'} {tr' : B' →ₗ[ℂ] ℂ} (hJ : IsJonesTower N M T e tr)
    (hJ' : IsJonesTower P Q T' e' tr')
    (h : (Tower.lattice hJ).Isomorphic (Tower.lattice hJ')) :
    HaveIsomorphicStandardInvariants N M P Q := by
  obtain ⟨𝔄, _, _, _, _, G₁, hG₁, hiso₁⟩ := StandardInvariantSanity.exists_isStandardInvariant_type
    (isStandardInvariant_towerLattice.{u, u} hJ)
  obtain ⟨𝔅, _, _, _, _, G₂, hG₂, hiso₂⟩ := StandardInvariantSanity.exists_isStandardInvariant_type
    (isStandardInvariant_towerLattice.{v, v} hJ')
  exact ⟨𝔄, 𝔅, _, _, _, _, _, _, _, _, G₁, G₂, hG₁, hG₂, hiso₁.symm.trans (h.trans hiso₂)⟩

end FurtherTheorems.IndexFour
