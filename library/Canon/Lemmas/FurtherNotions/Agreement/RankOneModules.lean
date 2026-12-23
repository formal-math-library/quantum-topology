import Canon.Lemmas.FurtherNotions.RMatrixBraiding.CartanPart
import Canon.Lemmas.QuantumGroup.Sl2BraidingThree

/-!
# Small modules in rank one

Let `C` be a Cartan datum with one index and `d` its symmetrizer. The quantum group at `q = s ^ 2`
has a module with the basis `e₀`, `e₁`, where `K e₀ = q ^ d e₀`, `K e₁ = q ^ (-d) e₁`, `E e₁ = e₀`
and `F e₀ = e₁`.

## Main definitions

* `FurtherNotions.RankOne.V`, `FurtherNotions.RankOne.e`: the two-dimensional module and its basis vectors.

## Main results

* `FurtherNotions.RankOne.isInternal`, `FurtherNotions.isInternal_three`: this module and the module of
  dimension three of quantum `sl₂` are the direct sums of their weight spaces.
-/

namespace FurtherNotions

open QuantumGroup RMatrixBraiding

/-- The determinant of a Cartan matrix with one entry is `2`. -/
theorem index_unit (C : CartanDatum Unit) : C.index = 2 := by
  rw [CartanDatum.index, Matrix.det_unique]
  exact C.cartan_diag _

/-- The scaled form on the weights of a Cartan datum with one index. -/
theorem scaledWeightForm_unit (C : CartanDatum Unit) (x y : Unit → ℤ) :
    C.scaledWeightForm x y = C.d () * (x () * y ()) := by
  rw [CartanDatum.scaledWeightForm, Matrix.adjugate_subsingleton]
  simp [dotProduct, Matrix.mulVec]
  ring

/-- The determinant of a Cartan matrix with one entry is not zero. -/
theorem index_unit_ne_zero (C : CartanDatum Unit) : C.index ≠ 0 := by
  rw [index_unit]
  exact two_ne_zero

variable {k : Type*} [Field k]

namespace RankOne

open Sl2Weyl

variable (C : CartanDatum Unit) (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

include hs in
/-- `q ^ d - q ^ (-d)` is not zero. -/
theorem sub_inv_ne_zero :
    (((s ^ C.index) ^ C.d default : kˣ) : k) - ((((s ^ C.index) ^ C.d default)⁻¹ : kˣ) : k) ≠ 0 :=
  val_pow_sub_inv_ne_zero (index_pow_ne_one (index_unit_ne_zero C) hs) (C.d_pos _)

/-- The value of the weight with coordinate `1` on the simple root. -/
theorem weight_root : C.weight (fun _ => 1) ((RootDatum.rootLattice C).root default) =
    (C.d default : ℤ) * ((1 : ℕ) : ℤ) := by
  rw [LatticeDatum.rootLattice_root, CartanDatum.weight_single]
  simp

/-- The two-dimensional module. -/
abbrev V : Type _ :=
  WeylModule (s ^ C.index) (RootDatum.rootLattice C) (C.weight fun _ => 1) 1
    (sub_inv_ne_zero C s hs) (weight_root C)

/-- The basis vectors `e₀` and `e₁` of the two-dimensional module. -/
noncomputable def e (j : Fin 2) : V C s hs := basisVec _ _ _ _ _ _ j

/-- The basis `e₀`, `e₁` of the two-dimensional module. -/
noncomputable def basis : Module.Basis (Fin 2) k (V C s hs) :=
  (Pi.basisFun k (Fin 2)).map (RepModule.of _)

/-- The vectors of the basis are `e₀` and `e₁`. -/
theorem basis_apply (j : Fin 2) : basis C s hs j = e C s hs j := by
  simp [basis, e, basisVec]

/-- The vector `e₀` has the weight with coordinate `1`. -/
theorem e_zero_mem : e C s hs 0 ∈ vectors C s (V C s hs) fun _ => 1 := fun μ => by
  rw [e, K_smul_basisVec]
  simp

/-- The vector `e₁` has the weight with coordinate `-1`. -/
theorem e_one_mem : e C s hs 1 ∈ vectors C s (V C s hs) fun _ => -1 := by
  rw [vectors, mem_weightSpace_rootLattice_iff]
  intro i
  rw [e, K_smul_basisVec, CartanDatum.weight_single, CartanDatum.weight_single]
  congr 3
  simp [RootDatum.rootLattice, C.cartan_diag]
  ring

/-- The two-dimensional module is the direct sum of its weight spaces. -/
theorem isInternal : DirectSum.IsInternal (vectors C s (V C s hs)) := by
  refine isInternal_vectors (index_unit_ne_zero C) hs (top_le_iff.1 ?_)
  rw [← (basis C s hs).span_eq, Submodule.span_le, Set.range_subset_iff, Fin.forall_fin_two,
    basis_apply, basis_apply]
  exact ⟨Submodule.mem_iSup_of_mem _ (e_zero_mem C s hs),
    Submodule.mem_iSup_of_mem _ (e_one_mem C s hs)⟩

variable {C s hs}

/-- `E e₀ = 0`. -/
theorem E_smul_e_zero :
    Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () • e C s hs 0 = 0 :=
  E_smul_basisVec_zero ()

/-- `E e₁ = e₀`. -/
theorem E_smul_e_one :
    Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () • e C s hs 1 = e C s hs 0 := by
  refine (E_smul_basisVec_succ () 0 (by norm_num)).trans ?_
  rw [show ((1 - 0 : ℕ) : ℤ) = 1 by norm_num, qInt_one, one_smul]
  rfl

/-- `F e₀ = e₁`. -/
theorem F_smul_e_zero :
    Uq.F k (s ^ C.index) (RootDatum.rootLattice C) () • e C s hs 0 = e C s hs 1 := by
  refine (F_smul_basisVec () 0 (by norm_num)).trans ?_
  rw [show ((0 + 1 : ℕ) : ℤ) = 1 by norm_num, qInt_one, one_smul]
  rfl

/-- `F e₁ = 0`. -/
theorem F_smul_e_one :
    Uq.F k (s ^ C.index) (RootDatum.rootLattice C) () • e C s hs 1 = 0 :=
  F_smul_basisVec_last ()

end RankOne

open Sl2Braiding (datum)
open Sl2BraidingThree

/-- The three-dimensional module of quantum `sl₂` is the direct sum of its weight spaces. -/
theorem isInternal_three (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) :
    DirectSum.IsInternal (vectors datum s (V s hs)) := by
  refine isInternal_vectors (index_unit_ne_zero _) hs (top_le_iff.1 fun v _ => ?_)
  obtain ⟨a, b, c, rfl⟩ := exists_eq_smul_add s hs v
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ a (Submodule.mem_iSup_of_mem (fun _ => 2) (e_zero_mem_weightSpace s hs)))
    (Submodule.smul_mem _ b (Submodule.mem_iSup_of_mem (fun _ => 0) (e_one_mem_weightSpace s hs))))
    (Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem (fun _ => -2) (e_two_mem_weightSpace s hs)))

end FurtherNotions
