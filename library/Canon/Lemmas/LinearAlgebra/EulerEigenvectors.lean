import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Coordinates on modules spanned by eigenvectors of the Euler operator

Let `x` and `d` be operators with `d x = x d + 1`, such as a coordinate and its derivative.  If
eigenvectors of `N x d` span a module and neither `0` nor `-N` is an eigenvalue, then `x` acts
bijectively.
-/

/-- **A coordinate acts bijectively** on a module that is spanned by eigenvectors of a multiple of
its Euler operator, if two eigenvalues do not occur. -/
theorem bijective_smul_of_eigenvectors {k D M : Type*} [Field k] [CharZero k] [Ring D] [Algebra k D]
    [AddCommGroup M] [Module D M] {x d : D} (hx : d * x = x * d + 1) {N : ℤ} {S : Set ℤ}
    (h0 : 0 ∉ S) (hN : -N ∉ S)
    (hS : AddSubgroup.closure {m : M | ∃ ν ∈ S, N • x • d • m = ν • m} = ⊤) :
    Function.Bijective fun m : M => x • m := by
  let := Module.compHom M (algebraMap k D)
  have : IsScalarTower k D M := .of_algebraMap_smul fun _ _ => rfl
  refine ⟨(injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom M x)).2 fun m hm => ?_,
    fun m => ?_⟩
  · let T : Module.End k M := N • Algebra.lsmul k k M (x * d)
    have hT (m : M) (ν : ℤ) : m ∈ T.eigenspace (ν : k) ↔ N • x • d • m = ν • m := by
      rw [Module.End.mem_eigenspace_iff, Int.cast_smul_eq_zsmul, ← mul_smul x]
      rfl
    have h1 : m ∈ T.eigenspace ((-N : ℤ) : k) := by
      have h : (x * d) • m = -m := by
        rw [eq_neg_iff_add_eq_zero]
        nth_rw 2 [← one_smul D m]
        rw [← add_smul, ← hx, mul_smul]
        exact (congrArg (d • ·) hm).trans (smul_zero d)
      rw [hT, ← mul_smul, h, smul_neg, neg_smul]
    have h2 : m ∈ ⨆ (j : k) (_ : j ≠ ((-N : ℤ) : k)), T.eigenspace j := by
      have h := hS.ge (AddSubgroup.mem_top m)
      refine (AddSubgroup.closure_le (⨆ (j : k) (_ : j ≠ ((-N : ℤ) : k)),
        T.eigenspace j).toAddSubgroup).2 ?_ h
      rintro y ⟨ν, hν, hy⟩
      exact Submodule.mem_iSup_of_mem (ν : k) (Submodule.mem_iSup_of_mem
        (fun h => hN (Int.cast_injective h ▸ hν)) ((hT y ν).2 hy))
    exact (Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep _)) m h1 h2
  · suffices h : (DistribSMul.toAddMonoidHom M x).range = ⊤ from h.ge (AddSubgroup.mem_top m)
    rw [← top_le_iff, ← hS, AddSubgroup.closure_le]
    rintro m ⟨ν, hν, h⟩
    have hν' : (ν : k) ≠ 0 := Int.cast_ne_zero.2 fun h => h0 (h ▸ hν)
    refine ⟨(ν : k)⁻¹ • N • d • m, ?_⟩
    change x • (ν : k)⁻¹ • N • d • m = m
    rw [smul_comm x, smul_comm x, h, ← Int.cast_smul_eq_zsmul k, inv_smul_smul₀ hν']
