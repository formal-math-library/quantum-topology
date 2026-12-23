import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Data.Real.Basic

/-!
# The lattice of integral homomorphisms

For a finitely generated abelian group `H` the homomorphisms to `ℤ` form a full lattice among
those to `ℝ`, and every homomorphism `Hom(H, ℤ) → ℤ` is the evaluation at an element of `H`.

## Main results

* `AddMonoidHom.exists_eq_eval`: evaluation `H → Hom(Hom(H, ℤ), ℤ)` is onto.
* `AddMonoidHom.exists_basis_realPart`: a real basis of `Hom(H, ℝ)` whose integral span is
  `Hom(H, ℤ)`.
-/

namespace AddMonoidHom

variable (H : Type*) [AddCommGroup H] [AddGroup.FG H]

/-- A finitely generated abelian group has finitely many elements `h i` and integral homomorphisms
`e i`, dual to one another, through which all homomorphisms to a torsion-free group factor. -/
theorem exists_dual_family :
    ∃ (n : ℕ) (h : Fin n → H) (e : Fin n → (H →+ ℤ)),
      (∀ i j, e i (h j) = if i = j then 1 else 0) ∧
        ∀ (R : Type) [AddCommGroup R] [IsAddTorsionFree R] (f : H →+ R) (x : H),
          f x = ∑ i, e i x • f (h i) := by
  classical
  have : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.2 inferInstance
  have : Module.Free ℤ (H ⧸ Submodule.torsion ℤ H) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ (H ⧸ Submodule.torsion ℤ H)
  choose h hh using fun i ↦ Submodule.mkQ_surjective (Submodule.torsion ℤ H) (b i)
  refine ⟨_, h, fun i ↦ ((b.coord i).comp (Submodule.torsion ℤ H).mkQ).toAddMonoidHom,
    fun i j ↦ ?_, fun R _ _ f x ↦ ?_⟩
  · simp [hh, Finsupp.single_apply, eq_comm]
  · have hzero : Submodule.torsion ℤ H ≤ LinearMap.ker f.toIntLinearMap := by
      rintro y ⟨a, ha⟩
      have h' : (a : ℤ) • f y = 0 := by
        rw [← map_zsmul, show (a : ℤ) • y = 0 from ha, map_zero]
      exact (smul_eq_zero.1 h').resolve_left (nonZeroDivisors.coe_ne_zero a)
    let g := (Submodule.torsion ℤ H).liftQ f.toIntLinearMap hzero
    calc f x = g ((Submodule.torsion ℤ H).mkQ x) := rfl
      _ = g (∑ i, b.repr ((Submodule.torsion ℤ H).mkQ x) i • b i) := by rw [b.sum_repr]
      _ = ∑ i, b.repr ((Submodule.torsion ℤ H).mkQ x) i • f (h i) := by
        simp only [map_sum, map_smul, ← hh]
        rfl

/-- Every homomorphism `Hom(H, ℤ) → ℤ` of a finitely generated abelian group is the evaluation at
an element. -/
theorem exists_eq_eval (F : (H →+ ℤ) →+ ℤ) : ∃ x : H, ∀ φ : H →+ ℤ, F φ = φ x := by
  obtain ⟨n, h, e, -, hf⟩ := exists_dual_family H
  refine ⟨∑ i, F (e i) • h i, fun φ ↦ ?_⟩
  have hφ : φ = ∑ i, φ (h i) • e i := by
    ext x
    rw [hf ℤ φ x, AddMonoidHom.finsetSum_apply]
    simp only [AddMonoidHom.smul_apply, smul_eq_mul, mul_comm]
  conv_lhs => rw [hφ]
  simp only [map_sum, map_zsmul, smul_eq_mul, mul_comm]

/-- The group of integral homomorphisms of a finitely generated abelian group is finitely
generated. -/
theorem fg_int : AddGroup.FG (H →+ ℤ) := by
  classical
  obtain ⟨n, h, e, -, hf⟩ := exists_dual_family H
  refine AddGroup.fg_def.2 ⟨Finset.univ.image e, eq_top_iff.2 fun φ _ ↦ ?_⟩
  have hφ : φ = ∑ i, φ (h i) • e i := by
    ext x
    rw [hf ℤ φ x, AddMonoidHom.finsetSum_apply]
    simp only [AddMonoidHom.smul_apply, smul_eq_mul, mul_comm]
  rw [hφ]
  exact AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.zsmul_mem _
    (AddSubgroup.subset_closure (by simp)) _

/-- The integral homomorphisms form a full lattice in the real vector space of real ones. -/
theorem exists_basis_realPart :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ (H →+ ℝ)),
      Set.range (fun φ : H →+ ℤ ↦ (Int.castAddHom ℝ).comp φ) =
        (Submodule.span ℤ (Set.range b) : Set (H →+ ℝ)) := by
  classical
  obtain ⟨n, h, e, he, hf⟩ := exists_dual_family H
  let Φ : (H →+ ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f i ↦ f (h i)
      map_add' := fun f g ↦ rfl
      map_smul' := fun r f ↦ rfl
      invFun := fun c ↦ ∑ i, c i • (Int.castAddHom ℝ).comp (e i)
      left_inv := fun f ↦ by
        ext x
        rw [AddMonoidHom.finsetSum_apply, hf ℝ f x]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [mul_comm]
      right_inv := fun c ↦ by
        ext j
        simp [AddMonoidHom.finsetSum_apply, he] }
  have hb : ∀ i, (Module.Basis.ofEquivFun Φ) i = (Int.castAddHom ℝ).comp (e i) := fun i ↦ by
    rw [Module.Basis.coe_ofEquivFun]
    apply Φ.injective
    rw [Φ.apply_symm_apply]
    ext j
    simp [Φ, he, Pi.single_apply, eq_comm]
  refine ⟨n, Module.Basis.ofEquivFun Φ, Set.ext fun f ↦ ⟨?_, fun hfm ↦ ?_⟩⟩
  · rintro ⟨φ, rfl⟩
    have hφ : (Int.castAddHom ℝ).comp φ = ∑ i, φ (h i) • (Module.Basis.ofEquivFun Φ) i := by
      ext x
      simp only [hb, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
        AddMonoidHom.comp_apply, Int.coe_castAddHom, zsmul_eq_mul]
      rw [hf ℤ φ x]
      push_cast [smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    change (Int.castAddHom ℝ).comp φ ∈ _
    rw [hφ]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hfm
    exact ⟨∑ i, c i • e i, by ext x; simp [hb, AddMonoidHom.finsetSum_apply]⟩

end AddMonoidHom
