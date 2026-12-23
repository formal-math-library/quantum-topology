/-
Absolutely irreducible representations span the matrix algebra.
-/
import Canon.Goldman.AbsolutelyIrreducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# The criterion of Burnside

A representation by matrices over `K = ℝ` or `ℂ` is absolutely irreducible exactly when the size
is positive and its values span all matrices over `K`.

## Main results

* `Representation.IsIrreducible.span_range_eq_top`: over an algebraically closed field the values
  of an irreducible representation of finite dimension span all endomorphisms.
* `Goldman.isAbsolutelyIrreducible_iff_span`: the criterion.
-/

open scoped MonoidAlgebra

noncomputable section

namespace Representation

/-- **Burnside's theorem**: the values of an irreducible finite-dimensional representation over
an algebraically closed field span the endomorphisms. -/
theorem IsIrreducible.span_range_eq_top {k G V : Type*} [Field k] [IsAlgClosed k] [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k G V}
    (hρ : IsIrreducible ρ) : Submodule.span k (Set.range ρ) = ⊤ := by
  have : IsSimpleModule k[G] ρ.asModule :=
    (irreducible_iff_isSimpleModule_asModule ρ).1 hρ
  let e : ρ.asModule ≃ₗ[k] V := ρ.asModuleEquiv
  have : FiniteDimensional k ρ.asModule := e.symm.finiteDimensional
  have : Module.Finite (Module.End k[G] ρ.asModule) ρ.asModule :=
    Module.Finite.of_restrictScalars_finite k _ _
  rw [eq_top_iff]
  rintro f -
  have hcomm : ∀ (g : Module.End k[G] ρ.asModule) (v : ρ.asModule),
      ∃ a : k, g v = a • v := fun g v => by
    obtain ⟨a, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).surjective g
    exact ⟨a, rfl⟩
  let F : Module.End (Module.End k[G] ρ.asModule) ρ.asModule :=
    { toFun := fun v => e.symm (f (e v))
      map_add' := fun v w => by simp
      map_smul' := fun g v => by
        obtain ⟨a, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).surjective g
        show e.symm (f (e (a • v))) = a • e.symm (f (e v))
        simp }
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective F
  have hf : f = ρ.asAlgebraHom r := LinearMap.ext fun v => by
    have h := LinearMap.congr_fun hr (e.symm v)
    have h' := congrArg e h
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply] at h'
    rw [← h']
    exact (asModuleEquiv_map_smul ρ r (e.symm v)).trans (by rw [show ρ.asModuleEquiv (e.symm v) = v
      from e.apply_symm_apply v])
  rw [hf, asAlgebraHom_def, MonoidAlgebra.lift_apply]
  exact Submodule.sum_mem _ fun g _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

end Representation

namespace Goldman

variable {π K : Type*} [Monoid π] [RCLike K] {n : ℕ}

/-- The real or complex numbers are embedded injectively. -/
theorem complexEmbedding_injective : Function.Injective (complexEmbedding K) :=
  (complexEmbedding K).injective

/-- The complex action is by the matrices with the entries read in `ℂ`. -/
theorem complexAction_eq (φ : π →* (Matrix (Fin n) (Fin n) K)ˣ) (γ : π) :
    complexAction φ γ =
      Matrix.toLinAlgEquiv' ((φ γ : Matrix (Fin n) (Fin n) K).map (complexEmbedding K)) :=
  rfl

/-- The values of an absolutely irreducible representation span all matrices. -/
theorem IsAbsolutelyIrreducible.span_eq_top {φ : π →* (Matrix (Fin n) (Fin n) K)ˣ}
    (hφ : IsAbsolutelyIrreducible φ) :
    Submodule.span K (Set.range fun γ => (φ γ : Matrix (Fin n) (Fin n) K)) = ⊤ := by
  have h := Representation.IsIrreducible.span_range_eq_top (ρ := complexAction φ) hφ
  by_contra hne
  obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
    inferInstance
  set ι := complexEmbedding K
  let F : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    ∑ i, ∑ j, ι (f (Matrix.single i j 1)) • Matrix.entryLinearMap ℂ ℂ i j
  have hF : ∀ A : Matrix (Fin n) (Fin n) K, F (A.map ι) = ι (f A) := fun A => by
    conv_rhs => rw [Matrix.matrix_eq_sum_single A]
    simp only [F, map_sum, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.entryLinearMap_apply,
      Matrix.map_apply, smul_eq_mul, ← map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : K) by simp, map_smul,
      smul_eq_mul, mul_comm]
  have hvan : F.comp (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).symm.toLinearMap = 0 := by
    refine LinearMap.ext_on_range h fun γ => ?_
    rw [LinearMap.comp_apply, complexAction_eq, LinearMap.zero_apply]
    show F ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).symm (Matrix.toLinAlgEquiv' _)) = 0
    rw [AlgEquiv.symm_apply_apply, hF]
    have hγ : f (φ γ : Matrix (Fin n) (Fin n) K) = 0 :=
      (Submodule.mem_bot K).1 (hker ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨γ, rfl⟩))
    rw [hγ, map_zero]
  refine hf (LinearMap.ext fun A => ?_)
  have h1 := LinearMap.congr_fun hvan (Matrix.toLinAlgEquiv' (A.map ι))
  rw [LinearMap.comp_apply] at h1
  change F ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).symm (Matrix.toLinAlgEquiv' _)) = 0 at h1
  rw [AlgEquiv.symm_apply_apply, hF] at h1
  exact complexEmbedding_injective (h1.trans (map_zero ι).symm)

/-- The criterion of Burnside for absolute irreducibility. -/
theorem isAbsolutelyIrreducible_iff_span (φ : π →* (Matrix (Fin n) (Fin n) K)ˣ) :
    IsAbsolutelyIrreducible φ ↔
      0 < n ∧ Submodule.span K (Set.range fun γ => (φ γ : Matrix (Fin n) (Fin n) K)) = ⊤ := by
  refine ⟨fun h => ⟨?_, h.span_eq_top⟩, fun ⟨hn, hspan⟩ => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨a, b, hab⟩ := (show IsSimpleOrder (Subrepresentation (complexAction φ)) from h)
        |>.exists_pair_ne
      exact absurd (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)) hab
    · exact hn
  · have hmem : ∀ (U : Subrepresentation (complexAction φ)) (A : Matrix (Fin n) (Fin n) K),
        ∀ v ∈ U.toSubmodule, (A.map (complexEmbedding K)).mulVec v ∈ U.toSubmodule := by
      intro U A v hv
      have hA : A ∈ Submodule.span K
          (Set.range fun γ => (φ γ : Matrix (Fin n) (Fin n) K)) := hspan ▸ Submodule.mem_top
      induction hA using Submodule.span_induction with
      | mem B hB =>
        obtain ⟨γ, rfl⟩ := hB
        exact U.apply_mem_toSubmodule γ hv
      | zero => simp
      | add B C _ _ hB hC =>
        rw [Matrix.map_add _ (map_add _), Matrix.add_mulVec]
        exact U.toSubmodule.add_mem hB hC
      | smul a B _ hB =>
        rw [show (a • B).map (complexEmbedding K) =
          complexEmbedding K a • B.map (complexEmbedding K) from
            Matrix.ext fun i j => map_mul (complexEmbedding K) a (B i j), Matrix.smul_mulVec]
        exact U.toSubmodule.smul_mem _ hB
    have hnt : Nontrivial (Subrepresentation (complexAction φ)) := by
      refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
      have h1 : (⊥ : Submodule ℂ (Fin n → ℂ)) = ⊤ := congrArg Subrepresentation.toSubmodule h
      have h2 : Pi.single (⟨0, hn⟩ : Fin n) (1 : ℂ) ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) :=
        h1 ▸ Submodule.mem_top
      simpa using congrFun ((Submodule.mem_bot ℂ).1 h2) ⟨0, hn⟩
    refine ⟨fun U => or_iff_not_imp_left.2 fun hU => ?_⟩
    refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun w _ => ?_)
    obtain ⟨v, hv, hv0⟩ := U.toSubmodule.exists_mem_ne_zero_of_ne_bot
      fun h => hU (Subrepresentation.toSubmodule_injective h)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
    rw [pi_eq_sum_univ w]
    refine U.toSubmodule.sum_mem fun i _ => U.toSubmodule.smul_mem _ ?_
    have h1 := U.toSubmodule.smul_mem (v j)⁻¹ (hmem U (Matrix.single i j 1) v hv)
    convert h1 using 1
    funext k
    simp [Matrix.mulVec, dotProduct, Matrix.single, Matrix.map_apply, apply_ite, ite_and, eq_comm,
      inv_mul_cancel₀ (show v j ≠ 0 from hj)]

end Goldman
