import Canon.LinearAlgebra.ProjectiveGeneralLinearGroup
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The centre of a general linear group and `PGL(V)`

The centre of the automorphism group of a vector space consists of the non-zero scalars, so two
automorphisms have one class in `PGL(V)` exactly when they differ by a scalar, and a basis turns
`PGL(V)` into `Matrix.ProjGenLinGroup`.
-/

namespace LinearEquiv

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem mem_center_iff_exists_smul {f : V ≃ₗ[k] V} :
    f ∈ Subgroup.center (V ≃ₗ[k] V) ↔ ∃ c : kˣ, ∀ v, f v = c • v := by
  refine ⟨fun hf => ?_, fun ⟨c, hc⟩ => Subgroup.mem_center_iff.2 fun g => ?_⟩
  · have key : ∀ v, ¬ LinearIndependent k ![v, f v] := by
      intro v hv
      have hv0 : v ≠ 0 := by simpa using hv.ne_zero 0
      have hmem : f v ∉ Submodule.span k {v} := by
        rw [Submodule.mem_span_singleton]
        rintro ⟨a, ha⟩
        exact (LinearIndependent.pair_iff' hv0).1 hv a ha
      obtain ⟨φ, hφ, hφv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
      have hφ0 : φ v = 0 := by
        have := Submodule.mem_map_of_mem (f := φ) (Submodule.mem_span_singleton_self v)
        simpa [hφv] using this
      have hg := LinearEquiv.congr_fun
        (Subgroup.mem_center_iff.1 hf (LinearEquiv.transvection (f := φ) (v := v) hφ0)) v
      change LinearMap.transvection φ v (f v) = f (LinearMap.transvection φ v v) at hg
      rw [LinearMap.transvection.apply, LinearMap.transvection.apply, hφ0] at hg
      simp [hφ, hv0] at hg
    obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := (f : V →ₗ[k] V)) key
    have hfa : ∀ v, f v = a • v := fun v => by simpa using LinearMap.congr_fun ha v
    rcases eq_or_ne a 0 with rfl | ha0
    · refine ⟨1, fun v => ?_⟩
      have hv : v = 0 := f.injective (by simp [hfa])
      simp [hv]
    · exact ⟨Units.mk0 a ha0, hfa⟩
  · ext v
    simp [hc, Units.smul_def]

theorem mk_eq_mk_iff_exists_smul {f g : V ≃ₗ[k] V} :
    (QuotientGroup.mk f : ProjGenLinGroup k V) = QuotientGroup.mk g ↔
      ∃ c : kˣ, ∀ v, g v = c • f v := by
  rw [QuotientGroup.eq, mem_center_iff_exists_smul]
  refine exists_congr fun c => ⟨fun h v => ?_, fun h v => ?_⟩
  · simpa [Units.smul_def] using congrArg f (h v)
  · show f.symm (g v) = c • v
    rw [f.symm_apply_eq, h, Units.smul_def, Units.smul_def, map_smul]

theorem nonempty_mulEquiv_matrixProjGenLinGroup {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n k V) :
    Nonempty (Matrix.ProjGenLinGroup n k ≃* ProjGenLinGroup k V) := by
  let e : GL n k ≃* (V ≃ₗ[k] V) :=
    (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).symm.toMulEquiv).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V)
  refine ⟨QuotientGroup.congr (Subgroup.center (GL n k)) _ e ?_⟩
  ext y
  rw [Subgroup.mem_map, Subgroup.mem_center_iff]
  refine ⟨?_, fun h => ⟨e.symm y, Subgroup.mem_center_iff.2 fun g => e.injective ?_, by simp⟩⟩
  · rintro ⟨x, hx, rfl⟩ g
    simpa using congrArg e (Subgroup.mem_center_iff.1 hx (e.symm g))
  · simpa using h (e g)

end LinearEquiv
