/-
Lagrangian subspaces of the first rational cohomology of a closed oriented surface.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.SurfaceRealClasses
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Existence
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Rational Lagrangian subspaces

The real classes of the rational classes span the first real cohomology of a closed oriented
surface.  So the real span of a Lagrangian subspace of the first rational cohomology is a Lagrangian
subspace of the first real cohomology.

## Main results

* `FurtherNotions.isLagrangianB_span_realClassMap`: the real span of a rational Lagrangian subspace is
  Lagrangian.
* `FurtherNotions.realClassMap_mem_span_iff`: the rational classes in the span are those of the
  subspace.
* `FurtherNotions.exists_isLagrangianB_comap_realClassMap`: a real Lagrangian subspace that is spanned
  by rational classes comes from a rational one.
-/

open Set AlgebraicTopology BordismB FarTopology.ConformalBlocks.CurveGlueing
open scoped Manifold

noncomputable section

namespace FurtherNotions

section LinearAlgebra

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℝ W]
  {f : V →ₛₗ[Rat.castHom ℝ] W} {β : LinearMap.BilinForm ℚ V} {B : LinearMap.BilinForm ℝ W}

/-- A real combination of rational vectors can be written with coefficients from a basis of the real
numbers over the rational numbers. -/
theorem exists_sum_basis_smul_eq {ι : Type*} (E : Module.Basis ι ℚ ℝ) (f : V →ₛₗ[Rat.castHom ℝ] W)
    (c : V →₀ ℝ) : ∃ g : ι →₀ V, (c.sum fun a r => r • f a) = g.sum fun k b => E k • f b := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add c d hc hd =>
    obtain ⟨g, hg⟩ := hc
    obtain ⟨h, hh⟩ := hd
    refine ⟨g + h, ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_smul]), hg, hh,
      Finsupp.sum_add_index' (by simp) (by simp)]
  | single a r =>
    refine ⟨(E.repr r).mapRange (fun q => q • a) (zero_smul ℚ a), ?_⟩
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_mapRange_index (by simp)]
    conv_lhs => rw [← E.linearCombination_repr r, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    show _ = E k • f (E.repr r k • a)
    rw [LinearMap.map_smulₛₗ, smul_smul, Rat.smul_def, mul_comm]
    rfl

/-- The real form vanishes on the real span of a subspace on which the rational form vanishes. -/
theorem apply_eq_zero_of_mem_span (hB : ∀ a b, B (f a) (f b) = β a b) {L : Submodule ℚ V}
    (hL : ∀ a ∈ L, ∀ b ∈ L, β a b = 0) {v w : W} (hv : v ∈ Submodule.span ℝ (f '' L))
    (hw : w ∈ Submodule.span ℝ (f '' L)) : B v w = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (B.flip w))).2 ?_ hv
  rintro _ ⟨a, ha, rfl⟩
  refine (Submodule.span_le (p := LinearMap.ker (B (f a)))).2 ?_ hw
  rintro _ ⟨b, hb, rfl⟩
  simp [hB, hL a ha b hb]

/-- The real span of a rational Lagrangian subspace is Lagrangian. -/
theorem isLagrangianB_span_image (hf : Submodule.span ℝ (range f) = ⊤)
    (hB : ∀ a b, B (f a) (f b) = β a b) (hβ : β.IsAlt) {L : Submodule ℚ V}
    (hL : β.IsLagrangianB L) : B.IsLagrangianB (Submodule.span ℝ (f '' L)) := by
  refine LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun w =>
    ⟨fun hw v hv => apply_eq_zero_of_mem_span hB hL.1 hw hv, fun hw => ?_⟩
  let E := Module.Basis.ofVectorSpace ℚ ℝ
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hf ▸ Submodule.mem_top (x := w))
  obtain ⟨g, hg⟩ := exists_sum_basis_smul_eq E f c
  rw [hg] at hw ⊢
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨g k, hL.mem_of_forall_apply_eq_zero hβ fun b hb => ?_, rfl⟩)
  refine linearIndependent_iff'.1 E.linearIndependent g.support (fun k => β (g k) b) ?_ k hk
  rw [← hw (f b) (Submodule.subset_span ⟨b, hb, rfl⟩), Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply, hB, smul_eq_mul, Rat.smul_def, mul_comm]

/-- The rational vectors in the real span of a rational Lagrangian subspace are its own. -/
theorem mem_span_image_iff (hB : ∀ a b, B (f a) (f b) = β a b) (hβ : β.IsAlt) {L : Submodule ℚ V}
    (hL : β.IsLagrangianB L) {a : V} : f a ∈ Submodule.span ℝ (f '' L) ↔ a ∈ L :=
  ⟨fun ha => hL.mem_of_forall_apply_eq_zero hβ fun b hb => by
    exact_mod_cast (hB a b).symm.trans
      (apply_eq_zero_of_mem_span hB hL.1 ha (Submodule.subset_span ⟨b, hb, rfl⟩)),
    fun ha => Submodule.subset_span ⟨a, ha, rfl⟩⟩

/-- The rational vectors of a real Lagrangian subspace that they span are a rational Lagrangian
subspace. -/
theorem isLagrangianB_of_span_image (hB : ∀ a b, B (f a) (f b) = β a b) (hB' : B.IsAlt)
    {L : Submodule ℚ V} {N : Submodule ℝ W} (hN : B.IsLagrangianB N) (hL : ∀ a, a ∈ L ↔ f a ∈ N)
    (hLN : N = Submodule.span ℝ (f '' L)) : β.IsLagrangianB L := by
  refine LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun a =>
    ⟨fun ha b hb => by exact_mod_cast (hB a b).symm.trans (hN.1 _ ((hL a).1 ha) _ ((hL b).1 hb)),
      fun ha => (hL a).2 (hN.mem_of_forall_apply_eq_zero hB' fun w hw => ?_)⟩
  rw [hLN] at hw
  refine (Submodule.span_le (p := LinearMap.ker (B (f a)))).2 ?_ hw
  rintro _ ⟨b, hb, rfl⟩
  simp [hB, ha b hb]

end LinearAlgebra

section Surface

variable {M : ClosedOrientedManifold 2}

/-- The real pairing of the real classes of two rational classes is the rational pairing. -/
theorem cupPairing_apply_realClassMap
    {β : LinearMap.BilinForm ℚ (singularCohomologyB ℚ M.carrier ℚ 1)}
    {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
    (hβ : M.IsCupPairing (p := 1) (q := 1) ℚ β) (hB : M.IsCupPairing (p := 1) (q := 1) ℝ B)
    (a b : singularCohomologyB ℚ M.carrier ℚ 1) :
    B (realClassMap M.carrier 1 a) (realClassMap M.carrier 1 b) = β a b := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq a
  obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq b
  obtain ⟨z, hz, hβ⟩ := hβ
  rw [realClassMap_cocycleClass, realClassMap_cocycleClass,
    ClosedOrientedManifold.IsCupPairing.apply_mk_mk (k := 1) hB hz, cochainCup_realCochain]
  exact (linearCombination_comp_addMonoidHom (Rat.castHom ℝ).toAddMonoidHom _ z).trans
    (congrArg _ (hβ ⟨φ, hφ⟩ ⟨ψ, hψ⟩).symm)

/-- **The real span of a rational Lagrangian subspace is Lagrangian.** -/
theorem isLagrangianB_span_realClassMap
    {β : LinearMap.BilinForm ℚ (singularCohomologyB ℚ M.carrier ℚ 1)}
    (hβ : M.IsCupPairing (p := 1) (q := 1) ℚ β)
    {L : Submodule ℚ (singularCohomologyB ℚ M.carrier ℚ 1)} (hL : β.IsLagrangianB L) :
    M.IsLagrangianB (Submodule.span ℝ (realClassMap M.carrier 1 '' L)) :=
  have ⟨B, hB⟩ := exists_isCupPairing_one ℝ M
  ⟨B, hB, isLagrangianB_span_image (span_range_realClassMap (𝓡 2) 0)
    (cupPairing_apply_realClassMap hβ hB) hβ.isAlt hL⟩

/-- The rational classes in the real span of a rational Lagrangian subspace are its own. -/
theorem realClassMap_mem_span_iff
    {β : LinearMap.BilinForm ℚ (singularCohomologyB ℚ M.carrier ℚ 1)}
    (hβ : M.IsCupPairing (p := 1) (q := 1) ℚ β)
    {L : Submodule ℚ (singularCohomologyB ℚ M.carrier ℚ 1)} (hL : β.IsLagrangianB L)
    {a : singularCohomologyB ℚ M.carrier ℚ 1} :
    realClassMap M.carrier 1 a ∈ Submodule.span ℝ (realClassMap M.carrier 1 '' L) ↔ a ∈ L :=
  have ⟨_, hB⟩ := exists_isCupPairing_one ℝ M
  mem_span_image_iff (cupPairing_apply_realClassMap hβ hB) hβ.isAlt hL

/-- The rational classes of a real Lagrangian subspace that they span are a rational Lagrangian
subspace. -/
theorem exists_isLagrangianB_comap_realClassMap
    {N : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)} (hN : M.IsLagrangianB N)
    (h : N = Submodule.span ℝ (realClassMap M.carrier 1 '' N.comap (realClassMap M.carrier 1))) :
    ∃ β : LinearMap.BilinForm ℚ (singularCohomologyB ℚ M.carrier ℚ 1),
      M.IsCupPairing (p := 1) (q := 1) ℚ β ∧
        β.IsLagrangianB (N.comap (realClassMap M.carrier 1)) :=
  have ⟨β, hβ⟩ := exists_isCupPairing_one ℚ M
  have ⟨_, hB, hN⟩ := hN
  ⟨β, hβ, isLagrangianB_of_span_image (cupPairing_apply_realClassMap hβ hB) hB.isAlt hN
    (fun _ => Iff.rfl) h⟩

end Surface

end FurtherNotions
