import Canon.Other.Proofs.HopfAlgebra.HopfSubalgebra
import Canon.Published.Hopf.Order

/-!
# Hopf subalgebras over a Dedekind domain

Let `B` be a Dedekind domain with field of fractions `K` and `H` a Hopf algebra over `K`. The
condition that the comultiplication of `H` restricts to a `B`-subalgebra `A` is written in two ways:
in `Canon.IsHopfSubalgebra` its values lie in the image of a map `A ⊗ A → H ⊗ H`, and in
`Published.Hopf.IsHopfSubalgebraOver` they lie in the `B`-submodule that the tensors of two elements
of `A` span. The two submodules are equal (`range_includeTensor`), so the two notions of a Hopf
subalgebra over `B` agree (`isHopfSubalgebra_iff`).
-/

open scoped TensorProduct

namespace Published.Links.Hopf

variable {B K H : Type*} [CommRing B] [Field K] [Algebra B K] [IsFractionRing B K] [Ring H]
  [HopfAlgebra K H] [Algebra B H] [IsScalarTower B K H]

variable (K) in
/-- The image of `A ⊗ A` in `H ⊗ H` is spanned over `B` by the tensors of two elements of `A`. -/
theorem range_includeTensor (A : Subalgebra B H) :
    Subalgebra.toSubmodule (Canon.HopfSubalgebra.includeTensor K A).range =
      Submodule.span B {t : H ⊗[K] H | ∃ a ∈ A, ∃ b ∈ A, a ⊗ₜ b = t} := by
  have h : Subalgebra.toSubmodule (Canon.HopfSubalgebra.includeTensor K A).range =
      Submodule.map (Canon.HopfSubalgebra.includeTensor K A).toLinearMap ⊤ := by
    ext t
    simp
  rw [h, ← TensorProduct.span_tmul_eq_top, Submodule.map_span]
  congr 1
  ext t
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
    rw [AlgHom.toLinearMap_apply, Canon.HopfSubalgebra.includeTensor_tmul]
    exact ⟨a, a.2, b, b.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨(⟨a, ha⟩ : A) ⊗ₜ[B] (⟨b, hb⟩ : A), ⟨_, _, rfl⟩, ?_⟩
    rw [AlgHom.toLinearMap_apply, Canon.HopfSubalgebra.includeTensor_tmul]

/-- A subalgebra is a Hopf subalgebra over a Dedekind domain in the sense of
`Canon.IsHopfSubalgebra` exactly when it is one in the sense of
`Published.Hopf.IsHopfSubalgebraOver`. -/
theorem isHopfSubalgebra_iff [IsDedekindDomain B] (A : Subalgebra B H) :
    Canon.IsHopfSubalgebra K A ↔ Published.Hopf.IsHopfSubalgebraOver K A := by
  have h : ∀ t : H ⊗[K] H, t ∈ (Canon.HopfSubalgebra.includeTensor K A).range ↔
      t ∈ Submodule.span B {t : H ⊗[K] H | ∃ a ∈ A, ∃ b ∈ A, a ⊗ₜ b = t} := fun t => by
    rw [← range_includeTensor K A, Subalgebra.mem_toSubmodule]
  exact ⟨fun hA => ⟨fun x hx => (h _).1 (hA.comul_mem x hx), hA.counit_mem, hA.antipode_mem⟩,
    fun hA => ⟨fun x hx => (h _).2 (hA.comul_mem x hx), hA.counit_mem, hA.antipode_mem⟩⟩

end Published.Links.Hopf
