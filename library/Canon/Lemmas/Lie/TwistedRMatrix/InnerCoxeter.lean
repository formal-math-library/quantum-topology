import Canon.Lemmas.Lie.TrigonometricRMatrix.TwistedSolution
import Canon.Lemmas.Lie.TwistedRMatrix.CartanFixedPoints

/-!
# Coxeter automorphisms in the identity component

A Coxeter automorphism of a simple Lie algebra lies on an entire family of automorphisms through the
identity if and only if its fixed points are a Cartan subalgebra. These are the Coxeter
automorphisms that belong to the trivial automorphism of the Dynkin diagram.

## Main results

* `FurtherNotions.IsCoxeterAutomorphism.isCartanSubalgebra_iff`: the comparison.
-/

noncomputable section

open Module LieModule LieAlgebra LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld

namespace FurtherNotions.IsCoxeterAutomorphism

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g}

/-- **Inner Coxeter automorphisms.** The fixed points of a Coxeter automorphism are a Cartan
subalgebra if and only if it is the value at `1` of an entire family of automorphisms that starts at
the identity. -/
theorem isCartanSubalgebra_iff (hC : IsCoxeterAutomorphism C h H) : H.IsCartanSubalgebra ↔
    ∃ φ : ℂ → g ≃ₗ⁅ℂ⁆ g, (∀ x, φ 0 x = x) ∧
      (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u ↦ ξ (φ u x)) ∧ φ 1 = C := by
  constructor
  · intro _
    obtain ⟨b⟩ := RootPairing.nonempty_base (rootSystem H)
    obtain ⟨deg, ⟨a, ha⟩, hdeg⟩ := hC.exists_degree b
    obtain ⟨φ, hφ, hφ0, hφd⟩ := exists_expAdjoint_path
      ((2 * Real.pi * Complex.I / h : ℂ) • (a : g))
    refine ⟨φ, hφ0, hφd, LieEquiv.ext fun x ↦ ?_⟩
    have hx : x ∈ ⨆ χ : Weight ℂ H g, (genWeightSpace g χ).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']
      trivial
    induction hx using Submodule.iSup_induction' with
    | zero => rw [map_zero, map_zero]
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
    | mem χ u hu =>
      have h1 : φ 1 u = Complex.exp (2 * Real.pi * Complex.I / h * χ a * 1) • u :=
        (LinearMap.congr_fun (hφ 1) u).trans (expAdjoint_apply_of_lie_eq_smul (by
          rw [smul_lie, show ⁅(a : g), u⁆ = χ a • u from lie_eq_smul_of_mem_rootSpace hu a,
            smul_smul]) 1)
      rw [h1, mul_one]
      by_cases hχ : χ.IsZero
      · have huH : u ∈ rootSpace H (0 : H → ℂ) := hχ.eq ▸ hu
        rw [rootSpace_zero_eq] at huH
        rw [(hC.mem_iff u).1 huH, hχ.eq, Pi.zero_apply, mul_zero, Complex.exp_zero, one_smul]
      · have h2 := mem_coxeterDegree.1 (hdeg ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩ hu)
        rw [h2, ← Complex.exp_int_mul, ha, mul_comm]
  · rintro ⟨φ, hφ0, hφd, hφ1⟩
    obtain ⟨z, hz⟩ := exists_isCartanSubalgebra_engel ℂ g
    obtain ⟨ψ, hψ⟩ := FurtherTheorems.TwistedTrigonometric.exists_forall_mem_map_eq C hC.ne_zero
      hC.pow_eq_one (fun x y hx hy ↦ hC.lie_eq_zero x ((hC.mem_iff x).2 hx) y ((hC.mem_iff y).2 hy))
      φ hφ0 hφd hφ1 (LieSubalgebra.engel ℂ z)
    have : IsLieAbelian H := ⟨fun x y ↦ Subtype.ext (hC.lie_eq_zero x x.2 y y.2)⟩
    refine isCartanSubalgebra_of_toral H hC.isPrincipalGrading.semisimple ?_
    rw [← finrank_cartan_eq_rank (LieSubalgebra.engel ℂ z)]
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (ψ : g →ₗ[ℂ] g).restrict fun x hx ↦ (hC.mem_iff _).2 (hψ x hx))
      fun x y hxy ↦ Subtype.ext (ψ.injective (congrArg Subtype.val hxy))

end FurtherNotions.IsCoxeterAutomorphism
