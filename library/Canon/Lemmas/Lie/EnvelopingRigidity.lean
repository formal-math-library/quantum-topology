/-
Rigidity of the representations of a semisimple Lie algebra over formal series.
-/
import Canon.Hadic.TensorSquare
import Canon.Lemmas.Lie.Cohomology.Associative
import Canon.Lemmas.Lie.EnvelopingFormalSeries
import Canon.Lemmas.PowerSeries.Conjugacy

/-!
# Rigidity of representations over `k⟦h⟧`

For a Lie algebra with non-degenerate Killing form in characteristic zero, a representation of
`U(g)⟦h⟧` in `End(V)⟦h⟧` that deforms a finite-dimensional representation is conjugate to the
undeformed one by an invertible series with constant term `1`
(`UniversalEnvelopingAlgebra.exists_unit_conj_rep`).  So two identifications of an algebra with
`U(g)⟦h⟧` that agree modulo `h` give conjugate representations
(`UniversalEnvelopingAlgebra.exists_unit_conj_comp_algEquiv`).
-/

open PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  [Module.Finite k g] [LieAlgebra.IsKilling k g] {V : Type*} [AddCommGroup V] [Module k V]
  [Module.Finite k V] (ρ : g →ₗ⁅k⁆ Module.End k V)

/-- **Rigidity.**  A representation of `U(g)⟦h⟧` by series of endomorphisms of `V` with constant
term `ρ` on `g` is conjugate to `ρ` by a series with constant term `1`. -/
theorem exists_unit_conj_rep
    (φ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      Hadic.FormalSeries (Module.End k V))
    (hφ : ∀ x : g, constantCoeff (Hadic.FormalSeries.toPowerSeries
      (φ (Hadic.FormalSeries.const (ι k x)))) = ρ x) :
    ∃ P : (Hadic.FormalSeries (Module.End k V))ˣ,
      constantCoeff (Hadic.FormalSeries.toPowerSeries P.val) = 1 ∧
      ∀ z, φ z * P.val = P.val * Hadic.FormalSeries.map (lift k ρ) z := by
  have hW : ∀ δ : g →ₗ[k] Module.End k V,
      (∀ x y, δ ⁅x, y⁆ = (ρ x * δ y - δ y * ρ x) - (ρ y * δ x - δ x * ρ y)) →
        ∃ a : Module.End k V, ∀ x, δ x = ρ x * a - a * ρ x :=
    fun δ hδ => LieAlgebra.IsKilling.exists_commutator_eq_of_derivation ρ
      (fun a => ⟨⊤, trivial, Module.Finite.fg_top, fun _ _ _ => trivial⟩) δ hδ
  let l : g →ₗ[k] PowerSeries (Module.End k V) :=
    { toFun := fun x => Hadic.FormalSeries.toPowerSeries (φ (Hadic.FormalSeries.const (ι k x)))
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun c x => by
        rw [map_smul (ι k), Hadic.FormalSeries.const_smul, map_smul, Algebra.smul_def, map_mul,
          Hadic.FormalSeries.algebraMap_apply, map_C, RingHom.id_apply, Algebra.smul_def,
          PowerSeries.algebraMap_apply] }
  obtain ⟨F, hF0, hF⟩ := exists_unit_mul_eq_mul_C_of_forall_derivation_inner ρ hW l
    (fun x y => by
      show Hadic.FormalSeries.toPowerSeries (φ (Hadic.FormalSeries.const (ι k ⁅x, y⁆))) = _
      rw [const_ι_lie, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul]
      rfl)
    (fun x => by rw [coeff_zero_eq_constantCoeff_apply]; exact hφ x)
  refine ⟨Units.map (Hadic.FormalSeries.toPowerSeries (S := Module.End k V)).symm.toMonoidHom F,
    by rw [← coeff_zero_eq_constantCoeff_apply]; exact hF0, fun z => ?_⟩
  let P : (Hadic.FormalSeries (Module.End k V))ˣ :=
    Units.map (Hadic.FormalSeries.toPowerSeries (S := Module.End k V)).symm.toMonoidHom F
  have h : φ = AlgHom.ofLinearMap
      (LinearMap.mulRight k⟦X⟧ P⁻¹.val ∘ₗ LinearMap.mulLeft k⟦X⟧ P.val ∘ₗ
        (Hadic.FormalSeries.map (lift k ρ)).toLinearMap)
      (by simp) (fun a b => by simp [mul_assoc]) := by
    refine formalSeries_algHom_ext fun x => ?_
    show φ (Hadic.FormalSeries.const (ι k x)) =
      P.val * Hadic.FormalSeries.map (lift k ρ) (Hadic.FormalSeries.const (ι k x)) * P⁻¹.val
    rw [Units.eq_mul_inv_iff_mul_eq]
    apply Hadic.FormalSeries.toPowerSeries.injective
    rw [map_mul, map_mul, Hadic.FormalSeries.toPowerSeries_map,
      Hadic.FormalSeries.toPowerSeries_const, map_C]
    simpa [P, l] using hF x
  show φ z * P.val = P.val * _
  rw [h]
  simp [mul_assoc]

/-- Two identifications of an algebra with `U(g)⟦h⟧` that agree modulo `h` turn a
finite-dimensional representation of `g` into conjugate representations. -/
theorem exists_unit_conj_comp_algEquiv {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (ψ ψ' : A ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (h : ∀ a, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ a)) =
      constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ' a))) :
    ∃ P : (Hadic.FormalSeries (Module.End k V))ˣ,
      constantCoeff (Hadic.FormalSeries.toPowerSeries P.val) = 1 ∧
      ∀ a, Hadic.FormalSeries.map (lift k ρ) (ψ' a) * P.val =
        P.val * Hadic.FormalSeries.map (lift k ρ) (ψ a) := by
  obtain ⟨P, hP0, hP⟩ := exists_unit_conj_rep ρ
    ((Hadic.FormalSeries.map (lift k ρ)).comp (ψ'.toAlgHom.comp ψ.symm.toAlgHom)) (fun x => by
      show constantCoeff (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.map (lift k ρ)
        (ψ' (ψ.symm (Hadic.FormalSeries.const (ι k x)))))) = _
      rw [Hadic.FormalSeries.toPowerSeries_map]
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        ← h, AlgEquiv.apply_symm_apply, Hadic.FormalSeries.toPowerSeries_const, constantCoeff_C]
      exact lift_ι_apply k ρ x)
  refine ⟨P, hP0, fun a => ?_⟩
  simpa using hP (ψ a)

end UniversalEnvelopingAlgebra
