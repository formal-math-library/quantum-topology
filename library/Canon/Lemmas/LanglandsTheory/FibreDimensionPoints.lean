import Canon.Lemmas.LanglandsTheory.FibreDimension
import Canon.Lemmas.RingTheory.CenterSurjection
import Canon.Lemmas.Unicity.Density
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-!
# The dimension of all fibres over an open of the base

For an injective map of domains of finite type over an algebraically closed field whose rational
fibres over a non-empty open have dimension at most `r`, all fibres over a smaller non-empty open,
the generic one among them, have dimension at most `r`.

## Main results

* `LanglandsTheory.ringKrullDim_fiber_le_of_integral_away`: fibres under Noether normalisation;
* `LanglandsTheory.exists_forall_topologicalKrullDim_preimage_le`: the bound from rational fibres.
-/

universe u

open MvPolynomial
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Where some power multiples of all elements are integral over `d` polynomial variables, the
fibres have dimension at most `d`. -/
theorem ringKrullDim_fiber_le_of_integral_away {g : A} {d : ℕ} (x : Fin d → B)
    (h : ∀ b : B, ∃ n : ℕ,
      ((aeval x : MvPolynomial (Fin d) A →ₐ[A] B)).toRingHom.IsIntegralElem (g ^ n • b))
    (p : Ideal A) [p.IsPrime] (hp : g ∉ p) : ringKrullDim (p.Fiber B) ≤ d := by
  let θ : MvPolynomial (Fin d) p.ResidueField →ₐ[p.ResidueField] p.Fiber B :=
    aeval fun i => 1 ⊗ₜ[A] x i
  have hθ : θ.toRingHom.comp (MvPolynomial.map (algebraMap A p.ResidueField)) =
      (Algebra.TensorProduct.includeRight : B →ₐ[A] p.Fiber B).toRingHom.comp
        (aeval x : MvPolynomial (Fin d) A →ₐ[A] B).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by
      simp [θ, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul])
      fun i => by simp [θ]
  have hg : (algebraMap A p.ResidueField g) ≠ 0 := fun h0 =>
    hp (Ideal.algebraMap_residueField_eq_zero.1 h0)
  have key : ∀ b : B, θ.toRingHom.IsIntegralElem (1 ⊗ₜ[A] b) := fun b => by
    obtain ⟨n, P, hP, hPb⟩ := h b
    have h₁ : θ.toRingHom.IsIntegralElem (1 ⊗ₜ[A] (g ^ n • b)) := by
      refine ⟨P.map (MvPolynomial.map (algebraMap A p.ResidueField)), hP.map _, ?_⟩
      rw [Polynomial.eval₂_map, hθ]
      exact ((Polynomial.hom_eval₂ P _
        (Algebra.TensorProduct.includeRight : B →ₐ[A] p.Fiber B).toRingHom _).symm).trans
          ((congrArg _ hPb).trans (map_zero _))
    have h₂ : (1 : p.ResidueField) ⊗ₜ[A] b =
        θ (C (algebraMap A p.ResidueField g ^ n)⁻¹) * 1 ⊗ₜ[A] (g ^ n • b) := by
      simp only [θ, aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [Algebra.smul_def, mul_one, map_pow, inv_mul_cancel₀ (pow_ne_zero n hg)]
    rw [h₂]
    exact θ.toRingHom.isIntegralElem_map.mul _ h₁
  refine (Algebra.ringKrullDim_le_of_isIntegral θ.toRingHom fun z => ?_).trans ?_
  · induction z using TensorProduct.induction_on with
    | zero => exact θ.toRingHom.isIntegralElem_zero
    | tmul c b =>
      have : c ⊗ₜ[A] b = θ (C c) * 1 ⊗ₜ[A] b := by
        simp [θ, Algebra.TensorProduct.algebraMap_apply]
      rw [this]
      exact θ.toRingHom.isIntegralElem_map.mul _ (key b)
    | add z w hz hw => exact hz.add _ hw
  · rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      Nat.card_eq_fintype_card, Fintype.card_fin]

variable [IsDomain A] [IsDomain B] [FaithfulSMul A B] [Algebra.FiniteType A B]
  (k : Type u) [Field k] [IsAlgClosed k] [Algebra k A] [Algebra k B] [IsScalarTower k A B]
  [Algebra.FiniteType k A]

/-- **All fibres over an open from the rational ones**: if the rational fibres over a non-empty
open have dimension at most `r`, so has every fibre over a smaller non-empty open. -/
theorem exists_forall_topologicalKrullDim_preimage_le {g₀ : A} (hg₀ : g₀ ≠ 0) {r : ℕ}
    (hr : ∀ s : A →ₐ[k] k, s g₀ ≠ 0 →
      ringKrullDim (B ⧸ (RingHom.ker s).map (algebraMap A B)) ≤ r) :
    ∃ h : A, h ≠ 0 ∧ ∀ p : PrimeSpectrum A, h ∉ p.asIdeal →
      topologicalKrullDim ↥(PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}) ≤ r := by
  obtain ⟨g, hg, d, x, hx, hint⟩ := exists_integral_away_aeval (A := A) (B := B)
  obtain ⟨g', hg', d', htr, hd'⟩ := exists_forall_ringKrullDim_fibre_eq (A := A) (B := B) k
  refine ⟨g * g' * g₀, mul_ne_zero (mul_ne_zero hg hg') hg₀, fun p hp => ?_⟩
  rw [(PrimeSpectrum.preimageHomeomorphFiber A B p).isHomeomorph.topologicalKrullDim_eq,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have hgp : g ∉ p.asIdeal := fun h =>
    hp (p.asIdeal.mul_mem_right _ (p.asIdeal.mul_mem_right _ h))
  refine (ringKrullDim_fiber_le_of_integral_away x hint p.asIdeal hgp).trans ?_
  obtain ⟨t, ht⟩ := Unicity.exists_algHom_apply_ne_zero (k := k)
    (mul_ne_zero (mul_ne_zero hg hg') hg₀)
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ht
  have h := hd' t ht.1.2
  rw [Nat.cast_inj.1 ((trdeg_eq_of_integral_away hg hx hint).symm.trans htr)]
  exact h.symm.le.trans (hr t ht.2)

end LanglandsTheory
