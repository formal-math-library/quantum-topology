/-
The complex structures of the moduli space vary in every direction of Teichmüller space.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.VelocityPairing
import Canon.Lemmas.FurtherNotions.HitchinOperator.QuadraticSpan
import Canon.Lemmas.FurtherNotions.HitchinOperator.TeichmullerDimension

/-!
# Directions of Teichmüller space are seen by the moduli space

In genus two the complex structure of the moduli space of flat `SU(2)`-connections varies, at some
class, in every direction of Teichmüller space.

## Main result

* `FurtherNotions.HitchinOperator.exists_sum_coordVariation_ne_zero`
-/

open Complex FurtherTheory.Faithful Filter LowDimensionalTopology.TwistedHodge MeasureTheory
open FurtherNotions.HitchinFormula QuantumRep.SUn Set
open UpperHalfPlane
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

section Orthogonal

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- The product of quadratic differentials is integrable. -/
theorem integrable_product (hχ : IsCutoff ι χ) (p q : quadraticDifferentials ι) :
    Integrable fun z => χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (p.1 z)) :=
  integrable_cutoff hχ (((by fun_prop : Continuous fun z : ℂ =>
    2 * (z.im : ℂ) ^ 2).continuousOn.mul (continuousOn_quadraticDifferential q)).mul
      (continuous_conj.comp_continuousOn (continuousOn_quadraticDifferential p)))

/-- A quadratic differential in the span of some others that is orthogonal to them is zero. -/
theorem eq_zero_of_mem_span (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) {κ : Type*}
    {p : κ → quadraticDifferentials ι} {q : quadraticDifferentials ι}
    (hq : q ∈ Submodule.span ℂ (range p))
    (h0 : ∀ k, ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj ((p k).1 z)) = 0) : q = 0 := by
  refine eq_zero_of_integral_eq_zero h hχ (le_of_eq ?_)
  have key : ∀ p' ∈ Submodule.span ℂ (range p),
      ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (p'.1 z)) = 0 := fun p' hp' => by
    induction hp' using Submodule.span_induction with
    | mem p' hp' =>
      obtain ⟨k, rfl⟩ := hp'
      exact h0 k
    | zero => simp
    | add p₁ p₂ _ _ h1 h2 =>
      rw [← add_zero (0 : ℂ), ← congrArg₂ (· + ·) h1 h2,
        ← integral_add (integrable_product hχ p₁ q) (integrable_product hχ p₂ q)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [mul_add]
    | smul a p₁ _ h1 =>
      rw [← mul_zero (conj a), ← h1, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp
      ring
  rw [key q hq, zero_re]

end Orthogonal

variable {N : ℕ} (Q : QuantumModuli 2 2 0) (C : TeichmullerCoordinates 2 N)
  (y : EuclideanSpace ℝ (Fin N))

/-- **Every direction of Teichmüller space** changes the complex structure of the moduli space at
some class. -/
theorem exists_sum_coordVariation_ne_zero {v : Fin N → ℝ} (hv : v ≠ 0) :
    ∃ m X, ∑ i, v i • coordVariation Q C y i m X ≠ 0 := by
  by_contra! hn
  let := Q.charted
  have := Q.isManifold
  have hh := C.isTeichmullerPoint_lift y
  have hp := isProperCocompact_markingHom le_rfl hh
  obtain ⟨χ, hχ⟩ := exists_isCutoff hp
  obtain ⟨p, hpi, hpt⟩ := exists_linearIndependent_trace hh
  choose ρ f f' hf hf' hff using hpt
  choose w hw using exists_sum_variationPairing_eq Q C y hχ
  let b : Fin 2 × Fin 3 → quadraticDifferentials (markingHom (C.lift y)) := fun j =>
    basisOneI j.1 • p j.2
  have hb : LinearIndependent ℝ b := linearIndependent_smul basisOneI.linearIndependent hpi
  let K : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {v | ∀ m X, ∑ i, v i • coordVariation Q C y i m X = 0}
      add_mem' := fun {v v'} h h' m X => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, h m X, h' m X, add_zero]
      zero_mem' := fun m X => by simp
      smul_mem' := fun a v h m X => by
        simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, h m X, smul_zero] }
  have hK : LinearIndependent ℝ fun j => K.mkQ (w (b j)) := by
    refine Fintype.linearIndependent_iff.2 fun x hx => Fintype.linearIndependent_iff.1 hb x ?_
    have hu : ∑ j, x j • w (b j) ∈ K := by
      rw [← Submodule.ker_mkQ K, LinearMap.mem_ker, map_sum]
      simpa only [map_smul] using hx
    refine eq_zero_of_mem_span hp hχ (p := p) (Submodule.sum_mem _ fun j _ => ?_) fun k => ?_
    · exact (Submodule.span ℂ (range p)).smul_of_tower_mem (x j)
        (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _)))
    obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff two_pos (ρ k)
    have hJ := (Q.complexStructureData _ hh (ρ k).toModuli).2
    obtain ⟨lam, -, hlam⟩ := exists_higgsCovector le_rfl hh hL hJ (hf k)
    obtain ⟨mu, -, hmu⟩ := exists_higgsCovector le_rfl hh hL hJ (hf' k)
    have h1 := fun j => hw (b j) (ρ k) (f k) (f' k) (hf k) (hf' k) lam mu (hlam χ hχ) (hmu χ hχ)
    have h2 : ∑ j, (x j : ℂ) * ∑ i, (w (b j) i : ℂ) *
        variationPairing Q C y i (ρ k).toModuli lam mu = 0 := by
      have h3 := congrArg lam (hu (ρ k).toModuli (formVector Q (ρ k).toModuli (reCLM.comp mu)))
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
        real_smul] at h3
      simp only [variationPairing, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
      rw [Finset.sum_comm, ← h3]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    have hA : (Real.pi / ampleMultiple 2 (0 : ZMod 2) : ℂ) ≠ 0 := by
      have := (pos_of_mul_pos_right (ampleMultiple_pos Q) zero_le_two).ne'
      exact div_ne_zero (by simp [Real.pi_ne_zero]) (by exact_mod_cast this)
    refine (mul_eq_zero.1 (Eq.trans ?_ h2)).resolve_left hA
    have h3 : ∀ j, ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * (b j).1 z * conj (f' k z * f k z).trace) =
        ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * (b j).1 z * conj ((p k).1 z)) := fun j => by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ upperHalfPlaneSet
      · simp only [hff k z hz, Matrix.trace_mul_comm (f k z)]
      · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
    have h4 : ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * (∑ j, x j • b j).1 z * conj ((p k).1 z)) =
        ∑ j, (x j : ℂ) * ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * (b j).1 z * conj ((p k).1 z)) := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ => (integrable_product hχ (p k) (b j)).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
        real_smul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h1, h3, mul_left_comm]
  have h1 := hK.fintype_card_le_finrank
  have h2 := K.finrank_quotient_add_finrank
  have h3 := teichmullerCoordinates_dim_le le_rfl C
  rw [Module.finrank_fin_fun] at h2
  simp only [Fintype.card_prod, Fintype.card_fin] at h1
  have h4 : K = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  exact hv ((Submodule.mem_bot ℝ).1 (h4 ▸ (show v ∈ K from hn)))

end FurtherNotions.HitchinOperator

end
