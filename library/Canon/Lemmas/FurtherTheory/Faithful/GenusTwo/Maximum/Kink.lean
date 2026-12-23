/-
A function on the moduli space of genus two with a kink at every reducible class.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.EntryFunction
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuaternionRep

/-!
# A function with a kink at every reducible class

A representation of the surface group of genus two in `SU(2)` is a quadruple of unit quaternions.
The length of the vector of the commutators of its members vanishes exactly at the reducible
representations, that of the vector of their imaginary parts exactly at the central ones.  The sum
of the two lengths is a function on the moduli space that is smooth at the irreducible classes only.

## Main definitions

* `FurtherTheory.Faithful.Tip.commutators`, `FurtherTheory.Faithful.Tip.imaginaryParts`
* `FurtherTheory.Faithful.Tip.kink`: the sum of the two lengths, as a function on the moduli space.

## Main results

* `FurtherTheory.Faithful.Tip.abs_kink_sub_le`: it is Lipschitz continuous in the representation.
* `FurtherTheory.Faithful.Tip.isEntrySmoothAt_kink`: it is smooth at irreducible representations.
-/

open Quaternion Filter Topology Matrix FlatConnection QuantumRep.SUn
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Tip

/-- The commutators of the members of a quadruple. -/
def commutators (a : Quadruple) : PiLp 2 fun _ : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => ℍ[ℝ] :=
  WithLp.toLp 2 fun x => a x.1 * a x.2 - a x.2 * a x.1

/-- The imaginary parts of the members of a quadruple. -/
def imaginaryParts (a : Quadruple) : PiLp 2 fun _ : Fin 2 × Fin 2 => ℍ[ℝ] :=
  WithLp.toLp 2 fun x => a x - star (a x)

/-- The sum of the lengths of the vectors of the commutators and of the imaginary parts. -/
def quadKink (a : Quadruple) : ℝ := ‖commutators a‖ + ‖imaginaryParts a‖

theorem quadKink_conjQuad {k : ℍ[ℝ]} (hk : ‖k‖ = 1) (a : Quadruple) :
    quadKink (conjQuad k a) = quadKink a := by
  have h1 : ∀ p q, k * p * star k - k * q * star k = k * (p - q) * star k :=
    fun p q => by rw [mul_sub, sub_mul]
  simp only [quadKink, PiLp.norm_eq_of_L2, commutators, imaginaryParts, conjQuad, conj_mul_conj hk,
    star_conj, h1, norm_mul, norm_star, hk, one_mul, mul_one]

theorem contDiff_commutators : ContDiff ℝ ∞ commutators :=
  contDiff_piLp' _ fun _ => ((contDiff_apply ℝ _ _).mul (contDiff_apply ℝ _ _)).sub
    ((contDiff_apply ℝ _ _).mul (contDiff_apply ℝ _ _))

theorem contDiff_imaginaryParts : ContDiff ℝ ∞ imaginaryParts :=
  contDiff_piLp' _ fun _ => (contDiff_apply ℝ _ _).sub (contDiff_star.comp (contDiff_apply ℝ _ _))

theorem commutators_eq_zero_iff {a : Quadruple} : commutators a = 0 ↔ IsCommuting a := by
  refine ⟨fun h x y => sub_eq_zero.1 (congrArg (fun v : PiLp 2 _ => v (x, y)) h), fun h => ?_⟩
  ext1 x
  exact sub_eq_zero.2 (h x.1 x.2)

theorem continuous_quadKink : Continuous quadKink :=
  contDiff_commutators.continuous.norm.add contDiff_imaginaryParts.continuous.norm

/-- The function is smooth where the members do not commute. -/
theorem contDiffAt_quadKink {a : Quadruple} (h : ¬ IsCommuting a) : ContDiffAt ℝ ∞ quadKink a := by
  refine (contDiff_commutators.contDiffAt.norm ℝ fun h0 => h (commutators_eq_zero_iff.1 h0)).add
    (contDiff_imaginaryParts.contDiffAt.norm ℝ fun h0 => h fun x y => ?_)
  have h1 : star (a x) = a x :=
    (sub_eq_zero.1 (congrArg (fun v : PiLp 2 _ => v x) h0)).symm
  rw [Quaternion.star_eq_self.1 h1]
  exact Quaternion.coe_commute _ _

/-- The sum of the lengths of the vectors of the commutators and of the imaginary parts of a
representation, as a function of its class. -/
def kink (m : SpecialUnitaryModuli 2 2 0) : ℝ := quadKink (quad (Quotient.out m))

theorem kink_mk (ρ : Rep) : kink (Quotient.mk'' ρ) = quadKink (quad ρ) := by
  obtain ⟨k, hk, h⟩ := mk_eq_iff.1 (Quotient.out_eq' (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0))
  rw [← h, quadKink_conjQuad hk]
  rfl

theorem continuous_kink : Continuous kink :=
  isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    ((continuous_quadKink.comp continuous_quad).congr fun ρ => (kink_mk ρ).symm)

theorem norm_le_sqrt_card_mul {ι : Type*} [Fintype ι] (v : PiLp 2 fun _ : ι => ℍ[ℝ]) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, ‖v i‖ ≤ c) : ‖v‖ ≤ √(Fintype.card ι) * c := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2

/-- The function is Lipschitz continuous in the representation. -/
theorem abs_kink_sub_le (ρ ρ' : Rep) :
    |kink (Quotient.mk'' ρ) - kink (Quotient.mk'' ρ')| ≤ 20 * ‖quad ρ - quad ρ'‖ := by
  set r := ‖quad ρ - quad ρ'‖ with hr
  have h0 : 0 ≤ r := norm_nonneg _
  have h1 : ∀ x, ‖quad ρ x - quad ρ' x‖ ≤ r := fun x => norm_le_pi_norm (quad ρ - quad ρ') x
  have h2 : ∀ x y, ‖quad ρ x * quad ρ y - quad ρ' x * quad ρ' y‖ ≤ 2 * r := fun x y => by
    have e : quad ρ x * quad ρ y - quad ρ' x * quad ρ' y =
        quad ρ x * (quad ρ y - quad ρ' y) + (quad ρ x - quad ρ' x) * quad ρ' y := by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, isUnitary_quad ρ x, isUnitary_quad ρ' y, one_mul, mul_one]
    linarith [h1 x, h1 y]
  have h3 : ‖commutators (quad ρ) - commutators (quad ρ')‖ ≤ 16 * r := by
    refine (norm_le_sqrt_card_mul _ (c := 4 * r) (by positivity) fun x => ?_).trans_eq ?_
    · have e : (commutators (quad ρ) - commutators (quad ρ')) x =
          (quad ρ x.1 * quad ρ x.2 - quad ρ' x.1 * quad ρ' x.2) -
            (quad ρ x.2 * quad ρ x.1 - quad ρ' x.2 * quad ρ' x.1) := sub_sub_sub_comm _ _ _ _
      rw [e]
      linarith [norm_sub_le (quad ρ x.1 * quad ρ x.2 - quad ρ' x.1 * quad ρ' x.2)
        (quad ρ x.2 * quad ρ x.1 - quad ρ' x.2 * quad ρ' x.1), h2 x.1 x.2, h2 x.2 x.1]
    · have e : (Fintype.card ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ℝ) = 4 ^ 2 := by norm_num
      rw [e, Real.sqrt_sq (by norm_num)]
      ring
  have h4 : ‖imaginaryParts (quad ρ) - imaginaryParts (quad ρ')‖ ≤ 4 * r := by
    refine (norm_le_sqrt_card_mul _ (c := 2 * r) (by positivity) fun x => ?_).trans_eq ?_
    · have e : (imaginaryParts (quad ρ) - imaginaryParts (quad ρ')) x =
          (quad ρ x - quad ρ' x) - star (quad ρ x - quad ρ' x) := by
        rw [star_sub]
        exact sub_sub_sub_comm _ _ _ _
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_star]
      linarith [h1 x]
    · have e : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 2 ^ 2 := by norm_num
      rw [e, Real.sqrt_sq (by norm_num)]
      ring
  rw [kink_mk, kink_mk, quadKink, quadKink, add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  linarith [abs_norm_sub_norm_le (commutators (quad ρ)) (commutators (quad ρ')),
    abs_norm_sub_norm_le (imaginaryParts (quad ρ)) (imaginaryParts (quad ρ'))]

/-- The function is smooth at irreducible representations. -/
theorem isEntrySmoothAt_kink {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (t : T) {ρ : Rep}
    (h : (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0) ∈ irreducibleModuli 2 2 0) :
    IsEntrySmoothAt (fun (_ : T) ρ => kink (Quotient.mk'' ρ)) t ρ := by
  let A : (Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℂ) → Quadruple := fun e x => ofMatrixCLM (of (e x))
  have hA : ContDiff ℝ ∞ A := contDiff_pi.2 fun x =>
    ofMatrixCLM.contDiff.comp (contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) x)
  refine ⟨fun y => quadKink (A y.2), ContDiffAt.comp (g := quadKink) (t, entries ρ)
    (contDiffAt_quadKink (mk_mem_irreducibleModuli.1 h)) (hA.comp contDiff_snd).contDiffAt,
    Eventually.of_forall fun y => kink_mk y.2⟩

end FurtherTheory.Faithful.Tip
