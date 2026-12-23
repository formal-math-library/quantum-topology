/-
The average over the lines of a seam shifts the propagator.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.CombinedState
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.SeamTensor
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedState
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PairContraction

/-!
# The average over the lines of a seam

For two families of residual fields of the pieces that the seam pairs, one contraction of a
functional on their lines is the contraction of pairs of coordinates with the kernel made of the
products of the two families.

## Main definitions

* `FurtherTheorems.BVBFVGluing.pairedKernel`: the kernel.
* `FurtherTheorems.BVBFVGluing.kernelContraction`: the contraction of pairs of coordinates.

## Main results

* `FurtherTheorems.BVBFVGluing.entryContraction_pairedLine`: one contraction.
* `FurtherTheorems.BVBFVGluing.iterate_entryContraction_pairedLine`: iterated contractions.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {ι J : Type} [Fintype J] {p : J → ℕ} {u v : J → c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ}

/-- The kernel made of the products of the two families. -/
def pairedKernel {ρ : Type} (n : ℕ) (p : J → ℕ) (u v : J → ρ → ℝ) (r s : ρ) : ℝ :=
  ∑ j, QuantisationTheory.BVBFV.pairingSign n (p j + 1) * (u j r * v j s)

/-- The pairs of residual coordinates of neighbouring form degrees. -/
abbrev JoinedPair : Type :=
  {s : (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) //
    joinedDegree c₁ c₂ s.2 = joinedDegree c₁ c₂ s.1 + 1}

/-- One contraction of the pairs of coordinates with a kernel. -/
def kernelContraction [Fintype ι]
    (K : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ)
    (X : List (gluedVariables c₁ c₂ G ι).Point → StateRing)
    (l : List (gluedVariables c₁ c₂ G ι).Point) : StateRing :=
  constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
    ∑ i, ∑ s : JoinedPair c₁ c₂, constantCoefficient (K s.1.1 s.1.2 : ℂ) 0 *
      X (residualEntry G c₁ c₂ ((false, i, s.1.2), 1) ::
        residualEntry G c₁ c₂ ((true, i, s.1.1), 1) :: l)

omit [Fintype J] in
/-- A combination along a vector of one kind and component. -/
theorem sum_componentVector_smul {ρ : Type} [Fintype ρ] [Fintype ι] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (k : Bool) (i : ι) (a : ρ → ℝ) (f : Bool × ι × ρ → E) :
    ∑ y, componentVector k i a y • f y = ∑ r, a r • f (k, i, r) := by
  simp only [componentVector_apply, ite_smul, zero_smul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k
    (fun b _ hb => Finset.sum_eq_zero fun z _ => if_neg fun e => hb e.1)
    (fun h => absurd (Finset.mem_univ k) h), Fintype.sum_prod_type,
    Finset.sum_eq_single i
    (fun b _ hb => Finset.sum_eq_zero fun z _ => if_neg fun e => hb e.2)
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

variable [Fintype ι]

/-- **One contraction on the lines is a contraction of pairs of coordinates.** -/
theorem entryContraction_pairedLine
    (hu : ∀ j r, joinedDegree c₁ c₂ r ≠ p j → u j r = 0)
    (hv : ∀ j r, joinedDegree c₁ c₂ r ≠ p j + 1 → v j r = 0)
    {X : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hX : X ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
    (l : List (gluedVariables c₁ c₂ G ι).Point) :
    constantCoefficient (Complex.I / 2) 1 * entryContraction G c₁ c₂
        (lineTensor c₁ c₂ (fun r => pairedLine u v (lineEquiv ι J r)) (pairedForm ι n p)) X l =
      kernelContraction G c₁ c₂ (pairedKernel n p u v) X l := by
  let F : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) →
      Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → StateRing := fun y z =>
    X (residualEntry G c₁ c₂ (y, 1) :: residualEntry G c₁ c₂ (z, 1) :: l)
  have hswap : ∀ i r s, joinedDegree c₁ c₂ s = joinedDegree c₁ c₂ r + 1 →
      F (true, i, r) (false, i, s) = (-1 : ℝ) ^ (joinedDegree c₁ c₂ r + 1) •
        F (false, i, s) (true, i, r) := fun i r s h => by
    refine (hX.2.2 [] l (residualEntry G c₁ c₂ ((true, i, r), 1))
      (residualEntry G c₁ c₂ ((false, i, s), 1))).trans ?_
    rw [FieldTheoryResults.BVBFV.koszulSign_mul_eq_smul]
    refine congrArg (· • F (false, i, s) (true, i, r)) ?_
    show (((coordinateDegree (joinedDegree c₁ c₂) (true, i, r) *
      coordinateDegree (joinedDegree c₁ c₂) (false, i, s)).negOnePow : ℤ) : ℝ) = _
    rw [← Int.cast_negOnePow_natCast, Int.cast_inj, Units.val_inj, Int.negOnePow_eq_iff]
    simp only [coordinateDegree, if_true, Bool.false_eq_true, if_false, h]
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self (joinedDegree c₁ c₂ r : ℤ)
    refine ⟨(joinedDegree c₁ c₂ r : ℤ) - k - 1, ?_⟩
    push_cast
    linear_combination -hk
  have hline : entryContraction G c₁ c₂ (lineTensor c₁ c₂
      (fun r => pairedLine u v (lineEquiv ι J r)) (pairedForm ι n p)) X l =
        ∑ i, ∑ r, ∑ s, (2 * (-1) ^ (n + 1) * pairedKernel n p u v r s) •
          F (false, i, s) (true, i, r) := by
    have hsum : entryContraction G c₁ c₂ (lineTensor c₁ c₂
        (fun r => pairedLine u v (lineEquiv ι J r)) (pairedForm ι n p)) X l =
          ∑ m : Bool × ι × J, lineSign n p (!m.1, m.2) • ∑ y, pairedLine u v m y •
            ∑ z, pairedLine u v (!m.1, m.2) z • F y z := by
      simp only [entryContraction, lineTensor_pairedLine, Finset.sum_smul, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm]
      simp only [mul_assoc, F]
    rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type,
      Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Bool.not_true, Bool.not_false, pairedLine, sum_componentVector_smul]
    have hright : ∑ r, ∑ s, (2 * (-1) ^ (n + 1) * pairedKernel n p u v r s) •
        F (false, i, s) (true, i, r) = ∑ j, ∑ r, ∑ s, (2 * (-1) ^ (n + 1) *
          (QuantisationTheory.BVBFV.pairingSign n (p j + 1) * (u j r * v j s))) •
            F (false, i, s) (true, i, r) := by
      simp only [pairedKernel, Finset.mul_sum, Finset.sum_smul]
      rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]
    rw [hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (f := fun s r => (lineSign n p (true, i, j) * (v j s * u j r)) •
      F (false, i, s) (true, i, r)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hr : joinedDegree c₁ c₂ r = p j
    swap
    · simp [hu j r hr]
    by_cases hs : joinedDegree c₁ c₂ s = p j + 1
    swap
    · simp [hv j s hs]
    rw [hswap i r s (by rw [hs, hr]), smul_smul, ← add_smul, hr]
    refine congrArg (· • F (false, i, s) (true, i, r)) ?_
    simp only [lineSign]
    have h₁ := pairing_action_sign_true n (p j)
    have h₂ := pairingSign_mul_self n (p j + 1)
    have h₃ : ((-1 : ℝ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
      rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    linear_combination 2 * u j r * v j s *
      ((-1) ^ (n + 1) * QuantisationTheory.BVBFV.pairingSign n (p j + 1) * h₁ -
        actionSign n (p j) * (-1) ^ (p j + 1) *
          (QuantisationTheory.BVBFV.pairingSign n (p j + 1) *
            QuantisationTheory.BVBFV.pairingSign n (p j + 1) * h₃ + h₂))
  have hpairs : ∀ i, ∑ s : JoinedPair c₁ c₂, pairedKernel n p u v s.1.1 s.1.2 •
      F (false, i, s.1.2) (true, i, s.1.1) =
        ∑ r, ∑ s, pairedKernel n p u v r s • F (false, i, s) (true, i, r) := by
    intro i
    rw [← Fintype.sum_prod_type']
    refine (Finset.sum_subtype (Finset.univ.filter fun s : (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) ×
        (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) =>
      joinedDegree c₁ c₂ s.2 = joinedDegree c₁ c₂ s.1 + 1) (fun s => by simp)
        fun s => pairedKernel n p u v s.1 s.2 • F (false, i, s.2) (true, i, s.1)).symm.trans ?_
    refine Finset.sum_filter_of_ne fun s _ h => by_contra fun hne => h ?_
    rw [pairedKernel, Finset.sum_eq_zero, zero_smul]
    intro j _
    by_cases hr : joinedDegree c₁ c₂ s.1 = p j
    · rw [hv j s.2 (by rw [← hr]; exact hne), mul_zero, mul_zero]
    · rw [hu j s.1 hr, zero_mul, mul_zero]
  have hsmul : ∀ (t : ℝ) (a : StateRing), constantCoefficient (t : ℂ) 0 * a = t • a :=
    fun t a => by rw [← algebraMap_eq_constantCoefficient, ← Algebra.smul_def]
  show _ = constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
    ∑ i, ∑ s : JoinedPair c₁ c₂, constantCoefficient (pairedKernel n p u v s.1.1 s.1.2 : ℂ) 0 *
      F (false, i, s.1.2) (true, i, s.1.1)
  simp only [hsmul, hpairs]
  rw [hline]
  simp only [← smul_smul, ← Finset.smul_sum]
  generalize (∑ i, ∑ r, ∑ s, pairedKernel n p u v r s • F (false, i, s) (true, i, r)) = Y
  rw [← hsmul, ← hsmul, ← mul_assoc, ← mul_assoc]
  refine congrArg (· * Y) ?_
  rw [constantCoefficient, constantCoefficient, constantCoefficient, constantCoefficient, ← map_mul,
    ← map_mul, hbarMonomial_mul, hbarMonomial_mul]
  exact congrArg _ (congrArg (hbarMonomial · (1 + 0 + 0)) (by push_cast; ring))

/-- **Iterated contractions on the lines are iterated contractions of pairs of coordinates.** -/
theorem iterate_entryContraction_pairedLine
    (hu : ∀ j r, joinedDegree c₁ c₂ r ≠ p j → u j r = 0)
    (hv : ∀ j r, joinedDegree c₁ c₂ r ≠ p j + 1 → v j r = 0)
    {X : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hX : X ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing) (j : ℕ) :
    (entryContraction G c₁ c₂ (lineTensor c₁ c₂ (fun r => pairedLine u v (lineEquiv ι J r))
        (pairedForm ι n p)))^[j] X ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing ∧
      ∀ l, constantCoefficient ((Complex.I / 2) ^ j) j *
          (entryContraction G c₁ c₂ (lineTensor c₁ c₂ (fun r => pairedLine u v (lineEquiv ι J r))
            (pairedForm ι n p)))^[j] X l =
        (kernelContraction G c₁ c₂ (pairedKernel n p u v))^[j] X l := by
  induction j with
  | zero =>
    refine ⟨hX, fun l => ?_⟩
    simp only [Function.iterate_zero_apply, pow_zero, Nat.cast_zero]
    rw [show constantCoefficient 1 0 = 1 by simp [constantCoefficient, hbarMonomial], one_mul]
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨entryContraction_mem G c₁ c₂ _ ih.1, fun l => ?_⟩
    rw [← funext ih.2, Nat.cast_succ, pow_succ, show constantCoefficient
        ((Complex.I / 2) ^ j * (Complex.I / 2)) ((j : ℤ) + 1) =
        constantCoefficient ((Complex.I / 2) ^ j) j * constantCoefficient (Complex.I / 2) 1 by
      rw [constantCoefficient, constantCoefficient, constantCoefficient, ← map_mul,
        hbarMonomial_mul], mul_assoc, entryContraction_pairedLine G c₁ c₂ hu hv ih.1]
    simp only [kernelContraction, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring

end FurtherTheorems.BVBFVGluing
