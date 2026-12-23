/-
Twists of representations of a surface group of genus two in SU(2) without common fixed classes.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Twist

/-!
# Fixed classes of twists in genus two

On the moduli space of flat `SU(2)`-connections on a closed surface of genus two every non-trivial
twist by a character of order two has a partner such that no class is fixed by both.

## Main result

* `FurtherTheory.Faithful.exists_partner`
-/

open FlatConnection Matrix QuantumRep.SUn
open scoped commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

/-- Vectors that are parallel to a non-zero vector are parallel. -/
theorem parallel_of_parallel {ι : Type*} {u v k : ι → ℂ} (hk : k ≠ 0)
    (hu : ∀ i j, u i * k j = u j * k i) (hv : ∀ i j, v i * k j = v j * k i) (i j : ι) :
    u i * v j = u j * v i := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hk
  refine mul_right_cancel₀ hl ?_
  linear_combination u i * hv j l + v l * hu i j - u j * hv i l

/-- Two-by-two matrices that commute with a third one, which is not a scalar, commute. -/
theorem commute_of_commute {A B K : Matrix (Fin 2) (Fin 2) ℂ} (hK : ∀ a : ℂ, K ≠ a • 1)
    (hA : A * K = K * A) (hB : B * K = K * B) : A * B = B * A := by
  let w : Matrix (Fin 2) (Fin 2) ℂ → Fin 3 → ℂ := fun X => ![X 0 0 - X 1 1, X 0 1, X 1 0]
  have hw : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y = Y * X ↔
      ∀ i j, w X i * w Y j = w X j * w Y i := fun X Y => by
    constructor
    · intro h
      have h00 := congrFun₂ h 0 0
      have h01 := congrFun₂ h 0 1
      have h10 := congrFun₂ h 1 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
      have e : w X 0 * w Y 1 = w X 1 * w Y 0 ∧ w X 0 * w Y 2 = w X 2 * w Y 0 ∧
          w X 1 * w Y 2 = w X 2 * w Y 1 := by
        simp only [w, Matrix.cons_val]
        exact ⟨by linear_combination h01, by linear_combination -h10, by linear_combination h00⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        first | rfl | exact e.1 | exact e.2.1 | exact e.2.2 | exact e.1.symm | exact e.2.1.symm |
          exact e.2.2.symm
    · intro h
      have e1 := h 0 1
      have e2 := h 0 2
      have e3 := h 1 2
      simp only [w, Matrix.cons_val] at e1 e2 e3
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]
      · linear_combination e3
      · linear_combination e1
      · linear_combination -e2
      · linear_combination -e3
  have hK' : w K ≠ 0 := fun h => hK (K 0 0) (by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all [w, sub_eq_zero])
  exact (hw A B).2 (parallel_of_parallel hK' ((hw A K).1 hA) ((hw B K).1 hB))

/-- A representation whose class a twist fixes is conjugate to its twist. -/
theorem exists_conj_of_isTwist {g n : ℕ} {d : ZMod n} {χ : Fin g × Fin 2 → ZMod n}
    {ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)}
    (h : QuantumModuli.IsTwist χ (Quotient.mk'' ρ : SpecialUnitaryModuli g n d) (Quotient.mk'' ρ)) :
    ∃ k : specialUnitaryGroup (Fin n) ℂ, ∀ x,
      k * ρ.1 (some x) = (specialUnitaryCentre n (χ x)).1 * ρ.1 (some x) * k := by
  obtain ⟨ρ₁, ρ₂, h₁, h₂, hχ⟩ := h
  obtain ⟨a, rfl⟩ := Quotient.exact h₁
  obtain ⟨b, rfl⟩ := Quotient.exact h₂
  refine ⟨(ConjAct.ofConjAct a)⁻¹ * ConjAct.ofConjAct b, fun x => ?_⟩
  have hx : ConjAct.ofConjAct b * ρ.1 (some x) * (ConjAct.ofConjAct b)⁻¹ =
      (specialUnitaryCentre n (χ x)).1 *
        (ConjAct.ofConjAct a * ρ.1 (some x) * (ConjAct.ofConjAct a)⁻¹) := hχ x
  have hz := Subgroup.mem_center_iff.1 (specialUnitaryCentre n (χ x)).2 (ConjAct.ofConjAct a)⁻¹
  rw [mul_inv_eq_iff_eq_mul] at hx
  rw [mul_assoc, hx, ← mul_assoc, ← mul_assoc, hz]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- The central value of the character with value one is `-1`. -/
theorem specialUnitaryCentre_two_one : (specialUnitaryCentre 2 1).1.1 = -1 := by
  have h : Complex.exp ((2 * Real.pi * (1 : ZMod 2).val / (2 : ℕ) : ℝ) * Complex.I) = -1 := by
    rw [ZMod.val_one, ← Complex.exp_pi_mul_I]
    congr 2
    push_cast
    ring
  exact (congrArg (· • (1 : Matrix (Fin 2) (Fin 2) ℂ)) h).trans (neg_one_smul ℂ 1)

theorem specialUnitaryCentre_two_zero : (specialUnitaryCentre 2 0).1.1 = 1 := by
  have h : Complex.exp ((2 * Real.pi * (0 : ZMod 2).val / (2 : ℕ) : ℝ) * Complex.I) = 1 := by
    simp
  exact (congrArg (· • (1 : Matrix (Fin 2) (Fin 2) ℂ)) h).trans (one_smul ℂ 1)

/-- In genus two the commutators of the two handles are inverse to each other. -/
theorem commutator_mul_commutator (ρ : centralHolonomyVariety 2 _ (specialUnitaryCentre 2 0)) :
    ⁅ρ.1 (some (0, 0)), ρ.1 (some (0, 1))⁆ * ⁅ρ.1 (some (1, 0)), ρ.1 (some (1, 1))⁆ = 1 := by
  have h := ρ.2.1 _ (Set.mem_insert _ _)
  have h1 : (FreeGroup.lift ρ.1).comp (FreeGroup.map some) =
      FreeGroup.lift fun x => ρ.1 (some x) := FreeGroup.ext_hom _ _ fun x => by simp
  rw [map_mul, map_inv, FreeGroup.lift_apply_of, ← MonoidHom.comp_apply, h1, mul_inv_eq_one,
    ρ.2.2, mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod] at h
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, map_commutatorElement, FreeGroup.lift_apply_of] at h
  exact h.trans (Subtype.ext specialUnitaryCentre_two_zero)

/-- **Partners**: every non-trivial twist has a partner with which it has no common fixed class. -/
theorem exists_partner {χ : Fin 2 × Fin 2 → ZMod 2} (hχ : χ ≠ 0) :
    ∃ χ' : Fin 2 × Fin 2 → ZMod 2, ∀ m : SpecialUnitaryModuli 2 2 0,
      QuantumModuli.IsTwist χ m m → ¬ QuantumModuli.IsTwist χ' m m := by
  classical
  obtain ⟨⟨i, j⟩, hij⟩ := Function.ne_iff.1 hχ
  have hij' : χ (i, j) = 1 := by
    generalize χ (i, j) = c at hij
    fin_cases c
    · exact absurd rfl hij
    · rfl
  refine ⟨Pi.single (i, 1 - j) 1, fun m h h' => ?_⟩
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_mk.surjective m
  obtain ⟨k, hk⟩ := exists_conj_of_isTwist h
  obtain ⟨k', hk'⟩ := exists_conj_of_isTwist h'
  have hu : ∀ a b : specialUnitaryGroup (Fin 2) ℂ, a.1 * b.1 ≠ -(a.1 * b.1) := fun a b h0 => by
    have h1 : (a * b).1 = 0 := by
      have h := eq_neg_iff_add_eq_zero.1 h0
      rw [← two_smul ℂ] at h
      exact (smul_eq_zero.1 h).resolve_left two_ne_zero
    have h2 := congrArg Subtype.val (mul_inv_cancel (a * b))
    rw [Submonoid.coe_mul, h1, zero_mul] at h2
    exact zero_ne_one h2
  have hs : ∀ {a b : specialUnitaryGroup (Fin 2) ℂ}, a.1 * b.1 = -(b.1 * a.1) →
      ∀ c : ℂ, a.1 ≠ c • 1 := fun {a b} h0 c hc => hu b a (by
    rw [← h0, hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  have hanti : ∀ {χ : Fin 2 × Fin 2 → ZMod 2} {k : specialUnitaryGroup (Fin 2) ℂ} {x},
      k * ρ.1 (some x) = (specialUnitaryCentre 2 (χ x)).1 * ρ.1 (some x) * k → χ x = 1 →
      k.1 * (ρ.1 (some x)).1 = -((ρ.1 (some x)).1 * k.1) := fun {χ k x} h hx => by
    have := congrArg Subtype.val h
    rwa [hx, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, specialUnitaryCentre_two_one,
      neg_one_mul, neg_mul] at this
  have hcomm : ∀ x, x ≠ (i, 1 - j) → (ρ.1 (some x)).1 * k'.1 = k'.1 * (ρ.1 (some x)).1 :=
    fun x hx => by
      have := congrArg Subtype.val (hk' x)
      rw [Pi.single_eq_of_ne hx, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
        specialUnitaryCentre_two_zero, one_mul] at this
      exact this.symm
  have hA := hanti (hk (i, j)) hij'
  have hB := hanti (hk' (i, 1 - j)) (Pi.single_eq_same _ _)
  have hk's := hs hB
  -- the commutator of the other handle, and hence of this one, is trivial
  have hother : ⁅ρ.1 (some (1 - i, 0)), ρ.1 (some (1 - i, 1))⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.2 (Subtype.ext (commute_of_commute hk's
      (hcomm _ (by fin_cases i <;> simp)) (hcomm _ (by fin_cases i <;> simp))))
  have hthis : ⁅ρ.1 (some (i, 0)), ρ.1 (some (i, 1))⁆ = 1 := by
    have := commutator_mul_commutator ρ
    fin_cases i
    · exact (mul_eq_one_iff_eq_inv.1 this).trans (by rw [inv_eq_one]; exact hother)
    · exact (mul_eq_one_iff_inv_eq.1 this).symm.trans (by rw [inv_eq_one]; exact hother)
  have hAB : (ρ.1 (some (i, 1 - j))).1 * (ρ.1 (some (i, j))).1 =
      (ρ.1 (some (i, j))).1 * (ρ.1 (some (i, 1 - j))).1 := by
    have := congrArg Subtype.val (commutatorElement_eq_one_iff_mul_comm.1 hthis)
    fin_cases j
    · exact this.symm
    · exact this
  have hA' : ∀ c : ℂ, (ρ.1 (some (i, j))).1 ≠ c • 1 := hs (by rw [hA, neg_neg])
  refine hu k' (ρ.1 (some (i, 1 - j))) ?_
  conv_rhs => rw [commute_of_commute hA' (hcomm _ (by fin_cases j <;> simp)).symm hAB]
  exact hB

end FurtherTheory.Faithful
