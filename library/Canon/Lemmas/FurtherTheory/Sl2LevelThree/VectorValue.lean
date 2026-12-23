/-
The quantum trace of the vector module of `sl₂` on braids at the twelfth roots of unity.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.VectorTrace
import Canon.Lemmas.Hecke.IsOcneanuTrace
import Canon.Lemmas.Braid.ExponentSum

/-!
# The vector module of `sl₂` at a twelfth root of unity

Let `t` satisfy `t ^ 12 = 1` and `t ^ 4 ≠ 1`, so that `v = t ^ 2` has a vanishing quantum
integer `[3]`.  The Markov parameter of the vector module is then the root `-v⁻¹` of the Hecke
relation, so the Ocneanu trace is the character `T ↦ -v⁻¹`.  The quantum trace of a braid on `n`
strands is therefore `[2] ^ n` times the power of `-t⁻³` by the exponent sum
(`FurtherTheory.Sl2LevelThree.trace_powOp_mul_wordOp_vectorCrossing`).
-/

open scoped Kronecker

namespace FurtherTheory.Sl2LevelThree

open QuantumInvariant QuantumInvariant.IsLinkValue HeckeAlgebraB

variable {K : Type*} [Field K]

section Character

variable {a b μ : K} (hμ : μ * μ = a * μ + b)

/-- The character of the Hecke algebra that sends every generator to a root of the quadratic
relation. -/
noncomputable def rootCharacter (n : ℕ) : HeckeAlgebraB K a b n →ₐ[K] K :=
  HeckeAlgebraB.lift _ _ (fun _ => μ) (fun _ => by simpa using hμ) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

/-- The value of the character on a generator. -/
theorem rootCharacter_T (n : ℕ) (i : Fin (n - 1)) : rootCharacter hμ n (T a b i) = μ :=
  lift_T _ _ _ _ _ _ _

/-- The characters form an Ocneanu trace whose parameter is the root. -/
theorem isOcneanuTrace_rootCharacter :
    IsOcneanuTrace a b μ (fun n => (rootCharacter hμ n).toLinearMap) := by
  have hincl : ∀ n, (rootCharacter hμ (n + 1)).comp (incl a b (Nat.le_succ n)) =
      rootCharacter hμ n := fun n => algHom_ext _ _ fun i => by
    rw [AlgHom.comp_apply, incl_T, rootCharacter_T, rootCharacter_T]
  refine IsOcneanuTrace.of_markov (fun n => map_one (rootCharacter hμ n))
    (fun n x => DFunLike.congr_fun (hincl n) x)
    fun n u w => ?_
  have h : ∀ x, rootCharacter hμ (n + 2) (incl a b (Nat.le_succ (n + 1)) x) =
      rootCharacter hμ (n + 1) x := fun x => DFunLike.congr_fun (hincl (n + 1)) x
  simp only [AlgHom.toLinearMap_apply, map_mul, h, rootCharacter_T]
  ring

end Character

/-- A sum over the states of three slots as an iterated sum. -/
theorem sum_three {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid R]
    (F : (Fin 3 → ι) → R) : ∑ f, F f = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
  let e : ι × ι × ι ≃ (Fin 3 → ι) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun f => (f 0, f 1, f 2)
      left_inv := fun p => rfl
      right_inv := fun f => funext fun i => by fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

variable (t : Kˣ)

/-- The crossing of two vector modules of `sl₂` solves the Yang–Baxter equation for every
parameter. -/
theorem vectorCrossing_one_yangBaxter :
    siteOp (n := 3) 0 (vectorCrossing t (n := 1)) * siteOp (n := 3) 1 (vectorCrossing t) *
        siteOp (n := 3) 0 (vectorCrossing t) =
      siteOp (n := 3) 1 (vectorCrossing t) * siteOp (n := 3) 0 (vectorCrossing t) *
        siteOp (n := 3) 1 (vectorCrossing t) := by
  have ht : (t : K) ≠ 0 := t.ne_zero
  have h0 : ∀ (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) a b c d e f,
      siteOp (n := 3) 0 X ![a, b, c] ![d, e, f] = if c = f then X (a, b) (d, e) else 0 := by
    intro X a b c d e f
    by_cases h : c = f <;> simp [siteOp, Fin.forall_fin_succ, h]
  have h1 : ∀ (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) a b c d e f,
      siteOp (n := 3) 1 X ![a, b, c] ![d, e, f] = if a = d then X (b, c) (e, f) else 0 := by
    intro X a b c d e f
    by_cases h : a = d <;> simp [siteOp, Fin.forall_fin_succ, h]
  set C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K := vectorCrossing t (n := 1) with hC
  set α : K := (t : K) with hα
  set β : K := (t : K)⁻¹ with hβ
  have hαβ : α * β = 1 := mul_inv_cancel₀ ht
  have c00 : ∀ q, C (0, 0) q = if q = (0, 0) then α else 0 := by
    rintro ⟨c, d⟩
    fin_cases c <;> fin_cases d <;> simp [hC, vectorCrossing, hα]
  have c11 : ∀ q, C (1, 1) q = if q = (1, 1) then α else 0 := by
    rintro ⟨c, d⟩
    fin_cases c <;> fin_cases d <;> simp [hC, vectorCrossing, hα]
  have c01 : ∀ q, C (0, 1) q =
      if q = (0, 1) then β * (α ^ 2 - β ^ 2) else if q = (1, 0) then β else 0 := by
    rintro ⟨c, d⟩
    fin_cases c <;> fin_cases d <;> simp [hC, vectorCrossing, hα, hβ]
  have c10 : ∀ q, C (1, 0) q = if q = (0, 1) then β else 0 := by
    rintro ⟨c, d⟩
    fin_cases c <;> fin_cases d <;> simp [hC, vectorCrossing, hβ]
  have p01 : ∀ a b c d e f, (siteOp (n := 3) 0 C * siteOp (n := 3) 1 C :
      Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) K) ![a, b, c] ![d, e, f] =
      ∑ g, C (a, b) (d, g) * C (g, c) (e, f) := by
    intro a b c d e f
    simp only [Matrix.mul_apply, sum_three, h0, h1]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, mul_ite]
  have p10 : ∀ a b c d e f, (siteOp (n := 3) 1 C * siteOp (n := 3) 0 C :
      Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) K) ![a, b, c] ![d, e, f] =
      ∑ g, C (b, c) (g, f) * C (a, g) (d, e) := by
    intro a b c d e f
    simp only [Matrix.mul_apply, sum_three, h0, h1]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, mul_ite]
  have key : ∀ a b c d e f : Fin 2,
      (siteOp (n := 3) 0 C * siteOp (n := 3) 1 C * siteOp (n := 3) 0 C :
        Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) K) ![a, b, c] ![d, e, f] =
      (siteOp (n := 3) 1 C * siteOp (n := 3) 0 C * siteOp (n := 3) 1 C :
        Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) K) ![a, b, c] ![d, e, f] := by
    intro a b c d e f
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_three, sum_three]
    simp only [p01, p10, h0, h1, Fin.sum_univ_two]
    clear_value C
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [c00, c01, c10, c11] <;>
      fin_cases d <;> fin_cases e <;> fin_cases f <;> simp <;> grind
  ext x y
  have hx : ∀ g : Fin 3 → Fin 2, g = ![g 0, g 1, g 2] := fun g => funext fun i => by
    fin_cases i <;> rfl
  rw [hx x, hx y]
  exact key _ _ _ _ _ _

variable {t} (h12 : (t : K) ^ 12 = 1) (h4 : (t : K) ^ 4 ≠ 1)

include h12 h4 in
/-- A twelfth root of unity whose fourth power is not one satisfies `t ^ 8 + t ^ 4 + 1 = 0`. -/
theorem pow_eight_add_pow_four_add_one : (t : K) ^ 8 + (t : K) ^ 4 + 1 = 0 := by
  have h : ((t : K) ^ 4 - 1) * ((t : K) ^ 8 + (t : K) ^ 4 + 1) = 0 := by
    linear_combination h12
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h4)

include h12 h4 in
/-- **The quantum trace of a braid in the vector module of `sl₂` at a twelfth root of unity.**
It is `[2] ^ n` times the power of `-t⁻³` by the exponent sum of the word. -/
theorem trace_powOp_mul_wordOp_vectorCrossing {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (powOp (Matrix.diagonal ![((t : K) ^ 2)⁻¹, (t : K) ^ 2]) *
        wordOp (vectorCrossing t (n := 1)) w : Matrix (Fin n → Fin 2) (Fin n → Fin 2) K).trace =
      ((t : K) ^ 2 + ((t : K) ^ 2)⁻¹) ^ n *
        (-((t : K) ^ 3)⁻¹) ^ Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  have ht : (t : K) ≠ 0 := t.ne_zero
  have h8 := pow_eight_add_pow_four_add_one h12 h4
  have hz : ((hS t 1 : Kˣ) : K) - ((hS t 1 : Kˣ) : K)⁻¹ ≠ 0 := by
    simp only [hS, Units.val_pow_eq_pow_val]
    intro h
    refine h4 ?_
    field_simp at h
    linear_combination h
  have hcirc : Homfly.circleValue (hV t 1) (hS t 1) = (t : K) ^ 2 + ((t : K) ^ 2)⁻¹ := by
    rw [Homfly.circleValue, div_eq_iff hz]
    simp only [hS, hV, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_inv]
    field_simp
    ring
  have hδ : Homfly.circleValue (hV t 1) (hS t 1) ≠ 0 := by
    rw [hcirc]
    intro h
    refine h4 ?_
    field_simp at h
    have h' : (t : K) ^ 8 = 1 := by linear_combination ((t : K) ^ 4 - 1) * h
    have h'' : (t : K) ^ 12 = (t : K) ^ 8 * (t : K) ^ 4 := by ring
    rw [h12, h', one_mul] at h''
    exact h''.symm
  set G : Matrix (Fin 2) (Fin 2) K :=
    Matrix.diagonal ![((t : K) ^ 2)⁻¹, (t : K) ^ 2] with hG'
  have hG : vectorCrossing t (n := 1) * (G ⊗ₖ G) = (G ⊗ₖ G) * vectorCrossing t := by
    rw [hG', Matrix.diagonal_kronecker_diagonal]
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [vectorCrossing] <;> ring
  have htr : G.trace = Homfly.circleValue (hV t 1) (hS t 1) := by
    rw [hcirc, hG', Matrix.trace_diagonal, Fin.sum_univ_two]
    simp [add_comm]
  have hpos : ∀ a b : Fin 2, ∑ p, ∑ q, G q p * vectorCrossing t (n := 1) (a, p) (b, q) =
      ((hX t : Kˣ) : K) * ((hV t 1 : Kˣ) : K)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) K) a b := by
    intro a b
    simp only [hX, hV, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_inv]
    fin_cases a <;> fin_cases b <;> simp [G, vectorCrossing, Fin.sum_univ_two]
    all_goals field_simp
    all_goals ring
  have hμ : (-((hS t 1 : Kˣ) : K)⁻¹) * (-((hS t 1 : Kˣ) : K)⁻¹) =
      (((hS t 1 : Kˣ) : K) - ((hS t 1 : Kˣ) : K)⁻¹) * (-((hS t 1 : Kˣ) : K)⁻¹) + 1 := by
    field_simp
    ring
  have hpar : (((hS t 1 : Kˣ) : K) - ((hS t 1 : Kˣ) : K)⁻¹) / (1 - ((hV t 1 : Kˣ) : K) ^ 2) =
      -((hS t 1 : Kˣ) : K)⁻¹ := by
    simp only [hS, hV, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    have hne : (1 : K) - (((t : K) ^ ((1 + 1) ^ 2))⁻¹) ^ 2 ≠ 0 := by
      intro h
      refine h4 ?_
      field_simp at h
      have h'' : (t : K) ^ 12 = (t : K) ^ 8 * (t : K) ^ 4 := by ring
      rw [h12, show (t : K) ^ 8 = 1 by linear_combination h, one_mul] at h''
      exact h''.symm
    rw [div_eq_iff hne]
    field_simp
    linear_combination ((t : K) ^ 4 - 1) * h8
  let : Invertible (1 : K) := invertibleOne
  have htrace := skeinTrace_eq_trace (vectorCrossing t) (isUnit_det_vectorCrossing t)
    (vectorCrossing_one_yangBaxter t) (vectorCrossing_skein t) G (hV t 1) hG hδ htr hpos n
    (Homfly.SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk n (FreeGroup.mk w)))
  rw [skeinOp_ofBraid, braidOp_mk, MulOpposite.unop_op] at htrace
  rw [← htrace, Homfly.skeinTrace_ofBraid (hX t) (hV t 1) (hS t 1)
    (tr := fun n => (rootCharacter hμ n).toLinearMap)
    (hpar.symm ▸ isOcneanuTrace_rootCharacter hμ), hcirc]
  let e : Braid.BraidGroup n →* K :=
    { toFun := fun β => (-((hS t 1 : Kˣ) : K)⁻¹) ^
        Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)
      map_one' := by simp
      map_mul' := fun β γ => by
        rw [map_mul (Braid.BraidGroup.exponentSum n), toAdd_mul,
          zpow_add₀ (neg_ne_zero.2 (inv_ne_zero (Units.ne_zero _)))] }
  have he : ((rootCharacter hμ n).toMonoidHom.comp (braidHom _ _ n)) = e :=
    Braid.BraidGroup.monoidHom_ext fun i => by
      show rootCharacter hμ n (braidHom _ _ n (Braid.BraidGroup.σ i)) = e (Braid.BraidGroup.σ i)
      rw [show braidHom (((hS t 1 : Kˣ) : K) - ((hS t 1 : Kˣ) : K)⁻¹) 1 n
        (Braid.BraidGroup.σ i) = T _ _ i by simp [braidHom, braidUnitHom, unitT], rootCharacter_T]
      simp [e, Braid.BraidGroup.exponentSum]
  have hb := DFunLike.congr_fun he (Braid.BraidGroup.mk n (FreeGroup.mk w))
  simp only [MonoidHom.comp_apply] at hb
  rw [show (rootCharacter hμ n).toLinearMap (braidHom _ _ n
    (Braid.BraidGroup.mk n (FreeGroup.mk w))) = _ from hb, mul_assoc]
  congr 1
  simp only [e, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← mul_zpow]
  congr 1
  simp only [hX, hS, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  field_simp

end FurtherTheory.Sl2LevelThree
