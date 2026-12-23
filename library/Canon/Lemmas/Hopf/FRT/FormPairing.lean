/-
The pairing of functions of words by nested cups.
-/
import Canon.Lemmas.Hopf.FRT.WordForms
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The pairing of functions of words by nested cups

The cups pair the first letter of one function with the last letter of the other. For this pairing
the braiding at one position is adjoint to the braiding at the mirror position, as the braiding
turned by half a turn is itself, and the insertion of the cap is adjoint to the contraction with
the cup.

## Main definitions

* `BMW.Datum.pairForm`: the pairing.
* `BMW.Datum.fixedForms`: the fixed functions of one length, a finite-dimensional space.

## Main results

* `BMW.Datum.pairForm_siteOp`, `BMW.Datum.pairForm_capInsert`.
-/

open Finset Matrix Bialgebra.FRT

universe u v

namespace BMW.Datum

variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] (d : Datum k k ι)

/-- The pairing of two functions of words of length `m` by nested cups. -/
def pairForm : ℕ → (List ι → k) → (List ι → k) → k
  | 0, φ, ψ => φ [] * ψ []
  | m + 1, φ, ψ => ∑ a, ∑ b,
      d.C a b * pairForm m (fun z => φ (a :: z)) (fun z => ψ (z ++ [b]))

/-- The pairing depends only on the values at the words of length `m`. -/
theorem pairForm_congr : ∀ (m : ℕ) {φ φ' ψ ψ' : List ι → k},
    (∀ w, w.length = m → φ w = φ' w) → (∀ w, w.length = m → ψ w = ψ' w) →
      d.pairForm m φ ψ = d.pairForm m φ' ψ'
  | 0, _, _, _, _, h, h' => by simp [pairForm, h [] rfl, h' [] rfl]
  | m + 1, _, _, _, _, h, h' => by
    simp only [pairForm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [pairForm_congr m (fun z hz => h (a :: z) (by simp [hz]))
        (fun z hz => h' (z ++ [b]) (by simp [hz]))]

/-- The pairing is linear in the first function. -/
theorem pairForm_sum_left {κ : Type*} (s : Finset κ) (c : κ → k) :
    ∀ (m : ℕ) (g : κ → List ι → k) (ψ : List ι → k),
      d.pairForm m (fun z => ∑ x ∈ s, c x * g x z) ψ = ∑ x ∈ s, c x * d.pairForm m (g x) ψ
  | 0, g, ψ => by simp [pairForm, Finset.sum_mul, mul_assoc]
  | m + 1, g, ψ => by
    simp only [pairForm, pairForm_sum_left s c m fun x z => g x (_ :: z), Finset.mul_sum,
      mul_left_comm (d.C _ _)]
    exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

/-- The pairing is linear in the second function. -/
theorem pairForm_sum_right {κ : Type*} (s : Finset κ) (c : κ → k) :
    ∀ (m : ℕ) (φ : List ι → k) (g : κ → List ι → k),
      d.pairForm m φ (fun z => ∑ x ∈ s, c x * g x z) = ∑ x ∈ s, c x * d.pairForm m φ (g x)
  | 0, φ, g => by simp [pairForm, Finset.mul_sum, mul_left_comm]
  | m + 1, φ, g => by
    simp only [pairForm, pairForm_sum_right s c m _ fun x z => g x (z ++ [_]), Finset.mul_sum,
      mul_left_comm (d.C _ _)]
    exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

/-- The pairing as a bilinear map. -/
def pairBilin (m : ℕ) : (List ι → k) →ₗ[k] (List ι → k) →ₗ[k] k :=
  LinearMap.mk₂ k (d.pairForm m)
    (fun φ φ' ψ => by
      have := d.pairForm_sum_left Finset.univ (fun _ : Bool => 1) m (fun b => cond b φ φ') ψ
      simpa [Pi.add_def] using this)
    (fun c φ ψ => by
      simpa [Pi.smul_def] using d.pairForm_sum_left {()} (fun _ => c) m (fun _ => φ) ψ)
    (fun φ ψ ψ' => by
      have := d.pairForm_sum_right Finset.univ (fun _ : Bool => 1) m φ (fun b => cond b ψ ψ')
      simpa [Pi.add_def] using this)
    fun c φ ψ => by
      simpa [Pi.smul_def] using d.pairForm_sum_right {()} (fun _ => c) m φ (fun _ => ψ)

/-- The bilinear pairing is the pairing by nested cups. -/
@[simp] theorem pairBilin_apply (m : ℕ) (φ ψ : List ι → k) :
    d.pairBilin m φ ψ = d.pairForm m φ ψ := rfl

/-- The braiding turned by half a turn is itself. -/
theorem sum_X_mul_C_mul_C (x y s t : ι) :
    ∑ a, ∑ b, d.X x y a b * (d.C a s * d.C b t) =
      ∑ p, ∑ r, d.C x p * d.C y r * d.X t s r p := by
  calc ∑ a, ∑ b, d.X x y a b * (d.C a s * d.C b t)
      = ∑ a, d.C a s * ∑ b, d.X x y a b * d.C b t := by
        simp only [Finset.mul_sum, mul_left_comm (d.C _ s)]
    _ = ∑ p, d.C x p * (∑ a, d.X y t p a * d.C a s) +
          (d.q - d.q⁻¹) * (d.C x s * d.C y t - d.C t s * d.C x y) := by
        simp only [d.slide_cup x y t, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_sub,
          mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => by ring
        · ring
    _ = _ := by
        simp only [d.slide_cup, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_sub, mul_ite,
          mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
        ring

/-- A braiding at a word with a last letter added. -/
theorem siteOp_snoc : ∀ (i : ℕ) (g : List ι → k) (w y : List ι), i + 2 ≤ w.length →
    d.siteOp i g (w ++ y) = d.siteOp i (fun z => g (z ++ y)) w
  | 0, g, u :: v :: w, y, _ => by simp
  | 0, g, [], y, h => by simp at h
  | 0, g, [u], y, h => by simp at h
  | i + 1, g, [], y, h => by simp at h
  | i + 1, g, u :: w, y, h => by
    simpa using siteOp_snoc i (fun z => g (u :: z)) w y (by simpa using h)

/-- A contraction at a word with letters added at the end. -/
theorem cupContract_snoc : ∀ (i : ℕ) (g : List ι → k) (w y : List ι), i ≤ w.length →
    d.cupContract i g (w ++ y) = d.cupContract i (fun z => g (z ++ y)) w
  | 0, g, w, y, _ => by simp
  | i + 1, g, [], y, h => by simp at h
  | i + 1, g, u :: w, y, h => by
    simpa using cupContract_snoc i (fun z => g (u :: z)) w y (by simpa using h)

/-- A contraction at the end of a word. -/
theorem cupContract_length : ∀ (g : List ι → k) (w : List ι),
    d.cupContract w.length g w = ∑ a, ∑ b, d.C a b * g (w ++ [a, b])
  | g, [] => by simp
  | g, u :: w => by simpa using cupContract_length (fun z => g (u :: z)) w

/-- The braidings at mirror positions are adjoint for the pairing. -/
theorem pairForm_siteOp : ∀ (i m : ℕ) (φ ψ : List ι → k), i + 2 ≤ m →
    d.pairForm m (d.siteOp i φ) ψ = d.pairForm m φ (d.siteOp (m - 2 - i) ψ)
  | 0, n + 2, φ, ψ, _ => by
    have hl : ∀ a₁ a₂, (fun z => d.siteOp 0 φ (a₁ :: a₂ :: z)) =
        fun z => ∑ x : ι × ι, d.X x.1 x.2 a₁ a₂ * φ (x.1 :: x.2 :: z) := fun _ _ => by
      funext z; simp [Fintype.sum_prod_type]
    have hr : ∀ a₁ a₂ b₂ b₁, d.pairForm n (fun z => φ (a₁ :: a₂ :: z))
          (fun z => d.siteOp n ψ (z ++ [b₂] ++ [b₁])) =
        d.pairForm n (fun z => φ (a₁ :: a₂ :: z))
          (fun z => ∑ x : ι × ι, d.X x.1 x.2 b₂ b₁ * ψ (z ++ [x.1] ++ [x.2])) := fun _ _ _ _ =>
      d.pairForm_congr n (fun _ _ => rfl) fun z hz => by
        rw [List.append_assoc, ← hz, show z.length = z.length + 0 from rfl, d.siteOp_append]
        simp [Fintype.sum_prod_type]
    simp only [pairForm, Nat.add_sub_cancel, Nat.sub_zero, hl, hr, pairForm_sum_left,
      pairForm_sum_right, Finset.mul_sum]
    calc ∑ a, ∑ s, ∑ b, ∑ t, ∑ x : ι × ι, d.C a s * (d.C b t * (d.X x.1 x.2 a b *
          d.pairForm n (fun z => φ (x.1 :: x.2 :: z)) fun z => ψ (z ++ [t] ++ [s])))
        = ∑ s, ∑ t, ∑ x : ι × ι, (∑ a, ∑ b, d.X x.1 x.2 a b * (d.C a s * d.C b t)) *
            d.pairForm n (fun z => φ (x.1 :: x.2 :: z)) fun z => ψ (z ++ [t] ++ [s]) := by
          simp only [Finset.sum_mul, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv
            ⟨fun t => (t.2.1, t.2.2.2.1, t.2.2.2.2, t.1, t.2.2.1),
              fun t => (t.2.2.2.1, t.1, t.2.2.2.2, t.2.1, t.2.2.1), fun _ => rfl, fun _ => rfl⟩
            _ _ fun t => by simp only [Equiv.coe_fn_mk]; ring
      _ = _ := by
          simp only [d.sum_X_mul_C_mul_C, Finset.sum_mul, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv
            ⟨fun t => (t.2.2.1.1, t.2.2.2.1, t.2.2.1.2, t.2.2.2.2, (t.2.1, t.1)),
              fun t => (t.2.2.2.2.2, t.2.2.2.2.1, (t.1, t.2.2.1), t.2.1, t.2.2.2.1),
              fun _ => rfl, fun _ => rfl⟩
            _ _ fun t => by simp only [Equiv.coe_fn_mk]; ring
  | i + 1, m + 1, φ, ψ, h => by
    simp only [pairForm, siteOp_succ_cons, pairForm_siteOp i m _ _ (by omega)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [d.pairForm_congr m (fun _ _ => rfl) (ψ' := fun z => d.siteOp (m + 1 - 2 - (i + 1)) ψ
      (z ++ [b])) fun z hz => ?_]
    rw [show m + 1 - 2 - (i + 1) = m - 2 - i by omega, d.siteOp_snoc _ ψ z [b] (by omega)]
  | 0, 0, _, _, h => by omega
  | 0, 1, _, _, h => by omega
  | i + 1, 0, _, _, h => by omega

/-- The insertion of the cap is adjoint to the contraction with the cup. -/
theorem pairForm_capInsert : ∀ (i n : ℕ) (χ ψ : List ι → k), i ≤ n →
    d.pairForm (n + 2) (d.capInsert i χ) ψ = d.pairForm n χ (d.cupContract (n - i) ψ)
  | 0, n, χ, ψ, _ => by
    have e : ∀ s t, ∑ a, ∑ b, d.C a s * d.C b t * d.D a b = d.C t s := fun s t => by
      calc ∑ a, ∑ b, d.C a s * d.C b t * d.D a b = ∑ a, d.C a s * ∑ b, d.D a b * d.C b t := by
            simp only [Finset.mul_sum, mul_assoc, mul_comm (d.C _ t)]
        _ = _ := by simp [d.snake_DC]
    have hl : ∀ a b, (fun z => d.capInsert 0 χ (a :: b :: z)) =
        fun z => d.D a b * χ z := fun _ _ => by funext z; simp
    have hs : ∀ c ψ', d.pairForm n (fun z => c * χ z) ψ' = c * d.pairForm n χ ψ' := fun c ψ' => by
      simpa using d.pairForm_sum_left {()} (fun _ => c) n (fun _ => χ) ψ'
    rw [d.pairForm_congr n (ψ := d.cupContract (n - 0) ψ) (fun _ _ => rfl)
      (ψ' := fun z => ∑ x : ι × ι, d.C x.1 x.2 * ψ (z ++ [x.1] ++ [x.2])) fun z hz => by
        rw [Nat.sub_zero, ← hz, cupContract_length]
        simp [Fintype.sum_prod_type]]
    simp only [pairForm, hl, hs, pairForm_sum_right]
    calc ∑ a, ∑ s, d.C a s * ∑ b, ∑ t, d.C b t *
          (d.D a b * d.pairForm n χ fun z => ψ (z ++ [t] ++ [s]))
        = ∑ t, ∑ s, (∑ a, ∑ b, d.C a s * d.C b t * d.D a b) *
            d.pairForm n χ fun z => ψ (z ++ [t] ++ [s]) := by
          simp only [Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv
            ⟨fun t => (t.2.2.2, t.2.1, t.1, t.2.2.1), fun t => (t.2.2.1, t.2.1, t.2.2.2, t.1),
              fun _ => rfl, fun _ => rfl⟩
            _ _ fun t => by simp only [Equiv.coe_fn_mk]; ring
      _ = _ := by simp [e, Fintype.sum_prod_type]
  | i + 1, n + 1, χ, ψ, h => by
    rw [pairForm, pairForm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [capInsert_succ_cons, Nat.add_sub_add_right]
    rw [pairForm_capInsert i n _ _ (by omega)]
    congr 1
    exact d.pairForm_congr n (fun _ _ => rfl) fun z hz =>
      (d.cupContract_snoc _ ψ z [b] (by omega)).symm
  | i + 1, 0, _, _, h => by omega

section Fixed

variable {H : Type v} [Ring H] [Algebra k H] (T : Matrix ι ι H)

omit [DecidableEq ι] in
/-- The transform is linear in the function. -/
theorem formValue_add_smul (c : k) (g g' : List ι → k) (w : List ι) :
    formValue T (c • g + g') w = c • formValue T g w + formValue T g' w := by
  have := formValue_sum (T := T) Finset.univ (fun b : Bool => cond b c 1)
    (fun b => cond b g g') w
  simpa [Pi.add_def, Pi.smul_def] using this

/-- The functions of words of length `m` that `T` fixes. -/
def fixedForms (m : ℕ) : Submodule k (List ι → k) where
  carrier := {g | IsFixedForm T m g ∧ ∀ w : List ι, w.length ≠ m → g w = 0}
  zero_mem' := ⟨fun w _ => by simp [show (0 : List ι → k) = fun _ => 0 from rfl, formValue_zero],
    fun _ _ => rfl⟩
  add_mem' {g g'} hg hg' := ⟨fun w hw => by
    simpa [hg.1 w hw, hg'.1 w hw] using formValue_add_smul T 1 g g' w,
    fun w hw => by simp [hg.2 w hw, hg'.2 w hw]⟩
  smul_mem' c g hg := ⟨fun w hw => by
    have := formValue_add_smul T c g 0 w
    rw [add_zero, show (0 : List ι → k) = fun _ => 0 from rfl, formValue_zero, add_zero] at this
    rw [this, hg.1 w hw]
    simp [Algebra.smul_def], fun w hw => by simp [hg.2 w hw]⟩

instance (m : ℕ) : FiniteDimensional k (fixedForms (k := k) T m) :=
  Module.Finite.of_injective
    ((LinearMap.pi fun I : Fin m → ι => LinearMap.proj (List.ofFn I)).comp
      (fixedForms (k := k) T m).subtype)
    fun g g' h => Subtype.ext <| funext fun w => by
      by_cases hw : w.length = m
      · subst hw
        simpa using congrFun h fun p => w[p]
      · rw [g.2.2 w hw, g'.2.2 w hw]

end Fixed

end BMW.Datum
