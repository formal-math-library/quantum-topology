/-
Coefficients of Chern–Simons theory on the product of a line and a sphere, reduced to the line.
-/
import Canon.FieldTheory.BV.ClassicalTheory
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The coefficients of Chern–Simons theory on the line times a sphere

The forms on the line times the cohomology of the two-sphere, with values in `𝔰𝔲(2)`, shifted by
one: twelve components, one for each of the forms `1`, `dt`, `ω`, `dt ω` and each vector of a
basis of `𝔰𝔲(2)`.  Their degrees are `-1`, `0`, `1`, `2`: the ghost, the gauge field, its antifield
and the antighost.  This is the theory `∫ B (dA + [A, A] / 2)` on the line.

The file has the tables of the differential, the bracket and the pairing, the identities among
them that make the brackets an L∞ algebra with invariant pairing, and the brackets as operators.

## Main definitions

* `FurtherTheory.LineChernSimons.fields`, `FurtherTheory.LineChernSimons.pairedFields`: the
  bundle and its pairing.
* `FurtherTheory.LineChernSimons.differential`: the de Rham differential on the components.
* `FurtherTheory.LineChernSimons.lineBracket`: the linear and the binary bracket.
-/

open scoped Manifold ContDiff Matrix
open MeasureTheory Finset BVTheory

noncomputable section

namespace FurtherTheory.LineChernSimons

/-! ### The tables -/

/-- The form `1`, `dt`, `ω` or `dt ω` of a component. -/
def form (a : Fin 12) : Fin 4 := (finProdFinEquiv.symm a : Fin 4 × Fin 3).1

/-- The vector of the basis of `𝔰𝔲(2)` of a component. -/
def colour (a : Fin 12) : Fin 3 := (finProdFinEquiv.symm a : Fin 4 × Fin 3).2

/-- The component of a form and a vector. -/
def component (i : Fin 4) (j : Fin 3) : Fin 12 := finProdFinEquiv (i, j)

/-- The form of a component. -/
theorem form_component (i : Fin 4) (j : Fin 3) : form (component i j) = i := by
  simp [form, component]

/-- The vector of a component. -/
theorem colour_component (i : Fin 4) (j : Fin 3) : colour (component i j) = j := by
  simp [colour, component]

/-- A sum over the components, by forms and vectors. -/
theorem sum_component {A : Type*} [AddCommMonoid A] (f : Fin 12 → A) :
    ∑ a, f a = ∑ i : Fin 4, ∑ j : Fin 3, f (component i j) := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 4 × Fin 3 ≃ Fin (4 * 3)) f, Fintype.sum_prod_type]
  rfl

/-- The degree of a component: one less than that of the form. -/
def deg (a : Fin 12) : ℤ := ((form a : ℕ) : ℤ) - 1

/-- The Koszul sign of two forms after the shift. -/
def formSign (i k : Fin 4) : ℤ :=
  if (i = 0 ∨ i = 2) ∧ (k = 0 ∨ k = 2) then -1 else 1

/-- The Koszul sign of two components. -/
def sgn (a b : Fin 12) : ℤ := formSign (form a) (form b)

/-- The sign of two components is the Koszul sign of their degrees. -/
theorem cast_sgn (a b : Fin 12) : (sgn a b : ℝ) = (-1 : ℝ) ^ (deg a * deg b) := by
  have key : ∀ i k : Fin 4,
      (formSign i k : ℝ) = (-1 : ℝ) ^ ((((i : ℕ) : ℤ) - 1) * (((k : ℕ) : ℤ) - 1)) := by
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [formSign] <;> simp [Fin.ext_iff]
  exact key _ _

/-- The product of forms, with the sign of the shift. -/
def formProduct (i k o : Fin 4) : ℤ :=
  if (i = 0 ∧ k = o) ∨ (k = 0 ∧ i = o) ∨ (i = 1 ∧ k = 2 ∧ o = 3) ∨ (i = 2 ∧ k = 1 ∧ o = 3) then
    (if i = 1 ∨ i = 3 then -1 else 1)
  else 0

/-- The totally antisymmetric symbol, the structure constants of `𝔰𝔲(2)`. -/
def levi (j k l : Fin 3) : ℤ :=
  (((j : ℕ) : ℤ) - (k : ℕ)) * (((k : ℕ) : ℤ) - (l : ℕ)) * (((l : ℕ) : ℤ) - (j : ℕ)) / 2

/-- The coefficient of the component `c` in the bracket of the components `a` and `b`. -/
def structConst (a b c : Fin 12) : ℤ :=
  formProduct (form a) (form b) (form c) * levi (colour a) (colour b) (colour c)

/-- The matrix of the differential, `1 ↦ dt` and `ω ↦ dt ω` on each vector. -/
def diffMat (a c : Fin 12) : ℤ :=
  if colour a = colour c ∧ ((form c = 0 ∧ form a = 1) ∨ (form c = 2 ∧ form a = 3)) then 1 else 0

/-- The pairing: the integral of the product of two forms with the invariant form of `𝔰𝔲(2)`,
with the sign of the shift. -/
def omega (a b : Fin 12) : ℤ :=
  if colour a = colour b ∧ (form a : ℕ) + (form b : ℕ) = 3 then (-1) ^ (form a : ℕ) else 0

/-- The coefficient of a word of three components in the cubic term of the action. -/
def cubic (p q r : Fin 12) : ℤ := ∑ a, omega a r * structConst p q a

/-- The bracket has degree one. -/
theorem deg_of_structConst {a b c : Fin 12} (h : structConst a b c ≠ 0) :
    deg a + deg b + 1 = deg c := by
  have key : ∀ i k o : Fin 4, formProduct i k o ≠ 0 → (i : ℕ) + (k : ℕ) = (o : ℕ) := by decide
  have := key _ _ _ (left_ne_zero_of_mul h)
  simp only [deg]
  omega

/-- The differential has degree one. -/
theorem deg_of_diffMat {a c : Fin 12} (h : diffMat a c ≠ 0) : deg c + 1 = deg a := by
  revert a c
  decide +kernel

/-- The bracket is graded symmetric. -/
theorem structConst_swap (a b c : Fin 12) :
    sgn a b * structConst b a c = structConst a b c := by
  have h1 : ∀ i k o : Fin 4, formSign i k * formProduct k i o = -formProduct i k o := by decide
  have h2 : ∀ j k l : Fin 3, levi k j l = -levi j k l := by decide
  rw [sgn, structConst, ← mul_assoc, h1, h2, structConst]
  ring

/-- The Jacobi identity with the signs of the shift. -/
theorem structConst_jacobi (p q r a : Fin 12) :
    ∑ e, structConst p q e * structConst e r a +
      sgn q r * ∑ e, structConst p r e * structConst e q a +
      sgn p q * sgn p r * ∑ e, structConst q r e * structConst e p a = 0 := by
  have h : ∀ x y z : Fin 12, ∑ e, structConst x y e * structConst e z a =
      (∑ h, formProduct (form x) (form y) h * formProduct h (form z) (form a)) *
        ∑ l, levi (colour x) (colour y) l * levi l (colour z) (colour a) := by
    intro x y z
    rw [sum_component, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [structConst, form_component, colour_component]
    ring
  have h1 : ∀ i k l o : Fin 4,
      formSign k l * ∑ h, formProduct i l h * formProduct h k o =
          -∑ h, formProduct i k h * formProduct h l o ∧
        formSign i k * formSign i l * ∑ h, formProduct k l h * formProduct h i o =
          ∑ h, formProduct i k h * formProduct h l o := by decide +kernel
  have h2 : ∀ i k l o : Fin 3, ∑ h, levi i k h * levi h l o - ∑ h, levi i l h * levi h k o +
      ∑ h, levi k l h * levi h i o = 0 := by decide +kernel
  rw [h p q r, h p r q, h q r p, sgn, sgn, sgn, ← mul_assoc, ← mul_assoc,
    (h1 (form p) (form q) (form r) (form a)).1, (h1 (form p) (form q) (form r) (form a)).2]
  linear_combination
    (∑ h, formProduct (form p) (form q) h * formProduct h (form r) (form a)) *
      h2 (colour p) (colour q) (colour r) (colour a)

/-- The differential is a derivation of the bracket in the first place. -/
theorem derivation_left : ∀ b c a : Fin 12,
    ∑ e, diffMat a e * structConst b c e + ∑ e, diffMat e b * structConst e c a = 0 := by
  decide +kernel

/-- The differential is a derivation of the bracket in the second place. -/
theorem derivation_right : ∀ b c a : Fin 12,
    ∑ e, diffMat a e * structConst b c e +
      sgn b c * ∑ e, diffMat e c * structConst e b a = 0 := by
  decide +kernel

/-- The differential squares to zero. -/
theorem diffMat_mul : ∀ a e c : Fin 12, diffMat a e * diffMat e c = 0 := by decide +kernel

/-- The differential and its transpose split the components. -/
theorem diffMat_split : ∀ a c : Fin 12,
    ∑ e, (diffMat a e * diffMat c e + diffMat e a * diffMat e c) = if a = c then 1 else 0 := by
  decide +kernel

/-- The quadratic term of the action is antisymmetric up to the Koszul sign. -/
theorem quadratic_swap : ∀ b c : Fin 12,
    ∑ a, omega a c * diffMat a b + sgn b c * ∑ a, omega a b * diffMat a c = 0 := by
  decide +kernel

/-- The cubic term is symmetric in the first two places up to the Koszul sign. -/
theorem cubic_swap_left : ∀ p q r : Fin 12, sgn p q * cubic q p r = cubic p q r := by
  decide +kernel

/-- The cubic term is symmetric in the last two places up to the Koszul sign. -/
theorem cubic_swap_right : ∀ p q r : Fin 12, sgn q r * cubic p r q = cubic p q r := by
  decide +kernel

/-! ### The bundle -/

/-- The fields. -/
abbrev fields : FieldBundle 1 (EuclideanSpace ℝ (Fin 1)) where
  size := 12
  degree := deg
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_one 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ a b h := Matrix.one_apply_ne fun hab => h (by rw [hab])

/-- The fields with their pairing. -/
abbrev pairedFields : PairedBundle 1 (EuclideanSpace ℝ (Fin 1)) where
  bundle := fields
  density := volume
  isSmoothPositiveDensity x₀ := by
    refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, ?_⟩
    simp [extChartAt, chartAt_self_eq]
  pairing _ := Matrix.of fun a b => (omega a b : ℝ)
  coevaluation _ := Matrix.of fun a b => (((-1) ^ ((form a : ℕ) + 1) * omega b a : ℤ) : ℝ)
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero _ a b h := by
    have key : ∀ a b : Fin 12, deg a + deg b ≠ 1 → omega a b = 0 := by decide +kernel
    rw [Matrix.of_apply, key a b h]
    simp
  pairing_swap _ a b := by
    have key : ∀ a b : Fin 12, omega b a = -(sgn a b * omega a b) := by decide +kernel
    rw [Matrix.of_apply, Matrix.of_apply, key a b, ← cast_sgn]
    push_cast
    ring
  coevaluation_pairing _ a c := by
    have key : ∀ a c : Fin 12,
        ∑ b, omega b a * omega b c = if a = c then 1 else 0 := by decide +kernel
    have hd : (-1 : ℝ) ^ deg a = (-1 : ℝ) ^ ((form a : ℕ) + 1) := by
      rw [deg, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_one, pow_succ]
      field_simp
    have hone : (-1 : ℝ) ^ ((form a : ℕ) + 1) * (-1) ^ ((form a : ℕ) + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    show ∑ b, (-1 : ℝ) ^ deg a * (((-1) ^ ((form a : ℕ) + 1) * omega b a : ℤ) : ℝ) *
      (omega b c : ℝ) = (1 : Matrix (Fin 12) (Fin 12) ℝ) a c
    rw [hd, Matrix.one_apply]
    calc ∑ b, (-1 : ℝ) ^ ((form a : ℕ) + 1) *
          (((-1) ^ ((form a : ℕ) + 1) * omega b a : ℤ) : ℝ) * (omega b c : ℝ)
        = ((∑ b, omega b a * omega b c : ℤ) : ℝ) := by
          push_cast
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← mul_assoc, hone, one_mul]
      _ = _ := by
          rw [key]
          push_cast
          rfl

/-! ### The operators -/

/-- The derivative along the line. -/
def lineDeriv (g : EuclideanSpace ℝ (Fin 1) → ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun x => deriv (fun t => g (EuclideanSpace.single 0 t)) (x 0)

/-- The derivative of zero is zero. -/
theorem lineDeriv_zero : lineDeriv (fun _ => 0) = 0 := by
  funext x
  simp [lineDeriv]

/-- The differential on the fields. -/
def differential : FieldOp fields :=
  fun u x a => ∑ c, (diffMat a c : ℝ) * lineDeriv (fun y => u y c) x

/-- The brackets: the differential, and the bracket of forms with values in `𝔰𝔲(2)`. -/
def lineBracket : (k : ℕ) → Kernel fields k → EuclideanSpace ℝ (Fin 1) → Fin 12 → ℝ
  | 1 => fun s => differential fun y c => s (fun _ => y) fun _ => c
  | 2 => fun s x a => ∑ b, ∑ c, (structConst b c a : ℝ) * s (fun _ => x) ![b, c]
  | _ => 0

/-- There are no brackets of other arities. -/
theorem lineBracket_eq_zero {k : ℕ} (h1 : k ≠ 1) (h2 : k ≠ 2) : lineBracket k = 0 := by
  rcases k with _ | _ | _ | k <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- The linear bracket written out. -/
theorem lineBracket_one_apply (t : Kernel fields 1) (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 12) :
    lineBracket 1 t x a =
      ∑ c, (diffMat a c : ℝ) * lineDeriv (fun y => t (fun _ => y) fun _ => c) x :=
  rfl

/-- The binary bracket written out. -/
theorem lineBracket_two_apply (t : Kernel fields 2) (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 12) :
    lineBracket 2 t x a = ∑ b, ∑ c, (structConst b c a : ℝ) * t (fun _ => x) ![b, c] :=
  rfl

/-- The array with a constant value on one word. -/
def wordKernel {k : ℕ} (w : Fin k → Fin 12) : Kernel fields k :=
  fun _ α => if α = w then 1 else 0

/-- The array of one word is smooth. -/
theorem isSmoothKernel_wordKernel {k : ℕ} (w : Fin k → Fin 12) :
    IsSmoothKernel (wordKernel w) :=
  contMDiff_const

/-- The coefficient of a word in the composite of the bracket with itself. -/
def compositeConst (p q r a : Fin 12) : ℤ := ∑ e, structConst p q e * structConst e r a

/-- The bracket applied after itself in the first place. -/
theorem lineBracket_two_composite (t : Kernel fields 3) (x : EuclideanSpace ℝ (Fin 1))
    (a : Fin 12) :
    lineBracket 2 (fun (y : Fin (1 + 1) → EuclideanSpace ℝ (Fin 1)) (γ : Fin (1 + 1) → Fin 12) =>
        lineBracket 2 (fun (z : Fin 2 → EuclideanSpace ℝ (Fin 1)) (α : Fin 2 → Fin 12) =>
          t (Fin.append z (y ∘ (Fin.natAdd 1 : Fin 1 → Fin (1 + 1))))
            (Fin.append α (γ ∘ (Fin.natAdd 1 : Fin 1 → Fin (1 + 1)))))
          (y (Fin.castAdd 1 0)) (γ (Fin.castAdd 1 0))) x a =
      ∑ b, ∑ c, ∑ d, (compositeConst b c d a : ℝ) * t (fun _ => x) ![b, c, d] := by
  have e0 : ∀ b c e d : Fin 12,
      t (Fin.append (fun _ : Fin 2 => x)
          ((fun _ : Fin (1 + 1) => x) ∘ (Fin.natAdd 1 : Fin 1 → Fin (1 + 1))))
        (Fin.append ![b, c] (![e, d] ∘ (Fin.natAdd 1 : Fin 1 → Fin (1 + 1)))) =
      t (fun _ => x) ![b, c, d] :=
    fun b c e d => congrArg₂ t (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)
  simp only [lineBracket_two_apply]
  show ∑ e, ∑ d, (structConst e d a : ℝ) * ∑ b, ∑ c, (structConst b c e : ℝ) *
    t (Fin.append (fun _ : Fin 2 => x)
        ((fun _ : Fin (1 + 1) => x) ∘ (Fin.natAdd 1 : Fin 1 → Fin (1 + 1))))
      (Fin.append ![b, c] (![e, d] ∘ (Fin.natAdd 1 : Fin 1 → Fin (1 + 1)))) = _
  simp only [e0, Finset.mul_sum]
  refine Finset.sum_comm.trans (Eq.trans (Finset.sum_congr rfl fun d _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_comm)) ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => ?_)
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [compositeConst]
  push_cast
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The composite on the array of one word. -/
theorem composite_wordKernel (p q r a : Fin 12) (x : EuclideanSpace ℝ (Fin 1)) :
    ∑ b, ∑ c, ∑ d, (compositeConst b c d a : ℝ) * wordKernel ![p, q, r] (fun _ => x) ![b, c, d] =
      (compositeConst p q r a : ℝ) := by
  rw [Finset.sum_eq_single p, Finset.sum_eq_single q, Finset.sum_eq_single r]
  · simp [wordKernel]
  · intro d _ hd
    simp [wordKernel, hd]
  · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ => ?_
    simp [wordKernel, hc]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    simp [wordKernel, hb]
  · simp

/-- The array of one word with the places permuted is that of the permuted word. -/
theorem wordKernel_comp_perm {k : ℕ} (π : Equiv.Perm (Fin k)) (w : Fin k → Fin 12) :
    (fun x α => wordKernel w (x ∘ π) (α ∘ π)) = wordKernel (w ∘ ⇑π⁻¹) := by
  funext x α
  refine if_congr ⟨fun h => funext fun i => ?_, fun h => funext fun i => ?_⟩ rfl rfl
  · rw [← h]
    simp
  · rw [h]
    simp

end FurtherTheory.LineChernSimons
