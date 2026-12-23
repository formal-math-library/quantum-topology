import Canon.Geometry.Manifold.FlatConnection.Moduli
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The two-form of a word on a family of homomorphisms

Let `ρ` be a smooth family of homomorphisms from a group to a normed algebra `𝔸` and `τ` a trace
on `𝔸`.  The variation `η = (dρ) ρ⁻¹` is a one-form with values in `𝔸` on the parameters.  For a
word in the generators of a free group, with the initial subwords `P₀, P₁, …`, the two-form
`∑ₗ τ (η(Pₗ) ∧ η(Pₗ₊₁))` has as exterior derivative minus the cubic form of the word plus those of
its letters.  For the relator of a surface group the letters cancel, so that the two-form is closed
where the value of the relator is constant.

## Main definitions

* `FurtherTheory.Faithful.variation`: the variation of a family of homomorphisms.
* `FurtherTheory.Faithful.cubicForm`: the cubic form of a trace.
* `FurtherTheory.Faithful.wordForm`: the two-form of a word.

## Main results

* `FurtherTheory.Faithful.cyclic_fderiv_wordForm`: its exterior derivative.
* `FurtherTheory.Faithful.cyclic_fderiv_wordForm_surfaceWord`: the relator of a surface group.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {F : Type*} [Group F]

/-- The variation of a family of homomorphisms to an algebra along a vector: at the element `w` it
is `(∂ᵥ ρ(w)) ρ(w)⁻¹`. -/
def variation (ρ : P → F →* 𝔸) (p v : P) (w : F) : 𝔸 :=
  fderiv ℝ (fun q => ρ q w) p v * ρ p w⁻¹

/-- The cubic form `τ ([a, b] c)` of a trace `τ`. -/
def cubicForm (τ : 𝔸 →L[ℝ] ℝ) (a b c : 𝔸) : ℝ :=
  τ (a * b * c) - τ (b * a * c)

omit [NormedAlgebra ℝ 𝔸] in
/-- The value at an element times the value at its inverse. -/
theorem map_mul_map_inv (φ : F →* 𝔸) (w : F) : φ w * φ w⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

omit [NormedAlgebra ℝ 𝔸] in
/-- The value at the inverse of an element times the value at the element. -/
theorem map_inv_mul_map (φ : F →* 𝔸) (w : F) : φ w⁻¹ * φ w = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

section Cocycle

variable {ρ : P → F →* 𝔸} {p : P}

/-- The variation is a cocycle. -/
theorem variation_mul (v : P) {x y : F} (hx : DifferentiableAt ℝ (fun q => ρ q x) p)
    (hy : DifferentiableAt ℝ (fun q => ρ q y) p) :
    variation ρ p v (x * y) = variation ρ p v x + ρ p x * variation ρ p v y * ρ p x⁻¹ := by
  have h : fderiv ℝ (fun q => ρ q (x * y)) p v =
      ρ p x * fderiv ℝ (fun q => ρ q y) p v + fderiv ℝ (fun q => ρ q x) p v * ρ p y := by
    simp only [map_mul]
    rw [fderiv_fun_mul' hx hy]
    simp
  rw [variation, h, mul_inv_rev, map_mul, add_mul, add_comm]
  congr 1
  · rw [mul_assoc, ← mul_assoc (ρ p y), map_mul_map_inv, one_mul, variation]
  · simp only [variation, mul_assoc]

/-- The variation at the inverse of an element. -/
theorem variation_inv (v : P) {x : F} (hx : DifferentiableAt ℝ (fun q => ρ q x) p)
    (hx' : DifferentiableAt ℝ (fun q => ρ q x⁻¹) p) :
    variation ρ p v x⁻¹ = -(ρ p x⁻¹ * variation ρ p v x * ρ p x) := by
  have h := variation_mul v hx' hx
  have h1 : variation ρ p v (1 : F) = 0 := by simp [variation]
  rw [inv_mul_cancel, h1, inv_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The variation at a fixed element is differentiable. -/
theorem differentiableAt_variation (v : P) {w : F} (hw : ContDiffAt ℝ 2 (fun q => ρ q w) p)
    (hw' : DifferentiableAt ℝ (fun q => ρ q w⁻¹) p) :
    DifferentiableAt ℝ (fun q => variation ρ q v w) p :=
  (((hw.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).clm_apply
    (differentiableAt_const v)).mul hw'

/-- The Maurer-Cartan equation of the variation. -/
theorem fderiv_variation_sub (u v : P) {w : F} (hw : ContDiffAt ℝ 2 (fun q => ρ q w) p)
    (hw' : DifferentiableAt ℝ (fun q => ρ q w⁻¹) p) :
    fderiv ℝ (fun q => variation ρ q v w) p u - fderiv ℝ (fun q => variation ρ q u w) p v =
      variation ρ p u w * variation ρ p v w - variation ρ p v w * variation ρ p u w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ fun q => ρ q w) p :=
    (hw.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hi : ∀ u, fderiv ℝ (fun q => ρ q w⁻¹) p u = -(ρ p w⁻¹ * variation ρ p u w) := fun u => by
    have h := variation_inv (ρ := ρ) u (hw.differentiableAt (by simp)) hw'
    simp only [variation, inv_inv] at h ⊢
    have h' := congrArg (· * ρ p w⁻¹) h
    simp only [mul_assoc, neg_mul, map_mul_map_inv, mul_one] at h'
    rw [h']
  have key : ∀ u v, fderiv ℝ (fun q => variation ρ q v w) p u =
      fderiv ℝ (fderiv ℝ fun q => ρ q w) p u v * ρ p w⁻¹ -
        variation ρ p v w * variation ρ p u w := fun u v => by
    have h : fderiv ℝ (fun q => variation ρ q v w) p u =
        fderiv ℝ (fun q => ρ q w) p v * fderiv ℝ (fun q => ρ q w⁻¹) p u +
          fderiv ℝ (fun q => fderiv ℝ (fun q => ρ q w) q v) p u * ρ p w⁻¹ := by
      simp only [variation]
      rw [fderiv_fun_mul' (hd.clm_apply (differentiableAt_const v)) hw']
      simp
    rw [h, hi, fderiv_clm_apply hd (differentiableAt_const v)]
    simp only [variation, mul_neg, mul_assoc, fderiv_fun_const]
    simp
    abel
  have hs : fderiv ℝ (fderiv ℝ fun q => ρ q w) p u v = fderiv ℝ (fderiv ℝ fun q => ρ q w) p v u :=
    (hw.isSymmSndFDerivAt (by simp)).eq u v
  rw [key, key, hs]
  abel

end Cocycle

section CubicForm

variable {τ : 𝔸 →L[ℝ] ℝ} (hτ : ∀ a b, τ (a * b) = τ (b * a))

include hτ in
/-- The cubic form is invariant under cyclic permutations. -/
theorem cubicForm_cyclic (a b c : 𝔸) : cubicForm τ a b c = cubicForm τ b c a := by
  have h1 : τ (a * b * c) = τ (b * c * a) := by rw [mul_assoc, hτ]
  have h2 : τ (b * a * c) = τ (c * b * a) := by rw [hτ, ← mul_assoc]
  rw [cubicForm, cubicForm, h1, h2]

include hτ in
/-- The cubic form is invariant under conjugation. -/
theorem cubicForm_conj {x y : 𝔸} (hyx : y * x = 1) (a b c : 𝔸) :
    cubicForm τ (x * a * y) (x * b * y) (x * c * y) = cubicForm τ a b c := by
  have h : ∀ a b c : 𝔸, τ (x * a * y * (x * b * y) * (x * c * y)) = τ (a * b * c) := by
    intro a b c
    have e : x * a * y * (x * b * y) * (x * c * y) = x * (a * b * c * y) := by
      simp only [mul_assoc, ← mul_assoc y x, hyx, one_mul]
    rw [e, hτ, mul_assoc, hyx, mul_one]
  rw [cubicForm, h, h, cubicForm]

omit hτ in
/-- The cubic form is odd. -/
theorem cubicForm_neg (a b c : 𝔸) : cubicForm τ (-a) (-b) (-c) = -cubicForm τ a b c := by
  simp only [cubicForm, neg_mul, mul_neg, map_neg, neg_neg]
  ring

include hτ in
/-- The cubic form of a sum `ζ = η + κ`, in terms of the products of two factors `η` or `ζ` with
one factor of the other kind. -/
theorem cubicForm_sum_sub (a b c a' b' c' : 𝔸) :
    cubicForm τ a b (c + c') + cubicForm τ b c (a + a') + cubicForm τ c a (b + b') -
        cubicForm τ (a + a') (b + b') c - cubicForm τ (b + b') (c + c') a -
        cubicForm τ (c + c') (a + a') b =
      cubicForm τ a b c + cubicForm τ a' b' c' - cubicForm τ (a + a') (b + b') (c + c') := by
  have h1 : ∀ x y z z', cubicForm τ x y (z + z') = cubicForm τ x y z + cubicForm τ x y z' := by
    intro x y z z'
    simp only [cubicForm, mul_add, map_add]
    ring
  have h2 : ∀ x y y' z, cubicForm τ x (y + y') z = cubicForm τ x y z + cubicForm τ x y' z := by
    intro x y y' z
    simp only [cubicForm, mul_add, add_mul, map_add]
    ring
  have h3 : ∀ x x' y z, cubicForm τ (x + x') y z = cubicForm τ x y z + cubicForm τ x' y z := by
    intro x x' y z
    simp only [cubicForm, mul_add, add_mul, map_add]
    ring
  have e := cubicForm_cyclic hτ
  simp only [h1, h2, h3]
  linear_combination e a b c' - e c' a b + e b c a' - e b' c a + e a b' c' - e c' a' b

end CubicForm

section WordForm

variable {S : Type*} (τ : 𝔸 →L[ℝ] ℝ)

/-- The two-form of a word `L` on a family of homomorphisms from a free group: the sum of
`τ (η(Pₗ) ∧ η(Pₗ₊₁))` over the successive initial subwords `P₀, P₁, …` of `L`, for the variation
`η`. -/
def wordForm (ρ : P → FreeGroup S →* 𝔸) (L : List (S × Bool)) (p v w : P) : ℝ :=
  ∑ l ∈ Finset.range L.length,
    (τ (variation ρ p v (FreeGroup.mk (L.take l)) *
        variation ρ p w (FreeGroup.mk (L.take (l + 1)))) -
      τ (variation ρ p w (FreeGroup.mk (L.take l)) *
        variation ρ p v (FreeGroup.mk (L.take (l + 1)))))

/-- The cubic form of the variation of a family of homomorphisms at an element. -/
def variationCubic (ρ : P → F →* 𝔸) (x : F) (p u v w : P) : ℝ :=
  cubicForm τ (variation ρ p u x) (variation ρ p v x) (variation ρ p w x)

variable {τ} (hτ : ∀ a b, τ (a * b) = τ (b * a))

include hτ in
/-- The exterior derivative of the two-form of two elements is minus the cubic form of their
product plus those of the factors. -/
theorem cyclic_fderiv_pair {ρ : P → F →* 𝔸} {p : P}
    (hρ : ∀ x, ContDiffAt ℝ 2 (fun q => ρ q x) p) (x y : F) (u v w : P) :
    let β : P → P → P → ℝ := fun v w q =>
      τ (variation ρ q v x * variation ρ q w (x * y)) -
        τ (variation ρ q w x * variation ρ q v (x * y))
    fderiv ℝ (β v w) p u + fderiv ℝ (β w u) p v + fderiv ℝ (β u v) p w =
      variationCubic τ ρ x p u v w + variationCubic τ ρ y p u v w -
        variationCubic τ ρ (x * y) p u v w := by
  intro β
  have hd : ∀ x, DifferentiableAt ℝ (fun q => ρ q x) p := fun x =>
    (hρ x).differentiableAt (by simp)
  have hv : ∀ v x, DifferentiableAt ℝ (fun q => variation ρ q v x) p := fun v x =>
    differentiableAt_variation v (hρ x) (hd _)
  have hβ : ∀ v w u, fderiv ℝ (β v w) p u =
      (τ (fderiv ℝ (fun q => variation ρ q v x) p u * variation ρ p w (x * y)) +
        τ (variation ρ p v x * fderiv ℝ (fun q => variation ρ q w (x * y)) p u)) -
      (τ (fderiv ℝ (fun q => variation ρ q w x) p u * variation ρ p v (x * y)) +
        τ (variation ρ p w x * fderiv ℝ (fun q => variation ρ q v (x * y)) p u)) := by
    intro v w u
    have h1 : ∀ v w, HasFDerivAt
        (fun q => τ (variation ρ q v x * variation ρ q w (x * y))) _ p := fun v w =>
      τ.hasFDerivAt.comp p ((hv v x).hasFDerivAt.mul' (hv w (x * y)).hasFDerivAt)
    refine (congrArg (fun L : P →L[ℝ] ℝ => L u) ((h1 v w).sub (h1 w v)).fderiv).trans ?_
    simp [add_comm]
  have hE : ∀ u v w, τ (fderiv ℝ (fun q => variation ρ q v x) p u * variation ρ p w (x * y)) -
      τ (fderiv ℝ (fun q => variation ρ q u x) p v * variation ρ p w (x * y)) =
        cubicForm τ (variation ρ p u x) (variation ρ p v x) (variation ρ p w (x * y)) := by
    intro u v w
    rw [← map_sub, ← sub_mul, fderiv_variation_sub u v (hρ x) (hd x⁻¹), sub_mul, map_sub, cubicForm]
  have hZ : ∀ u v w, τ (variation ρ p w x * fderiv ℝ (fun q => variation ρ q v (x * y)) p u) -
      τ (variation ρ p w x * fderiv ℝ (fun q => variation ρ q u (x * y)) p v) =
        cubicForm τ (variation ρ p u (x * y)) (variation ρ p v (x * y)) (variation ρ p w x) := by
    intro u v w
    rw [← map_sub, ← mul_sub, fderiv_variation_sub u v (hρ (x * y)) (hd (x * y)⁻¹), hτ, sub_mul,
      map_sub, cubicForm]
  have hs := cubicForm_sum_sub hτ (variation ρ p u x) (variation ρ p v x) (variation ρ p w x)
    (ρ p x * variation ρ p u y * ρ p x⁻¹) (ρ p x * variation ρ p v y * ρ p x⁻¹)
    (ρ p x * variation ρ p w y * ρ p x⁻¹)
  rw [← variation_mul u (hd x) (hd y), ← variation_mul v (hd x) (hd y),
    ← variation_mul w (hd x) (hd y), cubicForm_conj hτ (map_inv_mul_map (ρ p) x)] at hs
  simp only [hβ, variationCubic]
  linear_combination hs + hE u v w + hE v w u + hE w u v - hZ u v w - hZ v w u - hZ w u v

include hτ in
/-- The cubic form of the variation at the inverse of an element. -/
theorem variationCubic_inv {ρ : P → F →* 𝔸} {p : P}
    (hρ : ∀ x, DifferentiableAt ℝ (fun q => ρ q x) p) (x : F) (u v w : P) :
    variationCubic τ ρ x⁻¹ p u v w = -variationCubic τ ρ x p u v w := by
  simp only [variationCubic, variation_inv _ (hρ x) (hρ x⁻¹)]
  rw [cubicForm_neg, cubicForm_conj hτ (map_mul_map_inv (ρ p) x)]

omit hτ in
/-- The two-form of a word with one more letter. -/
theorem wordForm_concat (ρ : P → FreeGroup S →* 𝔸) (L : List (S × Bool)) (y : S × Bool)
    (p v w : P) :
    wordForm τ ρ (L ++ [y]) p v w = wordForm τ ρ L p v w +
      (τ (variation ρ p v (FreeGroup.mk L) *
          variation ρ p w (FreeGroup.mk L * FreeGroup.mk [y])) -
        τ (variation ρ p w (FreeGroup.mk L) *
          variation ρ p v (FreeGroup.mk L * FreeGroup.mk [y]))) := by
  rw [wordForm, List.length_append, List.length_singleton, Finset.sum_range_succ, wordForm]
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    rw [List.take_append_of_le_length hl.le, List.take_append_of_le_length hl]
  · rw [List.take_left, FreeGroup.mul_mk, List.take_of_length_le (by simp)]

omit hτ in
/-- The two-form of a word is differentiable along a smooth family. -/
theorem differentiableAt_wordForm {ρ : P → FreeGroup S →* 𝔸} {p : P}
    (hρ : ∀ x, ContDiffAt ℝ 2 (fun q => ρ q x) p) (L : List (S × Bool)) (v w : P) :
    DifferentiableAt ℝ (fun q => wordForm τ ρ L q v w) p := by
  have hv : ∀ v x, DifferentiableAt ℝ (fun q => variation ρ q v x) p := fun v x =>
    differentiableAt_variation v (hρ x) ((hρ _).differentiableAt (by simp))
  exact DifferentiableAt.fun_sum fun l _ =>
    (τ.differentiableAt.comp p ((hv _ _).mul (hv _ _))).sub
      (τ.differentiableAt.comp p ((hv _ _).mul (hv _ _)))

include hτ in
/-- **The exterior derivative of the two-form of a word** is minus the cubic form of the word plus
those of its letters. -/
theorem cyclic_fderiv_wordForm {ρ : P → FreeGroup S →* 𝔸} {p : P}
    (hρ : ∀ x, ContDiffAt ℝ 2 (fun q => ρ q x) p) (L : List (S × Bool)) (u v w : P) :
    fderiv ℝ (fun q => wordForm τ ρ L q v w) p u + fderiv ℝ (fun q => wordForm τ ρ L q w u) p v +
        fderiv ℝ (fun q => wordForm τ ρ L q u v) p w =
      (L.map fun y => variationCubic τ ρ (FreeGroup.mk [y]) p u v w).sum -
        variationCubic τ ρ (FreeGroup.mk L) p u v w := by
  induction L using List.reverseRecOn with
  | nil =>
    have h : ∀ v, variation ρ p v 1 = 0 := fun v => by simp [variation]
    simp [wordForm, variationCubic, cubicForm, ← FreeGroup.one_eq_mk, h]
  | append_singleton L y ih =>
    have hv : ∀ v x, DifferentiableAt ℝ (fun q => variation ρ q v x) p := fun v x =>
      differentiableAt_variation v (hρ x) ((hρ _).differentiableAt (by simp))
    have hp := cyclic_fderiv_pair hτ hρ (FreeGroup.mk L) (FreeGroup.mk [y]) u v w
    have hd : ∀ v w, DifferentiableAt ℝ (fun q => τ (variation ρ q v (FreeGroup.mk L) *
          variation ρ q w (FreeGroup.mk L * FreeGroup.mk [y])) -
        τ (variation ρ q w (FreeGroup.mk L) *
          variation ρ q v (FreeGroup.mk L * FreeGroup.mk [y]))) p := fun v w =>
      (τ.differentiableAt.comp p ((hv _ _).mul (hv _ _))).sub
        (τ.differentiableAt.comp p ((hv _ _).mul (hv _ _)))
    have h1 : ∀ v w u, fderiv ℝ (fun q => wordForm τ ρ (L ++ [y]) q v w) p u = _ := fun v w u => by
      simp only [wordForm_concat]
      rw [fderiv_fun_add (differentiableAt_wordForm hρ L v w) (hd v w), add_apply]
    rw [h1, h1, h1, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ← FreeGroup.mul_mk]
    linear_combination ih + hp

include hτ in
/-- **The two-form of the relator of a surface group** has as exterior derivative minus the cubic
form of the relator. -/
theorem cyclic_fderiv_wordForm_surfaceWord {g : ℕ} {ρ : P → FreeGroup (Fin g × Fin 2) →* 𝔸} {p : P}
    (hρ : ∀ x, ContDiffAt ℝ 2 (fun q => ρ q x) p) (u v w : P) :
    fderiv ℝ (fun q => wordForm τ ρ (FlatConnection.surfaceWord g) q v w) p u +
        fderiv ℝ (fun q => wordForm τ ρ (FlatConnection.surfaceWord g) q w u) p v +
        fderiv ℝ (fun q => wordForm τ ρ (FlatConnection.surfaceWord g) q u v) p w =
      -variationCubic τ ρ (FreeGroup.mk (FlatConnection.surfaceWord g)) p u v w := by
  have hi : ∀ x : Fin g × Fin 2, variationCubic τ ρ (FreeGroup.mk [(x, false)]) p u v w =
      -variationCubic τ ρ (FreeGroup.mk [(x, true)]) p u v w := fun x =>
    variationCubic_inv hτ (fun x => (hρ x).differentiableAt (by simp)) (FreeGroup.of x) u v w
  have h : ∀ L : List (Fin g), ((L.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]).map fun y =>
        variationCubic τ ρ (FreeGroup.mk [y]) p u v w).sum = 0 := fun L => by
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
      simp [hi]
  rw [cyclic_fderiv_wordForm hτ hρ, FlatConnection.surfaceWord, h, zero_sub]

end WordForm

end FurtherTheory.Faithful
