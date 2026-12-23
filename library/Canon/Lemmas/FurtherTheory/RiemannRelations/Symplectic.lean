/-
Bilinear relations for a symplectic family of vectors in a Hermitian space.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Symplectic families in a Hermitian space

The imaginary part of a Hermitian form `H` on a complex space of dimension `g` is a symplectic form
of the underlying real space.  If `a i`, `b i`, `i < g`, are a symplectic family then the expansion
of a vector in it gives two bilinear relations between the values `H (a i) x` and `H (b i) x`.

## Main results

* `smul_eq_sum_of_symplectic`: the expansion.
* `sum_mul_sub_mul_eq_of_symplectic`: the relations.
-/

open scoped ComplexConjugate
open Complex Module

noncomputable section

namespace FurtherTheory.RiemannRelations

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {g : ℕ}
  {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {κ : ℝ} {a b : Fin g → V}

/-- The expansion of a vector in a symplectic family. -/
theorem smul_eq_sum_of_symplectic (hV : finrank ℂ V = g) (hκ : κ ≠ 0)
    (hH : ∀ x y, conj (H x y) = H y x) (haa : ∀ i j, (H (a i) (a j)).im = 0)
    (hbb : ∀ i j, (H (b i) (b j)).im = 0)
    (hab : ∀ i j, (H (a i) (b j)).im = if i = j then -κ else 0) (x : V) :
    κ • x = ∑ i, ((H (b i) x).im • a i - (H (a i) x).im • b i) := by
  have hba : ∀ i j, (H (b i) (a j)).im = if i = j then κ else 0 := fun i j => by
    rw [← hH, conj_im, hab]
    split_ifs <;> simp_all
  let T : V →ₗ[ℝ] (Fin g → ℝ) × (Fin g → ℝ) :=
    { toFun := fun x => (fun i => (H (a i) x).im, fun i => (H (b i) x).im)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by
        ext <;> simp [← Complex.coe_smul] }
  have hval : ∀ p q : Fin g → ℝ, T (∑ i, (p i • a i - q i • b i)) = κ • (q, p) := fun p q => by
    ext j
    · simp [T, ← Complex.coe_smul, haa, hab, mul_comm]
    · simp [T, ← Complex.coe_smul, hbb, hba, mul_comm]
  have hfin : Module.Finite ℝ V := Module.Finite.trans ℂ V
  have hT : Function.Injective T := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 fun u => ?_
    · rw [finrank_real_of_complex, hV, finrank_prod, finrank_fin_fun, two_mul]
    · refine ⟨κ⁻¹ • ∑ i, (u.2 i • a i - u.1 i • b i), ?_⟩
      rw [map_smul, hval]
      ext <;> simp [hκ]
  refine hT ?_
  rw [map_smul, hval]
  rfl

/-- **The bilinear relations** of a symplectic family. -/
theorem sum_mul_sub_mul_eq_of_symplectic (hV : finrank ℂ V = g) (hκ : κ ≠ 0)
    (hH : ∀ x y, conj (H x y) = H y x) (haa : ∀ i j, (H (a i) (a j)).im = 0)
    (hbb : ∀ i j, (H (b i) (b j)).im = 0)
    (hab : ∀ i j, (H (a i) (b j)).im = if i = j then -κ else 0) (x y : V) :
    ∑ i, (H (b i) x * H (a i) y - H (a i) x * H (b i) y) = 0 ∧
      ∑ i, (conj (H (b i) x) * H (a i) y - conj (H (a i) x) * H (b i) y) =
        -2 * I * κ * H x y := by
  have h : ∀ x, κ * H x y =
      ∑ i, (((H (b i) x).im : ℂ) * H (a i) y - ((H (a i) x).im : ℂ) * H (b i) y) := fun x => by
    have h1 := congrArg (fun v => H v y) (smul_eq_sum_of_symplectic hV hκ hH haa hbb hab x)
    simpa [← Complex.coe_smul] using h1
  have h1 := h x
  have h2 := h (I • x)
  simp only [map_smulₛₗ, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, I_mul_im,
    conj_I] at h2
  have h3 : ∀ w : ℂ, w = w.re + w.im * I := fun w => (re_add_im w).symm
  constructor
  · have e : ∀ i, H (b i) x * H (a i) y - H (a i) x * H (b i) y =
        (((H (b i) x).re : ℂ) * H (a i) y - ((H (a i) x).re : ℂ) * H (b i) y) +
          I * (((H (b i) x).im : ℂ) * H (a i) y - ((H (a i) x).im : ℂ) * H (b i) y) := fun i => by
      conv_lhs => rw [h3 (H (b i) x), h3 (H (a i) x)]
      ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.mul_sum, ← h1, ← h2]
    ring
  · have e : ∀ i, conj (H (b i) x) * H (a i) y - conj (H (a i) x) * H (b i) y =
        (((H (b i) x).re : ℂ) * H (a i) y - ((H (a i) x).re : ℂ) * H (b i) y) -
          I * (((H (b i) x).im : ℂ) * H (a i) y - ((H (a i) x).im : ℂ) * H (b i) y) := fun i => by
      conv_lhs => rw [h3 (H (b i) x), h3 (H (a i) x)]
      simp only [map_add, map_mul, conj_ofReal, conj_I]
      ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, ← h2]
    ring

end FurtherTheory.RiemannRelations
