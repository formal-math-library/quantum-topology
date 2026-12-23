/-
Power series in `str ((ad x)ⁿ)` on `gl(1|1)`: their values on the powers of `N` and their
vanishing on the monomials with a factor `E`, `ψ⁺` or `ψ⁻`.
-/
import Canon.Lemmas.LieSuper.Duflo.Gl11Supertrace
import Canon.Lemmas.LieSuper.Duflo.Gl11Invariants
import Canon.Lemmas.LieSuper.Duflo.SinhSeries

/-!
# Functionals on `S(gl(1|1))` built from `str ((ad x)ⁿ)`

Let `a` be a power series over `k`.  The power series `x ↦ ∑ₙ aₙ str ((ad x)ⁿ)` on `gl(1|1)`
depends on the coordinate `ν` of `N` only: it is `Λ(ν)` with
`Λ(t) = -∑_{n ≥ 1} (1 + (-1)ⁿ) aₙ tⁿ`, and its exponential is `exp (Λ (ν))`.

* `gl11Series F`: the series `∑ᵣ F (nʳ) tʳ / r!` of a functional `F`, its restriction to the
  line through `N`; `gl11Series_convolve`, `gl11Series_convPow`: it is multiplicative.
* `gl11Lambda a`: the series `Λ`.
* `byDegree_family_comp_mulLeft`, `expStar_family_comp_mulLeft`: the functional
  `∑ₙ aₙ str ((ad x)ⁿ)` and its exponential vanish on the left multiples of a homogeneous
  element of `gl(1|1)` without `N` component.
* `gl11Series_byDegree_family`, `gl11Series_expStar_family`: their series are `Λ` and `exp Λ`.
-/

namespace LieSuper

namespace Duflo

open UniversalEnveloping SuperSymmetricAlgebra PowerSeries

variable {k : Type*} [Field k] [CharZero k]

/-- The restriction of a functional `F` on the symmetric algebra of `gl(1|1)`, a power series
on `gl(1|1)`, to the line through `N`: the power series `∑ᵣ F (nʳ) tʳ / r!`. -/
noncomputable def gl11Series (F : SuperSymmetricAlgebra (gl11 k) →ₗ[k] k) : k⟦X⟧ :=
  PowerSeries.mk fun r => F (symN k ^ r) / (r.factorial : k)

/-- The restriction to the line through `N` turns convolutions of functionals into products of
power series. -/
theorem gl11Series_convolve (F G : SuperSymmetricAlgebra (gl11 k) →ₗ[k] k) :
    gl11Series (convolve (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) F G) =
      gl11Series F * gl11Series G := by
  ext r
  have h := convolve_ι_pow (g := LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) F G
    (x := gl11N k) (gl11N_mem k) r
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun i j => coeff i (gl11Series F) * coeff j (gl11Series G)) r]
  simp only [gl11Series, coeff_mk]
  rw [symN, h, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hc : ((r.choose i : ℕ) : k) * (i.factorial : k) * ((r - i).factorial : k) =
      (r.factorial : k) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hir]
  have hi0 : (i.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
  have hri0 : ((r - i).factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (r - i))
  have hch0 : ((r.choose i : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hir).ne'
  rw [← hc, nsmul_eq_mul]
  field_simp

/-- The restriction to the line through `N` turns convolution powers into powers. -/
theorem gl11Series_convPow (F : SuperSymmetricAlgebra (gl11 k) →ₗ[k] k) (m : ℕ) :
    gl11Series (convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) F m) =
      gl11Series F ^ m := by
  induction m with
  | zero =>
    ext r
    rw [pow_zero, gl11Series, coeff_mk, convPow_zero_apply, map_pow, symN, counit_ι, coeff_one]
    rcases r with _ | r
    · simp
    · simp
  | succ m ih => rw [convPow_succ, gl11Series_convolve, ih, pow_succ']

/-- The power series `Λ(t) = -∑_{l ≥ 1} (1 + (-1)ˡ) aₗ tˡ`: the restriction of
`x ↦ ∑ₗ aₗ str ((ad x)ˡ)` on `gl(1|1)` to the line through `N`. -/
noncomputable def gl11Lambda (a : k⟦X⟧) : k⟦X⟧ :=
  PowerSeries.mk fun l => if l = 0 then 0 else -(1 + (-1) ^ l) * coeff l a

omit [CharZero k] in
/-- The series `Λ` has no constant term. -/
theorem constantCoeff_gl11Lambda (a : k⟦X⟧) : constantCoeff (gl11Lambda a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, gl11Lambda, coeff_mk, if_pos rfl]

section Family

variable (a : k⟦X⟧) (f : ℕ → SuperSymmetricAlgebra (gl11 k) →ₗ[k] k)
  (hf : ∀ l : ℕ, f (l + 1) =
    coeff (l + 1) a • ((gl11 k).supertrace ∘ₗ adPow (gl11 k) (l + 1)))

include hf in
/-- The functional `x ↦ ∑ₗ aₗ str ((ad x)ˡ)` on `gl(1|1)` vanishes on the left multiples of a
homogeneous element without `N` component. -/
theorem byDegree_family_comp_mulLeft {j : ZMod 2} {y : Fin 4 → k} (hy : y ∈ (gl11 k).part j)
    (hy1 : y 1 = 0) :
    SuperSymmetricAlgebra.byDegree (gl11 k) f ∘ₗ
      LinearMap.mulLeft k (SuperSymmetricAlgebra.ι (gl11 k) y) = 0 := by
  have hy' : y ∈ (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl).part j := hy
  have hξ : gl11Xi k ∘ₗ LinearMap.mulLeft k (SuperSymmetricAlgebra.ι (gl11 k) y) = 0 := by
    rw [gl11Xi, linearForm_comp_mulLeft, LinearMap.proj_apply, hy1, zero_smul]
  have hξ' : (-gl11Xi k) ∘ₗ LinearMap.mulLeft k (SuperSymmetricAlgebra.ι (gl11 k) y) = 0 := by
    rw [LinearMap.neg_comp, hξ, neg_zero]
  refine byDegree_comp_mulLeft_eq_zero (SuperSymmetricAlgebra.bracket_eq_zero (gl11 k)) ?_
  intro l
  rw [hf l, gl11_supertrace_adPow_succ, LinearMap.smul_comp, LinearMap.neg_comp,
    LinearMap.add_comp, convPow_comp_mulLeft_eq_zero hy' hξ,
    convPow_comp_mulLeft_eq_zero hy' hξ', add_zero, neg_zero, smul_zero]

include hf in
/-- The exponential of the functional `x ↦ ∑ₗ aₗ str ((ad x)ˡ)` on `gl(1|1)` vanishes on the left
multiples of a homogeneous element without `N` component. -/
theorem expStar_family_comp_mulLeft {j : ZMod 2} {y : Fin 4 → k} (hy : y ∈ (gl11 k).part j)
    (hy1 : y 1 = 0) :
    SuperSymmetricAlgebra.byDegree (gl11 k) (fun n : ℕ => ∑ m ∈ Finset.Iic n,
        ((m.factorial : k))⁻¹ • convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
          (SuperSymmetricAlgebra.byDegree (gl11 k) f) m) ∘ₗ
      LinearMap.mulLeft k (SuperSymmetricAlgebra.ι (gl11 k) y) = 0 := by
  have hy' : y ∈ (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl).part j := hy
  refine byDegree_comp_mulLeft_eq_zero (SuperSymmetricAlgebra.bracket_eq_zero (gl11 k)) ?_
  intro n
  ext u
  rw [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  have h := LinearMap.congr_fun (convPow_comp_mulLeft_eq_zero hy'
    (byDegree_family_comp_mulLeft a f hf hy hy1) m) u
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at h
  rw [LinearMap.smul_apply, h, smul_zero]

include hf in
/-- The restriction of `x ↦ ∑ₗ aₗ str ((ad x)ˡ)` on `gl(1|1)` to the line through `N` is the
series `Λ`. -/
theorem gl11Series_byDegree_family (hf0 : f 0 1 = 0) :
    gl11Series (SuperSymmetricAlgebra.byDegree (gl11 k) f) = gl11Lambda a := by
  ext l
  rw [gl11Series, coeff_mk, gl11Lambda, coeff_mk, symN, byDegree_ι_pow]
  rcases l with _ | l
  · rw [pow_zero, hf0, zero_div, if_pos rfl]
  · have h1 : gl11Xi k 1 = 0 := by
      rw [gl11Xi_apply, linearPart_one, Pi.zero_apply]
    have h2 : ∀ m : ℕ, gl11Xi k (SuperSymmetricAlgebra.ι (gl11 k) (gl11N k) ^ (m + 2)) = 0 := by
      intro m
      rw [gl11Xi_apply, linearPart_ι_pow, Pi.zero_apply]
    have h3 : gl11Xi k (SuperSymmetricAlgebra.ι (gl11 k) (gl11N k)) = 1 := by
      rw [gl11Xi_apply, linearPart_ι]
      simp [gl11N]
    have hN : gl11N k ∈ (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl).part 0 :=
      gl11N_mem k
    have e1 := convPow_ι_pow_self (f := gl11Xi k) h1 hN h2 (l + 1)
    have e2 := convPow_ι_pow_self (f := -gl11Xi k)
      (by rw [LinearMap.neg_apply, h1, neg_zero]) hN
      (fun m => by rw [LinearMap.neg_apply, h2, neg_zero]) (l + 1)
    rw [LinearMap.neg_apply, h3] at e2
    rw [h3] at e1
    have hl0 : ((l + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (l + 1))
    rw [if_neg (Nat.succ_ne_zero l), hf l, gl11_supertrace_adPow_succ, LinearMap.smul_apply,
      LinearMap.neg_apply, LinearMap.add_apply, e1, e2, one_pow, nsmul_eq_mul, nsmul_eq_mul,
      smul_eq_mul]
    field_simp

include hf in
/-- The restriction of the exponential of `x ↦ ∑ₗ aₗ str ((ad x)ˡ)` on `gl(1|1)` to the line
through `N` is the exponential of the series `Λ`. -/
theorem gl11Series_expStar_family (hf0 : f 0 1 = 0) :
    gl11Series (SuperSymmetricAlgebra.byDegree (gl11 k) (fun n : ℕ => ∑ m ∈ Finset.Iic n,
        ((m.factorial : k))⁻¹ • convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
          (SuperSymmetricAlgebra.byDegree (gl11 k) f) m)) =
      (exp k).subst (gl11Lambda a) := by
  ext r
  rw [coeff_exp_subst (constantCoeff_gl11Lambda a), gl11Series, coeff_mk, symN, byDegree_ι_pow,
    LinearMap.sum_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := congrArg (coeff r) (gl11Series_convPow (SuperSymmetricAlgebra.byDegree (gl11 k) f) m)
  rw [gl11Series_byDegree_family a f hf hf0, gl11Series, coeff_mk, symN] at h
  rw [LinearMap.smul_apply, smul_eq_mul, mul_div_assoc, h]

end Family

end Duflo

end LieSuper
