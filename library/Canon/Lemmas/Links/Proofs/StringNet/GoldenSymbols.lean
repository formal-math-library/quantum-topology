import Canon.FusionRules.SmallRank
import Canon.Lemmas.FusionMat.FibonacciGalois
import Canon.Lemmas.YangLee.Automorphism
import Canon.Lemmas.YangLeeNet.Model
import Canon.YangLee.Category

/-!
# The symbols of golden string nets and those of the Fibonacci categories

A parameter `s` of golden string nets lies in any commutative ring `K` and satisfies
`s⁴ = s² + 1`. Its vertex rule, its block of F-symbols and its dimension are compared with those of
the string-net model over the complex numbers and of the Fibonacci categories, along every ring
homomorphism from `K`.

* `Published.Links.GoldenStringNet.admissible_iff_fibonacci`: the vertex rule.
* `Published.Links.GoldenStringNet.block_eq_fSymbol`: the block of F-symbols.
* `Published.Links.GoldenStringNet.d_eq_ribbonScalarDim`: the dimension, over the complex numbers,
  with `exists_ringEquiv_goldenRatio` for the automorphism that it needs.
* `Published.Links.GoldenStringNet.block_eq_realization_fSymbol`,
  `Published.Links.GoldenStringNet.d_eq_ribbonScalarDim_obj`: the block and the dimension over any
  field.
-/

open CategoryTheory MonoidalCategory FSymbol.Fibonacci YangLee

namespace Published.Links.GoldenStringNet

/-- `YangLeeNet.admissible` and `FusionRules.fibonacci` are the same rule, for all labels: the
multiplicity of the third label in the product of the first two is one when the three labels may
meet, and zero when they may not. -/
theorem fibonacci_eq_ite_admissible (a b c : Bool) :
    FusionRules.fibonacci (finTwoEquiv.symm a) (finTwoEquiv.symm b) (finTwoEquiv.symm c) =
      if YangLeeNet.admissible a b c then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Three labels may meet, in the sense of `YangLeeNet.admissible`, exactly when the third occurs
in the product of the first two under the rules `FusionRules.fibonacci`. -/
theorem admissible_iff_fibonacci (a b c : Bool) :
    YangLeeNet.admissible a b c ↔
      FusionRules.fibonacci (finTwoEquiv.symm a) (finTwoEquiv.symm b) (finTwoEquiv.symm c) ≠ 0 := by
  rw [fibonacci_eq_ite_admissible]
  split_ifs with h <;> simp [h]

variable {K F : Type*} [CommRing K]

/-- The image of a parameter of golden string nets under a ring homomorphism. -/
def mapParam [CommRing F] (f : K →+* F) (p : YangLeeNet.Param K) : YangLeeNet.Param F where
  s := f p.s
  s_pow_four := by rw [← map_pow, p.s_pow_four, map_add, map_pow, map_one]

/-- The dimension of the image of a parameter. -/
theorem d_mapParam [CommRing F] (f : K →+* F) (p : YangLeeNet.Param K) :
    (mapParam f p).d = f p.d :=
  (map_pow f _ _).symm

/-- The inverse square root of the dimension of the image of a parameter. -/
theorem sInv_mapParam [CommRing F] (f : K →+* F) (p : YangLeeNet.Param K) :
    (mapParam f p).sInv = f p.sInv := by
  simp [YangLeeNet.Param.sInv, mapParam]

/-- The block of F-symbols of the image of a parameter. -/
theorem block_mapParam [CommRing F] (f : K →+* F) (p : YangLeeNet.Param K) (m n : Bool) :
    YangLeeNet.block (mapParam f p) m n = f (YangLeeNet.block p m n) := by
  cases m <;> cases n <;> simp [YangLeeNet.block, d_mapParam, sInv_mapParam]

/-- The block `YangLeeNet.block` of a parameter `s` consists of the symbols
`YangLee.StringNet.fSymbol` whose four outer labels are `τ`, for every `s` in a commutative ring
and every homomorphism of the ring to the complex numbers. -/
theorem block_eq_fSymbol (f : K →+* ℂ) (p : YangLeeNet.Param K) (m n : Bool) :
    f (YangLeeNet.block p m n) = StringNet.fSymbol (f p.s) true true true true m n := by
  rw [← block_mapParam]
  refine Eq.trans ?_ (YangLeeNet.fSymbol_eq (mapParam f p) true true m true true n).symm
  cases m <;> cases n <;> rfl

/-- The parameters of a Fibonacci category given by a parameter of golden string nets: the inverse
of the dimension and that of its square root. -/
def datum [Field F] (p : YangLeeNet.Param F) : Datum F where
  a := p.d - 1
  b := p.sInv
  b_mul_self := by rw [← sq, p.sInv_sq]
  a_mul_self_add := by linear_combination p.d_sq

/-- Over a field, `YangLeeNet.block` consists of the F-symbols of the Fibonacci category with the
same parameters. -/
theorem block_eq_realization_fSymbol [Field F] (p : YangLeeNet.Param F) (m n : Bool) :
    YangLeeNet.block p m n = (Fib.realization (datum p)).fSymbol 1 1 1 1
      (finTwoEquiv.symm m) (finTwoEquiv.symm n) := by
  have h0 : finTwoEquiv.symm false = 0 := rfl
  have h1 : finTwoEquiv.symm true = 1 := rfl
  rw [Fib.realization_fSymbol]
  cases m <;> cases n <;> simp [YangLeeNet.block, fSymbol, fusion, datum, h0, h1]

/-- A root `z` of `z² - d z + 1`, for the dimension `d` of a parameter, is a root of the tenth
cyclotomic polynomial. -/
theorem cyclotomic_of_sq_add_one {p : YangLeeNet.Param K} {z : K} (hz : z ^ 2 + 1 = p.d * z) :
    z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0 := by
  linear_combination (z ^ 2 + 1 + p.d * z - z) * hz + z ^ 2 * p.d_sq

/-- The inverse of the dimension in terms of a root `z` of `z² - d z + 1`. -/
theorem datum_a [Field F] {p : YangLeeNet.Param F} {z : F} (hz : z ^ 2 + 1 = p.d * z) :
    (datum p).a = z - z ^ 4 - 1 := by
  have h := cyclotomic_of_sq_add_one hz
  have h0 := ne_zero_of_cyclotomic h
  refine mul_right_cancel₀ h0 ?_
  change (p.d - 1) * z = _
  linear_combination -hz + (z + 1) * h

/-- Over a field, `YangLeeNet.Param.d` is the dimension `TensorCat.ribbonScalarDim` of the simple
object `τ` of the Fibonacci category with the same parameters, for the braiding and the twist
given by any root `z` of `z² - d z + 1`. -/
theorem d_eq_ribbonScalarDim_obj [Field F] (p : YangLeeNet.Param F)
    [RightRigidCategory (Fib (datum p))] {z : F} (hz : z ^ 2 + 1 = p.d * z) :
    letI := Fib.braidedCategory (datum p) z (cyclotomic_of_sq_add_one hz) (datum_a hz)
    p.d = TensorCat.ribbonScalarDim F (Fib.twist (datum p) z (cyclotomic_of_sq_add_one hz))
      (Fib.obj (datum p) 1) := by
  refine Eq.trans ?_ (Fib.ribbonScalarDim_obj (datum p) (cyclotomic_of_sq_add_one hz)
    (datum_a hz) 1).symm
  rw [if_pos rfl, Datum.inv_a]
  exact (sub_add_cancel _ _).symm

/-- The golden ratio in terms of the tenth root of unity `ζ = e^{πi/5}`. -/
theorem goldenRatio_eq : ((Real.goldenRatio : ℝ) : ℂ) = zeta - zeta ^ 4 := by
  rw [Real.goldenRatio]
  push_cast
  linear_combination (1 / 2 : ℂ) * sqrt_five_eq

/-- Every complex dimension is the image of the golden ratio under some automorphism of the
complex numbers. -/
theorem exists_ringEquiv_goldenRatio (p : YangLeeNet.Param ℂ) :
    ∃ σ : ℂ ≃+* ℂ, σ (Real.goldenRatio : ℂ) = p.d := by
  have h5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h : (p.d - (1 + ((√5 : ℝ) : ℂ)) / 2) * (p.d - (1 - ((√5 : ℝ) : ℂ)) / 2) = 0 := by
    linear_combination p.d_sq - (1 / 4 : ℂ) * h5
  rcases mul_eq_zero.1 h with h | h
  · refine ⟨RingEquiv.refl ℂ, ?_⟩
    rw [sub_eq_zero.1 h, Real.goldenRatio]
    push_cast
    rfl
  · obtain ⟨σ, hσ⟩ := exists_ringEquiv_sqrt_five
    refine ⟨σ, ?_⟩
    rw [sub_eq_zero.1 h, Real.goldenRatio]
    push_cast
    rw [map_div₀, map_add, map_one, hσ, map_ofNat]
    ring

/-- `YangLeeNet.Param.d` is the dimension `TensorCat.ribbonScalarDim` of the simple object `τ` of
the Fibonacci category with its structure constants conjugated by `σ`, for every parameter in a
commutative ring, every homomorphism `f` of the ring to the complex numbers and every `σ` that
sends the golden ratio to the image of the dimension. -/
theorem d_eq_ribbonScalarDim (f : K →+* ℂ) (p : YangLeeNet.Param K) {σ : ℂ →+* ℂ}
    [RightRigidCategory (FibonacciConjugate σ).Obj] (hσ : σ (Real.goldenRatio : ℂ) = f p.d) :
    f p.d = TensorCat.ribbonScalarDim ℂ (FibonacciConjugate.twist σ)
      (FibonacciConjugate.label σ 1) := by
  let _ : RightRigidCategory (Fib (conjugateParameters σ)) :=
    ‹RightRigidCategory (FibonacciConjugate σ).Obj›
  refine Eq.trans ?_ (Fib.ribbonScalarDim_obj (conjugateParameters σ) (cyclotomic_sigma_zeta σ)
    (by simp [conjugateParameters]) 1).symm
  rw [if_pos rfl, Datum.inv_a, ← hσ, goldenRatio_eq]
  simp [conjugateParameters]

end Published.Links.GoldenStringNet
