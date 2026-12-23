import Canon.Lemmas.KhovanovRozansky.Moves.CubeModel
import Canon.Lemmas.KhovanovRozansky.Moves.CubeTensor
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Models by cubes of quotients: a positive crossing, an arc, a change of the vertices

A model of a complex of graded bimodules `Y` by a cube of quotients gives a model of the
complex `Fm i j Y` of a positive crossing on top of `Y` by the tensor product with the cube of
the crossing, and a model of `Y` itself by the tensor product with the cube of an arc.  A model
can be carried along a bijection of the vertices.

* `KhovanovRozansky.CubeModel.fm`: the model of `Fm i j Y`.
* `KhovanovRozansky.CubeModel.arc`: the model of `Y` with a new top variable on one strand.
* `KhovanovRozansky.CubeModel.reindex`: a model over an equal cube with other vertices.
-/

open MvPolynomial MatrixFactorization Soergel Soergel.BimoduleComplex

namespace KhovanovRozansky

variable {m : ℕ} {ι T T' : Type}

namespace QuotientCube

variable (n : ℕ) (i₁ i₂ i₃ i₄ : ι)

/-- The polynomial `x₁ - x₄` lies in the ideal of the vertex `false` of the cube of a positive
crossing, the ideal of the oriented resolution. -/
theorem crossing_true_mem_false_left :
    X i₁ - X i₄ ∈ (crossing n true i₁ i₂ i₃ i₄).I false := by
  simp only [crossing, resolutionIdeal]
  exact Ideal.subset_span (by simp)

/-- The polynomial `x₂ - x₃` lies in the ideal of the vertex `false` of the cube of a positive
crossing, the ideal of the oriented resolution. -/
theorem crossing_true_mem_false_right :
    X i₂ - X i₃ ∈ (crossing n true i₁ i₂ i₃ i₄).I false := by
  simp only [crossing, resolutionIdeal]
  exact Ideal.subset_span (by simp)

/-- The polynomial `x₁ + x₂ - x₃ - x₄` lies in the ideal of the vertex `true` of the cube of a
positive crossing, the ideal of the wide edge. -/
theorem crossing_true_mem_true_add :
    X i₁ + X i₂ - X i₃ - X i₄ ∈ (crossing n true i₁ i₂ i₃ i₄).I true := by
  simp only [crossing, resolutionIdeal]
  exact Ideal.subset_span (by simp)

/-- The polynomial `x₁ x₂ - x₃ x₄` lies in the ideal of the vertex `true` of the cube of a positive
crossing, the ideal of the wide edge. -/
theorem crossing_true_mem_true_mul :
    X i₁ * X i₂ - X i₃ * X i₄ ∈ (crossing n true i₁ i₂ i₃ i₄).I true := by
  simp only [crossing, resolutionIdeal]
  exact Ideal.subset_span (by simp)

/-- In the cube of a positive crossing the differential from the vertex `false` to the vertex `true`
multiplies by `x₄ - x₂`. -/
theorem crossing_true_coef_false_true :
    (crossing n true i₁ i₂ i₃ i₄).coef false true = X i₄ - X i₂ := by
  simp [crossing]

/-- In the cube of a positive crossing the coefficient of the differential from the vertex `true` to
the vertex `false` is zero. -/
theorem crossing_true_coef_true_false : (crossing n true i₁ i₂ i₃ i₄).coef true false = 0 := by
  simp [crossing]

end QuotientCube

/-- Multiplication by a polynomial on a quotient of the polynomial ring is multiplication by its
class. -/
private theorem smul_eq_mk_mul {J : Ideal (MvPolynomial ι ℚ)} (x : MvPolynomial ι ℚ)
    (w : MvPolynomial ι ℚ ⧸ J) : x • w = Ideal.Quotient.mk J x * w := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective w
  rfl

namespace CubeModel

variable [Fintype T] [DecidableEq T] {Y : BimoduleComplex ℚ m} {C : QuotientCube ι T}
  {top bot : Fin m → ι} {a₀ b₀ : ℤ}

section Fm

variable (M : CubeModel Y C top bot a₀ b₀) (n : ℕ) (i j : Fin m) (i₁ i₂ : ι)

/-- The comparison map of the model of a positive crossing on top. -/
noncomputable def fmΘ : (Fm i j Y).carrier →ₗ[ℚ] (∀ tb : T × Bool, MvPolynomial ι ℚ ⧸
    (C.tensor (QuotientCube.crossing n true i₁ i₂ (top j) (top i))).I tb) where
  toFun u tb :=
    match tb with
    | (t, false) => ((C.deg t).negOnePow : ℤ) • C.toTensor _ t false (M.Θ (Fm.p0 i j u) t)
    | (t, true) => C.toTensor _ t true (M.Θ (Fm.p1 i j u) t) +
        (X i₁ : MvPolynomial ι ℚ) • C.toTensor _ t true (M.Θ (Fm.p2 i j u) t)
  map_add' u v := by
    funext ⟨t, b⟩
    cases b
    · simp only [map_add, Pi.add_apply, smul_add]
    · simp only [map_add, Pi.add_apply, smul_add]
      exact add_add_add_comm _ _ _ _
  map_smul' c u := by
    funext ⟨t, b⟩
    cases b
    · simp only [map_smul, Pi.smul_apply, RingHom.id_apply, map_rat_smul]
      exact smul_comm _ _ _
    · simp only [map_smul, Pi.smul_apply, RingHom.id_apply, map_rat_smul, smul_add]
      rw [smul_comm (X i₁ : MvPolynomial ι ℚ) c]

/-- At a vertex `(t, false)` the comparison map `fmΘ` is the image in the tensor product of the
cubes of the value at `t` of the model on the component in the first term of `Fm i j Y`, with the
sign `(-1)^(deg t)`. -/
theorem fmΘ_false (u : (Fm i j Y).carrier) (t : T) :
    M.fmΘ n i j i₁ i₂ u (t, false) =
      ((C.deg t).negOnePow : ℤ) • C.toTensor _ t false (M.Θ (Fm.p0 i j u) t) :=
  rfl

/-- At a vertex `(t, true)` the comparison map `fmΘ` is the image in the tensor product of the cubes
of the value at `t` of the model on the coefficient of `1 ⊗ 1`, plus `x_{i₁}` times that on the
coefficient of `x_i ⊗ 1`, in the second term of `Fm i j Y`. -/
theorem fmΘ_true (u : (Fm i j Y).carrier) (t : T) :
    M.fmΘ n i j i₁ i₂ u (t, true) = C.toTensor _ t true (M.Θ (Fm.p1 i j u) t) +
      (X i₁ : MvPolynomial ι ℚ) • C.toTensor _ t true (M.Θ (Fm.p2 i j u) t) :=
  rfl

/-- The comparison map `fmΘ` takes the right multiplication by the `p`-th variable to the
multiplication by `x_{bot p}`. -/
theorem fmΘ_xr (p : Fin m) (u : (Fm i j Y).carrier) (tb : T × Bool) :
    M.fmΘ n i j i₁ i₂ ((Fm i j Y).xr p u) tb =
      (X (bot p) : MvPolynomial ι ℚ) • M.fmΘ n i j i₁ i₂ u tb := by
  obtain ⟨t, b⟩ := tb
  cases b
  · rw [fmΘ_false, fmΘ_false, Fm.p0_xr, M.Θ_xr, QuotientCube.toTensor_smul, smul_comm]
  · rw [fmΘ_true, fmΘ_true, Fm.p1_xr, Fm.p2_xr, M.Θ_xr, M.Θ_xr, QuotientCube.toTensor_smul,
      QuotientCube.toTensor_smul, smul_add, smul_comm (X i₁ : MvPolynomial ι ℚ)]

omit [Fintype T] in
/-- The two relations of the wide edge, between the classes of the variables. -/
private theorem wide_relations (t : T) :
    let φ := Ideal.Quotient.mk
      ((C.tensor (QuotientCube.crossing n true i₁ i₂ (top j) (top i))).I (t, true))
    φ (X i₁) + φ (X i₂) - φ (X (top j)) - φ (X (top i)) = 0 ∧
      φ (X i₁) * φ (X i₂) - φ (X (top j)) * φ (X (top i)) = 0 := by
  intro φ
  constructor
  · rw [← map_add, ← map_sub, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_sup_right (QuotientCube.crossing_true_mem_true_add n i₁ i₂ (top j) (top i)))
  · rw [← map_mul, ← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_sup_right (QuotientCube.crossing_true_mem_true_mul n i₁ i₂ (top j) (top i)))

/-- For `i ≠ j` the comparison map `fmΘ` takes the left multiplication by the `p`-th variable to the
multiplication by the variable of `p` in `top` with its values at `i` and `j` replaced by `i₁` and
`i₂`. -/
theorem fmΘ_xl (hij : i ≠ j) (p : Fin m) (u : (Fm i j Y).carrier) (tb : T × Bool) :
    M.fmΘ n i j i₁ i₂ ((Fm i j Y).xl p u) tb =
      (X (Function.update (Function.update top i i₁) j i₂ p) : MvPolynomial ι ℚ) •
        M.fmΘ n i j i₁ i₂ u tb := by
  obtain ⟨t, b⟩ := tb
  cases b
  · rw [fmΘ_false, fmΘ_false, Fm.p0_xl, M.Θ_xl, QuotientCube.toTensor_smul, smul_comm,
      ← sub_eq_zero, ← sub_smul]
    refine QuotientCube.smul_eq_zero_of_mem_right _ _ t false ?_ _
    by_cases hpj : p = j
    · subst hpj
      rw [Function.update_self, ← neg_sub]
      exact neg_mem (QuotientCube.crossing_true_mem_false_right n i₁ i₂ (top p) (top i))
    · rw [Function.update_of_ne hpj]
      by_cases hpi : p = i
      · subst hpi
        rw [Function.update_self, ← neg_sub]
        exact neg_mem (QuotientCube.crossing_true_mem_false_left n i₁ i₂ (top j) (top p))
      · rw [Function.update_of_ne hpi, sub_self]
        exact zero_mem _
  · obtain ⟨h1, h2⟩ := wide_relations (C := C) (top := top) n i j i₁ i₂ t
    rw [fmΘ_true, fmΘ_true]
    by_cases hpj : p = j
    · subst hpj
      rw [Function.update_self, Fm.p1_xl_right hij, Fm.p2_xl_right hij]
      simp only [map_add, map_neg, Pi.add_apply, Pi.neg_apply, M.Θ_xl, smul_eq_mk_mul, map_mul,
        QuotientCube.toTensor_mk]
      linear_combination (-(C.toTensor _ t true (M.Θ (Fm.p1 i p u) t))) * h1 -
        (C.toTensor _ t true (M.Θ (Fm.p2 i p u) t)) * h2
    · rw [Function.update_of_ne hpj]
      by_cases hpi : p = i
      · subst hpi
        rw [Function.update_self, Fm.p1_xl_left hij, Fm.p2_xl_left hij]
        simp only [map_add, map_neg, Pi.add_apply, Pi.neg_apply, M.Θ_xl, smul_eq_mk_mul, map_mul,
          QuotientCube.toTensor_mk]
        linear_combination (C.toTensor _ t true (M.Θ (Fm.p2 p j u) t)) * h2 -
          (C.toTensor _ t true (M.Θ (Fm.p2 p j u) t) * Ideal.Quotient.mk _ (X i₁)) * h1
      · rw [Function.update_of_ne hpi, Fm.p1_xl_of_ne hpi hpj, Fm.p2_xl_of_ne hpi hpj, M.Θ_xl,
          M.Θ_xl, QuotientCube.toTensor_smul, QuotientCube.toTensor_smul, smul_add,
          smul_comm (X i₁ : MvPolynomial ι ℚ)]

/-- The comparison map `fmΘ` takes the differential of `Fm i j Y` to the differential of the tensor
product of the cube with the cube of the positive crossing. -/
theorem fmΘ_d (u : (Fm i j Y).carrier) (tb' : T × Bool) :
    M.fmΘ n i j i₁ i₂ ((Fm i j Y).d u) tb' =
      ∑ tb, (C.tensor (QuotientCube.crossing n true i₁ i₂ (top j) (top i))).D tb tb'
        (M.fmΘ n i j i₁ i₂ u tb) := by
  obtain ⟨t', b'⟩ := tb'
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases b'
  · rw [fmΘ_false, Fm.p0_d, map_neg, Pi.neg_apply, M.Θ_d, map_neg, map_sum, smul_neg,
      Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [QuotientCube.tensor_D_eq_zero C _ t t' true false (by simp)
      (fun _ => QuotientCube.crossing_true_coef_true_false n i₁ i₂ (top j) (top i)),
      LinearMap.zero_apply, zero_add, fmΘ_false, map_zsmul, QuotientCube.tensor_D_toTensor]
    by_cases h : C.deg t' = C.deg t + 1
    · rw [h, Int.negOnePow_succ, Units.val_neg, neg_smul, neg_neg]
    · rw [C.D_eq_zero t t' h, LinearMap.zero_apply, map_zero, smul_zero, smul_zero, neg_zero]
  · obtain ⟨h1, -⟩ := wide_relations (C := C) (top := top) n i j i₁ i₂ t'
    have hsum : ∑ t, (C.tensor (QuotientCube.crossing n true i₁ i₂ (top j) (top i))).D (t, false)
          (t', true) (M.fmΘ n i j i₁ i₂ u (t, false)) =
        (X (top i) - X i₂ : MvPolynomial ι ℚ) • C.toTensor _ t' true (M.Θ (Fm.p0 i j u) t') := by
      rw [Finset.sum_eq_single t' (fun t _ ht => by
          rw [QuotientCube.tensor_D_eq_zero C _ t t' false true (by simp) (fun h => absurd h ht),
            LinearMap.zero_apply]) (fun h => absurd (Finset.mem_univ t') h),
        fmΘ_false, map_zsmul, QuotientCube.tensor_D_toTensor_same, smul_smul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_smul, QuotientCube.crossing_true_coef_false_true]
    rw [Finset.sum_add_distrib, hsum, fmΘ_true, Fm.p1_d, Fm.p2_d]
    simp only [fmΘ_true, map_add, map_neg, map_smul, Pi.add_apply, Pi.neg_apply, M.Θ_xl, M.Θ_d,
      map_sum, QuotientCube.toTensor_smul, QuotientCube.tensor_D_toTensor,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    simp only [smul_eq_mk_mul, map_sub]
    linear_combination (C.toTensor _ t' true (M.Θ (Fm.p0 i j u) t')) * h1

/-- The comparison map `fmΘ` takes an element of bidegree `(a, b)` of `Fm i j Y` to a family of
classes of homogeneous polynomials, of degree `a + (a₀ - n)` counted with the degree of the
generator of the vertex, and this family is zero at the vertices whose cohomological degree is not
`b + (b₀ + 1)`. -/
theorem fmΘ_piece (a b : ℤ) (u : (Fm i j Y).carrier) (hu : u ∈ (Fm i j Y).piece a b)
    (tb : T × Bool) :
    ((C.tensor (QuotientCube.crossing n true i₁ i₂ (top j) (top i))).deg tb ≠ b + (b₀ + 1) →
        M.fmΘ n i j i₁ i₂ u tb = 0) ∧
      ∃ q, HasDegree q (a + (a₀ - n) -
          (C.tensor (QuotientCube.crossing n true i₁ i₂ (top j) (top i))).shift tb) ∧
        M.fmΘ n i j i₁ i₂ u tb = Ideal.Quotient.mk _ q := by
  obtain ⟨t, β⟩ := tb
  obtain ⟨h0, h1, h2⟩ := (Fm.mem_piece_iff i j a b u).1 hu
  cases β
  · obtain ⟨hz, q, hq, hΘ⟩ := M.Θ_piece _ _ _ h0 t
    have hdeg : (C.tensor (QuotientCube.crossing n true i₁ i₂ (top j) (top i))).deg (t, false) =
        C.deg t := by
      simp [QuotientCube.tensor, QuotientCube.crossing]
    have hshift : a + (a₀ - n) -
        (C.tensor (QuotientCube.crossing n true i₁ i₂ (top j) (top i))).shift (t, false) =
          a - 1 + a₀ - C.shift t := by
      simp only [QuotientCube.tensor, QuotientCube.crossing, if_true, Bool.false_eq_true, if_false]
      ring
    refine ⟨fun h => ?_, ((C.deg t).negOnePow : ℤ) • q, ?_, ?_⟩
    · rw [fmΘ_false, hz fun h' => h (by rw [hdeg, h']; ring), map_zero, smul_zero]
    · rw [hshift]
      exact (mem_weightedHomogeneousSubmodule ℚ _ _ _).1
        (zsmul_mem ((mem_weightedHomogeneousSubmodule ℚ _ _ q).2 hq) _)
    · rw [fmΘ_false, hΘ, QuotientCube.toTensor_mk, map_zsmul]
  · obtain ⟨hz1, q1, hq1, hΘ1⟩ := M.Θ_piece _ _ _ h1 t
    obtain ⟨hz2, q2, hq2, hΘ2⟩ := M.Θ_piece _ _ _ h2 t
    have hdeg : (C.tensor (QuotientCube.crossing n true i₁ i₂ (top j) (top i))).deg (t, true) =
        C.deg t + 1 := by
      simp [QuotientCube.tensor, QuotientCube.crossing]
    have hshift : a + (a₀ - n) -
        (C.tensor (QuotientCube.crossing n true i₁ i₂ (top j) (top i))).shift (t, true) =
          a + 1 + a₀ - C.shift t := by
      simp only [QuotientCube.tensor, QuotientCube.crossing, if_true]
      ring
    have hX : HasDegree (X i₁ * q2) (a + 1 + a₀ - C.shift t) := by
      have h := (isWeightedHomogeneous_X ℚ (fun _ : ι => (2 : ℤ)) i₁).mul hq2
      have e : (2 : ℤ) + (a - 1 + a₀ - C.shift t) = a + 1 + a₀ - C.shift t := by ring
      rw [e] at h
      exact h
    refine ⟨fun h => ?_, q1 + X i₁ * q2, ?_, ?_⟩
    · rw [fmΘ_true, hz1 fun h' => h (by rw [hdeg, h']; ring),
        hz2 fun h' => h (by rw [hdeg, h']; ring), map_zero, smul_zero, add_zero]
    · rw [hshift]
      exact hq1.add hX
    · rw [fmΘ_true, hΘ1, hΘ2, QuotientCube.toTensor_mk, QuotientCube.toTensor_mk, smul_eq_mk_mul,
        ← map_mul, ← map_add]

end Fm

/-- A positive crossing on top: `Fm i j Y` is modelled by the tensor product with the cube of
the crossing.  At the vertex `(t, false)` the comparison map is `(-1)^{deg t} [Θ (p0 u) t]`, at
the vertex `(t, true)` it is `[Θ (p1 u) t] + x_{i₁} [Θ (p2 u) t]`. -/
noncomputable def fm (M : CubeModel Y C top bot a₀ b₀) (n : ℕ) (i j : Fin m) (hij : i ≠ j)
    (i₁ i₂ : ι) :
    CubeModel (Fm i j Y) (C.tensor (QuotientCube.crossing n true i₁ i₂ (top j) (top i)))
      (Function.update (Function.update top i i₁) j i₂) bot (a₀ - n) (b₀ + 1) where
  Θ := M.fmΘ n i j i₁ i₂
  Θ_xl := M.fmΘ_xl n i j i₁ i₂ hij
  Θ_xr := M.fmΘ_xr n i j i₁ i₂
  Θ_d := M.fmΘ_d n i j i₁ i₂
  Θ_piece := M.fmΘ_piece n i j i₁ i₂

/-- At a vertex `(t, false)` the comparison map of the model `fm` of `Fm i j Y` is the image of the
value at `t` of the model on the component in the first term, with the sign `(-1)^(deg t)`. -/
theorem fm_Θ_false (M : CubeModel Y C top bot a₀ b₀) (n : ℕ) (i j : Fin m) (hij : i ≠ j)
    (i₁ i₂ : ι) (u : (Fm i j Y).carrier) (t : T) :
    (M.fm n i j hij i₁ i₂).Θ u (t, false)
      = ((C.deg t).negOnePow : ℤ) • Ideal.Quotient.factor le_sup_left (M.Θ (Fm.p0 i j u) t) :=
  rfl

/-- At a vertex `(t, true)` the comparison map of the model `fm` of `Fm i j Y` is the image of the
value at `t` of the model on the coefficient of `1 ⊗ 1`, plus `x_{i₁}` times that on the coefficient
of `x_i ⊗ 1`, in the second term. -/
theorem fm_Θ_true (M : CubeModel Y C top bot a₀ b₀) (n : ℕ) (i j : Fin m) (hij : i ≠ j)
    (i₁ i₂ : ι) (u : (Fm i j Y).carrier) (t : T) :
    (M.fm n i j hij i₁ i₂).Θ u (t, true)
      = Ideal.Quotient.factor le_sup_left (M.Θ (Fm.p1 i j u) t)
        + (X i₁ : MvPolynomial ι ℚ) • Ideal.Quotient.factor le_sup_left (M.Θ (Fm.p2 i j u) t) :=
  rfl

section Arc

variable (M : CubeModel Y C top bot a₀ b₀) (p : Fin m) (i₁ : ι)

/-- The comparison map of the model with an arc on top. -/
noncomputable def arcΘ : Y.carrier →ₗ[ℚ] (∀ tb : T × Unit, MvPolynomial ι ℚ ⧸
    (C.tensor (QuotientCube.arc (top p) i₁)).I tb) where
  toFun u tb := C.toTensor _ tb.1 tb.2 (M.Θ u tb.1)
  map_add' u v := by
    funext tb
    simp only [map_add, Pi.add_apply]
  map_smul' c u := by
    funext tb
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, map_rat_smul]

/-- At a vertex `(t, b)` the comparison map `arcΘ` is the image in the tensor product with the cube
of the arc of the value of the model at `t`. -/
theorem arcΘ_apply (u : Y.carrier) (t : T) (b : Unit) :
    M.arcΘ p i₁ u (t, b) = C.toTensor _ t b (M.Θ u t) :=
  rfl

end Arc

/-- An arc on top of the strand in position `p`: the same complex is modelled by the tensor
product with the cube of the arc, with the new top variable `i₁` on this strand.  The comparison
map is that of the given model followed by the quotient maps. -/
noncomputable def arc (M : CubeModel Y C top bot a₀ b₀) (p : Fin m) (i₁ : ι) :
    CubeModel Y (C.tensor (QuotientCube.arc (top p) i₁)) (Function.update top p i₁) bot a₀ b₀ where
  Θ := M.arcΘ p i₁
  Θ_xl q u tb := by
    obtain ⟨t, b⟩ := tb
    rw [arcΘ_apply, arcΘ_apply, M.Θ_xl, QuotientCube.toTensor_smul, ← sub_eq_zero, ← sub_smul]
    refine QuotientCube.smul_eq_zero_of_mem_right _ _ t b ?_ _
    by_cases hq : q = p
    · subst hq
      rw [Function.update_self, ← neg_sub]
      exact neg_mem (Ideal.subset_span rfl)
    · rw [Function.update_of_ne hq, sub_self]
      exact zero_mem _
  Θ_xr q u tb := by
    obtain ⟨t, b⟩ := tb
    rw [arcΘ_apply, arcΘ_apply, M.Θ_xr, QuotientCube.toTensor_smul]
  Θ_d u tb' := by
    obtain ⟨t', b'⟩ := tb'
    rw [Fintype.sum_prod_type, arcΘ_apply, M.Θ_d, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_unique, arcΘ_apply, Subsingleton.elim default b',
      QuotientCube.tensor_D_toTensor]
  Θ_piece a b u hu tb := by
    obtain ⟨t, β⟩ := tb
    obtain ⟨hz, q, hq, hΘ⟩ := M.Θ_piece a b u hu t
    have hdeg : (C.tensor (QuotientCube.arc (top p) i₁)).deg (t, β) = C.deg t := by
      simp [QuotientCube.tensor, QuotientCube.arc]
    have hshift : (C.tensor (QuotientCube.arc (top p) i₁)).shift (t, β) = C.shift t := by
      simp [QuotientCube.tensor, QuotientCube.arc]
    refine ⟨fun h => ?_, q, ?_, ?_⟩
    · rw [arcΘ_apply, hz fun h' => h (by rw [hdeg, h']), map_zero]
    · rw [hshift]
      exact hq
    · rw [arcΘ_apply, hΘ, QuotientCube.toTensor_mk]

/-- At a vertex `(t, ())` the comparison map of the model `arc` is the image of the value of the
model at `t` under the quotient map. -/
theorem arc_Θ (M : CubeModel Y C top bot a₀ b₀) (p : Fin m) (i₁ : ι) (u : Y.carrier) (t : T) :
    (M.arc p i₁).Θ u (t, ()) = Ideal.Quotient.factor le_sup_left (M.Θ u t) :=
  rfl

section Reindex

variable [Fintype T'] (M : CubeModel Y C top bot a₀ b₀) (e : T ≃ T') (C' : QuotientCube ι T')
  (hI : ∀ t, C'.I (e t) = C.I t)

include hI in
omit [Fintype T] [DecidableEq T] [Fintype T'] in
/-- The ideal of a vertex of the reindexed cube. -/
private theorem reindex_ideal (t' : T') : C.I (e.symm t') = C'.I t' := by
  rw [← hI, e.apply_symm_apply]

/-- The comparison map of a model over an equal cube with reindexed vertices. -/
noncomputable def reindexΘ : Y.carrier →ₗ[ℚ] (∀ t', MvPolynomial ι ℚ ⧸ C'.I t') where
  toFun u t' := Ideal.Quotient.factor (le_of_eq (reindex_ideal e C' hI t')) (M.Θ u (e.symm t'))
  map_add' u v := by
    funext t'
    simp only [map_add, Pi.add_apply]
  map_smul' c u := by
    funext t'
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, map_rat_smul]

omit [DecidableEq T] [Fintype T'] in
/-- At the vertex `e t` the comparison map `reindexΘ` is the image of the value of the model at `t`
under the quotient map between the two equal ideals. -/
theorem reindexΘ_apply (u : Y.carrier) (t : T) :
    M.reindexΘ e C' hI u (e t) = Ideal.Quotient.factor (le_of_eq (hI t).symm) (M.Θ u t) := by
  have key : ∀ s (_ : s = t) (h₁ : C.I s ≤ C'.I (e t)),
      Ideal.Quotient.factor h₁ (M.Θ u s) =
        Ideal.Quotient.factor (le_of_eq (hI t).symm) (M.Θ u t) := by
    rintro s rfl h₁
    rfl
  exact key _ (e.symm_apply_apply t) (le_of_eq (reindex_ideal e C' hI (e t)))

end Reindex

/-- The quotient map between the quotients by two ideals, one inside the other, is linear over
the ring. -/
private theorem factor_smul {I J : Ideal (MvPolynomial ι ℚ)} (h : I ≤ J) (x : MvPolynomial ι ℚ)
    (z : MvPolynomial ι ℚ ⧸ I) :
    Ideal.Quotient.factor h (x • z) = x • Ideal.Quotient.factor h z := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- The quotient maps between the quotients by two equal ideals are inverse to each other. -/
private theorem factor_factor {I J : Ideal (MvPolynomial ι ℚ)} (h : I ≤ J) (h' : J ≤ I)
    (z : MvPolynomial ι ℚ ⧸ I) :
    Ideal.Quotient.factor h' (Ideal.Quotient.factor h z) = z := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- A model over a cube, seen over an equal cube with reindexed vertices: a cube with the same
ideals, degrees and coefficients along a bijection of the vertices. -/
noncomputable def reindex [Fintype T'] (M : CubeModel Y C top bot a₀ b₀) (e : T ≃ T')
    (C' : QuotientCube ι T') (hI : ∀ t, C'.I (e t) = C.I t) (hdeg : ∀ t, C'.deg (e t) = C.deg t)
    (hshift : ∀ t, C'.shift (e t) = C.shift t)
    (hcoef : ∀ t u, C'.coef (e t) (e u) = C.coef t u) : CubeModel Y C' top bot a₀ b₀ where
  Θ := M.reindexΘ e C' hI
  Θ_xl p u t' := by
    obtain ⟨t, rfl⟩ := e.surjective t'
    rw [reindexΘ_apply, reindexΘ_apply, M.Θ_xl, factor_smul]
  Θ_xr p u t' := by
    obtain ⟨t, rfl⟩ := e.surjective t'
    rw [reindexΘ_apply, reindexΘ_apply, M.Θ_xr, factor_smul]
  Θ_d u t' := by
    obtain ⟨t, rfl⟩ := e.surjective t'
    rw [reindexΘ_apply, M.Θ_d, map_sum, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [reindexΘ_apply]
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (M.Θ u s)
    rw [← hq, QuotientCube.D_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
      QuotientCube.D_mk, hcoef]
  Θ_piece a b u hu t' := by
    obtain ⟨t, rfl⟩ := e.surjective t'
    obtain ⟨hz, q, hq, hΘ⟩ := M.Θ_piece a b u hu t
    refine ⟨fun h => ?_, q, ?_, ?_⟩
    · rw [reindexΘ_apply, hz fun h' => h (by rw [hdeg, h']), map_zero]
    · rw [hshift]
      exact hq
    · rw [reindexΘ_apply, hΘ, Ideal.Quotient.factor_mk]

omit [DecidableEq T] in
/-- If the comparison map of a model is bijective, then so is that of the model over an equal cube
with reindexed vertices. -/
theorem reindex_bijective [Fintype T'] (M : CubeModel Y C top bot a₀ b₀) (e : T ≃ T')
    (C' : QuotientCube ι T') (hI : ∀ t, C'.I (e t) = C.I t) (hdeg : ∀ t, C'.deg (e t) = C.deg t)
    (hshift : ∀ t, C'.shift (e t) = C.shift t)
    (hcoef : ∀ t u, C'.coef (e t) (e u) = C.coef t u) (h : Function.Bijective M.Θ) :
    Function.Bijective (M.reindex e C' hI hdeg hshift hcoef).Θ := by
  constructor
  · intro u v huv
    refine h.1 (funext fun t => ?_)
    have ht : M.reindexΘ e C' hI u (e t) = M.reindexΘ e C' hI v (e t) := congrFun huv (e t)
    rw [reindexΘ_apply, reindexΘ_apply] at ht
    rw [← factor_factor (le_of_eq (hI t).symm) (le_of_eq (hI t)) (M.Θ u t), ht, factor_factor]
  · intro w
    obtain ⟨u, hu⟩ := h.2 fun t => Ideal.Quotient.factor (le_of_eq (hI t)) (w (e t))
    refine ⟨u, funext fun t' => ?_⟩
    obtain ⟨t, rfl⟩ := e.surjective t'
    change M.reindexΘ e C' hI u (e t) = w (e t)
    rw [reindexΘ_apply, hu, factor_factor]

end CubeModel

end KhovanovRozansky
