import Canon.Lemmas.KhovanovRozansky.Moves.CubeModel
import Canon.Lemmas.KhovanovRozansky.Moves.CubeTensor
import Canon.Lemmas.MatrixFactorization.Degree
import Mathlib.Algebra.Module.Rat
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Models by cubes of quotients: the polynomial ring and a negative crossing on top

The regular bimodule is modelled by the cube of quotients with one vertex.  A model of a complex
of graded bimodules `Y` by a cube of quotients gives a model of the complex `Fp i j Y` of a
negative crossing on top of `Y` by the tensor product with the cube of the crossing.

* `KhovanovRozansky.CubeModel.regular`: the model of the regular bimodule.
* `KhovanovRozansky.CubeModel.fp`: the model of `Fp i j Y`.
-/

open MvPolynomial MatrixFactorization Soergel Soergel.BimoduleComplex

namespace KhovanovRozansky

variable {m : ℕ} {ι T : Type}

namespace QuotientCube

variable (n : ℕ) (i₁ i₂ i₃ i₄ : ι)

/-- The difference of the two variables of the left strand lies in the ideal of the oriented
resolution of a negative crossing. -/
theorem crossing_false_mem_true_left :
    X i₁ - X i₄ ∈ (crossing n false i₁ i₂ i₃ i₄).I true := by
  simp only [crossing, resolutionIdeal]
  exact Ideal.subset_span (by simp)

/-- The difference of the two variables of the right strand lies in the ideal of the oriented
resolution of a negative crossing. -/
theorem crossing_false_mem_true_right :
    X i₂ - X i₃ ∈ (crossing n false i₁ i₂ i₃ i₄).I true := by
  simp only [crossing, resolutionIdeal]
  exact Ideal.subset_span (by simp)

/-- The linear relation of the wide edge lies in the ideal of the wide resolution of a negative
crossing. -/
theorem crossing_false_mem_false_add :
    X i₁ + X i₂ - X i₃ - X i₄ ∈ (crossing n false i₁ i₂ i₃ i₄).I false := by
  simp only [crossing, resolutionIdeal]
  exact Ideal.subset_span (by simp)

/-- The quadratic relation of the wide edge lies in the ideal of the wide resolution of a
negative crossing. -/
theorem crossing_false_mem_false_mul :
    X i₁ * X i₂ - X i₃ * X i₄ ∈ (crossing n false i₁ i₂ i₃ i₄).I false := by
  simp only [crossing, resolutionIdeal]
  exact Ideal.subset_span (by simp)

/-- The differential of the cube of a negative crossing is the quotient map. -/
theorem crossing_false_coef_false_true :
    (crossing n false i₁ i₂ i₃ i₄).coef false true = 1 := by
  simp [crossing]

/-- The cube of a negative crossing has no differential from the oriented resolution to the
wide one. -/
theorem crossing_false_coef_true_false : (crossing n false i₁ i₂ i₃ i₄).coef true false = 0 := by
  simp [crossing]

end QuotientCube

/-- Multiplication by a polynomial on a quotient of the polynomial ring is multiplication by its
class. -/
private theorem smul_eq_mk_mul {J : Ideal (MvPolynomial ι ℚ)} (x : MvPolynomial ι ℚ)
    (w : MvPolynomial ι ℚ ⧸ J) : x • w = Ideal.Quotient.mk J x * w := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective w
  rfl

/-- The class of the renaming of a product with a variable. -/
private theorem mk_rename_X_mul (bot : Fin m → ι) (I : Ideal (MvPolynomial ι ℚ)) (p : Fin m)
    (u : MvPolynomial (Fin m) ℚ) :
    Ideal.Quotient.mk I (rename bot (X p * u))
      = (X (bot p) : MvPolynomial ι ℚ) • Ideal.Quotient.mk I (rename bot u) := by
  rw [map_mul, rename_X]
  rfl

namespace CubeModel

/-- The polynomial ring is modelled by the cube with one vertex: `p ↦ rename bot p`. -/
noncomputable def regular (bot : Fin m → ι) :
    CubeModel (Soergel.regular ℚ m) (QuotientCube.unit ι) bot bot 0 0 where
  Θ := LinearMap.pi fun t =>
    (Ideal.Quotient.mkₐ ℚ ((QuotientCube.unit ι).I t)).toLinearMap ∘ₗ
      (rename bot : MvPolynomial (Fin m) ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toLinearMap
  Θ_xl p u t := mk_rename_X_mul bot _ p u
  Θ_xr p u t := mk_rename_X_mul bot _ p u
  Θ_d u t' := by
    change Ideal.Quotient.mk _ (rename bot (0 : MvPolynomial (Fin m) ℚ)) = _
    rw [map_zero, map_zero]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    rw [QuotientCube.D_eq_zero _ t t' (by simp [QuotientCube.unit]), LinearMap.zero_apply]
  Θ_piece a b u hu t := by
    by_cases hb : b = 0
    · subst hb
      refine ⟨fun h => absurd (by simp [QuotientCube.unit]) h, rename bot u, ?_, rfl⟩
      have hu' : u ∈ polyPiece ℚ m a := by
        change u ∈ (if (0 : ℤ) = 0 then polyPiece ℚ m a else ⊥) at hu
        rwa [if_pos rfl] at hu
      have h1 : HasDegree (rename bot u) a :=
        HasDegree.rename bot ((mem_weightedHomogeneousSubmodule ℚ _ a u).1 hu')
      exact h1.congr (by simp [QuotientCube.unit])
    · have hu' : u = 0 := by
        change u ∈ (if b = 0 then polyPiece ℚ m a else ⊥) at hu
        rw [if_neg hb] at hu
        exact (Submodule.mem_bot ℚ).1 hu
      subst hu'
      exact ⟨fun _ => by rw [map_zero]; rfl, 0, HasDegree.zero _, by rw [map_zero, map_zero]; rfl⟩

/-- The comparison map of the model of the regular bimodule is the renaming of the variables. -/
theorem regular_Θ (bot : Fin m → ι) (p : MvPolynomial (Fin m) ℚ) (t : Unit) :
    (regular bot).Θ p t = Ideal.Quotient.mk _ (rename bot p) :=
  rfl

variable [Fintype T] [DecidableEq T] {Y : BimoduleComplex ℚ m} {C : QuotientCube ι T}
  {top bot : Fin m → ι} {a₀ b₀ : ℤ}

section Fp

variable (M : CubeModel Y C top bot a₀ b₀) (n : ℕ) (i j : Fin m) (i₁ i₂ : ι)

/-- The comparison map of the model of a negative crossing on top. -/
noncomputable def fpΘ : (Fp i j Y).carrier →ₗ[ℚ] (∀ tb : T × Bool, MvPolynomial ι ℚ ⧸
    (C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i))).I tb) where
  toFun u tb :=
    match tb with
    | (t, false) => C.toTensor _ t false (M.Θ (Fp.p0 i j u) t) +
        (X i₁ : MvPolynomial ι ℚ) • C.toTensor _ t false (M.Θ (Fp.p1 i j u) t)
    | (t, true) => ((C.deg t).negOnePow : ℤ) • C.toTensor _ t true (M.Θ (Fp.p2 i j u) t)
  map_add' u v := by
    funext ⟨t, b⟩
    cases b
    · simp only [map_add, Pi.add_apply, smul_add]
      exact add_add_add_comm _ _ _ _
    · simp only [map_add, Pi.add_apply, smul_add]
  map_smul' c u := by
    funext ⟨t, b⟩
    cases b
    · simp only [map_smul, Pi.smul_apply, RingHom.id_apply, map_rat_smul, smul_add]
      rw [smul_comm (X i₁ : MvPolynomial ι ℚ) c]
    · simp only [map_smul, Pi.smul_apply, RingHom.id_apply, map_rat_smul]
      exact smul_comm _ _ _

/-- The comparison map at a vertex with the wide resolution. -/
theorem fpΘ_false (u : (Fp i j Y).carrier) (t : T) :
    M.fpΘ n i j i₁ i₂ u (t, false) = C.toTensor _ t false (M.Θ (Fp.p0 i j u) t) +
      (X i₁ : MvPolynomial ι ℚ) • C.toTensor _ t false (M.Θ (Fp.p1 i j u) t) :=
  rfl

/-- The comparison map at a vertex with the oriented resolution. -/
theorem fpΘ_true (u : (Fp i j Y).carrier) (t : T) :
    M.fpΘ n i j i₁ i₂ u (t, true) =
      ((C.deg t).negOnePow : ℤ) • C.toTensor _ t true (M.Θ (Fp.p2 i j u) t) :=
  rfl

/-- The comparison map takes the right multiplications to the multiplications by the bottom
variables. -/
theorem fpΘ_xr (p : Fin m) (u : (Fp i j Y).carrier) (tb : T × Bool) :
    M.fpΘ n i j i₁ i₂ ((Fp i j Y).xr p u) tb =
      (X (bot p) : MvPolynomial ι ℚ) • M.fpΘ n i j i₁ i₂ u tb := by
  obtain ⟨t, b⟩ := tb
  cases b
  · rw [fpΘ_false, fpΘ_false, Fp.p0_xr, Fp.p1_xr, M.Θ_xr, M.Θ_xr, QuotientCube.toTensor_smul,
      QuotientCube.toTensor_smul, smul_add, smul_comm (X i₁ : MvPolynomial ι ℚ)]
  · rw [fpΘ_true, fpΘ_true, Fp.p2_xr, M.Θ_xr, QuotientCube.toTensor_smul, smul_comm]

omit [Fintype T] in
/-- The two relations of the wide edge, between the classes of the variables. -/
private theorem wide_relations (t : T) :
    let φ := Ideal.Quotient.mk
      ((C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i))).I (t, false))
    φ (X i₁) + φ (X i₂) - φ (X (top j)) - φ (X (top i)) = 0 ∧
      φ (X i₁) * φ (X i₂) - φ (X (top j)) * φ (X (top i)) = 0 := by
  intro φ
  constructor
  · rw [← map_add, ← map_sub, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_sup_right (QuotientCube.crossing_false_mem_false_add n i₁ i₂ (top j) (top i)))
  · rw [← map_mul, ← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_sup_right (QuotientCube.crossing_false_mem_false_mul n i₁ i₂ (top j) (top i)))

/-- The comparison map takes the left multiplications to the multiplications by the new top
variables. -/
theorem fpΘ_xl (hij : i ≠ j) (p : Fin m) (u : (Fp i j Y).carrier) (tb : T × Bool) :
    M.fpΘ n i j i₁ i₂ ((Fp i j Y).xl p u) tb =
      (X (Function.update (Function.update top i i₁) j i₂ p) : MvPolynomial ι ℚ) •
        M.fpΘ n i j i₁ i₂ u tb := by
  obtain ⟨t, b⟩ := tb
  cases b
  · obtain ⟨h1, h2⟩ := wide_relations (C := C) (top := top) n i j i₁ i₂ t
    rw [fpΘ_false, fpΘ_false]
    by_cases hpj : p = j
    · subst hpj
      rw [Function.update_self, Fp.p0_xl_right hij, Fp.p1_xl_right hij]
      simp only [map_add, map_neg, Pi.add_apply, Pi.neg_apply, M.Θ_xl, smul_eq_mk_mul, map_mul,
        QuotientCube.toTensor_mk]
      linear_combination (-(C.toTensor _ t false (M.Θ (Fp.p0 i p u) t))) * h1 -
        (C.toTensor _ t false (M.Θ (Fp.p1 i p u) t)) * h2
    · rw [Function.update_of_ne hpj]
      by_cases hpi : p = i
      · subst hpi
        rw [Function.update_self, Fp.p0_xl_left hij, Fp.p1_xl_left hij]
        simp only [map_add, map_neg, Pi.add_apply, Pi.neg_apply, M.Θ_xl, smul_eq_mk_mul, map_mul,
          QuotientCube.toTensor_mk]
        linear_combination (C.toTensor _ t false (M.Θ (Fp.p1 p j u) t)) * h2 -
          (C.toTensor _ t false (M.Θ (Fp.p1 p j u) t) * Ideal.Quotient.mk _ (X i₁)) * h1
      · rw [Function.update_of_ne hpi, Fp.p0_xl_of_ne hpi hpj, Fp.p1_xl_of_ne hpi hpj, M.Θ_xl,
          M.Θ_xl, QuotientCube.toTensor_smul, QuotientCube.toTensor_smul, smul_add,
          smul_comm (X i₁ : MvPolynomial ι ℚ)]
  · rw [fpΘ_true, fpΘ_true, Fp.p2_xl, M.Θ_xl, QuotientCube.toTensor_smul, smul_comm,
      ← sub_eq_zero, ← sub_smul]
    refine QuotientCube.smul_eq_zero_of_mem_right _ _ t true ?_ _
    by_cases hpj : p = j
    · subst hpj
      rw [Function.update_self, ← neg_sub]
      exact neg_mem (QuotientCube.crossing_false_mem_true_right n i₁ i₂ (top p) (top i))
    · rw [Function.update_of_ne hpj]
      by_cases hpi : p = i
      · subst hpi
        rw [Function.update_self, ← neg_sub]
        exact neg_mem (QuotientCube.crossing_false_mem_true_left n i₁ i₂ (top j) (top p))
      · rw [Function.update_of_ne hpi, sub_self]
        exact zero_mem _

/-- The comparison map takes the differential of `Fp i j Y` to that of the tensor product of
the cubes. -/
theorem fpΘ_d (u : (Fp i j Y).carrier) (tb' : T × Bool) :
    M.fpΘ n i j i₁ i₂ ((Fp i j Y).d u) tb' =
      ∑ tb, (C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i))).D tb tb'
        (M.fpΘ n i j i₁ i₂ u tb) := by
  obtain ⟨t', b'⟩ := tb'
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases b'
  · rw [fpΘ_false, Fp.p0_d, Fp.p1_d, M.Θ_d, M.Θ_d, map_sum, map_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [QuotientCube.tensor_D_eq_zero C _ t t' true false (by simp)
      (fun _ => QuotientCube.crossing_false_coef_true_false n i₁ i₂ (top j) (top i)),
      LinearMap.zero_apply, zero_add, fpΘ_false, map_add, map_smul,
      QuotientCube.tensor_D_toTensor, QuotientCube.tensor_D_toTensor]
  · have hrel : Ideal.Quotient.mk
          ((C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i))).I (t', true)) (X i₁)
        - Ideal.Quotient.mk _ (X (top i)) = 0 := by
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_sup_right (QuotientCube.crossing_false_mem_true_left n i₁ i₂ (top j) (top i)))
    have hsum : ∑ t, (C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i))).D
          (t, false) (t', true) (M.fpΘ n i j i₁ i₂ u (t, false)) =
        ((C.deg t').negOnePow : ℤ) • (C.toTensor _ t' true (M.Θ (Fp.p0 i j u) t') +
          (X i₁ : MvPolynomial ι ℚ) • C.toTensor _ t' true (M.Θ (Fp.p1 i j u) t')) := by
      rw [Finset.sum_eq_single t' (fun t _ ht => by
          rw [QuotientCube.tensor_D_eq_zero C _ t t' false true (by simp) (fun h => absurd h ht),
            LinearMap.zero_apply]) (fun h => absurd (Finset.mem_univ t') h),
        fpΘ_false]
      simp only [map_add, map_smul, QuotientCube.tensor_D_toTensor_same,
        QuotientCube.crossing_false_coef_false_true, one_smul, smul_add]
      rw [smul_comm (X i₁ : MvPolynomial ι ℚ)]
    have hsum2 : ∑ t, (C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i))).D
          (t, true) (t', true) (M.fpΘ n i j i₁ i₂ u (t, true)) =
        -(((C.deg t').negOnePow : ℤ) •
          C.toTensor _ t' true (∑ t, C.D t t' (M.Θ (Fp.p2 i j u) t))) := by
      rw [map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [fpΘ_true, map_zsmul, QuotientCube.tensor_D_toTensor]
      by_cases h : C.deg t' = C.deg t + 1
      · rw [h, Int.negOnePow_succ, Units.val_neg, neg_smul, neg_neg]
      · rw [C.D_eq_zero t t' h, LinearMap.zero_apply, map_zero, smul_zero, smul_zero, neg_zero]
    rw [Finset.sum_add_distrib, hsum, hsum2, fpΘ_true, Fp.p2_d]
    simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, M.Θ_xl, M.Θ_d, smul_eq_mk_mul,
      zsmul_eq_mul, map_mul, QuotientCube.toTensor_mk]
    linear_combination (-(Int.cast ((C.deg t').negOnePow : ℤ) *
      C.toTensor _ t' true (M.Θ (Fp.p1 i j u) t'))) * hrel

/-- The comparison map takes an element of bidegree `(a, b)` to classes of homogeneous
polynomials at the vertices of the cohomological degree `b + (b₀ - 1)`. -/
theorem fpΘ_piece (a b : ℤ) (u : (Fp i j Y).carrier) (hu : u ∈ (Fp i j Y).piece a b)
    (tb : T × Bool) :
    ((C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i))).deg tb ≠ b + (b₀ - 1) →
        M.fpΘ n i j i₁ i₂ u tb = 0) ∧
      ∃ q, HasDegree q (a + (a₀ + n) -
          (C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i))).shift tb) ∧
        M.fpΘ n i j i₁ i₂ u tb = Ideal.Quotient.mk _ q := by
  obtain ⟨t, β⟩ := tb
  obtain ⟨h0, h1, h2⟩ := (Fp.mem_piece_iff i j a b u).1 hu
  cases β
  · obtain ⟨hz0, q0, hq0, hΘ0⟩ := M.Θ_piece _ _ _ h0 t
    obtain ⟨hz1, q1, hq1, hΘ1⟩ := M.Θ_piece _ _ _ h1 t
    have hdeg : (C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i))).deg (t, false) =
        C.deg t - 1 := by
      simp [QuotientCube.tensor, QuotientCube.crossing]
      ring
    have hshift : a + (a₀ + n) -
        (C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i))).shift (t, false) =
          a + 1 + a₀ - C.shift t := by
      simp only [QuotientCube.tensor, QuotientCube.crossing, Bool.false_eq_true, if_false]
      ring
    have hX : HasDegree (X i₁ * q1) (a + 1 + a₀ - C.shift t) := by
      have h := (isWeightedHomogeneous_X ℚ (fun _ : ι => (2 : ℤ)) i₁).mul hq1
      have e : (2 : ℤ) + (a - 1 + a₀ - C.shift t) = a + 1 + a₀ - C.shift t := by ring
      rw [e] at h
      exact h
    refine ⟨fun h => ?_, q0 + X i₁ * q1, ?_, ?_⟩
    · rw [fpΘ_false, hz0 fun h' => h (by rw [hdeg, h']; ring),
        hz1 fun h' => h (by rw [hdeg, h']; ring), map_zero, smul_zero, add_zero]
    · rw [hshift]
      exact hq0.add hX
    · rw [fpΘ_false, hΘ0, hΘ1, QuotientCube.toTensor_mk, QuotientCube.toTensor_mk, smul_eq_mk_mul,
        ← map_mul, ← map_add]
  · obtain ⟨hz, q, hq, hΘ⟩ := M.Θ_piece _ _ _ h2 t
    have hdeg : (C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i))).deg (t, true) =
        C.deg t := by
      simp [QuotientCube.tensor, QuotientCube.crossing]
    have hshift : a + (a₀ + n) -
        (C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i))).shift (t, true) =
          a - -1 + a₀ - C.shift t := by
      simp only [QuotientCube.tensor, QuotientCube.crossing, Bool.false_eq_true, if_false]
      ring
    refine ⟨fun h => ?_, ((C.deg t).negOnePow : ℤ) • q, ?_, ?_⟩
    · rw [fpΘ_true, hz fun h' => h (by rw [hdeg, h']; ring), map_zero, smul_zero]
    · rw [hshift]
      exact (mem_weightedHomogeneousSubmodule ℚ _ _ _).1
        (zsmul_mem ((mem_weightedHomogeneousSubmodule ℚ _ _ q).2 hq) _)
    · rw [fpΘ_true, hΘ, QuotientCube.toTensor_mk, map_zsmul]

end Fp

/-- A negative crossing on top: `Fp i j Y` is modelled by the tensor product with the cube of
the crossing.  At the vertex `(t, false)` the comparison map is
`[Θ (p0 u) t] + x_{i₁} [Θ (p1 u) t]`, at the vertex `(t, true)` it is `(-1)^{deg t} [Θ (p2 u) t]`.
-/
noncomputable def fp (M : CubeModel Y C top bot a₀ b₀) (n : ℕ) (i j : Fin m) (hij : i ≠ j)
    (i₁ i₂ : ι) :
    CubeModel (Fp i j Y) (C.tensor (QuotientCube.crossing n false i₁ i₂ (top j) (top i)))
      (Function.update (Function.update top i i₁) j i₂) bot (a₀ + n) (b₀ - 1) where
  Θ := M.fpΘ n i j i₁ i₂
  Θ_xl := M.fpΘ_xl n i j i₁ i₂ hij
  Θ_xr := M.fpΘ_xr n i j i₁ i₂
  Θ_d := M.fpΘ_d n i j i₁ i₂
  Θ_piece := M.fpΘ_piece n i j i₁ i₂

/-- The comparison map of `fp` at a vertex with the wide resolution. -/
theorem fp_Θ_false (M : CubeModel Y C top bot a₀ b₀) (n : ℕ) (i j : Fin m) (hij : i ≠ j)
    (i₁ i₂ : ι) (u : (Fp i j Y).carrier) (t : T) :
    (M.fp n i j hij i₁ i₂).Θ u (t, false)
      = Ideal.Quotient.factor le_sup_left (M.Θ (Fp.p0 i j u) t)
        + (X i₁ : MvPolynomial ι ℚ) • Ideal.Quotient.factor le_sup_left (M.Θ (Fp.p1 i j u) t) :=
  rfl

/-- The comparison map of `fp` at a vertex with the oriented resolution. -/
theorem fp_Θ_true (M : CubeModel Y C top bot a₀ b₀) (n : ℕ) (i j : Fin m) (hij : i ≠ j)
    (i₁ i₂ : ι) (u : (Fp i j Y).carrier) (t : T) :
    (M.fp n i j hij i₁ i₂).Θ u (t, true)
      = ((C.deg t).negOnePow : ℤ) • Ideal.Quotient.factor le_sup_left (M.Θ (Fp.p2 i j u) t) :=
  rfl

end CubeModel

end KhovanovRozansky
