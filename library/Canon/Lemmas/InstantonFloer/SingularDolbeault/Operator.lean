/-
The operator `∂̄ + ∂̄*` of an almost complex structure over a cobordism of links with an arc.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.SingularCobordism.SelfDual
import Canon.Lemmas.FurtherProofs.SingularCobordism.StructureForm
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismForms

/-!
# The operator `∂̄_A + ∂̄_A*` over a cobordism

An almost complex structure `J` of `ℝ × S³` which is orthogonal for the metric splits the complex
forms with values in the adjoint bundle into types.  The operator `∂̄_A + ∂̄_A*` of a connection `A`
goes from the forms of type `(0, 1)` to the pairs of a function and a form of type `(0, 2)`.  Read
on real forms it can be compared with the linearised operator `-d_A* + 2 d_A⁺`.

## Main definition

* `SingularInstanton.dolbeaultOperator`: the operator `∂̄_A + ∂̄_A*`, read on real forms.

## Main result

* `FurtherProofs.Orbifold.readValue_dolbeaultOperator`: the operator in an orthonormal frame, by
  the complex linear part of the linearised operator.
-/

open scoped ContDiff Manifold Matrix Quaternion
open FurtherProofs.InstantonKnot (IsCobordismReading fieldForm formProduct productMatrix readPath
  readValue scalarPart scalarPart_apply symbolMatrix twoForm)

noncomputable section

namespace SingularInstanton

/-- The two-form `d_A u` at the time `t` and the point `x`, for vectors given by their components in
the frame `(∂/∂t, e₁, e₂, e₃)`. -/
def covDifferential (A u : PairPath) (t : ℝ) (x : ℍ[ℝ]) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℍ[ℝ] :=
  twoForm (fun a => electric A u t a x) fun a => covCurl (A t).2 (u t).2 a x

/-- The real part of the part of type `(0, 2)` of the complex 2-form `φ + i ψ`, for the almost
complex structure with the matrix `J`. -/
def antiTwo (J : Matrix (Fin 4) (Fin 4) ℝ) (φ ψ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℍ[ℝ])
    (v w : Fin 4 → ℝ) : ℍ[ℝ] :=
  (4 : ℝ)⁻¹ • (φ v w - φ (J *ᵥ v) (J *ᵥ w) - ψ (J *ᵥ v) w - ψ v (J *ᵥ w))

/-- **The operator `∂̄_A + ∂̄_A*`** of the almost complex structure `J`, read on real forms.  The
1-form `u` stands for the form `u + i u ∘ J` of type `(0, 1)`.  The complex function `f` and the
form `b` of type `(0, 2)` that the operator makes of it are read as the function `-Re f` and the
self-dual 2-form `2 Re b - (Im f) Ω`, where `Ω (v, w) = G (J v, w)`.  As in
`SingularInstanton.cobordismOperator` the 2-form is given by its electric part. -/
def dolbeaultOperator (W : ℝ → Set ℍ[ℝ]) (G J : Gram4) (A u : PairPath) : PairPath := fun t =>
  restrict (W t) (divergence G A u t, fun k x =>
    (2 : ℝ) • antiTwo (J t x) (covDifferential A u t x)
        (-covDifferential A (oneFormStructure J u) t x) (Pi.single 0 1) (Pi.single k.succ 1) -
      ((J t x)ᵀ * G t x) 0 k.succ • divergence G A (oneFormStructure J u) t x)

end SingularInstanton

namespace FurtherProofs.Orbifold

open SingularInstanton hiding symbolMatrix

section Algebra

/-- The matrix of a real component of a two-form. -/
private def formMatrix (c : ℍ[ℝ] →ₗ[ℝ] ℝ) (D β : Fin 3 → ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν => c (twoForm D β (Pi.single μ 1) (Pi.single ν 1))

private theorem map_twoForm (c : ℍ[ℝ] →ₗ[ℝ] ℝ) (D β : Fin 3 → ℍ[ℝ]) (v w : Fin 4 → ℝ) :
    c (twoForm D β v w) = v ⬝ᵥ formMatrix c D β *ᵥ w := by
  simp [twoForm, formMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
  ring

private theorem transpose_formMatrix (c : ℍ[ℝ] →ₗ[ℝ] ℝ) (D β : Fin 3 → ℍ[ℝ]) :
    (formMatrix c D β)ᵀ = -formMatrix c D β := by
  ext μ ν
  simp only [formMatrix, Matrix.transpose_apply, Matrix.neg_apply, ← map_neg, twoForm,
    ← Finset.sum_neg_distrib]
  exact congrArg c (Finset.sum_congr rfl fun a _ => by module)

variable {x y : Matrix (Fin 4) (Fin 4) ℝ} {m : PiLp 2 fun _ : Fin 3 => ℝ}

/-- The part of type `(0, 2)` in an orthonormal frame, by the self-dual parts. -/
private theorem antiTwo_entry (hx : xᵀ = -x) (hy : yᵀ = -y) (hm : ‖m‖ = 1) (f g : ℝ) :
    let P := productMatrix (fieldForm m)
    let q : Fin 4 → ℝ := Fin.cons f (PropertyP.selfDual x)
    let q' : Fin 4 → ℝ := Fin.cons g (PropertyP.selfDual y)
    let B := (2 : ℝ)⁻¹ • (x + P * x * P + P * y - y * P) - g • P
    B 0 0 = 0 ∧ ∀ i : Fin 3, B 0 i.succ =
      2⁻¹ * (q + P *ᵥ q') i.succ + P i.succ 0 * (2⁻¹ * (P *ᵥ (q - P *ᵥ q')) 0) := by
  intro P q q' B
  have hx' (i j) : x j i = -x i j := congrFun (congrFun hx i) j
  have hy' (i j) : y j i = -y i j := congrFun (congrFun hy i) j
  have hx0 (i) : x i i = 0 := by linarith [hx' i i]
  have hy0 (i) : y i i = 0 := by linarith [hy' i i]
  have h1 : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by
    have h2 := PiLp.norm_sq_eq_of_L2 _ m
    rw [hm, Fin.sum_univ_three] at h2
    simpa using h2.symm
  have e0 : fieldForm m 0 = 0 := rfl
  have e1 : fieldForm m 1 = m 0 := rfl
  have e2 : fieldForm m 2 = m 1 := rfl
  have e3 : fieldForm m 3 = m 2 := rfl
  have k2 (a : ℝ) (f : Fin 3 → ℝ) : (Fin.cons a f : Fin 4 → ℝ) 2 = f 1 := rfl
  have k3 (a : ℝ) (f : Fin 3 → ℝ) : (Fin.cons a f : Fin 4 → ℝ) 3 = f 2 := rfl
  have hB : B = (2 : ℝ)⁻¹ • (x + P * x * P + P * y - y * P) - g • P := rfl
  refine ⟨?_, fun i => ?_⟩
  · simp [hB, P, productMatrix, symbolMatrix, Matrix.mul_apply, Fin.sum_univ_four, e0, e1, e2, e3,
      hx0, hy0, hx' 0 1, hx' 0 2, hx' 0 3, hx' 1 2, hx' 1 3, hx' 2 3, hy' 0 1, hy' 0 2, hy' 0 3]
    ring
  · fin_cases i <;>
      simp [k2, k3, hB, P, q, q', productMatrix, symbolMatrix, PropertyP.selfDual, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, e0, e1, e2, e3, hx0, hy0, hx' 0 1, hx' 0 2,
        hx' 0 3, hx' 1 2, hx' 1 3, hx' 2 3, hy' 1 2, hy' 1 3, hy' 2 3]
    · linear_combination (x 2 3 / 2 - m 0 * g / 2) * h1
    · linear_combination (-x 1 3 / 2 - m 1 * g / 2) * h1
    · linear_combination (x 1 2 / 2 - m 2 * g / 2) * h1

/-- The operator `∂̄ + ∂̄*` at a point in an orthonormal frame. -/
private theorem sum_electric {R G J : Matrix (Fin 4) (Fin 4) ℝ} (hR : R * G * Rᵀ = 1)
    (h0 : ∀ a : Fin 3, R 0 a.succ = 0) (hm : ‖m‖ = 1)
    (hJ : productMatrix (fieldForm m) = (R * G * J * Rᵀ)ᵀ) (c : ℍ[ℝ] →ₗ[ℝ] ℝ)
    (D β D' β' : Fin 3 → ℍ[ℝ]) (f g : ℍ[ℝ]) (i : Fin 3) :
    let P := productMatrix (fieldForm m)
    let q : Fin 4 → ℝ := Fin.cons (c f) (PropertyP.selfDual (R * formMatrix c D β * Rᵀ))
    let q' : Fin 4 → ℝ := Fin.cons (c g) (PropertyP.selfDual (R * formMatrix c D' β' * Rᵀ))
    R 0 0 * ∑ a : Fin 3, R i.succ a.succ * c ((2 : ℝ) • antiTwo J (twoForm D β) (-twoForm D' β')
        (Pi.single 0 1) (Pi.single a.succ 1) - (Jᵀ * G) 0 a.succ • g) =
      2⁻¹ * (q + P *ᵥ q') i.succ + P i.succ 0 * (2⁻¹ * (P *ᵥ (q - P *ᵥ q')) 0) := by
  intro P q q'
  obtain ⟨X, hX⟩ : ∃ X, X = formMatrix c D β := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = formMatrix c D' β' := ⟨_, rfl⟩
  set B := (2 : ℝ)⁻¹ • (X - Jᵀ * X * J + Jᵀ * Y + Y * J) - c g • (Jᵀ * G) with hB
  have hP : Pᵀ = -P := by
    have e0 : fieldForm m 0 = 0 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, productMatrix, symbolMatrix, Fin.sum_univ_four, e0]
  have hRG : Rᵀ * R * G = 1 := by
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.1 hR
  have hJR : J * Rᵀ = -(Rᵀ * P) := by
    have h1 : R * G * J * Rᵀ = -P := hP ▸ (congrArg Matrix.transpose hJ).symm
    have h2 := congrArg (Rᵀ * ·) h1
    simp only [← Matrix.mul_assoc, hRG, Matrix.one_mul, Matrix.mul_neg] at h2
    exact h2
  have hRJ : R * Jᵀ = P * R := by
    have h1 := congrArg Matrix.transpose hJR
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg,
      Matrix.transpose_mul, Matrix.transpose_transpose, hP, Matrix.neg_mul, neg_neg] at h1
  have hF : R * B * Rᵀ = (2 : ℝ)⁻¹ • (R * X * Rᵀ + P * (R * X * Rᵀ) * P + P * (R * Y * Rᵀ) -
      R * Y * Rᵀ * P) - c g • P := by
    have h1 : R * (Jᵀ * X * J) * Rᵀ = -(P * (R * X * Rᵀ) * P) := by
      calc _ = R * Jᵀ * X * (J * Rᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hRJ, hJR]
          simp only [Matrix.mul_assoc, Matrix.mul_neg]
    have h2 : R * (Jᵀ * Y) * Rᵀ = P * (R * Y * Rᵀ) := by
      rw [← Matrix.mul_assoc R, hRJ]
      simp only [Matrix.mul_assoc]
    have h3 : R * (Y * J) * Rᵀ = -(R * Y * Rᵀ * P) := by
      calc _ = R * Y * (J * Rᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hJR]
          simp only [Matrix.mul_assoc, Matrix.mul_neg]
    have h4 : R * (Jᵀ * G) * Rᵀ = P := by
      rw [← Matrix.mul_assoc R, hRJ, Matrix.mul_assoc P, Matrix.mul_assoc P, hR, Matrix.mul_one]
    rw [hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
      Matrix.add_mul, Matrix.sub_mul, h1, h2, h3, h4, sub_neg_eq_add, ← sub_eq_add_neg]
  have hskew {Z : Matrix (Fin 4) (Fin 4) ℝ} (hZ : Zᵀ = -Z) : (R * Z * Rᵀ)ᵀ = -(R * Z * Rᵀ) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hZ, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  obtain ⟨h1, h2⟩ := antiTwo_entry (hskew (hX ▸ transpose_formMatrix c D β))
    (hskew (hY ▸ transpose_formMatrix c D' β')) hm (c f) (c g)
  rw [← hF] at h1 h2
  have h3 (μ : Fin 4) : (R * B * Rᵀ) 0 μ = R 0 0 * ∑ ν, R μ ν * B 0 ν := by
    have h4 (ν : Fin 4) : (R * B) 0 ν = R 0 0 * B 0 ν := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [h0]
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by rw [h4, Matrix.transpose_apply]; ring
  have h4 (ν : Fin 4) : c ((2 : ℝ) • antiTwo J (twoForm D β) (-twoForm D' β') (Pi.single 0 1)
      (Pi.single ν 1) - (Jᵀ * G) 0 ν • g) = B 0 ν := by
    have e1 : J.col 0 ⬝ᵥ X *ᵥ J.col ν = (Jᵀ * X * J) 0 ν := by
      rw [Matrix.mul_assoc]
      rfl
    have e2 : J.col 0 ⬝ᵥ Y.col ν = (Jᵀ * Y) 0 ν := rfl
    have e3 : (Y *ᵥ J.col ν) 0 = (Y * J) 0 ν := rfl
    simp only [antiTwo, Pi.neg_apply, map_sub, map_smul, map_neg, map_twoForm, ← hX, ← hY]
    simp [hB, e1, e2, e3]
    ring
  have h5 : B 0 0 = 0 := by
    have h6 : R 0 0 ≠ 0 := fun h => by
      have h7 := congrFun (congrFun hR 0) 0
      have h8 (ν : Fin 4) : R 0 ν = 0 := Fin.cases h h0 ν
      simp [Matrix.mul_apply, h8] at h7
    have h7 := h3 0
    rw [h1, Fin.sum_univ_succ] at h7
    simpa [h0, h6] using h7
  simp only [h4]
  have h6 := h3 i.succ
  rw [h2 i, Fin.sum_univ_succ, h5, mul_zero, zero_add] at h6
  subst hX hY
  exact h6.symm

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : InstantonKnot.MetricFrame I N 4} {F : InstantonKnot.QuaternionBundle T}
  {V : ℝ → Set ℍ[ℝ]} {G R J : Gram4} {A₀ : PairPath} {p : N → ℝ × ℍ[ℝ]} {y : N}

/-- The self-dual part of `d_A u` in the orthonormal frame. -/
private theorem map_readValue (h : IsCobordismReading V G A₀ R F p) (hy : (p y).2 ∈ V (p y).1)
    (A u : PairPath) (c : ℍ[ℝ] →ₗ[ℝ] ℝ) (i : Fin 3) :
    c (readValue R p (cobordismOperator V G 0 A u) y i.succ) =
      PropertyP.selfDual (R (p y).1 (p y).2 * formMatrix c (fun a => electric A u (p y).1 a (p y).2)
        (fun a => covCurl (A (p y).1).2 (u (p y).1).2 a (p y).2) * (R (p y).1 (p y).2)ᵀ) i := by
  have h1 := h.selfDual_twoForm hy (fun a => electric A u (p y).1 a (p y).2)
    (fun a => covCurl (A (p y).1).2 (u (p y).1).2 a (p y).2) i
  have h2 : readValue R p (cobordismOperator V G 0 A u) y i.succ = R (p y).1 (p y).2 0 0 •
      ∑ a : Fin 3, R (p y).1 (p y).2 i.succ a.succ • (electric A u (p y).1 a (p y).2 +
        starElectric (G (p y).1 (p y).2) (fun a => electric A u (p y).1 a (p y).2)
          (fun a => covCurl (A (p y).1).2 (u (p y).1).2 a (p y).2) a) := by
    simp [readValue, cobordismOperator, SingularInstanton.restrict, hy, selfDualPart]
  have h3 (R : Matrix (Fin 4) (Fin 4) ℝ) (D β : Fin 3 → ℍ[ℝ]) (j k : Fin 4) :
      c (twoForm D β (R j) (R k)) = (R * formMatrix c D β * Rᵀ) j k := by
    rw [map_twoForm, Matrix.mul_assoc]
    rfl
  rw [h2, ← h1]
  simp only [PropertyP.selfDual, map_add, h3]

variable (h : IsCobordismReading V G A₀ R F p) (hy : (p y).2 ∈ V (p y).1)
  (hJ : J (p y).1 (p y).2 * J (p y).1 (p y).2 = -1) (hp : IsPositive (J (p y).1 (p y).2))
  (ho : (J (p y).1 (p y).2)ᵀ * G (p y).1 (p y).2 * J (p y).1 (p y).2 = G (p y).1 (p y).2)
include h hy hJ hp ho

/-- The operator `∂̄_A + ∂̄_A*` in the orthonormal frame, by the linearised operator of a form and
of its multiple. -/
private theorem readValue_eq (A u : PairPath) :
    let I' := fun a => -formProduct ℍ[ℝ] (fieldForm (structureForm G R J p y)) a
    let q := readValue R p (cobordismOperator V G 0 A u) y
    let q' := readValue R p (cobordismOperator V G 0 A (oneFormStructure J u)) y
    readValue R p (dolbeaultOperator V G J A u) y = (2 : ℝ)⁻¹ • (q - I' q') +
      (scalarPart ((2 : ℝ)⁻¹ • (q + I' q')) + I' (scalarPart (I' ((2 : ℝ)⁻¹ • (q + I' q'))))) := by
  intro I' q q'
  have h0 (u : PairPath) : readValue R p (cobordismOperator V G 0 A u) y 0 =
      divergence G A u (p y).1 (p y).2 := by
    simp [readValue, cobordismOperator, SingularInstanton.restrict, hy]
  obtain ⟨P, hP⟩ : ∃ P, P = productMatrix (fieldForm (structureForm G R J p y)) := ⟨_, rfl⟩
  have hP0 : P 0 0 = 0 := by
    have e0 : fieldForm (structureForm G R J p y) 0 = 0 := rfl
    simp [hP, productMatrix, symbolMatrix, Fin.sum_univ_four, e0]
  have hI (a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (i : Fin 4) : I' a i = -∑ k, P i k • a k := by
    rw [hP]
    rfl
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · have h1 : readValue R p (dolbeaultOperator V G J A u) y 0 = q 0 := by
      rw [h0]
      simp [readValue, dolbeaultOperator, SingularInstanton.restrict, hy]
    rw [h1]
    simp [scalarPart_apply, hI, Fin.sum_univ_succ, hP0]
    module
  · refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun c => ?_)
    rw [map_sub, sub_eq_zero]
    have h1 := sum_electric (h.mul_mul_transpose hy) (fun a => h.apply_zero_succ a hy)
      (structureForm_eq h hy hJ hp ho).1 (productMatrix_structureForm h hy hJ hp ho) c
      (fun a => electric A u (p y).1 a (p y).2)
      (fun a => covCurl (A (p y).1).2 (u (p y).1).2 a (p y).2)
      (fun a => electric A (oneFormStructure J u) (p y).1 a (p y).2)
      (fun a => covCurl (A (p y).1).2 (oneFormStructure J u (p y).1).2 a (p y).2)
      (divergence G A u (p y).1 (p y).2) (divergence G A (oneFormStructure J u) (p y).1 (p y).2) i
    have h2 (u : PairPath) : (Fin.cons (c (divergence G A u (p y).1 (p y).2)) (PropertyP.selfDual
        (R (p y).1 (p y).2 * formMatrix c (fun a => electric A u (p y).1 a (p y).2)
          (fun a => covCurl (A (p y).1).2 (u (p y).1).2 a (p y).2) * (R (p y).1 (p y).2)ᵀ)) :
            Fin 4 → ℝ) = fun k => c (readValue R p (cobordismOperator V G 0 A u) y k) :=
      funext fun k => Fin.cases (congrArg c (h0 u)).symm
        (fun i => (map_readValue h hy A u c i).symm) k
    have h3 : c (readValue R p (dolbeaultOperator V G J A u) y i.succ) = R (p y).1 (p y).2 0 0 *
        ∑ a : Fin 3, R (p y).1 (p y).2 i.succ a.succ * c ((2 : ℝ) • antiTwo (J (p y).1 (p y).2)
          (covDifferential A u (p y).1 (p y).2)
            (-covDifferential A (oneFormStructure J u) (p y).1 (p y).2) (Pi.single 0 1)
              (Pi.single a.succ 1) - ((J (p y).1 (p y).2)ᵀ * G (p y).1 (p y).2) 0
              a.succ • divergence G A (oneFormStructure J u) (p y).1 (p y).2) := by
      simp only [readValue, dolbeaultOperator, SingularInstanton.restrict, Set.indicator_of_mem hy,
        Fin.cons_succ, map_smul, map_sum, smul_eq_mul]
    rw [h2, h2, ← hP] at h1
    refine h3.trans (h1.trans ?_)
    have h4 (a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (k : Fin 4) :
        c (I' a k) = -(P *ᵥ fun l => c (a l)) k := by
      rw [hI]
      simp [Matrix.mulVec, dotProduct]
    have h5 (b : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
        c (I' (scalarPart b) i.succ) = -(P i.succ 0 * c (b 0)) := by
      rw [h4, scalarPart_apply]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have h6 (b : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) : scalarPart b i.succ = 0 := by
      rw [scalarPart_apply]
      rfl
    have h7 : (fun l => c (((2 : ℝ)⁻¹ • (q + I' q')) l)) = (2 : ℝ)⁻¹ •
        ((fun l => c (q l)) - P *ᵥ fun l => c (q' l)) := funext fun l => by
      rw [PiLp.smul_apply, PiLp.add_apply, map_smul, map_add, h4]
      rfl
    rw [PiLp.add_apply, PiLp.add_apply, map_add, map_add, h5, h4, h7, h6, Matrix.mulVec_smul,
      PiLp.smul_apply, PiLp.sub_apply, map_smul, map_sub, h4]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_zero]
    ring

/-- **The operator `∂̄_A + ∂̄_A*` and the complex linear part** of the linearised operator without a
perturbation, in the orthonormal frame: they differ by the complex linear part of the map that keeps
only the functions. -/
theorem readValue_dolbeaultOperator (A u : PairPath) :
    let I' := fun a => -formProduct ℍ[ℝ] (fieldForm (structureForm G R J p y)) a
    let c := readValue R p (deformedOperator V G 0 J A (fun _ => 1) u) y
    let d := readValue R p (cobordismOperator V G 0 A u) y - c
    readValue R p (dolbeaultOperator V G J A u) y =
      c + (scalarPart d + I' (scalarPart (I' d))) := by
  intro I' c d
  have h1 := readValue_eq h hy hJ hp ho A u
  have h2 := ((structureForm_eq h hy hJ hp ho).2
    (cobordismOperator V G 0 A (oneFormStructure J u))).2
  have h3 : c = (2 : ℝ)⁻¹ • (readValue R p (cobordismOperator V G 0 A u) y -
      I' (readValue R p (cobordismOperator V G 0 A (oneFormStructure J u)) y)) := by
    refine (readValue_deformedOperator u y).trans ?_
    rw [h2]
    module
  have h4 : d = (2 : ℝ)⁻¹ • (readValue R p (cobordismOperator V G 0 A u) y +
      I' (readValue R p (cobordismOperator V G 0 A (oneFormStructure J u)) y)) := by
    change _ - c = _
    rw [h3]
    module
  rw [h3, h4]
  exact h1

end FurtherProofs.Orbifold
