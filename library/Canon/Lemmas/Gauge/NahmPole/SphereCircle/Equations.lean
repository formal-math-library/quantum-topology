/-
The Kapustin–Witten equations for fields with the symmetry of the sphere, in coordinates.
-/
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Values
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The equations with the symmetry of the sphere

On `ℝ³` without the origin times an interval take the metric `|dx|² / (K |x|²) + dy²`.  For a triple
`t` with `[t₁, t₂] = t₃` and cyclically, write `T v = ∑ vₐ tₐ`.  The connection whose value on a
vector `v` of `ℝ³` is `-T (x × v) / |x|²` and the one-form with the value
`(K |x|²)^(-1/2) T (f v + (h - f) (x · v) x / |x|²)`, for functions `f` and `h` of `y`, satisfy the
Kapustin–Witten equations when `f' = -f h` and `h' = -(K + f²)`.

## Main definitions

* `KapustinWitten.SphereCircle.connectionVector`, `KapustinWitten.SphereCircle.higgsVector`: the
  arguments of `T`.

## Main results

* `KapustinWitten.SphereCircle.jetEquations_eq_zero`: the equations.
-/

open Matrix

noncomputable section

namespace KapustinWitten.SphereCircle

section Metric

variable {s : ℝ}

/-- The root of the determinant of the metric `s² |dx|² + dy²`. -/
theorem sqrt_det_diagonal (hs : 0 < s) : √(diagonal ![s ^ 2, s ^ 2, s ^ 2, 1]).det = s ^ 3 := by
  rw [det_diagonal, Fin.prod_univ_four]
  simp only [cons_val_zero, cons_val_one, cons_val, mul_one]
  rw [show s ^ 2 * s ^ 2 * s ^ 2 = (s ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- The inverse of the metric `s² |dx|² + dy²`. -/
theorem inv_diagonal (hs : 0 < s) : (diagonal ![s ^ 2, s ^ 2, s ^ 2, 1])⁻¹ =
    diagonal ![(s ^ 2)⁻¹, (s ^ 2)⁻¹, (s ^ 2)⁻¹, 1] := by
  refine inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [hs.ne']

variable {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸]

/-- The diagonal components of a skew two-form vanish. -/
theorem apply_self_eq_zero {ω : Fin 4 → Fin 4 → 𝔸} (hω : ∀ μ ν, ω ν μ = -ω μ ν) (μ : Fin 4) :
    ω μ μ = 0 := by
  have h : (2 : ℝ) • ω μ μ = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hω μ μ)
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- The star of a skew two-form for the metric `s² |dx|² + dy²`. -/
theorem starTwo_diagonal (hs : 0 < s) {ω : Fin 4 → Fin 4 → 𝔸} (hω : ∀ μ ν, ω ν μ = -ω μ ν) :
    starTwo (diagonal ![s ^ 2, s ^ 2, s ^ 2, 1]) ω 0 3 = s⁻¹ • ω 1 2 ∧
      starTwo (diagonal ![s ^ 2, s ^ 2, s ^ 2, 1]) ω 1 3 = s⁻¹ • ω 2 0 ∧
      starTwo (diagonal ![s ^ 2, s ^ 2, s ^ 2, 1]) ω 2 3 = s⁻¹ • ω 0 1 ∧
      starTwo (diagonal ![s ^ 2, s ^ 2, s ^ 2, 1]) ω 1 2 = s • ω 0 3 ∧
      starTwo (diagonal ![s ^ 2, s ^ 2, s ^ 2, 1]) ω 2 0 = s • ω 1 3 ∧
      starTwo (diagonal ![s ^ 2, s ^ 2, s ^ 2, 1]) ω 0 1 = s • ω 2 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [starTwo, sqrt_det_diagonal hs, inv_diagonal hs, leviCivita_eq, Fin.sum_univ_four,
      diagonal_apply] <;>
    simp [apply_self_eq_zero hω, hω 1 0, hω 2 0, hω 3 0, hω 2 1, hω 3 1, hω 3 2] <;>
    match_scalars <;> field_simp <;> norm_num

/-- A skew two-form vanishes if six of its components do. -/
theorem eq_zero_of_skew {ω : Fin 4 → Fin 4 → 𝔸} (hω : ∀ μ ν, ω ν μ = -ω μ ν) (h03 : ω 0 3 = 0)
    (h13 : ω 1 3 = 0) (h23 : ω 2 3 = 0) (h12 : ω 1 2 = 0) (h20 : ω 2 0 = 0) (h01 : ω 0 1 = 0) :
    ω = 0 := by
  funext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [apply_self_eq_zero hω, h03, h13, h23, h12, h20, h01, hω 0 3, hω 1 3, hω 2 3, hω 1 2,
      hω 2 0, hω 0 1]

end Metric

section Triple

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {t : Fin 3 → 𝔸}

/-- The commutator of two combinations of the triple is that of the cross product. -/
theorem linearCombination_commutator (h01 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h12 : t 1 * t 2 - t 2 * t 1 = t 0) (h20 : t 2 * t 0 - t 0 * t 2 = t 1) (u v : Fin 3 → ℝ) :
    Fintype.linearCombination ℝ t u * Fintype.linearCombination ℝ t v -
        Fintype.linearCombination ℝ t v * Fintype.linearCombination ℝ t u =
      Fintype.linearCombination ℝ t (u ⨯₃ v) := by
  have h10 : t 1 * t 0 = t 0 * t 1 - t 2 := by rw [← h01]; abel
  have h21 : t 2 * t 1 = t 1 * t 2 - t 0 := by rw [← h12]; abel
  have h02 : t 0 * t 2 = t 2 * t 0 - t 1 := by rw [← h20]; abel
  simp only [Fintype.linearCombination_apply, Fin.sum_univ_three, cross_apply, cons_val_zero,
    cons_val_one, cons_val, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h10, h21,
    h02, smul_sub]
  match_scalars <;> ring

/-- The Kapustin–Witten equations for combinations of the triple, from equations between vectors:
`a` and `φ` are the coefficients of the fields and `a'`, `φ'` those of their derivatives. -/
theorem jetEquations_linearCombination (h01 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h12 : t 1 * t 2 - t 2 * t 1 = t 0) (h20 : t 2 * t 0 - t 0 * t 2 = t 1) {s : ℝ} (hs : 0 < s)
    {c : Fin 4 → ℝ} {a φ : Fin 4 → Fin 3 → ℝ} {a' φ' P D : Fin 4 → Fin 4 → Fin 3 → ℝ}
    (hP : ∀ μ ν, P μ ν = a' μ ν - a' ν μ + a μ ⨯₃ a ν - φ μ ⨯₃ φ ν)
    (hD : ∀ μ ν, D μ ν = φ' μ ν - φ' ν μ + a μ ⨯₃ φ ν - a ν ⨯₃ φ μ)
    (e03 : P 0 3 + s⁻¹ • D 1 2 = 0) (e13 : P 1 3 + s⁻¹ • D 2 0 = 0)
    (e23 : P 2 3 + s⁻¹ • D 0 1 = 0) (e12 : P 1 2 + s • D 0 3 = 0) (e20 : P 2 0 + s • D 1 3 = 0)
    (e01 : P 0 1 + s • D 2 3 = 0)
    (hc : c 0 • φ 0 + c 1 • φ 1 + c 2 • φ 2 + c 3 • φ 3 + ((s ^ 2)⁻¹ • (φ' 0 0 + a 0 ⨯₃ φ 0) +
      (s ^ 2)⁻¹ • (φ' 1 1 + a 1 ⨯₃ φ 1) + (s ^ 2)⁻¹ • (φ' 2 2 + a 2 ⨯₃ φ 2) +
        (φ' 3 3 + a 3 ⨯₃ φ 3)) = 0) :
    jetEquations (diagonal ![s ^ 2, s ^ 2, s ^ 2, 1]) c
      (fun μ => Fintype.linearCombination ℝ t (a μ),
        fun μ ν => Fintype.linearCombination ℝ t (a' μ ν))
      (fun μ => Fintype.linearCombination ℝ t (φ μ),
        fun μ ν => Fintype.linearCombination ℝ t (φ' μ ν)) = 0 := by
  obtain ⟨s03, s13, s23, s12, s20, s01⟩ := starTwo_diagonal hs
    (ω := fun μ ν => Fintype.linearCombination ℝ t (D μ ν)) fun μ ν => by
      rw [← map_neg]
      congr 1
      rw [hD, hD]
      abel
  have hE : ∀ μ ν, (jetEquations (diagonal ![s ^ 2, s ^ 2, s ^ 2, 1]) c
      (fun μ => Fintype.linearCombination ℝ t (a μ),
        fun μ ν => Fintype.linearCombination ℝ t (a' μ ν))
      (fun μ => Fintype.linearCombination ℝ t (φ μ),
        fun μ ν => Fintype.linearCombination ℝ t (φ' μ ν))).1 μ ν =
      Fintype.linearCombination ℝ t (P μ ν) + starTwo (diagonal ![s ^ 2, s ^ 2, s ^ 2, 1])
        (fun μ ν => Fintype.linearCombination ℝ t (D μ ν)) μ ν := fun μ ν => by
    simp only [jetEquations, linearCombination_commutator h01 h12 h20, hP, hD, map_sub, map_add]
  refine Prod.ext (eq_zero_of_skew (fun μ ν => ?_) ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · rw [hE, hE, starTwo_swap _ _ μ ν, hP, hP, ← cross_anticomm (a μ), ← cross_anticomm (φ μ)]
    simp only [map_sub, map_add, map_neg]
    abel
  · rw [hE, s03, ← map_smul, ← map_add, e03, map_zero]
  · rw [hE, s13, ← map_smul, ← map_add, e13, map_zero]
  · rw [hE, s23, ← map_smul, ← map_add, e23, map_zero]
  · rw [hE, s12, ← map_smul, ← map_add, e12, map_zero]
  · rw [hE, s20, ← map_smul, ← map_add, e20, map_zero]
  · rw [hE, s01, ← map_smul, ← map_add, e01, map_zero]
  · refine Eq.trans ?_ ((congrArg (Fintype.linearCombination ℝ t) hc).trans (map_zero _))
    simp only [jetEquations, divergence, linearCombination_commutator h01 h12 h20,
      inv_diagonal hs, Fin.sum_univ_four, diagonal_apply]
    simp

end Triple

/-- The coefficients of the connection on the vector `v`: `-(x × v) / |x|²`. -/
def connectionVector (x v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -((x ⬝ᵥ x)⁻¹ • (x ⨯₃ v))

/-- The coefficients of the one-form on the vector `v`, for the values `f` and `h`. -/
def higgsVector (K f h : ℝ) (x v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (√(K * (x ⬝ᵥ x)))⁻¹ • (f • v + ((h - f) * (x ⬝ᵥ v) * (x ⬝ᵥ x)⁻¹) • x)

/-- The derivative of `KapustinWitten.SphereCircle.connectionVector` along `w`. -/
def connectionDeriv (x v w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (2 * (x ⬝ᵥ w) * ((x ⬝ᵥ x)⁻¹) ^ 2) • (x ⨯₃ v) - (x ⬝ᵥ x)⁻¹ • (w ⨯₃ v)

/-- The derivative of `KapustinWitten.SphereCircle.higgsVector` along `w`, when `f` and `h` have the
derivatives `f'` and `h'`. -/
def higgsDeriv (K f h f' h' : ℝ) (x v w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (√(K * (x ⬝ᵥ x)))⁻¹ • (f' • v + ((h' - f') * (x ⬝ᵥ v) * (x ⬝ᵥ x)⁻¹ +
      (h - f) * (w ⬝ᵥ v) * (x ⬝ᵥ x)⁻¹ -
        2 * (h - f) * (x ⬝ᵥ v) * (x ⬝ᵥ w) * ((x ⬝ᵥ x)⁻¹) ^ 2) • x +
      ((h - f) * (x ⬝ᵥ v) * (x ⬝ᵥ x)⁻¹) • w) -
    ((√(K * (x ⬝ᵥ x)))⁻¹ * (x ⬝ᵥ w) * (x ⬝ᵥ x)⁻¹) •
      (f • v + ((h - f) * (x ⬝ᵥ v) * (x ⬝ᵥ x)⁻¹) • x)

/-- The derivative of the square of the length along a line. -/
theorem hasDerivAt_dotProduct_self (x w : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ => (x + s • w) ⬝ᵥ (x + s • w)) (2 * (x ⬝ᵥ w)) 0 := by
  have h : (fun s : ℝ => (x + s • w) ⬝ᵥ (x + s • w)) =
      fun s => x ⬝ᵥ x + s * (2 * (x ⬝ᵥ w)) + s ^ 2 * (w ⬝ᵥ w) := by
    funext s
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [h]
  exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _ |>.add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)).congr_deriv (by simp)

/-- A line has its direction as derivative. -/
theorem hasDerivAt_line (x w : Fin 3 → ℝ) : HasDerivAt (fun s : ℝ => x + s • w) w 0 :=
  (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add _).congr_deriv (one_smul ℝ w)

/-- The derivative of the length of a coordinate vector in the metric `|dx|² / (K |x|²)`. -/
theorem hasDerivAt_scale {K : ℝ} (hK : 0 < K) {x : Fin 3 → ℝ} (hx : 0 < x ⬝ᵥ x) (w : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ => (√(K * ((x + s • w) ⬝ᵥ (x + s • w))))⁻¹)
      (-((√(K * (x ⬝ᵥ x)))⁻¹ * ((x ⬝ᵥ w) * (x ⬝ᵥ x)⁻¹))) 0 := by
  have h0 : x + (0 : ℝ) • w = x := by simp
  have hr := (((hasDerivAt_dotProduct_self x w).const_mul K).sqrt
    (by simpa using (mul_pos hK hx).ne')).inv (by simpa using (Real.sqrt_pos.2 (mul_pos hK hx)).ne')
  refine hr.congr_deriv ?_
  rw [h0, Real.sq_sqrt (mul_pos hK hx).le]
  field_simp

/-- The derivative of the coefficients of the connection. -/
theorem hasDerivAt_connectionVector {x : Fin 3 → ℝ} (hx : 0 < x ⬝ᵥ x) (v w : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ => connectionVector (x + s • w) v) (connectionDeriv x v w) 0 := by
  have h0 : x + (0 : ℝ) • w = x := by simp
  have hq := (hasDerivAt_dotProduct_self x w).inv (by simpa using hx.ne')
  have hl : HasDerivAt (fun s : ℝ => (x + s • w) ⨯₃ v) (w ⨯₃ v) 0 := by
    have h : (fun s : ℝ => (x + s • w) ⨯₃ v) = fun s => x ⨯₃ v + s • (w ⨯₃ v) := by
      funext s
      simp
    rw [h]
    exact hasDerivAt_line _ _
  refine (hq.smul hl).neg.congr_deriv ?_
  simp only [h0, connectionDeriv, Pi.inv_apply]
  match_scalars <;> field_simp

/-- The derivative of the coefficients of the one-form. -/
theorem hasDerivAt_higgsVector {K : ℝ} (hK : 0 < K) {x : Fin 3 → ℝ} (hx : 0 < x ⬝ᵥ x)
    (v w : Fin 3 → ℝ) {f h : ℝ → ℝ} {f' h' : ℝ} (hf : HasDerivAt f f' 0) (hh : HasDerivAt h h' 0) :
    HasDerivAt (fun s : ℝ => higgsVector K (f s) (h s) (x + s • w) v)
      (higgsDeriv K (f 0) (h 0) f' h' x v w) 0 := by
  have h0 : x + (0 : ℝ) • w = x := by simp
  have hd := hasDerivAt_dotProduct_self x w
  have hq := hd.inv (by simpa using hx.ne')
  have hr := hasDerivAt_scale hK hx w
  have hv : HasDerivAt (fun s : ℝ => (x + s • w) ⬝ᵥ v) (w ⬝ᵥ v) 0 := by
    have h : (fun s : ℝ => (x + s • w) ⬝ᵥ v) = fun s => x ⬝ᵥ v + s * (w ⬝ᵥ v) := by
      funext s
      simp [add_dotProduct, smul_dotProduct]
    rw [h]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (w ⬝ᵥ v)).const_add _).congr_deriv (one_mul _)
  refine (hr.smul ((hf.smul_const v).add ((((hh.sub hf).mul hv).mul hq).smul
    (hasDerivAt_line x w)))).congr_deriv ?_
  have hs := Real.sqrt_pos.2 (mul_pos hK hx)
  simp only [h0, higgsDeriv, Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, Pi.add_apply, Pi.smul_apply']
  match_scalars <;> field_simp <;> ring

/-- The coordinate vectors along `ℝ³`. -/
abbrev tangent (μ : Fin 4) : Fin 3 → ℝ := Fin.init (Pi.single μ 1 : Coord)

theorem tangent_zero : tangent 0 = ![1, 0, 0] := by
  funext a; fin_cases a <;> simp [tangent, Fin.init]

theorem tangent_one : tangent 1 = ![0, 1, 0] := by
  funext a; fin_cases a <;> simp [tangent, Fin.init]

theorem tangent_two : tangent 2 = ![0, 0, 1] := by
  funext a; fin_cases a <;> simp [tangent, Fin.init]

theorem tangent_three : tangent 3 = ![0, 0, 0] := by
  funext a; fin_cases a <;> simp [tangent, Fin.init]

section Vector

variable {K : ℝ} (f h : ℝ) {x : Fin 3 → ℝ} {s : ℝ}

/-- The derivative of the coefficients of the one-form along a coordinate vector when `f' = -f h`
and `h' = -(K + f²)`. -/
def higgsCoordDeriv (K f h : ℝ) (x : Fin 3 → ℝ) (μ ν : Fin 4) : Fin 3 → ℝ :=
  higgsDeriv K f h ((Pi.single μ 1 : Coord) 3 * -(f * h))
    ((Pi.single μ 1 : Coord) 3 * -(K + f ^ 2)) x (tangent ν) (tangent μ)

/-- The coefficients of `F - φ ∧ φ`. -/
def curvatureVector (K f h : ℝ) (x : Fin 3 → ℝ) (μ ν : Fin 4) : Fin 3 → ℝ :=
  connectionDeriv x (tangent ν) (tangent μ) - connectionDeriv x (tangent μ) (tangent ν) +
    connectionVector x (tangent μ) ⨯₃ connectionVector x (tangent ν) -
      higgsVector K f h x (tangent μ) ⨯₃ higgsVector K f h x (tangent ν)

/-- The coefficients of `d_A φ`. -/
def covariantVector (K f h : ℝ) (x : Fin 3 → ℝ) (μ ν : Fin 4) : Fin 3 → ℝ :=
  higgsCoordDeriv K f h x μ ν - higgsCoordDeriv K f h x ν μ +
    connectionVector x (tangent μ) ⨯₃ higgsVector K f h x (tangent ν) -
      connectionVector x (tangent ν) ⨯₃ higgsVector K f h x (tangent μ)

private theorem cross_values (u v : Fin 3 → ℝ) : (u ⨯₃ v) 0 = u 1 * v 2 - u 2 * v 1 ∧
    (u ⨯₃ v) 1 = u 2 * v 0 - u 0 * v 2 ∧ (u ⨯₃ v) 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [cross_apply]

private theorem dotProduct_three (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

private theorem eq_zero_of_coordinates {u : Fin 3 → ℝ} (h0 : u 0 = 0) (h1 : u 1 = 0)
    (h2 : u 2 = 0) : u = 0 := by
  funext a
  fin_cases a <;> assumption

private theorem single_three : (Pi.single 0 1 : Coord) 3 = 0 ∧ (Pi.single 1 1 : Coord) 3 = 0 ∧
    (Pi.single 2 1 : Coord) 3 = 0 ∧ (Pi.single 3 1 : Coord) 3 = 1 := by
  simp

/-- The components with a normal index of the first equation. -/
theorem curvatureVector_normal (hs0 : 0 < s) (hq : 0 < x ⬝ᵥ x) (hs : s = (√(K * (x ⬝ᵥ x)))⁻¹) :
    curvatureVector K f h x 0 3 + s⁻¹ • covariantVector K f h x 1 2 = 0 ∧
      curvatureVector K f h x 1 3 + s⁻¹ • covariantVector K f h x 2 0 = 0 ∧
      curvatureVector K f h x 2 3 + s⁻¹ • covariantVector K f h x 0 1 = 0 := by
  rw [dotProduct_three] at hs hq
  have hqx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by simpa only [pow_two] using hq.ne'
  obtain ⟨e0, e1, e2, -⟩ := single_three
  refine ⟨eq_zero_of_coordinates ?_ ?_ ?_, eq_zero_of_coordinates ?_ ?_ ?_,
    eq_zero_of_coordinates ?_ ?_ ?_⟩ <;>
  · simp only [curvatureVector, covariantVector, higgsCoordDeriv, connectionVector, higgsVector,
      connectionDeriv, higgsDeriv, dotProduct_three, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, cross_values, tangent_zero, tangent_one, tangent_two,
      tangent_three, cons_val_zero, cons_val_one, cons_val, ← hs, e0, e1, e2, mul_zero, zero_mul,
      add_zero, zero_add, sub_zero, zero_sub, mul_one, neg_zero]
    field_simp
    ring

/-- The components along `ℝ³` of the first equation. -/
theorem curvatureVector_tangential (hs0 : 0 < s) (hq : 0 < x ⬝ᵥ x)
    (hs : s = (√(K * (x ⬝ᵥ x)))⁻¹) (hK : K = (s ^ 2 * (x ⬝ᵥ x))⁻¹) :
    curvatureVector K f h x 1 2 + s • covariantVector K f h x 0 3 = 0 ∧
      curvatureVector K f h x 2 0 + s • covariantVector K f h x 1 3 = 0 ∧
      curvatureVector K f h x 0 1 + s • covariantVector K f h x 2 3 = 0 := by
  rw [dotProduct_three] at hs hq hK
  have hqx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by simpa only [pow_two] using hq.ne'
  obtain ⟨e0, e1, e2, e3⟩ := single_three
  refine ⟨eq_zero_of_coordinates ?_ ?_ ?_, eq_zero_of_coordinates ?_ ?_ ?_,
    eq_zero_of_coordinates ?_ ?_ ?_⟩ <;>
  · simp only [curvatureVector, covariantVector, higgsCoordDeriv, connectionVector, higgsVector,
      connectionDeriv, higgsDeriv, dotProduct_three, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, cross_values, tangent_zero, tangent_one, tangent_two,
      tangent_three, cons_val_zero, cons_val_one, cons_val, ← hs, e0, e1, e2, e3, mul_zero,
      zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
    rw [hK]
    field_simp
    ring

/-- The second equation. -/
theorem divergence_higgsVector (hs0 : 0 < s) (hq : 0 < x ⬝ᵥ x) (hs : s = (√(K * (x ⬝ᵥ x)))⁻¹)
    (hK : K = (s ^ 2 * (x ⬝ᵥ x))⁻¹) :
    -(K * x 0) • higgsVector K f h x (tangent 0) + -(K * x 1) • higgsVector K f h x (tangent 1) +
      -(K * x 2) • higgsVector K f h x (tangent 2) + (0 : ℝ) • higgsVector K f h x (tangent 3) +
    ((s ^ 2)⁻¹ • (higgsCoordDeriv K f h x 0 0 +
        connectionVector x (tangent 0) ⨯₃ higgsVector K f h x (tangent 0)) +
      (s ^ 2)⁻¹ • (higgsCoordDeriv K f h x 1 1 +
        connectionVector x (tangent 1) ⨯₃ higgsVector K f h x (tangent 1)) +
      (s ^ 2)⁻¹ • (higgsCoordDeriv K f h x 2 2 +
        connectionVector x (tangent 2) ⨯₃ higgsVector K f h x (tangent 2)) +
      (higgsCoordDeriv K f h x 3 3 +
        connectionVector x (tangent 3) ⨯₃ higgsVector K f h x (tangent 3))) = 0 := by
  rw [dotProduct_three] at hs hq hK
  have hqx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by simpa only [pow_two] using hq.ne'
  obtain ⟨e0, e1, e2, e3⟩ := single_three
  refine eq_zero_of_coordinates ?_ ?_ ?_ <;>
  · simp only [higgsCoordDeriv, connectionVector, higgsVector, higgsDeriv, dotProduct_three,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, cross_values,
      tangent_zero, tangent_one, tangent_two, tangent_three, cons_val_zero, cons_val_one, cons_val,
      ← hs, e0, e1, e2, e3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one,
      one_mul, neg_zero]
    rw [hK]
    field_simp
    ring

end Vector

/-- **The fields satisfy the Kapustin–Witten equations** at a point `x` and at values `f`, `h` of
functions with the derivatives `-f h` and `-(K + f²)`. -/
theorem jetEquations_eq_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {t : Fin 3 → 𝔸}
    (h01 : t 0 * t 1 - t 1 * t 0 = t 2) (h12 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h20 : t 2 * t 0 - t 0 * t 2 = t 1) {K : ℝ} (hK : 0 < K) (f h : ℝ) {x : Fin 3 → ℝ}
    (hx : 0 < x ⬝ᵥ x) {s : ℝ} (hs : s = (√(K * (x ⬝ᵥ x)))⁻¹) :
    jetEquations (diagonal ![s ^ 2, s ^ 2, s ^ 2, 1]) ![-(K * x 0), -(K * x 1), -(K * x 2), 0]
      (fun μ => Fintype.linearCombination ℝ t (connectionVector x (tangent μ)),
        fun μ ν => Fintype.linearCombination ℝ t (connectionDeriv x (tangent ν) (tangent μ)))
      (fun μ => Fintype.linearCombination ℝ t (higgsVector K f h x (tangent μ)),
        fun μ ν => Fintype.linearCombination ℝ t (higgsCoordDeriv K f h x μ ν)) = 0 := by
  have hs0 : 0 < s := hs ▸ inv_pos.2 (Real.sqrt_pos.2 (mul_pos hK hx))
  have hKs : K = (s ^ 2 * (x ⬝ᵥ x))⁻¹ := by
    rw [hs, inv_pow, Real.sq_sqrt (mul_pos hK hx).le]
    field_simp
  obtain ⟨e03, e13, e23⟩ := curvatureVector_normal f h hs0 hx hs
  obtain ⟨e12, e20, e01⟩ := curvatureVector_tangential f h hs0 hx hs hKs
  exact jetEquations_linearCombination h01 h12 h20 hs0 (fun _ _ => rfl) (fun _ _ => rfl)
    e03 e13 e23 e12 e20 e01 (divergence_higgsVector f h hs0 hx hs hKs)

end KapustinWitten.SphereCircle

end
