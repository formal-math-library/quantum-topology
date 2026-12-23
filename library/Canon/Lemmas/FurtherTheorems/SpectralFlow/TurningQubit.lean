/-
The spectral flow of a qubit in a field that turns.
-/
import Canon.Lemmas.Quantum.CommutingProjector.Response
import Canon.Lemmas.Quantum.Lattice.FilterTransform
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Lemmas.Quantum.Lattice.PathTerms
import Canon.Lemmas.Quantum.Lattice.Propagator
import Canon.Lemmas.Quantum.Lattice.TwoSiteResponse
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# A qubit in a turning field

The Hamiltonian of a qubit is the projection onto a state that turns.  Its levels are `0` and `1`,
and for every weight at the gap `1` the generator of the spectral flow is the flip of the qubit, so
that the flow turns the observables with the state.

* `FurtherTheorems.SpectralFlow.turningMatrix`: the Hamiltonians.
* `FurtherTheorems.SpectralFlow.flow_turning`: the spectral flow.
* `FurtherTheorems.SpectralFlow.oneSite`: the interaction with one term, at one site.
* `FurtherTheorems.SpectralFlow.turningField`: the interaction of one qubit with the field.
* `FurtherTheorems.SpectralFlow.turning`: the automorphisms that turn the observables of one site.
-/

open Set MeasureTheory Complex
open Quantum.Lattice Quantum.Lattice.TwoSiteResponse Quantum.SpectralFlow

noncomputable section

namespace FurtherTheorems.SpectralFlow

/-- The projection onto the state `(i sin s, cos s)`. -/
def turningMatrix (s : ℝ) : M₂ :=
  !![Real.sin s ^ 2, I * Real.sin s * Real.cos s; -(I * Real.sin s * Real.cos s), Real.cos s ^ 2]

/-- The derivative of the projection. -/
def turningDeriv (s : ℝ) : M₂ :=
  !![2 * Real.sin s * Real.cos s, I * (Real.cos s ^ 2 - Real.sin s ^ 2);
    -(I * (Real.cos s ^ 2 - Real.sin s ^ 2)), -(2 * Real.sin s * Real.cos s)]

/-- The operator from the lower to the upper state. -/
def raisingMatrix (s : ℝ) : M₂ :=
  !![I * Real.sin s * Real.cos s, Real.sin s ^ 2; Real.cos s ^ 2, -(I * Real.sin s * Real.cos s)]

/-- The flip of a qubit. -/
def flipMatrix : M₂ := !![0, 1; 1, 0]

/-- The unitaries of the flow. -/
def turningUnitary (s : ℝ) : M₂ :=
  !![(Real.cos s : ℂ), I * Real.sin s; I * Real.sin s, Real.cos s]

/-- The identity of the circle, in the complex numbers. -/
theorem sin_sq_add_cos_sq (s : ℝ) : (Real.sin s : ℂ) ^ 2 + (Real.cos s : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.sin_sq_add_cos_sq s

/-- The operator from the upper to the lower state. -/
theorem star_raisingMatrix (s : ℝ) : star (raisingMatrix s) =
    !![-(I * Real.sin s * Real.cos s), Real.cos s ^ 2; Real.sin s ^ 2,
      I * Real.sin s * Real.cos s] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raisingMatrix, -ofReal_sin, -ofReal_cos]

/-- The Hamiltonians are self-adjoint. -/
theorem star_turningMatrix (s : ℝ) : star (turningMatrix s) = turningMatrix s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turningMatrix, -ofReal_sin, -ofReal_cos]

/-- The raising operator raises the energy by one. -/
theorem commutator_raisingMatrix (s : ℝ) :
    turningMatrix s * raisingMatrix s - raisingMatrix s * turningMatrix s = raisingMatrix s := by
  have h := sin_sq_add_cos_sq s
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [turningMatrix, raisingMatrix, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination (I * Real.sin s * Real.cos s) * h
  · linear_combination (Real.sin s : ℂ) ^ 2 * h -
      2 * (Real.sin s : ℂ) ^ 2 * (Real.cos s : ℂ) ^ 2 * I_sq
  · linear_combination (Real.cos s : ℂ) ^ 2 * h -
      2 * (Real.sin s : ℂ) ^ 2 * (Real.cos s : ℂ) ^ 2 * I_sq
  · linear_combination -(I * Real.sin s * Real.cos s) * h

/-- The derivative of the Hamiltonian in terms of the operators between the levels. -/
theorem turningDeriv_eq (s : ℝ) :
    turningDeriv s = (-I) • raisingMatrix s + I • star (raisingMatrix s) := by
  rw [star_raisingMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [turningDeriv, raisingMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination (2 * (Real.sin s : ℂ) * Real.cos s) * I_sq
  · ring
  · ring
  · linear_combination -(2 * (Real.sin s : ℂ) * Real.cos s) * I_sq

/-- The flip is self-adjoint. -/
theorem star_flipMatrix : star flipMatrix = flipMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipMatrix]

/-- The operators between the levels add up to the flip. -/
theorem raisingMatrix_add_star (s : ℝ) : raisingMatrix s + star (raisingMatrix s) = flipMatrix := by
  have h := sin_sq_add_cos_sq s
  rw [star_raisingMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [flipMatrix, raisingMatrix, Matrix.add_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · ring
  · linear_combination h
  · linear_combination h
  · ring

variable {A : Type*} [CStarAlgebra A] (f : M₂ →⋆ₐ[ℂ] A)

/-- The value of a homomorphism on a matrix in terms of the matrix units. -/
theorem apply_matrix (a b c d : ℂ) : f !![a, b; c, d] = a • f !![1, 0; 0, 0] +
    b • f !![0, 1; 0, 0] + c • f !![0, 0; 1, 0] + d • f !![0, 0; 0, 1] := by
  rw [← map_smul f, ← map_smul f, ← map_smul f, ← map_smul f, ← map_add f, ← map_add f,
    ← map_add f]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- A path of matrices is differentiated entry by entry. -/
theorem hasDerivAt_apply_matrix {a b c d : ℝ → ℂ} {a' b' c' d' : ℂ} {s : ℝ} (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) (hc : HasDerivAt c c' s) (hd : HasDerivAt d d' s) :
    HasDerivAt (fun s => f !![a s, b s; c s, d s]) (f !![a', b'; c', d']) s := by
  rw [apply_matrix f a' b' c' d',
    show (fun s => f !![a s, b s; c s, d s]) = _ from funext fun s => apply_matrix f _ _ _ _]
  exact (((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)).add (hd.smul_const _)

/-- The derivative of the Hamiltonian. -/
theorem hasDerivAt_turningMatrix (s : ℝ) :
    HasDerivAt (fun s => f (turningMatrix s)) (f (turningDeriv s)) s := by
  have hx := (Real.hasDerivAt_sin s).ofReal_comp
  have hy := (Real.hasDerivAt_cos s).ofReal_comp
  refine (hasDerivAt_apply_matrix f (hx.pow 2) ((hx.const_mul I).mul hy)
    ((hx.const_mul I).mul hy).neg (hy.pow 2)).congr_deriv (congrArg f ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turningDeriv, -ofReal_sin, -ofReal_cos] <;> ring

/-- The Hamiltonian is a smooth function of the parameter. -/
theorem contDiff_apply_turningMatrix {n : WithTop ℕ∞} :
    ContDiff ℝ n fun s => f (turningMatrix s) := by
  have hx : ContDiff ℝ n fun s => (Real.sin s : ℂ) := ofRealCLM.contDiff.comp Real.contDiff_sin
  have hy : ContDiff ℝ n fun s => (Real.cos s : ℂ) := ofRealCLM.contDiff.comp Real.contDiff_cos
  have hxy := (contDiff_const (c := I)).mul hx |>.mul hy
  rw [show (fun s => f (turningMatrix s)) = _ from funext fun s => apply_matrix f _ _ _ _]
  exact ((((hx.pow 2).smul contDiff_const).add (hxy.smul contDiff_const)).add
    (hxy.neg.smul contDiff_const)).add ((hy.pow 2).smul contDiff_const)

/-- The adjoints of the unitaries. -/
theorem star_turningUnitary (s : ℝ) : star (turningUnitary s) =
    !![(Real.cos s : ℂ), -(I * Real.sin s); -(I * Real.sin s), Real.cos s] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turningUnitary, -ofReal_sin, -ofReal_cos]

/-- The unitaries are unitary. -/
theorem turningUnitary_mem_unitary (s : ℝ) : turningUnitary s ∈ unitary M₂ := by
  have h := sin_sq_add_cos_sq s
  rw [Unitary.mem_iff, star_turningUnitary]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [turningUnitary, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.one_apply_ne]
  all_goals first | ring1 | linear_combination h - (Real.sin s : ℂ) ^ 2 * I_sq

/-- The unitaries turn the projection onto the first basis vector. -/
theorem star_turningUnitary_mul_mul (s : ℝ) :
    star (turningUnitary s) * !![1, 0; 0, 0] * turningUnitary s =
      !![(Real.cos s : ℂ) ^ 2, I * Real.sin s * Real.cos s; -(I * Real.sin s * Real.cos s),
        Real.sin s ^ 2] := by
  rw [star_turningUnitary]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [turningUnitary, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · ring
  · ring
  · ring
  · linear_combination -(Real.sin s : ℂ) ^ 2 * I_sq

/-- The unitaries solve the equation of the flow for the flip. -/
theorem isPropagator_turning :
    IsPropagator (fun _ => -f flipMatrix) 0 fun s => f (turningUnitary s) := by
  have hx := fun s => (Real.hasDerivAt_sin s).ofReal_comp
  have hy := fun s => (Real.hasDerivAt_cos s).ofReal_comp
  refine ⟨left_mem_Icc.2 zero_le_one, fun s _ => Unitary.map_mem f (turningUnitary_mem_unitary s),
    ?_, fun s _ => ?_⟩
  · rw [show turningUnitary 0 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [turningUnitary],
      map_one]
  · refine ((hasDerivAt_apply_matrix f (hy s) ((hx s).const_mul I) ((hx s).const_mul I)
      (hy s)).congr_deriv ?_).hasDerivWithinAt
    rw [neg_mul, smul_neg, neg_smul, neg_neg, ← map_mul, ← map_smul f]
    refine congrArg f ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [flipMatrix, turningUnitary, -ofReal_sin, -ofReal_cos, ← mul_assoc]

/-- The generator for a function `W` in terms of its integrals against the two frequencies. -/
theorem generator_turning_eq {W : ℝ → ℝ} (hW : Integrable W) (s : ℝ) :
    generator W (f (turningMatrix s)) (f (turningDeriv s)) =
      (-I * ∫ t, (W t : ℂ) * exp (I * t)) • f (raisingMatrix s) +
        (I * ∫ t, (W t : ℂ) * exp (-(I * t))) • f (star (raisingMatrix s)) := by
  have hR : f (turningMatrix s) * f (raisingMatrix s) - f (raisingMatrix s) * f (turningMatrix s) =
      f (raisingMatrix s) := by
    rw [← map_mul, ← map_mul, ← map_sub, commutator_raisingMatrix]
  have hR' : f (turningMatrix s) * f (star (raisingMatrix s)) -
      f (star (raisingMatrix s)) * f (turningMatrix s) = -f (star (raisingMatrix s)) := by
    have h := congrArg star hR
    rw [star_sub, star_mul, star_mul, ← map_star, ← map_star, star_turningMatrix] at h
    rw [← neg_sub, h]
  have hc : ∀ (z : ℂ) {x y : A}, f (turningMatrix s) * x - x * f (turningMatrix s) = y →
      f (turningMatrix s) * (z • x) - z • x * f (turningMatrix s) = z • y := fun z x y h => by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h]
  have h := Quantum.CommutingProjector.smearedEvolution_sum_of_frequency hW
    (S := f (turningMatrix s)) (s := Finset.univ) (j := ![1, -1])
    (a := ![(-I) • f (raisingMatrix s), I • f (star (raisingMatrix s))]) fun n _ => by
      fin_cases n
      · exact (hc _ hR).trans (by simp)
      · exact (hc _ hR').trans (by simp)
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
  rw [generator_eq_smearedEvolution, turningDeriv_eq, map_add, map_smul, map_smul]
  refine h.trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [mul_comm]
    exact (smul_smul _ _ _).trans (by simp)
  · rw [mul_comm]
    exact (smul_smul _ _ _).trans (by simp)

/-- **The generator is the flip**, for every weight at the gap `1`. -/
theorem generator_turning {w : ℝ → ℝ} (hw : IsWeight 1 w)
    (hi : Integrable (Quantum.SpectralFlow.filter w)) (s : ℝ) :
    generator (Quantum.SpectralFlow.filter w) (f (turningMatrix s)) (f (turningDeriv s)) =
      f flipMatrix := by
  have key : ∀ ω : ℝ, 1 ≤ |ω| → ω ≠ 0 →
      ∫ t, (Quantum.SpectralFlow.filter w t : ℂ) * exp (I * t * ω) = I / ω := fun ω h h0 => by
    rw [← neg_inj, ← integral_neg, ← neg_div, ← hw.integral_neg_filter_mul_exp hi h h0]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [mul_right_comm I, ofReal_neg, neg_mul]
  have h1 := key 1 (by simp) one_ne_zero
  have h2 := key (-1) (by simp) (by norm_num)
  simp only [ofReal_neg, ofReal_one, mul_neg, mul_one, div_neg, div_one] at h1 h2
  rw [generator_turning_eq f hi, h1, h2, ← raisingMatrix_add_star s, map_add]
  simp

/-- Paths that agree in the end with a limit converge to it. -/
theorem tendstoUniformlyOn_of_eventually {κ : Type*} {l : Filter κ} {F : κ → ℝ → A} {f : ℝ → A}
    (h : ∀ᶠ n in l, EqOn (F n) f (Icc 0 1)) : TendstoUniformlyOn F f l (Icc 0 1) := fun _ hu =>
  h.mono fun _ hn _ hs => hn hs ▸ refl_mem_uniformity hu

/-- A path of Hamiltonians whose generator vanishes moves nothing. -/
theorem flow_eq_self {W : ℝ → ℝ} {H : ℝ → A}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, generator W (H r) (derivWithin H (Icc 0 1) r) = 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (a : A) : flow W H 0 s a = a := by
  rw [flow_eq_conj (U := fun _ => 1) (D := fun _ => 0) ⟨left_mem_Icc.2 zero_le_one,
    fun _ _ => one_mem _, rfl, fun t _ => by simpa using hasDerivWithinAt_const t _ (1 : A)⟩
    (fun r hr => by rw [h r hr, neg_zero]) hs, star_one, one_mul, mul_one]

/-- **The spectral flow** of the turning field turns the observables. -/
theorem flow_turning {w : ℝ → ℝ} (hw : IsWeight 1 w)
    (hi : Integrable (Quantum.SpectralFlow.filter w)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a : A) :
    flow (Quantum.SpectralFlow.filter w) (fun r => f (turningMatrix r)) 0 s a =
      star (f (turningUnitary s)) * a * f (turningUnitary s) :=
  flow_eq_conj (isPropagator_turning f) (fun r hr => by
    rw [(hasDerivAt_turningMatrix f r).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one r hr), generator_turning f hw hi]) hs a

section OneSite

variable {Γ : Type*} [DecidableEq Γ] {d : Γ → ℕ} {ι : ∀ X : Finset Γ, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The interaction with one term, the operator `h` of the site `x`. -/
def oneSite (x : Γ) (h : VolumeOp d {x}) (X : Finset Γ) : VolumeOp d X :=
  if e : {x} = X then e ▸ h else 0

/-- Its Hamiltonian in the volumes that contain the site. -/
theorem apply_volumeHamiltonian_oneSite (hι : IsQuasiLocalAlgebra d ι) {x : Γ} (h : VolumeOp d {x})
    {Λ : Finset Γ} (hx : x ∈ Λ) : ι Λ (volumeHamiltonian (oneSite x h) Λ) = ι {x} h := by
  rw [hι.apply_volumeHamiltonian, Finset.sum_eq_single_of_mem {x}
    (Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hx)), oneSite, dif_pos rfl]
  exact fun X _ hX => by rw [oneSite, dif_neg hX.symm, map_zero]

/-- Its Hamiltonian in the other volumes. -/
theorem volumeHamiltonian_oneSite {x : Γ} (h : VolumeOp d {x}) {Λ : Finset Γ} (hx : x ∉ Λ) :
    volumeHamiltonian (oneSite x h) Λ = 0 :=
  Finset.sum_eq_zero fun X _ => by
    rw [← includeHom_apply, oneSite, dif_neg, map_zero]
    exact fun e => hx (Finset.mem_powerset.1 X.2 (e ▸ Finset.mem_singleton_self x))

/-- The term is self-adjoint. -/
theorem isSelfAdjoint_oneSite {x : Γ} {h : VolumeOp d {x}} (hh : IsSelfAdjoint h) (X : Finset Γ) :
    IsSelfAdjoint (oneSite x h X) := by
  rw [oneSite]
  split_ifs with e
  · subst e
    exact hh
  · exact IsSelfAdjoint.zero (VolumeOp d X)

end OneSite

section Field

variable {Γ : Type} [DecidableEq Γ]

/-- The interaction of one qubit, at the site `x`, with the turning field. -/
def turningField (x : Γ) (s : ℝ) : ∀ X : Finset Γ, VolumeOp (Qubits Γ) X :=
  oneSite x (siteHom x (turningMatrix s))

/-- The terms are self-adjoint. -/
theorem isSelfAdjoint_turningField (x : Γ) (s : ℝ) (X : Finset Γ) :
    IsSelfAdjoint (turningField x s X) :=
  isSelfAdjoint_oneSite (by rw [isSelfAdjoint_iff, ← map_star, star_turningMatrix]) X

/-- The terms are smooth functions of the parameter. -/
theorem contDiff_turningField (x : Γ) {n : WithTop ℕ∞} (X : Finset Γ) :
    ContDiff ℝ n fun s => turningField x s X := by
  by_cases e : {x} = X
  · subst e
    simp only [turningField, oneSite, dif_pos]
    exact contDiff_apply_turningMatrix (siteHom x)
  · simp only [turningField, oneSite, dif_neg e]
    exact contDiff_const

variable {ι : ∀ X : Finset Γ, VolumeOp (Qubits Γ) X →⋆ₐ[ℂ] A}

/-- In a volume without the qubit nothing moves. -/
theorem flow_turningField_of_notMem (W : ℝ → ℝ) {x : Γ} {Λ : Finset Γ} (hx : x ∉ Λ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (a : A) :
    flow W (fun r => ι Λ (volumeHamiltonian (turningField x r) Λ)) 0 s a = a :=
  flow_eq_self (fun r _ => by
    simp [turningField, volumeHamiltonian_oneSite _ hx, generator]) hs a

end Field

section Automorphisms

variable {Γ : Type} [DecidableEq Γ] {ι : ∀ X : Finset Γ, VolumeOp (Qubits Γ) X →⋆ₐ[ℂ] A}

/-- The automorphisms that turn the observables of the qubit `x`. -/
def turning (ι : ∀ X : Finset Γ, VolumeOp (Qubits Γ) X →⋆ₐ[ℂ] A) (x : Γ) (s : ℝ) : A ≃⋆ₐ[ℂ] A :=
  Unitary.conjStarAlgAut ℂ A (star ⟨ι {x} (siteHom x (turningUnitary s)),
    Unitary.map_mem (ι {x}) (Unitary.map_mem (siteHom x) (turningUnitary_mem_unitary s))⟩)

/-- The field turns the observables: the flow is not the identity. -/
theorem turning_ne_refl (hι : IsQuasiLocalAlgebra (Qubits Γ) ι) (x : Γ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : turning ι x s ≠ .refl ℂ A := by
  intro h
  have h1 : turning ι x s (ι {x} (siteHom x !![1, 0; 0, 0])) = ι {x} (siteHom x !![1, 0; 0, 0]) :=
    congrArg (fun φ : A ≃⋆ₐ[ℂ] A => φ (ι {x} (siteHom x !![1, 0; 0, 0]))) h
  simp only [turning, Unitary.conjStarAlgAut_star_apply, ← map_star, ← map_mul,
    star_turningUnitary_mul_mul] at h1
  have h2 : (Real.sin s : ℂ) ^ 2 = 0 :=
    congrFun (congrFun (siteHom_injective x (hι.injective _ h1)) 1) 1
  exact (Real.sin_pos_of_pos_of_le_one hs.1 hs.2).ne'
    (ofReal_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2))

end Automorphisms

end FurtherTheorems.SpectralFlow
