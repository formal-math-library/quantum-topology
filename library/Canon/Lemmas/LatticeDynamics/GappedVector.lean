/-
A non-degenerate ground vector below a gap: excess energies, phases and averaged commutators.
-/
import Canon.Lemmas.LatticeDynamics.GappedSmearing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A ground vector below a gap

For a self-adjoint `H`, a unit eigenvector `ψ` of energy `e` and a gap above it, the excess energy
`⟪v, (H - e) v⟫` controls the part of `v` orthogonal to `ψ`.  Excess energies of two unitaries or
observables localised apart add, so a product that almost fixes `ψ` has factors that almost fix it.

* `LatticeDynamics.IsGappedVector`: the hypotheses.
* `LatticeDynamics.IsGappedVector.orthPart_smearedEvolution`: the averaged commutator with the
  Hamiltonian reproduces an observable away from the ground vector.
* `LatticeDynamics.IsGappedVector.excess_mul`, `excess_add`: additivity of the excess energy.
* `LatticeDynamics.norm_exp_apply_sub_le`: exponentials on an approximate eigenvector.
* `LatticeDynamics.exists_int_abs_sub_le`: a phase near one comes from a number near an integer.
-/

open MeasureTheory Module
open scoped InnerProductSpace

namespace LatticeDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The expectation of an operator in a vector. -/
noncomputable def expectation (ψ : E) (X : E →L[ℂ] E) : ℂ := ⟪ψ, X ψ⟫_ℂ

/-- The part of a vector orthogonal to a unit vector. -/
noncomputable def orthPart (ψ v : E) : E := v - ⟪ψ, v⟫_ℂ • ψ

/-- A unit eigenvector of a self-adjoint operator of eigenvalue `e` with a gap `Δ` above `e` on its
orthogonal complement. -/
structure IsGappedVector (H : E →L[ℂ] E) (ψ : E) (e Δ : ℝ) [CompleteSpace E] : Prop where
  isSelfAdjoint : IsSelfAdjoint H
  norm_eq_one : ‖ψ‖ = 1
  eigen : H ψ = (e : ℂ) • ψ
  gap : ∀ φ, ⟪ψ, φ⟫_ℂ = 0 → Δ * ‖φ‖ ^ 2 ≤ (⟪φ, H φ - (e : ℂ) • φ⟫_ℂ).re

variable {ψ : E}

/-- The orthogonal part is orthogonal. -/
theorem inner_orthPart (hψ : ‖ψ‖ = 1) (v : E) : ⟪ψ, orthPart ψ v⟫_ℂ = 0 := by
  simp [orthPart, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]

/-- The orthogonal part is the distance to the multiples of the vector. -/
theorem norm_orthPart_le (hψ : ‖ψ‖ = 1) (v : E) (c : ℂ) : ‖orthPart ψ v‖ ≤ ‖v - c • ψ‖ := by
  have h0 := inner_orthPart hψ v
  have h : v - c • ψ = orthPart ψ v + (⟪ψ, v⟫_ℂ - c) • ψ := by
    rw [orthPart, sub_smul]; abel
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (orthPart ψ v)
    ((⟪ψ, v⟫_ℂ - c) • ψ) (by rw [inner_smul_right, inner_eq_zero_symm.1 h0, mul_zero])
  rw [← h] at h2
  nlinarith [norm_nonneg (orthPart ψ v), norm_nonneg (v - c • ψ),
    mul_self_nonneg ‖(⟪ψ, v⟫_ℂ - c) • ψ‖]

/-- The orthogonal part is linear. -/
theorem orthPart_sub (ψ u v : E) : orthPart ψ (u - v) = orthPart ψ u - orthPart ψ v := by
  simp only [orthPart, inner_sub_right, sub_smul]
  abel

/-- An expectation is at most the length of the image of the vector. -/
theorem norm_expectation_le (hψ : ‖ψ‖ = 1) (X : E →L[ℂ] E) : ‖expectation ψ X‖ ≤ ‖X ψ‖ := by
  simpa [expectation, hψ] using norm_inner_le_norm ψ (X ψ)

variable [CompleteSpace E]

/-- An observable whose orthogonal part is small has small commutators in the state. -/
theorem norm_expectation_commutator_le (hψ : ‖ψ‖ = 1) {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) :
    ‖expectation ψ (A * B - B * A)‖ ≤ 2 * ‖orthPart ψ (A ψ)‖ * ‖B‖ := by
  have hsA := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA
  have hsB := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hB
  have hre : (starRingEnd ℂ) ⟪ψ, A ψ⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := by
    rw [inner_conj_symm]; exact hsA ψ ψ
  have hB' : ⟪B ψ, ψ⟫_ℂ = ⟪ψ, B ψ⟫_ℂ := hsB ψ ψ
  have h : expectation ψ (A * B - B * A) =
      ⟪orthPart ψ (A ψ), B ψ⟫_ℂ - ⟪B ψ, orthPart ψ (A ψ)⟫_ℂ := by
    have h1 : ⟪ψ, A (B ψ)⟫_ℂ = ⟪A ψ, B ψ⟫_ℂ := (hsA _ _).symm
    have h2 : ⟪ψ, B (A ψ)⟫_ℂ = ⟪B ψ, A ψ⟫_ℂ := (hsB _ _).symm
    simp only [expectation, sub_apply, mul_apply_eq_comp, inner_sub_right, h1, h2, orthPart,
      inner_sub_left, inner_smul_left, inner_smul_right, hre, hB']
    ring
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  have hle : ‖B ψ‖ ≤ ‖B‖ := by simpa [hψ] using B.le_opNorm ψ
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (orthPart ψ (A ψ)) (B ψ)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (B ψ) (orthPart ψ (A ψ))
  nlinarith [norm_nonneg (orthPart ψ (A ψ))]

/-- The exponential of `i X` moves a vector by at most the length of its image under `X`. -/
theorem norm_exp_apply_sub_self_le {X : E →L[ℂ] E} (hX : IsSelfAdjoint X) (v : E) :
    ‖NormedSpace.exp (Complex.I • X) v - v‖ ≤ ‖X v‖ := by
  set f : ℝ → E := fun s => NormedSpace.exp (s • (Complex.I • X)) v
  have hd : ∀ s, HasDerivAt f (NormedSpace.exp (s • (Complex.I • X)) ((Complex.I • X) v)) s :=
    fun s => ((ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const (Complex.I • X) s)
  have hb : ∀ s : ℝ, ‖NormedSpace.exp (s • (Complex.I • X)) ((Complex.I • X) v)‖ ≤ ‖X v‖ := by
    intro s
    have hu : NormedSpace.exp (s • (Complex.I • X)) = star (expPropagator X s) := by
      rw [star_expPropagator hX]
      congr 1
      rw [← Complex.coe_smul, smul_smul, mul_comm]
    have hiso : ‖NormedSpace.exp (s • (Complex.I • X)) ((Complex.I • X) v)‖ = ‖(Complex.I • X) v‖ := by
      have hm := Unitary.star_mem (expPropagator_mem_unitary hX s)
      rw [hu]
      exact ContinuousLinearMap.norm_map_of_mem_unitary hm _
    rw [hiso, smul_apply, norm_smul, Complex.norm_I, one_mul]
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => hb s) (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one)
  simpa [f] using this

/-- The exponential of `i s T` is almost the phase `s τ` on an approximate eigenvector of
eigenvalue `τ`. -/
theorem norm_exp_apply_sub_le [FiniteDimensional ℂ E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (v : E) (s τ : ℝ) :
    ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • T) v - Complex.exp (Complex.I * (s * τ : ℝ)) • v‖ ≤
      |s| * ‖T v - (τ : ℂ) • v‖ := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  set X : E →L[ℂ] E := s • (T - (τ : ℂ) • (1 : E →L[ℂ] E)) with hXdef
  have hX : IsSelfAdjoint X := IsSelfAdjoint.smul (IsSelfAdjoint.all s)
    (hT.sub (by rw [isSelfAdjoint_iff, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]))
  have hsplit : (Complex.I * (s : ℂ)) • T =
      Complex.I • X + (Complex.I * (s * τ : ℝ)) • (1 : E →L[ℂ] E) := by
    rw [hXdef, ← Complex.coe_smul, smul_sub, smul_smul, smul_sub, smul_smul, smul_smul]
    push_cast
    ring_nf; abel
  rw [hsplit, NormedSpace.exp_add_of_commute ((Commute.one_right _).smul_right _),
    mul_apply_eq_comp, exp_apply_eigenvector (K := (Complex.I * (s * τ : ℝ)) • (1 : E →L[ℂ] E))
      (ψ := v) (z := Complex.I * (s * τ : ℝ)) (by simp),
    map_smul, ← smul_sub, norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine (norm_exp_apply_sub_self_le hX v).trans (le_of_eq ?_)
  simp only [hXdef, smul_apply, sub_apply, one_apply_eq_self, norm_smul, Real.norm_eq_abs]

/-- A real number whose phase is near one is near an integer. -/
theorem exists_int_abs_sub_le (τ : ℝ) :
    ∃ n : ℤ, 4 * |τ - n| ≤ ‖Complex.exp (Complex.I * (2 * Real.pi * τ : ℝ)) - 1‖ := by
  refine ⟨round τ, ?_⟩
  have hu := abs_sub_round τ
  have h : Complex.exp (Complex.I * (2 * Real.pi * τ : ℝ)) =
      Complex.exp (Complex.I * (2 * Real.pi * (τ - round τ) : ℝ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨round τ, by push_cast; ring⟩
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * Real.pi * (τ - round τ) / 2 = Real.pi * (τ - round τ) by ring]
  have hpi := Real.pi_pos
  have h1 := Real.mul_abs_le_abs_sin (x := Real.pi * (τ - round τ)) (by
    rw [abs_mul, abs_of_pos hpi]; nlinarith)
  rw [abs_mul, abs_of_pos hpi, ← mul_assoc, div_mul_cancel₀ _ hpi.ne'] at h1
  linarith

namespace IsGappedVector

variable {H : E →L[ℂ] E} {e Δ : ℝ} (h : IsGappedVector H ψ e Δ)

include h

/-- The excess energy controls the orthogonal part. -/
theorem gap_orthPart (v : E) :
    Δ * ‖orthPart ψ v‖ ^ 2 ≤ (⟪v, H v - (e : ℂ) • v⟫_ℂ).re := by
  refine (h.gap _ (inner_orthPart h.norm_eq_one v)).trans (le_of_eq (congrArg Complex.re ?_))
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h.isSelfAdjoint
  have hw : H (orthPart ψ v) - (e : ℂ) • orthPart ψ v = H v - (e : ℂ) • v := by
    simp only [orthPart, map_sub, map_smul, h.eigen, smul_sub, smul_comm _ (e : ℂ)]
    abel
  have hz : ⟪ψ, H v - (e : ℂ) • v⟫_ℂ = 0 := by
    have hs : ⟪ψ, H v⟫_ℂ = ⟪H ψ, v⟫_ℂ := (hsym ψ v).symm
    rw [inner_sub_right, hs, h.eigen, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      sub_self]
  rw [hw, orthPart, inner_sub_left, inner_smul_left, hz, mul_zero, sub_zero]

/-- A vector near the multiples of the ground vector has little excess energy. -/
theorem excess_le (v : E) (c : ℂ) :
    (⟪v, H v - (e : ℂ) • v⟫_ℂ).re ≤ (‖H‖ + |e|) * ‖v - c • ψ‖ ^ 2 := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h.isSelfAdjoint
  set w := v - c • ψ
  have hw : H v - (e : ℂ) • v = H w - (e : ℂ) • w := by
    simp only [w, map_sub, map_smul, h.eigen, smul_sub, smul_comm _ (e : ℂ)]
    abel
  have hz : ⟪ψ, H w - (e : ℂ) • w⟫_ℂ = 0 := by
    have hs : ⟪ψ, H w⟫_ℂ = ⟪H ψ, w⟫_ℂ := (hsym ψ w).symm
    rw [inner_sub_right, hs, h.eigen, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      sub_self]
  have hv : v = w + c • ψ := by simp [w]
  rw [hw, hv, inner_add_left, inner_smul_left, hz, mul_zero, add_zero]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc ‖w‖ * ‖H w - (e : ℂ) • w‖ ≤ ‖w‖ * (‖H‖ * ‖w‖ + |e| * ‖w‖) := by
        gcongr
        refine (norm_sub_le _ _).trans (add_le_add (H.le_opNorm w) (le_of_eq ?_))
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ = _ := by ring

/-- The eigenvalue is bounded by the norm. -/
theorem abs_energy_le : |e| ≤ ‖H‖ := by
  have h1 := H.le_opNorm ψ
  rw [h.eigen, norm_smul, Complex.norm_real, Real.norm_eq_abs, h.norm_eq_one] at h1
  simpa using h1

/-- The averaged commutator of an observable with the Hamiltonian agrees with the observable away
from the ground vector. -/
theorem orthPart_smearedEvolution [FiniteDimensional ℂ E] (hΔ : 0 < Δ) {γ : ℝ} (hγ : γ ≤ Δ)
    {W : ℝ → ℝ} (hW : Integrable W) (hF : ∀ ω : ℝ, γ ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω) (Q : E →L[ℂ] E) :
    orthPart ψ (smearedEvolution W H (Complex.I • (H * Q - Q * H)) ψ) = orthPart ψ (Q ψ) := by
  have hsym : (H : E →ₗ[ℂ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h.isSelfAdjoint
  set K := smearedEvolution W H (Complex.I • (H * Q - Q * H))
  set b := hsym.eigenvectorBasis rfl
  rw [← sub_eq_zero, ← orthPart_sub]
  refine InnerProductSpace.ext_inner_left_basis b.toBasis fun i => ?_
  rw [OrthonormalBasis.coe_toBasis, inner_zero_right]
  set φ := b i
  obtain ⟨a, hφ⟩ : ∃ a : ℝ, H φ = (a : ℂ) • φ :=
    ⟨_, hsym.apply_eigenvectorBasis rfl i⟩
  by_cases hae : a = e
  · have hperp : orthPart ψ φ = 0 := by
      have h1 := h.gap_orthPart φ
      rw [hφ, hae, sub_self, inner_zero_right, Complex.zero_re] at h1
      have h2 : ‖orthPart ψ φ‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))
    rw [orthPart, sub_eq_zero] at hperp
    rw [hperp, inner_smul_left, inner_orthPart h.norm_eq_one, mul_zero]
  · have horth : ⟪φ, ψ⟫_ℂ = 0 := by
      have h1 : ⟪H φ, ψ⟫_ℂ = ⟪φ, H ψ⟫_ℂ := hsym φ ψ
      rw [hφ, h.eigen, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
      by_contra hne
      exact hae (Complex.ofReal_injective (mul_right_cancel₀ hne h1))
    have hne : φ ≠ 0 := (b.orthonormal.ne_zero i)
    have hge : Δ ≤ a - e := by
      have h1 := h.gap φ (inner_eq_zero_symm.1 horth)
      rw [hφ, ← sub_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h1
      simpa using h1
    have hω : γ ≤ |a - e| := hγ.trans (hge.trans (le_abs_self _))
    rw [orthPart, inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero, inner_sub_right,
      inner_smearedEvolution_eigenvector hW h.isSelfAdjoint hφ h.eigen, hF _ hω]
    have hs : ∀ u, ⟪φ, H u⟫_ℂ = ⟪H φ, u⟫_ℂ := fun u => (hsym φ u).symm
    simp only [smul_apply, sub_apply, mul_apply_eq_comp, inner_smul_right, inner_sub_right, hs,
      hφ, h.eigen, map_smul, inner_smul_left, Complex.conj_ofReal]
    have hae' : ((a : ℂ) - e) ≠ 0 := sub_ne_zero.2 fun hh => hae (Complex.ofReal_injective hh)
    rw [Complex.ofReal_sub]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The excess energies of two unitaries add when the change of the Hamiltonian by either commutes
with the other. -/
theorem excess_mul {V₁ V₂ : E →L[ℂ] E} (h₁ : V₁ ∈ unitary (E →L[ℂ] E))
    (h₂ : V₂ ∈ unitary (E →L[ℂ] E)) (hD : Commute (star V₁ * H * V₁ - H) V₂) :
    ⟪V₁ (V₂ ψ), H (V₁ (V₂ ψ)) - (e : ℂ) • V₁ (V₂ ψ)⟫_ℂ =
      ⟪V₁ ψ, H (V₁ ψ) - (e : ℂ) • V₁ ψ⟫_ℂ + ⟪V₂ ψ, H (V₂ ψ) - (e : ℂ) • V₂ ψ⟫_ℂ := by
  have key : ∀ U ∈ unitary (E →L[ℂ] E),
      ⟪U ψ, H (U ψ) - (e : ℂ) • U ψ⟫_ℂ = expectation ψ (star U * H * U - H) := by
    intro U hU
    have hUU : star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.star_mul_self_of_mem hU) ψ
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    simp only [expectation, sub_apply, mul_apply_eq_comp, map_sub, map_smul, hUU, h.eigen]
  have key' := key _ (mul_mem h₁ h₂)
  rw [mul_apply_eq_comp] at key'
  rw [key', key _ h₁, key _ h₂]
  have hid : star (V₁ * V₂) * H * (V₁ * V₂) - H =
      (star V₂ * H * V₂ - H) + (star V₁ * H * V₁ - H) := by
    have hc : star V₂ * (star V₁ * H * V₁ - H) * V₂ = star V₁ * H * V₁ - H := by
      rw [mul_assoc, hD.eq, ← mul_assoc, Unitary.star_mul_self_of_mem h₂, one_mul]
    rw [mul_sub, sub_mul] at hc
    rw [star_mul]
    simp only [← mul_assoc] at hc ⊢
    rw [← hc]
    abel
  rw [hid]
  simp only [expectation, add_apply, inner_add_right]
  ring

/-- The excess energies of two commuting observables add when one commutes with the commutator of
the other with the Hamiltonian. -/
theorem excess_add {T₁ T₂ : E →L[ℂ] E} (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂)
    (h12 : Commute T₁ T₂) (hH : Commute T₁ (H * T₂ - T₂ * H)) :
    ⟪(T₁ + T₂) ψ, H ((T₁ + T₂) ψ) - (e : ℂ) • (T₁ + T₂) ψ⟫_ℂ =
      ⟪T₁ ψ, H (T₁ ψ) - (e : ℂ) • T₁ ψ⟫_ℂ + ⟪T₂ ψ, H (T₂ ψ) - (e : ℂ) • T₂ ψ⟫_ℂ := by
  have hs : ∀ {T : E →L[ℂ] E}, IsSelfAdjoint T → ∀ u w, ⟪T u, w⟫_ℂ = ⟪u, T w⟫_ℂ :=
    fun hT => ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT
  have hsym := hs h.isSelfAdjoint
  have hc : ⟪T₁ ψ, H (T₂ ψ)⟫_ℂ + ⟪T₂ ψ, H (T₁ ψ)⟫_ℂ =
      (e : ℂ) * (⟪T₁ ψ, T₂ ψ⟫_ℂ + ⟪T₂ ψ, T₁ ψ⟫_ℂ) := by
    have h12' : T₁ (T₂ ψ) = T₂ (T₁ ψ) := DFunLike.congr_fun h12.eq ψ
    have h' := congrArg (fun X : E →L[ℂ] E => ⟪ψ, X ψ⟫_ℂ) hH.eq
    simp only [mul_apply_eq_comp, sub_apply, map_sub, inner_sub_right, ← hsym ψ, h.eigen,
      map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, h12'] at h'
    simp only [hs h₁ ψ, hs h₂ ψ, h12']
    linear_combination h'
  simp only [add_apply, map_add, smul_add, inner_add_left, inner_add_right, inner_sub_right,
    inner_smul_right]
  linear_combination hc

/-- Both summands of an observable that almost has the ground vector as eigenvector almost have it,
when their excess energies add. -/
theorem norm_orthPart_sq_le_of_add {T₁ T₂ : E →L[ℂ] E} (h₁ : IsSelfAdjoint T₁)
    (h₂ : IsSelfAdjoint T₂) (h12 : Commute T₁ T₂) (hH : Commute T₁ (H * T₂ - T₂ * H))
    (hΔ : 0 ≤ Δ) : Δ * ‖orthPart ψ (T₁ ψ)‖ ^ 2 ≤ 2 * ‖H‖ * ‖orthPart ψ ((T₁ + T₂) ψ)‖ ^ 2 := by
  have hsum := congrArg Complex.re (h.excess_add h₁ h₂ h12 hH)
  rw [Complex.add_re] at hsum
  have h3 := h.excess_le ((T₁ + T₂) ψ) ⟪ψ, (T₁ + T₂) ψ⟫_ℂ
  rw [← orthPart] at h3
  nlinarith [h.gap_orthPart (T₁ ψ), h.gap_orthPart (T₂ ψ), h.abs_energy_le,
    sq_nonneg ‖orthPart ψ (T₂ ψ)‖, sq_nonneg ‖orthPart ψ ((T₁ + T₂) ψ)‖]

end IsGappedVector

end LatticeDynamics
