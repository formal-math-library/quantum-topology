/-
Interactions with one term, and three sites with a conserved charge.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.States
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Lemmas.Quantum.Lattice.ProductState
import Canon.Lemmas.Quantum.Lattice.TwoSiteResponse

/-!
# One projection as the energy

An interaction with a single term, a projection `P` times an energy `E > 0`, has a dynamics and every
state of value zero on `P` as a ground state; the expectation of the square of `[E P, a]` is then `E`
times that of the energy.  On three sites with one excitation the projection on the uniform
superposition conserves the number of excitations.  The superpositions orthogonal to it are ground
states, and the averaged currents of two sites respond by the imaginary part of the product of their
amplitudes.

* `FurtherTheory.SingleTerm.integral_current_smul`: the averaged currents, which do not see `E`.
* `FurtherTheory.ThreeSites.IsSuperposition`: the states with one excitation over a volume.
* `FurtherTheory.ThreeSites.IsSuperposition.response_eq`: their response.
* `FurtherTheory.ThreeSites.exists_model`: the model.
-/

open Filter Topology MeasureTheory ComplexOrder Matrix
open CStarAlgebra (IsState)
open Quantum.Lattice

noncomputable section

namespace FurtherTheory

variable {V : Type} [DecidableEq V]

namespace SingleTerm

/-- The interaction with the single term `P` on `Z`. -/
def interaction {d : V → ℕ} (Z : Finset V) (P : VolumeOp d Z) (X : Finset V) : VolumeOp d X :=
  if h : Z = X then h ▸ P else 0

variable {d : V → ℕ} {A : Type} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra d ι) {Z : Finset V} {P : VolumeOp d Z}

/-- The term on its set is `P`. -/
theorem interaction_self : interaction Z P Z = P := dif_pos rfl

/-- There is no other term. -/
theorem interaction_of_ne {X : Finset V} (h : X ≠ Z) : interaction Z P X = 0 := dif_neg (Ne.symm h)

section State

variable (hP : IsStarProjection P) {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) (h0 : ψ (ι Z P) = 0)
include hP hψ h0

/-- A state of value zero on `P` vanishes on every product ending in `P`. -/
theorem apply_mul_projection (y : A) : ψ (y * ι Z P) = 0 := by
  have hp := hP.map (ι Z)
  let φ : StrongDual ℂ A := ψ.mkContinuous 1 fun x => by rw [one_mul]; exact hψ.norm_apply_le x
  refine CStarAlgebra.IsState.mul_eq_zero (φ := φ) hψ ?_ y
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  exact h0

/-- A state of value zero on `P` vanishes on every product beginning with `P`. -/
theorem apply_projection_mul (y : A) : ψ (ι Z P * y) = 0 := by
  have hp := hP.map (ι Z)
  let φ : StrongDual ℂ A := ψ.mkContinuous 1 fun x => by rw [one_mul]; exact hψ.norm_apply_le x
  have h := CStarAlgebra.IsState.map_star (φ := φ) hψ (star y * ι Z P)
  rw [star_mul, star_star, hp.isSelfAdjoint.star_eq] at h
  exact h.trans (by rw [show φ (star y * ι Z P) = 0 from apply_mul_projection hP hψ h0 _,
    star_zero])

/-- The energy of `a` in the state is the value of `a* P a`. -/
theorem apply_star_mul_commutator (x : A) :
    ψ (star x * (ι Z P * x - x * ι Z P)) = ψ (star x * ι Z P * x) := by
  rw [mul_sub, map_sub, ← mul_assoc, ← mul_assoc, apply_mul_projection hP hψ h0, sub_zero]

/-- The square of the energy is the energy. -/
theorem apply_star_commutator_mul (x : A) :
    ψ (star (ι Z P * x - x * ι Z P) * (ι Z P * x - x * ι Z P)) = ψ (star x * ι Z P * x) := by
  have hp := hP.map (ι Z)
  simp only [star_sub, star_mul, hp.isSelfAdjoint.star_eq, sub_mul, mul_sub, map_sub]
  rw [show star x * ι Z P * (ι Z P * x) = star x * ι Z P * x by
      rw [mul_assoc (star x), ← mul_assoc (ι Z P) (ι Z P), hp.isIdempotentElem.eq, mul_assoc],
    ← mul_assoc (star x * ι Z P) x, apply_mul_projection hP hψ h0,
    mul_assoc (ι Z P) (star x) (ι Z P * x), apply_projection_mul hP hψ h0,
    mul_assoc (ι Z P) (star x) (x * ι Z P), apply_projection_mul hP hψ h0]
  simp

/-- The commutator of two averaged currents in a state of value zero on `P`. -/
theorem apply_commutator_parts (k l : A) :
    ψ (-(ι Z P * k + k * ι Z P - (2 : ℂ) • (ι Z P * k * ι Z P)) *
          -(ι Z P * l + l * ι Z P - (2 : ℂ) • (ι Z P * l * ι Z P)) -
        -(ι Z P * l + l * ι Z P - (2 : ℂ) • (ι Z P * l * ι Z P)) *
          -(ι Z P * k + k * ι Z P - (2 : ℂ) • (ι Z P * k * ι Z P))) =
      ψ (k * ι Z P * l) - ψ (l * ι Z P * k) := by
  have hr := apply_mul_projection hP hψ h0
  have hl := apply_projection_mul hP hψ h0
  have hp : ι Z P * ι Z P = ι Z P := (hP.map (ι Z)).isIdempotentElem.eq
  have key : ∀ k l : A, ψ ((ι Z P * k + k * ι Z P - (2 : ℂ) • (ι Z P * k * ι Z P)) *
      (ι Z P * l + l * ι Z P - (2 : ℂ) • (ι Z P * l * ι Z P))) = ψ (k * ι Z P * l) := fun k l => by
    simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, map_sub, map_add,
      map_smul, smul_eq_mul]
    rw [show k * ι Z P * (ι Z P * l) = k * ι Z P * l by
      rw [mul_assoc k, ← mul_assoc (ι Z P), hp, mul_assoc]]
    simp [hr, ← mul_assoc]
    simp [mul_assoc, hl]
  rw [map_sub, neg_mul_neg, neg_mul_neg, key, key]

end State

include hι

/-- The Hamiltonian of every volume containing the set is the projection. -/
theorem apply_volume {Λ : Finset V} (h : Z ⊆ Λ) :
    ι Λ (volumeHamiltonian (interaction Z P) Λ) = ι Z P := by
  rw [hι.apply_volumeHamiltonian, Finset.sum_eq_single_of_mem _ (Finset.mem_powerset.2 h)
    (fun X _ hX => by rw [interaction_of_ne hX, map_zero]), interaction_self]

/-- The commutators with the volume Hamiltonians settle at the commutator with `P`. -/
theorem tendsto_commutator (X : Finset V) (a : VolumeOp d X) :
    Tendsto (fun Λ => ι Λ (volumeHamiltonian (interaction Z P) Λ) * ι X a -
      ι X a * ι Λ (volumeHamiltonian (interaction Z P) Λ)) atTop
      (𝓝 (ι Z P * ι X a - ι X a * ι Z P)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop Z).mono fun Λ hΛ => by
    beta_reduce; rw [apply_volume hι hΛ])

variable (hP : IsStarProjection P) {ψ : A →ₗ[ℂ] ℂ}
include hP

/-- The term is self-adjoint. -/
theorem isSelfAdjoint_interaction (X : Finset V) : IsSelfAdjoint (interaction Z P X) := by
  refine hι.injective X ?_
  by_cases h : Z = X
  · subst h
    rw [interaction_self, hP.isSelfAdjoint.star_eq]
  · rw [interaction_of_ne (Ne.symm h)]
    exact congrArg (ι X) (star_zero (VolumeOp d X))

variable (hψ : IsState ψ) (h0 : ψ (ι Z P) = 0)
include hψ h0

/-- A state of value zero on the projection is a ground state. -/
theorem isGroundState : IsGroundState ι (interaction Z P) ψ := by
  refine ⟨hι, hψ, isSelfAdjoint_interaction hι hP, fun X a =>
    ⟨_, tendsto_commutator hι X a, ?_⟩⟩
  have hp := hP.map (ι Z)
  rw [apply_star_mul_commutator hP hψ h0, show star (ι X a) * ι Z P * ι X a =
      star (ι Z P * ι X a) * (ι Z P * ι X a) by
    rw [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc (star _) (ι Z P) (ι Z P * ι X a),
      ← mul_assoc (ι Z P) (ι Z P), hp.isIdempotentElem.eq, mul_assoc]]
  exact hψ.apply_star_mul_self_nonneg _

omit hψ h0

/-- The evolution of the term `E P` is that of `P` run at the speed `E`. -/
theorem tendsto_evolution_smul (E t : ℝ) (X : Finset V) (a : VolumeOp d X) :
    Tendsto (fun Λ => NormedSpace.exp ((Complex.I * t) •
        ι Λ (volumeHamiltonian (interaction Z ((E : ℂ) • P)) Λ)) * ι X a *
      NormedSpace.exp (-((Complex.I * t) •
        ι Λ (volumeHamiltonian (interaction Z ((E : ℂ) • P)) Λ))))
      atTop (𝓝 (TwoSiteResponse.evolution (hP.map (ι Z)) (E * t) (ι X a))) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop Z).mono fun Λ hΛ => by
    beta_reduce
    rw [apply_volume hι hΛ, map_smul (ι Z), smul_smul, TwoSiteResponse.evolution_apply, ← neg_smul,
      TwoSiteResponse.exp_smul_projection (hP.map (ι Z)),
      TwoSiteResponse.exp_smul_projection (hP.map (ι Z)),
      show Complex.I * (t : ℂ) * (E : ℂ) = Complex.I * ((E * t : ℝ) : ℂ) by push_cast; ring])

/-- These evolutions are a continuous group. -/
theorem exists_evolution_smul (E : ℝ) : ∃ τ : ℝ → (A ≃⋆ₐ[ℂ] A),
    (∀ (s t : ℝ) (a : A), τ (s + t) a = τ s (τ t a)) ∧ (∀ a : A, Continuous fun t => τ t a) ∧
      ∀ (t : ℝ) (X : Finset V) (a : VolumeOp d X),
        Tendsto (fun Λ => NormedSpace.exp ((Complex.I * t) •
            ι Λ (volumeHamiltonian (interaction Z ((E : ℂ) • P)) Λ)) * ι X a *
          NormedSpace.exp (-((Complex.I * t) •
            ι Λ (volumeHamiltonian (interaction Z ((E : ℂ) • P)) Λ))))
          atTop (𝓝 (τ t (ι X a))) :=
  ⟨fun t => TwoSiteResponse.evolution (hP.map (ι Z)) (E * t),
    fun s t a => by simp only [mul_add]; exact TwoSiteResponse.evolution_add _ _ _ a,
    fun a => (TwoSiteResponse.continuous_evolution _ a).comp (continuous_const.mul continuous_id),
    fun t X a => tendsto_evolution_smul hι hP E t X a⟩

/-- The averaged current `i [E P, k]` does not see the energy `E`, when the transform of the filter
is `i / ω` from `E` on. -/
theorem integral_current_smul {E : ℝ} (hE : 0 < E) {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hτ : ∀ (t : ℝ) (X : Finset V) (a : VolumeOp d X),
      Tendsto (fun Λ => NormedSpace.exp ((Complex.I * t) •
          ι Λ (volumeHamiltonian (interaction Z ((E : ℂ) • P)) Λ)) * ι X a *
        NormedSpace.exp (-((Complex.I * t) •
          ι Λ (volumeHamiltonian (interaction Z ((E : ℂ) • P)) Λ))))
        atTop (𝓝 (τ t (ι X a))))
    {W : ℝ → ℝ} (hW : Integrable W)
    (htr : ∀ ω : ℝ, E ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω) (k : VolumeOp d Z) :
    ∫ t, (W t : ℂ) • τ t (Complex.I • (ι Z ((E : ℂ) • P) * ι Z k - ι Z k * ι Z ((E : ℂ) • P))) =
      -(ι Z P * ι Z k + ι Z k * ι Z P - (2 : ℂ) • (ι Z P * ι Z k * ι Z P)) := by
  have hτ' : ∀ t (a : VolumeOp d Z),
      τ t (ι Z a) = TwoSiteResponse.evolution (hP.map (ι Z)) (E * t) (ι Z a) := fun t a =>
    tendsto_nhds_unique (hτ t Z a) (tendsto_evolution_smul hι hP E t Z a)
  set U : ℝ → ℝ := fun s => W (s / E) with hU
  have hUi : Integrable U := hW.comp_div hE.ne'
  have hUt : ∀ ω : ℝ, 1 ≤ |ω| →
      ∫ s, (U s : ℂ) * Complex.exp (Complex.I * ω * s) = Complex.I / ω := fun ω hω => by
    have h0 : ω ≠ 0 := fun h => by rw [h, abs_zero] at hω; linarith
    have h1 := MeasureTheory.Measure.integral_comp_mul_left
      (fun s => (U s : ℂ) * Complex.exp (Complex.I * ω * s)) E
    have h2 : ∀ t : ℝ, (U (E * t) : ℂ) * Complex.exp (Complex.I * ω * ((E * t : ℝ) : ℂ)) =
        (W t : ℂ) * Complex.exp (Complex.I * ((ω * E : ℝ) : ℂ) * t) := fun t => by
      rw [hU]; beta_reduce; rw [mul_div_cancel_left₀ _ hE.ne']; push_cast; ring_nf
    simp only [h2] at h1
    rw [htr (ω * E) (by rw [abs_mul, abs_of_pos hE]; exact le_mul_of_one_le_left hE.le hω),
      abs_of_pos (inv_pos.2 hE), Complex.real_smul] at h1
    have hEc : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hE.ne'
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
    push_cast at h1
    field_simp at h1 ⊢
    linear_combination -h1
  rw [← TwoSiteResponse.integral_evolution_current (hP.map (ι Z)) hUi hUt (ι Z k)]
  have h1 := MeasureTheory.Measure.integral_comp_mul_left (fun s => (U s : ℂ) •
    TwoSiteResponse.evolution (hP.map (ι Z)) s (Complex.I • (ι Z P * ι Z k - ι Z k * ι Z P))) E
  have h2 : ∀ t : ℝ, (W t : ℂ) • τ t
        (Complex.I • (ι Z ((E : ℂ) • P) * ι Z k - ι Z k * ι Z ((E : ℂ) • P))) =
      (E : ℂ) • ((U (E * t) : ℂ) • TwoSiteResponse.evolution (hP.map (ι Z)) (E * t)
        (Complex.I • (ι Z P * ι Z k - ι Z k * ι Z P))) := fun t => by
    rw [hU]; beta_reduce
    rw [mul_div_cancel_left₀ _ hE.ne', map_smul (ι Z), smul_mul_assoc, mul_smul_comm, ← smul_sub,
      smul_comm Complex.I (E : ℂ), map_smul, smul_comm (W t : ℂ) (E : ℂ), ← map_mul, ← map_mul,
      ← map_sub, ← map_smul (ι Z), hτ']
  simp only [h2, integral_smul, h1]
  rw [abs_of_pos (inv_pos.2 hE), ← Complex.coe_smul, smul_smul]
  push_cast
  rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hE.ne'), one_smul]

include hψ h0

/-- A state of value zero on `P` is a ground state of `E P` for `E > 0`, with the energy `E` times
that of `P`. -/
theorem isGroundState_smul {E : ℝ} (hE : 0 < E) :
    IsGroundState ι (interaction Z ((E : ℂ) • P)) ψ := by
  refine ⟨hι, hψ, fun X => ?_, fun X a => ?_⟩
  · refine hι.injective X ?_
    show ι X (star (interaction Z ((E : ℂ) • P) X)) = _
    rw [map_star]
    by_cases h : Z = X
    · subst h
      rw [interaction_self, map_smul (ι Z), star_smul, (hP.map (ι Z)).isSelfAdjoint.star_eq,
        Complex.star_def, Complex.conj_ofReal]
    · rw [interaction_of_ne (Ne.symm h), map_zero, star_zero]
  · obtain ⟨b, hb, hb0⟩ := (isGroundState hι hP hψ h0).nonneg X a
    rw [tendsto_nhds_unique hb (tendsto_commutator hι X a)] at hb0
    refine ⟨_, tendsto_commutator hι X a, ?_⟩
    rw [map_smul (ι Z), smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_smul_comm, map_smul,
      smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.2 hE.le) hb0

end SingleTerm

namespace ThreeSites

open TwoSiteResponse (siteHom numberMatrix)

/-- The matrix of a product is the product of the matrices. -/
theorem opMatrix_mul {d : V → ℕ} {X : Finset V} (a b : VolumeOp d X) :
    opMatrix (a * b) = opMatrix a * opMatrix b :=
  map_mul (Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ)).symm a b

/-- The matrix of an adjoint is the conjugate transpose. -/
theorem opMatrix_star {d : V → ℕ} {X : Finset V} (a : VolumeOp d X) :
    opMatrix (star a) = (opMatrix a)ᴴ :=
  (Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ)).symm.map_star' a

/-- The matrix of the operator of a matrix. -/
theorem opMatrix_toEuclideanCLM {d : V → ℕ} {X : Finset V}
    (M : Matrix (∀ x : X, Fin (d x)) (∀ x : X, Fin (d x)) ℂ) :
    opMatrix (Matrix.toEuclideanCLM (𝕜 := ℂ) M) = M :=
  (Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ)).symm_apply_apply M

variable {Z : Finset V}

/-- The configuration with its only excitation at `s`. -/
def excited (s : Z) : ∀ _ : Z, Fin 2 := fun x => if x = s then 1 else 0

/-- The vector with amplitude `f s` at the configuration excited at `s`. -/
def oneExcitation (f : Z → ℂ) (u : ∀ _ : Z, Fin 2) : ℂ :=
  ∑ s, if u = excited s then f s else 0

/-- Configurations excited at different sites differ. -/
theorem excited_injective : Function.Injective (excited (Z := Z)) := fun s t h => by
  have := congrFun h s
  by_contra hne
  simp [excited, hne] at this

/-- The amplitude at a configuration with one excitation. -/
theorem oneExcitation_excited (f : Z → ℂ) (s : Z) : oneExcitation f (excited s) = f s := by
  rw [oneExcitation, Finset.sum_eq_single s (fun t _ ht => if_neg fun h =>
    ht (excited_injective h).symm) (by simp), if_pos rfl]

/-- An inner product with such a vector is a sum over the sites. -/
theorem dotProduct_oneExcitation (f : Z → ℂ) (g : (∀ _ : Z, Fin 2) → ℂ) :
    oneExcitation f ⬝ᵥ g = ∑ s, f s * g (excited s) := by
  simp only [dotProduct, oneExcitation, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [ite_mul]

/-- A diagonal matrix scales the amplitudes. -/
theorem diagonal_mulVec_oneExcitation (D : (∀ _ : Z, Fin 2) → ℂ) (f : Z → ℂ) :
    diagonal D *ᵥ oneExcitation f = oneExcitation fun s => D (excited s) * f s := by
  funext u
  simp only [mulVec_diagonal, oneExcitation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

/-- Conjugation acts on the amplitudes. -/
theorem star_oneExcitation (f : Z → ℂ) : star (oneExcitation f) = oneExcitation (star f) := by
  funext u
  simp only [Pi.star_apply, oneExcitation, star_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- The projection on the uniform superposition of one excitation over three sites, as a matrix. -/
def uniformMatrix (Z : Finset V) : Matrix (∀ _ : Z, Fin 2) (∀ _ : Z, Fin 2) ℂ :=
  (3⁻¹ : ℂ) • vecMulVec (oneExcitation fun _ => 1) (oneExcitation fun _ => 1)

/-- That projection. -/
def uniform (Z : Finset V) : VolumeOp (fun _ => 2) Z :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (uniformMatrix Z)

/-- It is a projection. -/
theorem isStarProjection_uniform (h3 : Z.card = 3) : IsStarProjection (uniform Z) := by
  have hv : star (oneExcitation fun _ : Z => (1 : ℂ)) = oneExcitation fun _ => 1 := by
    rw [star_oneExcitation]
    congr 1
    funext s
    simp
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, uniform, ← map_mul, uniformMatrix, smul_mul_smul_comm,
      vecMulVec_mul_vecMulVec, dotProduct_oneExcitation]
    congr 1
    ext u w
    simp [oneExcitation_excited, h3, vecMulVec_apply]
    ring
  · rw [IsSelfAdjoint, uniform, ← map_star, uniformMatrix, Matrix.star_eq_conjTranspose,
      conjTranspose_smul, conjTranspose_vecMulVec, hv]
    simp

/-- The excitation number of a site in the set is diagonal. -/
theorem opMatrix_number {j : V} (hj : j ∈ Z) :
    opMatrix (includeOp (Finset.singleton_subset_iff.2 hj) (siteHom j numberMatrix)) =
      diagonal fun u => ((u ⟨j, hj⟩ : ℕ) : ℂ) := by
  ext u w
  rw [opMatrix_includeOp]
  simp only [opMatrix, siteHom, StarAlgHom.comp_apply, StarAlgHom.coe_coe, StarAlgHom.coe_mk',
    StarAlgEquiv.symm_apply_apply]
  by_cases huw : u = w
  · subst huw
    rw [if_pos fun _ _ => rfl, diagonal_apply_eq]
    show numberMatrix (u ⟨j, hj⟩) (u ⟨j, hj⟩) = _
    generalize u ⟨j, hj⟩ = x
    fin_cases x <;> simp [numberMatrix]
  · rw [diagonal_apply_ne _ huw]
    split_ifs with hout
    · show numberMatrix (u ⟨j, hj⟩) (w ⟨j, hj⟩) = 0
      have hne : u ⟨j, hj⟩ ≠ w ⟨j, hj⟩ := fun h => huw (funext fun i => by
        by_cases hi : (i : V) = j
        · rw [show i = ⟨j, hj⟩ from Subtype.ext hi, h]
        · exact hout i (by simpa using hi))
      revert hne
      generalize u ⟨j, hj⟩ = x
      generalize w ⟨j, hj⟩ = y
      fin_cases x <;> fin_cases y <;> simp [numberMatrix]
    · rfl

/-- The total number commutes with the projection. -/
theorem commute_total :
    Commute (∑ j : Z, includeOp (Finset.singleton_subset_iff.2 j.2) (siteHom (j : V) numberMatrix))
      (uniform Z) := by
  set N : (∀ _ : Z, Fin 2) → ℂ := fun u => ∑ j : Z, ((u j : ℕ) : ℂ) with hN
  have hm : opMatrix (∑ j : Z, includeOp (Finset.singleton_subset_iff.2 j.2)
      (siteHom (j : V) numberMatrix)) = diagonal N := by
    rw [show opMatrix (∑ j : Z, includeOp (Finset.singleton_subset_iff.2 j.2)
        (siteHom (j : V) numberMatrix)) = ∑ j : Z, opMatrix (includeOp
          (Finset.singleton_subset_iff.2 j.2) (siteHom (j : V) numberMatrix)) from map_sum _ _ _,
      Finset.sum_congr rfl fun j _ => opMatrix_number j.2]
    ext u w
    simp [Matrix.sum_apply, diagonal_apply, hN]
  have hv : diagonal N *ᵥ oneExcitation (fun _ : Z => (1 : ℂ)) = oneExcitation fun _ => 1 := by
    rw [diagonal_mulVec_oneExcitation]
    congr 1
    funext s
    simp [hN, excited, apply_ite]
  have hv' : oneExcitation (fun _ : Z => (1 : ℂ)) ᵥ* diagonal N = oneExcitation fun _ => 1 := by
    rw [← mulVec_transpose, diagonal_transpose, hv]
  refine opMatrix_injective ?_
  rw [opMatrix_mul, opMatrix_mul, hm,
    show opMatrix (uniform Z) = uniformMatrix Z from StarAlgEquiv.symm_apply_apply _ _,
    uniformMatrix, mul_smul_comm, smul_mul_assoc, mul_vecMulVec, vecMulVec_mul, hv, hv']

variable {A : Type} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- On the volume `Z` the functional `ψ` is the vector state of the superposition of one excitation
with amplitudes `f`. -/
def IsSuperposition (ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (Z : Finset V)
    (f : V → ℂ) (ψ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ x : VolumeOp (fun _ => 2) Z, ψ (ι Z x) =
    star (oneExcitation fun s : Z => f s) ⬝ᵥ (opMatrix x *ᵥ oneExcitation fun s : Z => f s)

/-- The norm of the vector. -/
theorem star_oneExcitation_dotProduct (f : V → ℂ) :
    star (oneExcitation fun s : Z => f s) ⬝ᵥ oneExcitation (fun s : Z => f s) =
      ∑ s ∈ Z, star (f s) * f s := by
  rw [star_oneExcitation, dotProduct_oneExcitation, ← Finset.sum_coe_sort Z]
  simp only [oneExcitation_excited, Pi.star_apply]

/-- Unit vectors have states. -/
theorem exists_isSuperposition (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (Z : Finset V) {f : V → ℂ}
    (hf : ∑ s ∈ Z, star (f s) * f s = 1) :
    ∃ ψ : A →ₗ[ℂ] ℂ, IsState ψ ∧ IsSuperposition ι Z f ψ := by
  set φ := oneExcitation fun s : Z => f s with hφ
  have hnorm : star φ ⬝ᵥ φ = 1 := by rw [hφ, star_oneExcitation_dotProduct, hf]
  set p : VolumeOp (fun _ => 2) Z := Matrix.toEuclideanCLM (𝕜 := ℂ) (vecMulVec φ (star φ)) with hp
  have hpp : IsStarProjection p := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, hp, ← map_mul, vecMulVec_mul_vecMulVec, hnorm, one_smul]
    · rw [IsSelfAdjoint, hp, ← map_star, Matrix.star_eq_conjTranspose, conjTranspose_vecMulVec,
        star_star]
  have hne : p ≠ 0 := fun h => by
    have h' : vecMulVec φ (star φ) = 0 := (map_eq_zero_iff _
      (EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)))).1 h
    have := congrArg (fun M => star φ ⬝ᵥ (M *ᵥ φ)) h'
    simp [vecMulVec_mulVec, hnorm] at this
  obtain ⟨ψ, hψ, hψp⟩ := exists_isState_apply_eq_one (hpp.map (ι Z))
    fun h => hne ((map_eq_zero_iff _ (hι.injective Z)).1 h)
  refine ⟨ψ, hψ, fun x => ?_⟩
  rw [← (hψ.apply_compress (hpp.map (ι Z)) hψp (ι Z x)).1,
    ← (hψ.apply_compress (hpp.map (ι Z)) hψp (ι Z p * ι Z x)).2]
  rw [← map_mul, ← map_mul, show p * x * p = (star φ ⬝ᵥ (opMatrix x *ᵥ φ)) • p by
    refine opMatrix_injective ?_
    simp only [opMatrix, map_mul, map_smul, hp, StarAlgEquiv.symm_apply_apply]
    rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, dotProduct_mulVec]
    exact vecMulVec_smul _ _ _, map_smul, map_smul, hψp, smul_eq_mul, mul_one]

variable {f : V → ℂ} {ψ : A →ₗ[ℂ] ℂ} (h : IsSuperposition ι Z f ψ)
include h

/-- Orthogonal to the uniform superposition the projection has the value zero. -/
theorem IsSuperposition.apply_uniform (h0 : ∑ s ∈ Z, f s = 0) : ψ (ι Z (uniform Z)) = 0 := by
  rw [h, show opMatrix (uniform Z) = _ from StarAlgEquiv.symm_apply_apply _ _, uniformMatrix,
    smul_mulVec, vecMulVec_mulVec, dotProduct_oneExcitation]
  simp only [oneExcitation_excited, one_mul]
  rw [Finset.sum_coe_sort Z f, h0]
  simp

/-- The values around the projection of two excitation numbers. -/
theorem IsSuperposition.apply_number_mul_number (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {j k : V}
    (hj : j ∈ Z) (hk : k ∈ Z) :
    ψ (ι {j} (siteHom j numberMatrix) * ι Z (uniform Z) * ι {k} (siteHom k numberMatrix)) =
      3⁻¹ * (star (f j) * f k) := by
  have hd : ∀ {i : V} (hi : i ∈ Z) (g : V → ℂ),
      ∑ s : Z, ((excited s ⟨i, hi⟩ : ℕ) : ℂ) * g s = g i := fun {i} hi g => by
    rw [Finset.sum_eq_single ⟨i, hi⟩ (fun s _ hs => by simp [excited, hs.symm]) (by simp)]
    simp [excited]
  rw [← hι.apply_includeOp (Finset.singleton_subset_iff.2 hj) (siteHom j numberMatrix),
    ← hι.apply_includeOp (Finset.singleton_subset_iff.2 hk) (siteHom k numberMatrix),
    ← map_mul, ← map_mul, h]
  rw [opMatrix_mul, opMatrix_mul, opMatrix_number hj, opMatrix_number hk,
    show opMatrix (uniform Z) = _ from StarAlgEquiv.symm_apply_apply _ _, uniformMatrix,
    ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, vecMulVec_mulVec,
    mulVec_smul, op_smul_eq_smul, dotProduct_smul, dotProduct_smul,
    diagonal_mulVec_oneExcitation, diagonal_mulVec_oneExcitation, star_oneExcitation,
    dotProduct_oneExcitation, dotProduct_oneExcitation]
  simp only [oneExcitation_excited, smul_eq_mul, one_mul, mul_one, Pi.star_apply]
  rw [hd hk f, Finset.sum_congr rfl fun s _ => mul_comm _ _, hd hj fun s => star (f s)]
  ring

/-- The averaged currents of two sites respond by the imaginary part of the product of their
amplitudes, whatever the energy. -/
theorem IsSuperposition.response_eq (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (h3 : Z.card = 3)
    (hψ : IsState ψ) (h0 : ∑ s ∈ Z, f s = 0) {E : ℝ} (hE : 0 < E) {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hτ : ∀ (t : ℝ) (X : Finset V) (a : VolumeOp (fun _ => 2) X),
      Tendsto (fun Λ => NormedSpace.exp ((Complex.I * t) • ι Λ (volumeHamiltonian
          (SingleTerm.interaction Z ((E : ℂ) • uniform Z)) Λ)) * ι X a *
        NormedSpace.exp (-((Complex.I * t) • ι Λ (volumeHamiltonian
          (SingleTerm.interaction Z ((E : ℂ) • uniform Z)) Λ)))) atTop (𝓝 (τ t (ι X a))))
    {W : ℝ → ℝ} (hW : Integrable W) (htr : ∀ ω : ℝ, E ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω) {K : V → A}
    (hK : ∀ i, K i = ∫ t, (W t : ℂ) • τ t (Complex.I •
      (ι Z ((E : ℂ) • uniform Z) * ι {i} (siteHom i numberMatrix) -
        ι {i} (siteHom i numberMatrix) * ι Z ((E : ℂ) • uniform Z)))) {j k : V} (hj : j ∈ Z)
    (hk : k ∈ Z) :
    Complex.I * ψ (K j * K k - K k * K j) = ((-(2 / 3) * (star (f j) * f k).im : ℝ) : ℂ) := by
  have hP := isStarProjection_uniform h3
  have hK' : ∀ i ∈ Z, K i = -(ι Z (uniform Z) * ι {i} (siteHom i numberMatrix) +
      ι {i} (siteHom i numberMatrix) * ι Z (uniform Z) - (2 : ℂ) • (ι Z (uniform Z) *
        ι {i} (siteHom i numberMatrix) * ι Z (uniform Z))) := fun i hi => by
    rw [hK, ← hι.apply_includeOp (Finset.singleton_subset_iff.2 hi) (siteHom i numberMatrix)]
    exact SingleTerm.integral_current_smul hι hP hE hτ hW htr _
  rw [hK' j hj, hK' k hk, SingleTerm.apply_commutator_parts hP hψ (h.apply_uniform h0),
    h.apply_number_mul_number hι hj hk, h.apply_number_mul_number hι hk hj]
  apply Complex.ext <;> simp <;> ring

/-- Taking the excitation away leads to another vector of energy zero. -/
theorem IsSuperposition.exists_annihilation (hf : ∑ s ∈ Z, star (f s) * f s = 1) :
    ∃ a : VolumeOp (fun _ => 2) Z, ψ (ι Z a) = 0 ∧ ψ (star (ι Z a) * ι Z a) = 1 ∧
      uniform Z * a = 0 := by
  set φ := oneExcitation fun s : Z => f s with hφ
  have hnorm : star φ ⬝ᵥ φ = 1 := by rw [hφ, star_oneExcitation_dotProduct, hf]
  set o : (∀ _ : Z, Fin 2) → ℂ := Pi.single (fun _ => 0) 1 with ho
  have hov : ∀ g : Z → ℂ, oneExcitation g ⬝ᵥ o = 0 := fun g => by
    rw [dotProduct_oneExcitation]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [ho, Pi.single_eq_of_ne fun h => ?_, mul_zero]
    simpa [excited] using congrFun h s
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (vecMulVec o (star φ)), ?_, ?_, ?_⟩
  · rw [h, opMatrix, StarAlgEquiv.symm_apply_apply, vecMulVec_mulVec, hnorm, star_oneExcitation]
    simp [hov]
  · rw [← map_star, ← map_mul, h, opMatrix_mul, opMatrix_star, opMatrix_toEuclideanCLM,
      conjTranspose_vecMulVec, star_star]
    have hoo : star o ⬝ᵥ o = 1 := by simp [ho]
    rw [vecMulVec_mul_vecMulVec, hoo, one_smul, vecMulVec_mulVec, hnorm]
    simp [← hφ, hnorm]
  · refine opMatrix_injective ?_
    simp only [opMatrix, map_mul, map_zero, StarAlgEquiv.symm_apply_apply]
    rw [show (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (uniform Z) = _ from
      StarAlgEquiv.symm_apply_apply _ _, uniformMatrix, smul_mul_assoc, vecMulVec_mul_vecMulVec, hov]
    simp

omit h in
/-- **The model.** The projection on the uniform superposition of one excitation over three sites,
times an energy `E`, has a dynamics on some quasi-local algebra and conserves the number of
excitations.  The superpositions orthogonal to it are ground states in which the square of the
energy is `E` times the energy. -/
theorem exists_model (h3 : Z.card = 3) {E : ℝ} (hE : 0 < E) (h0 : ∑ s ∈ Z, f s = 0)
    (hf : ∑ s ∈ Z, star (f s) * f s = 1) : ∃ (A : Type) (_ : CStarAlgebra A)
      (ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (τ : ℝ → (A ≃⋆ₐ[ℂ] A))
      (ψ : A →ₗ[ℂ] ℂ), IsQuasiLocalAlgebra (fun _ => 2) ι ∧ IsSuperposition ι Z f ψ ∧
        IsGroundState ι (SingleTerm.interaction Z ((E : ℂ) • uniform Z)) ψ ∧
        (∀ (s t : ℝ) (a : A), τ (s + t) a = τ s (τ t a)) ∧ (∀ a : A, Continuous fun t => τ t a) ∧
        (∀ (t : ℝ) (X : Finset V) (a : VolumeOp (fun _ => 2) X),
          Tendsto (fun Λ => NormedSpace.exp ((Complex.I * t) • ι Λ (volumeHamiltonian
              (SingleTerm.interaction Z ((E : ℂ) • uniform Z)) Λ)) * ι X a *
            NormedSpace.exp (-((Complex.I * t) • ι Λ (volumeHamiltonian
              (SingleTerm.interaction Z ((E : ℂ) • uniform Z)) Λ)))) atTop (𝓝 (τ t (ι X a)))) ∧
        (∀ (X : Finset V) (a : VolumeOp (fun _ => 2) X) (b : A),
          Tendsto (fun Λ => ι Λ (volumeHamiltonian
              (SingleTerm.interaction Z ((E : ℂ) • uniform Z)) Λ) * ι X a - ι X a *
            ι Λ (volumeHamiltonian (SingleTerm.interaction Z ((E : ℂ) • uniform Z)) Λ))
            atTop (𝓝 b) → (ψ (star b * b)).re = E * (ψ (star (ι X a) * b)).re) ∧
        ∀ X : Finset V, Commute (∑ j ∈ X, ι {j} (siteHom j numberMatrix))
          (ι X (SingleTerm.interaction Z ((E : ℂ) • uniform Z) X)) := by
  obtain ⟨A, _, ι, hι⟩ := exists_isQuasiLocalAlgebra (V := V) (fun _ => 2) fun _ => one_le_two
  have hP := isStarProjection_uniform h3
  obtain ⟨ψ, hs, hψ⟩ := exists_isSuperposition hι Z hf
  have h0' := hψ.apply_uniform h0
  obtain ⟨τ, hadd, hcont, htend⟩ := SingleTerm.exists_evolution_smul hι hP E
  refine ⟨A, _, ι, τ, ψ, hι, hψ, SingleTerm.isGroundState_smul hι hP hs h0' hE, hadd, hcont, htend,
    fun X a b hb => ?_, fun X => ?_⟩
  · rw [tendsto_nhds_unique hb (SingleTerm.tendsto_commutator hι X a), map_smul (ι Z),
      smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_smul_comm, map_smul, star_smul,
      smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
      SingleTerm.apply_star_mul_commutator hP hs h0',
      SingleTerm.apply_star_commutator_mul hP hs h0']
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]
  · rcases eq_or_ne X Z with rfl | hX
    · have hN : ∑ j ∈ X, ι {j} (siteHom j numberMatrix) = ι X (∑ j : X,
          includeOp (Finset.singleton_subset_iff.2 j.2) (siteHom (j : V) numberMatrix)) := by
        rw [map_sum, ← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun j _ => (hι.apply_includeOp _ _).symm
      rw [SingleTerm.interaction_self, map_smul (ι X), hN]
      exact (commute_total.map (ι X)).smul_right _
    · rw [SingleTerm.interaction_of_ne hX, map_zero]
      exact Commute.zero_right _

end ThreeSites

end FurtherTheory
