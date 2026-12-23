import Canon.Honeycomb.Model
import Canon.Lemmas.Quantum.ProductOperator
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Perturbation theory of the honeycomb model about the `z`-links

Lemmas on the operators of `Canon.Honeycomb.Model`: the action of the embedding `Υ`, of its adjoint
and of the Green function `G₀′(E)` on the basis vectors, and the action of the plaquette operator
on the ground states of the main part of the Hamiltonian.
-/

namespace Honeycomb

open Quantum

variable (L : ℕ) [NeZero L]

/-! ## Basis vectors -/

/-- The bit string of the spins of the honeycomb model made from a bit string `m` of the effective
spins: the bit `m j` at the lower end of each `z`-link `j` and, at its upper end, the same bit if
`J_z > 0` and the opposite bit otherwise. -/
noncomputable def doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2) :
    (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2 :=
  fun e => if 0 < Jz ∨ e.2 = 0 then m e.1 else m e.1 + 1

/-- The embedding sends the basis vector of a bit string `m` to the basis vector of the bit string
with the bit `m j` at the lower end of each `z`-link `j` and, at its upper end, the same bit if
`J_z > 0` and the opposite bit otherwise. -/
theorem embedding_single (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2) (c : ℂ) :
    embedding L Jz (EuclideanSpace.single m c) = EuclideanSpace.single (doubled L Jz m) c := by
  unfold doubled
  ext s
  simp only [embedding, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    PiLp.ofLp_single, Matrix.mulVec_single, PiLp.single_apply]
  by_cases h : s = fun e : (ZMod L × ZMod (2 * L)) × Fin 2 =>
    if 0 < Jz ∨ e.2 = 0 then m e.1 else m e.1 + 1 <;> simp [h]

/-- The coordinates of the adjoint of the embedding: the coordinate at `m` is the coordinate of
the vector at the image of `m`. -/
theorem adjoint_embedding_apply (Jz : ℝ)
    (v : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2))
    (m : ZMod L × ZMod (2 * L) → ZMod 2) :
    (ContinuousLinearMap.adjoint (embedding L Jz) v).ofLp m = v.ofLp (doubled L Jz m) := by
  have h := ContinuousLinearMap.adjoint_inner_right (embedding L Jz) (EuclideanSpace.single m 1) v
  rw [embedding_single, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at h
  simpa using h

/-- The embedding is an isometry: `Υ† Υ = 1`. -/
theorem adjoint_embedding_comp_embedding (Jz : ℝ) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp (embedding L Jz) = 1 := by
  refine ext_single fun m => ?_
  ext m'
  rw [ContinuousLinearMap.comp_apply, adjoint_embedding_apply, embedding_single,
    one_apply_eq_self, PiLp.single_apply, PiLp.single_apply]
  congr 1
  refine propext ⟨fun h => ?_, fun h => by rw [h]⟩
  funext j
  have hj := congrFun h (j, (0 : Fin 2))
  simpa [doubled] using hj

/-- The Green function at the energy `E` multiplies the basis vector of `s` by `(E - E_s)⁻¹`, or
by `0` if `E_s = E₀`. -/
theorem excitedGreen_single (Jz E : ℝ) (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) (c : ℂ) :
    excitedGreen L Jz E (EuclideanSpace.single s c) =
      EuclideanSpace.single s
        ((if mainEnergy L Jz s = groundEnergy L Jz then (0 : ℂ)
          else ((E - mainEnergy L Jz s : ℝ) : ℂ)⁻¹) * c) := by
  ext y
  rw [excitedGreen, toEuclideanCLM_single_apply, Matrix.diagonal_apply, PiLp.single_apply]
  by_cases h : y = s
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg h, zero_mul]

omit [NeZero L] in
/-- Flipping both ends of the `z`-link `j` in a doubled bit string is flipping the bit `j` and
doubling. -/
theorem doubled_flip (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2) (j : ZMod L × ZMod (2 * L)) :
    doubled L Jz m + Pi.single (j, (0 : Fin 2)) 1 + Pi.single (j, (1 : Fin 2)) 1 =
      doubled L Jz (m + Pi.single j 1) := by
  funext ⟨k, t⟩
  by_cases hk : k = j
  · subst hk
    fin_cases t <;> by_cases hJz : 0 < Jz <;> simp [doubled, hJz]
  · simp [doubled, hk]

/-- `σᶻ` at the lower end of a `z`-link acts on a doubled basis vector as `σᶻ` on the effective
spin. -/
theorem pauliZ_lower_single_doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2)
    (j : ZMod L × ZMod (2 * L)) (c : ℂ) :
    pauliZ (j, (0 : Fin 2)) (EuclideanSpace.single (doubled L Jz m) c) =
      EuclideanSpace.single (doubled L Jz m) ((if m j = 0 then 1 else -1) * c) := by
  rw [pauliZ_single]
  simp [doubled]

/-- `σᶻ` at the upper end of a `z`-link acts on a doubled basis vector as `σᶻ` on the effective
spin if `J_z > 0`, and as its opposite otherwise. -/
theorem pauliZ_upper_single_doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2)
    (j : ZMod L × ZMod (2 * L)) (c : ℂ) :
    pauliZ (j, (1 : Fin 2)) (EuclideanSpace.single (doubled L Jz m) c) =
      EuclideanSpace.single (doubled L Jz m)
        ((if 0 < Jz then 1 else -1) * ((if m j = 0 then 1 else -1) * c)) := by
  rw [pauliZ_single]
  congr 1
  by_cases hJz : 0 < Jz
  · simp [doubled, hJz]
  · rcases bit_eq_zero_or_one (m j) with h | h <;>
      simp [doubled, hJz, h, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- `σˣ` at the lower end and `σʸ` at the upper end of a `z`-link act on a doubled basis vector as
`σʸ` on the effective spin if `J_z > 0`, and as its opposite otherwise. -/
theorem pauliX_lower_pauliY_upper_single_doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2)
    (j : ZMod L × ZMod (2 * L)) (c : ℂ) :
    pauliX (j, (0 : Fin 2)) (pauliY (j, (1 : Fin 2)) (EuclideanSpace.single (doubled L Jz m) c)) =
      EuclideanSpace.single (doubled L Jz (m + Pi.single j 1))
        ((if 0 < Jz then 1 else -1) * ((if m j = 0 then Complex.I else -Complex.I) * c)) := by
  rw [pauliY_single, pauliX_single, add_right_comm, doubled_flip]
  congr 1
  by_cases hJz : 0 < Jz
  · simp [doubled, hJz]
  · rcases bit_eq_zero_or_one (m j) with h | h <;>
      simp [doubled, hJz, h, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- `σˣ` at the upper end and `σʸ` at the lower end of a `z`-link act on a doubled basis vector as
`σʸ` on the effective spin. -/
theorem pauliX_upper_pauliY_lower_single_doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2)
    (j : ZMod L × ZMod (2 * L)) (c : ℂ) :
    pauliX (j, (1 : Fin 2)) (pauliY (j, (0 : Fin 2)) (EuclideanSpace.single (doubled L Jz m) c)) =
      EuclideanSpace.single (doubled L Jz (m + Pi.single j 1))
        ((if m j = 0 then Complex.I else -Complex.I) * c) := by
  rw [pauliY_single, pauliX_single, doubled_flip]
  simp [doubled]

/-- The plaquette operator acts on the ground states of the main part of the Hamiltonian as the
product `σʸ σʸ σᶻ σᶻ` on the effective spins to the left, to the right, above and below the
hexagon: `W_p Υ = Υ σʸ_p σʸ_{p + (1, 0)} σᶻ_{p + (1, 1)} σᶻ_{p - (0, 1)}`, for either sign of
`J_z`. -/
theorem plaquetteOp_comp_embedding (Jz : ℝ) (p : ZMod L × ZMod (2 * L)) :
    (plaquetteOp L p).comp (embedding L Jz) =
      (embedding L Jz).comp
        (pauliY p * pauliY (p + (1, 0)) * pauliZ (p + (1, 1)) * pauliZ (p - (0, 1))) := by
  have hne : p + (1, 1) ≠ p + (1, 0) := by
    intro h
    have : Fact (1 < 2 * L) := ⟨by have := NeZero.pos L; omega⟩
    have h2 : p.2 + 1 = p.2 + 0 := congrArg Prod.snd h
    exact one_ne_zero (add_left_cancel h2)
  refine ext_single fun m => ?_
  unfold plaquetteOp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, embedding_single,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, pauliZ_upper_single_doubled,
    pauliX_upper_pauliY_lower_single_doubled, pauliZ_lower_single_doubled,
    pauliX_lower_pauliY_upper_single_doubled, pauliZ_single, pauliZ_single, pauliY_single,
    pauliY_single, embedding_single]
  have h1 : (m + (Pi.single (p + (1, 0)) 1 : ZMod L × ZMod (2 * L) → ZMod 2)) (p + (1, 1)) =
      m (p + (1, 1)) := by
    rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
  rw [h1]
  congr 1
  by_cases hJz : 0 < Jz
  · simp only [hJz, if_true, one_mul]
    ring
  · simp only [hJz, if_false]
    ring

end Honeycomb
