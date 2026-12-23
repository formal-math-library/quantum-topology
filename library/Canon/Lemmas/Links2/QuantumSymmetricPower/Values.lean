/-
The generators on the quantum symmetric powers of the vector representation.
-/
import Canon.Published2.QuantumSymmetricPower

/-!
# The generators on the quantum symmetric powers

* `rep_E`, `rep_F`, `rep_K`: the generators of `U_q(gl_N)` are exchange operators and the torus.
* `slRep_E`, `slRep_F`, `slRep_K`: the same for `U_q(sl_N)`.
-/

namespace Published2.QuantumSymmetricPower

open QuantumGroup

variable {k : Type*} [Field k] (q : kˣ) (N n : ℕ) (hq : q ^ 2 ≠ 1)

/-- `E_i` exchanges `x_(i+1)` for `x_i`. -/
theorem rep_E (i : Fin (N - 1)) : rep q N n hq (Uq.E k q (glLattice N) i) =
    exchange q ⟨i, by have := i.isLt; omega⟩ ⟨i + 1, by have := i.isLt; omega⟩ := by
  rw [rep, Uq.lift_E]

/-- `F_i` exchanges `x_i` for `x_(i+1)`. -/
theorem rep_F (i : Fin (N - 1)) : rep q N n hq (Uq.F k q (glLattice N) i) =
    exchange q ⟨i + 1, by have := i.isLt; omega⟩ ⟨i, by have := i.isLt; omega⟩ := by
  rw [rep, Uq.lift_F]

/-- `K_μ` acts by the torus. -/
theorem rep_K (μ : Fin N → ℤ) : rep q N n hq (Uq.K k q (glLattice N) μ) = torus q μ := by
  rw [rep, Uq.lift_K]

/-- `E_i` of `U_q(sl_N)` exchanges `x_(i+1)` for `x_i`. -/
theorem slRep_E (i : Fin (N - 1)) :
    slRep q N n hq (Uq.E k q (RootDatum.rootLattice (glCartan N)) i) =
      exchange q ⟨i, by have := i.isLt; omega⟩ ⟨i + 1, by have := i.isLt; omega⟩ := by
  rw [slRep, AlgHom.comp_apply, Uq.mapLattice_E, rep_E]

/-- `F_i` of `U_q(sl_N)` exchanges `x_i` for `x_(i+1)`. -/
theorem slRep_F (i : Fin (N - 1)) :
    slRep q N n hq (Uq.F k q (RootDatum.rootLattice (glCartan N)) i) =
      exchange q ⟨i + 1, by have := i.isLt; omega⟩ ⟨i, by have := i.isLt; omega⟩ := by
  rw [slRep, AlgHom.comp_apply, Uq.mapLattice_F, rep_F]

/-- `K_i` of `U_q(sl_N)` acts by the torus at `e_i - e_(i+1)`. -/
theorem slRep_K (i : Fin (N - 1)) :
    slRep q N n hq (Uq.K k q (RootDatum.rootLattice (glCartan N)) (Finsupp.single i 1)) =
      torus q (Pi.single ⟨i, by have := i.isLt; omega⟩ 1 -
        Pi.single ⟨i + 1, by have := i.isLt; omega⟩ 1) := by
  rw [slRep, AlgHom.comp_apply, Uq.mapLattice_K, rep_K, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply, one_zsmul]
  rfl

end Published2.QuantumSymmetricPower
