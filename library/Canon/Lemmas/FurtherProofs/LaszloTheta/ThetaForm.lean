/-
What the free fermions give: forms on the vacuum module with determinants for values.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Words
import Canon.Lemmas.FurtherProofs.LaszloTheta.Basic

/-!
# Determinants as vacua

The `r × N` matrices over the Laurent series carry the loops of `SL(N)`, which multiply the rows.
A subspace `W` of the vectors of `r` Laurent series complementary to those of power series gives a
form of level `r`, whose value at the orbit vector of a word `w` is the determinant of the
projection along `W` of the lattice `w` of the matrices of power series.

## Main definitions

* `LaszloTheta.columnsIn`, `LaszloTheta.rowsMul`.
* `LaszloTheta.IsThetaForm`: the forms of all subspaces `W`.
-/

noncomputable section

open QuantumRep.SUn LaszloLoops

namespace LaszloTheta

variable {N r : ℕ}

/-- The `r × N` matrices over the Laurent series whose columns lie in `W`. -/
def columnsIn (N : ℕ) (W : Submodule ℂ (Fin r → LaurentSeries ℂ)) :
    Submodule ℂ (Fin r × Fin N → LaurentSeries ℂ) where
  carrier := {x | ∀ j, (fun l => x (l, j)) ∈ W}
  zero_mem' _ := W.zero_mem
  add_mem' hx hy j := W.add_mem (hx j) (hy j)
  smul_mem' c _ hx j := W.smul_mem c (hx j)

/-- The rows of an `r × N` matrix multiplied by a matrix over the Laurent series. -/
def rowsMul (r : ℕ) (G : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    (Fin r × Fin N → LaurentSeries ℂ) →ₗ[ℂ] Fin r × Fin N → LaurentSeries ℂ where
  toFun x p := ∑ j, G p.2 j * x (p.1, j)
  map_add' x y := funext fun p => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := funext fun p => by
    rw [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_left_comm]

/-- The forms `Φ W` of level `r` are vacua when `W` is stable under the functions regular off the
marked point.  Each word `w` has a frame `u` of its lattice modulo the matrices of series without
terms below a degree, not depending on `W`, and the value of `Φ W` at the orbit vector of `w` is the
determinant of the coefficients of the components of the frame along `W`. -/
structure IsThetaForm (hN : 2 ≤ N) (r : ℕ)
    (Φ : Submodule ℂ (Fin r → LaurentSeries ℂ) → Module.Dual ℂ (vacuumModule hN r)) : Prop where
  mem_vacuaFibre : ∀ {W : Submodule ℂ (Fin r → LaurentSeries ℂ)},
    IsCompl W (regularSeries (Fin r) 0) →
    ∀ {g : ℕ} {h : FlatConnection.SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ},
    (∀ (f : ℂ → ℂ) (c : LaurentSeries ℂ), IsRegularOffOrbit h f →
      c.IsExpansionAtZero (fun s => f (Complex.I + s)) → ∀ x ∈ W, c • x ∈ W) →
    Φ W ∈ vacuaFibre hN r h
  exists_frame : ∀ w : List (RootFactor N), ∃ (n : ℕ)
    (u : Fin n × Fin r × Fin N → Fin r × Fin N → LaurentSeries ℂ),
    (∀ x, rowsMul r (seriesMatrix (w.map monomialFactor))⁻¹.1 x ∈ regularSeries _ 0 ↔
      ∃ t : Fin n × Fin r × Fin N → ℂ, x - ∑ k, t k • u k ∈ regularSeries _ n) ∧
    (∀ t : Fin n × Fin r × Fin N → ℂ, ∑ k, t k • u k ∈ regularSeries _ n → t = 0) ∧
    ∀ W : Submodule ℂ (Fin r → LaurentSeries ℂ), IsCompl W (regularSeries (Fin r) 0) →
      ∀ y : Fin n × Fin r × Fin N → Fin r × Fin N → LaurentSeries ℂ,
        (∀ k, y k ∈ regularSeries _ 0) → (∀ k, u k - y k ∈ columnsIn N W) →
        Φ W (loopOrbitVector hN r w) =
          (Matrix.of fun k l : Fin n × Fin r × Fin N => (y k l.2).coeff l.1).det

end LaszloTheta

end
