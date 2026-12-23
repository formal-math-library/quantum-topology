/-
The quantum Yang–Baxter equation of the standard matrices of types B, C and D.
-/
import Canon.Lemmas.BMW.VectorDatum
import Canon.Lemmas.Hopf.FRT.ClassicalBridge
import Canon.Lemmas.Hopf.FRT.QuantumEquation

/-!
# The standard matrices of types `B`, `C`, `D` solve the quantum Yang–Baxter equation

The standard matrix of the series is the gauged vector braiding read with the flip. The gauge is
diagonal, so the braid relation of the braiding data gives the quantum Yang–Baxter equation.

## Main results

* `ClassicalSeries.exists_isVector`: the braiding data of the series.
* `ClassicalSeries.isQYBE_rMatrix_of_ne_A`, `ClassicalSeries.isQuantumYangBaxter_rMatrix_of_ne_A`.
-/

open Bialgebra.FRT

universe u

namespace ClassicalSeries

variable {k : Type u} [Field k] {S : ClassicalSeries} (hS : S ≠ A) {n : ℕ} {t : kˣ}
include hS

/-- The braiding data of the vector representation of the series. -/
theorem exists_isVector (hq : (t ^ S.scale) ^ 2 ≠ 1) :
    ∃ d : BMW.Datum k k (Fin (S.dim n)),
      BMW.IsVector S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) d := by
  have h0 : ((t ^ S.scale : kˣ) : k) ≠ 0 := Units.ne_zero _
  have hz : ((t ^ S.scale : kˣ) : k) ^ 2 - 1 ≠ 0 := fun h => hq <| by
    refine Units.ext ?_
    simpa [sub_eq_zero] using h
  rcases S with _ | (_ | _) | _
  · exact absurd rfl hS
  · exact ⟨_, BMW.orthDatum_isVector k _ h0 hz _⟩
  · exact ⟨_, BMW.orthDatum_isVector k _ h0 hz _⟩
  · exact ⟨_, BMW.sympDatum_isVector k _ h0 hz n⟩

/-- The standard matrix of types `B`, `C`, `D` solves the quantum Yang–Baxter equation in
coordinates. -/
theorem isQYBE_rMatrix_of_ne_A (hq : (t ^ S.scale) ^ 2 ≠ 1) : IsQYBE (S.rMatrix n t) := by
  obtain ⟨d, hd⟩ := exists_isVector (n := n) hS hq
  intro i j c m p e
  have hg := S.gauge_ne_zero n t
  let g := S.gauge n t
  have hX : ∀ x y a b : Fin (S.dim n), S.rMatrix n t (x, y) (a, b) =
      g x * g y * d.X y x a b / (g a * g b) := fun x y a b => by
    rw [rMatrix_eq_gauge hS, hd.X_eq]
  let G : k := g i * g j * g c / (g m * g p * g e)
  have e₁ : ∀ a b r : Fin (S.dim n),
      S.rMatrix n t (i, j) (a, b) * S.rMatrix n t (a, c) (m, r) * S.rMatrix n t (b, r) (p, e) =
        G * (d.X j i a b * d.X c a m r * d.X r b p e) := fun a b r => by
    simp only [hX, G]
    field_simp [g, hg]
  have e₂ : ∀ a b r : Fin (S.dim n),
      S.rMatrix n t (j, c) (b, r) * S.rMatrix n t (i, r) (a, e) * S.rMatrix n t (a, b) (m, p) =
        G * (d.X c j b r * d.X r i a e * d.X b a m p) := fun a b r => by
    simp only [hX, G]
    field_simp [g, hg]
  simp only [e₁, e₂, ← Finset.mul_sum]
  congr 1
  calc ∑ a, ∑ b, ∑ r, d.X j i a b * d.X c a m r * d.X r b p e
      = ∑ r, ∑ a, ∑ b, d.X j i a b * d.X c a m r * d.X r b p e := by
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ b, ∑ r, ∑ a, d.X c j b r * d.X r i a e * d.X b a m p := (d.ybe c j i m p e).symm
    _ = ∑ a, ∑ b, ∑ r, d.X c j b r * d.X r i a e * d.X b a m p := by
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- The operator of the standard matrix of types `B`, `C`, `D` solves the quantum Yang–Baxter
equation. -/
theorem isQuantumYangBaxter_rMatrix_of_ne_A (hq : (t ^ S.scale) ^ 2 ≠ 1) :
    IsQuantumYangBaxter (Matrix.toLin
      ((Pi.basisFun k (Fin (S.dim n))).tensorProduct (Pi.basisFun k (Fin (S.dim n))))
      ((Pi.basisFun k (Fin (S.dim n))).tensorProduct (Pi.basisFun k (Fin (S.dim n))))
      (S.rMatrix n t)) :=
  (isQYBE_rMatrix_of_ne_A hS hq).isQuantumYangBaxter _

end ClassicalSeries
