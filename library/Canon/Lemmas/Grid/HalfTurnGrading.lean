/-
The Maslov and Alexander functions and the signed count of the grid states after a half turn.
-/
import Canon.Lemmas.Grid.HalfTurn
import Canon.Lemmas.Grid.TotalAlexander

/-!
# The gradings after the half turn of a grid diagram

The half turn of a grid diagram `G` about its diagonal (`Grid.Diagram.halfTurn`) carries the grid
state `x` to the grid state `x⁻¹` of the turned diagram.  It is the exchange of the two kinds of
decorations, which changes the sign of the symmetrised Alexander functions and shifts the Maslov
function by the total Alexander function, followed by the reflection in the diagonal, which
keeps both functions.  So, for the component `c` of `G` through the column `a`, with `n_c`
columns, and the component of the turned diagram through the row of the `O` of `a`:

* `A'(x⁻¹) = -A_c(x) - (n_c - 1)` (`Grid.Diagram.halfTurn_alexander_inv`);
* `M'(x⁻¹) = M(x) - 2 ∑ A_c(x) - (n - ℓ)`, where `ℓ` is the number of components
  (`Grid.Diagram.halfTurn_maslov_inv`); the sum of the `A_c(x)` is an integer, so the parity of
  the Maslov function changes by that of `n - ℓ` (`Grid.Diagram.negOnePow_halfTurn_maslov_inv`);
* the signed count `∑ x, (-1) ^ M(x) * t ^ A(x)` of the grid states of the turned diagram is
  therefore that of `G` with every variable inverted, times `(-1) ^ (n - ℓ)` and the monomial
  with the exponents `-(n_c - 1)` (`Grid.Diagram.mapDomain_sum_single_halfTurn`).
-/

/-- The map of group algebras along a map of the exponents carries finite sums to finite
sums. -/
theorem AddMonoidAlgebra.mapDomain_finsetSum {R M N κ : Type*} [Semiring R] (f : M → N)
    (s : Finset κ) (v : κ → AddMonoidAlgebra R M) :
    mapDomain f (∑ i ∈ s, v i) = ∑ i ∈ s, mapDomain f (v i) :=
  map_sum (⟨⟨mapDomain f, mapDomain_zero f⟩, mapDomain_add f⟩ :
    AddMonoidAlgebra R M →+ AddMonoidAlgebra R N) v s

namespace Grid

namespace Diagram

open AddMonoidAlgebra Equiv

variable {n : ℕ}

/-- The components of the turned diagram correspond to those of `G`: the component through the
column `a` of `G` goes to the component through the row of the `O` of `a`. -/
def halfTurnComponent (G : Diagram n) : G.Component ≃ G.halfTurn.Component :=
  Quotient.congr G.O fun a b => by
    have h := G.halfTurn_comp_eq_iff (a := a) (b := b)
    rw [comp_eq_comp_iff, comp_eq_comp_iff] at h
    exact h.symm

/-- The component of the turned diagram that corresponds to the component of `G` through the
column `a`. -/
theorem halfTurnComponent_comp (G : Diagram n) (a : Fin n) :
    G.halfTurnComponent (G.comp a) = G.halfTurn.comp (G.O a) := rfl

/-- **The Alexander function after the half turn.** The half turn changes the sign of the
symmetrised Alexander function `A + (n_c - 1) / 2` of every component `c`, where `n_c` is the
number of `O`s on `c`. -/
theorem halfTurn_alexander_inv (G : Diagram n) (x : Perm (Fin n)) (a : Fin n) :
    G.halfTurn.alexander x⁻¹ (G.halfTurn.comp (G.O a)) =
      -G.alexander x (G.comp a) - ((G.numO (G.comp a) : ℚ) - 1) := by
  set E : Diagram n := ⟨G.X, G.O, fun i => (G.O_ne_X i).symm⟩ with hE
  have h1 := alexander_inv E G.halfTurn rfl rfl x (G.next a)
  have h2 := alexander_of_exchange G E rfl rfl x (G.next a)
  have h3 : E.O (G.next a) = G.O a := G.X_next a
  rw [h3] at h1
  rw [h1, h2, G.comp_next]

/-- **The Maslov function after the half turn**: it changes by twice the sum of the Alexander
functions of the components plus `n - ℓ`, where `ℓ` is the number of components. -/
theorem halfTurn_maslov_inv (G : Diagram n) (x : Perm (Fin n)) :
    G.halfTurn.maslov x⁻¹ =
      G.maslov x - 2 * G.totalAlexander x - ((n : ℤ) - Fintype.card G.Component) := by
  set E : Diagram n := ⟨G.X, G.O, fun i => (G.O_ne_X i).symm⟩ with hE
  have h1 := maslov_inv E G.halfTurn rfl x
  have h2 := maslov_sub_maslov_of_exchange G E rfl x
  rw [← G.totalAlexander_cast x] at h2
  have h3 : G.maslov x - E.maslov x =
      2 * G.totalAlexander x + ((n : ℤ) - Fintype.card G.Component) := by
    exact_mod_cast h2
  rw [h1]
  linarith

/-- The half turn changes the parity of the Maslov function by the parity of `n - ℓ`, the same
for all grid states. -/
theorem negOnePow_halfTurn_maslov_inv (G : Diagram n) (x : Perm (Fin n)) :
    (G.halfTurn.maslov x⁻¹).negOnePow =
      ((n : ℤ) - Fintype.card G.Component).negOnePow * (G.maslov x).negOnePow := by
  rw [halfTurn_maslov_inv, Int.negOnePow_sub, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_comm]
  simp

/-- **The signed count of the grid states after the half turn.** With the components numbered
by columns `start k` of `G` and by the rows of their `O`s in the turned diagram, the signed
count `∑ x, (-1) ^ M(x) * t ^ A(x)` of the grid states of the turned diagram is that of `G`
with every variable inverted, times the sign `(-1) ^ (n - ℓ)` and the monomial with the
exponents `-(n_k - 1)`, where `n_k` is the number of `O`s on the component numbered `k`. -/
theorem mapDomain_sum_single_halfTurn (G : Diagram n) {ι : Type*} (start : ι → Fin n) :
    mapDomain (fun (s : G.halfTurn.Component → ℚ) (k : ι) => s (G.halfTurn.comp (G.O (start k))))
        (∑ x : Perm (Fin n),
          single (G.halfTurn.alexander x) ((G.halfTurn.maslov x).negOnePow : ℤ)) =
      (((n : ℤ) - Fintype.card G.Component).negOnePow : ℤ) •
        (single (fun k : ι => -((G.numO (G.comp (start k)) : ℚ) - 1)) (1 : ℤ) *
          mapDomain (fun v : ι → ℚ => -v)
            (mapDomain (fun (s : G.Component → ℚ) (k : ι) => s (G.comp (start k)))
              (∑ x : Perm (Fin n), single (G.alexander x) ((G.maslov x).negOnePow : ℤ)))) := by
  rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin n))), mapDomain_finsetSum, mapDomain_finsetSum,
    mapDomain_finsetSum, Finset.mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Equiv.inv_apply, mapDomain_single, mapDomain_single, mapDomain_single, single_mul_single,
    smul_single, one_mul, smul_eq_mul, negOnePow_halfTurn_maslov_inv, Units.val_mul]
  congr 1
  funext k
  rw [halfTurn_alexander_inv, Pi.add_apply, Pi.neg_apply]
  ring

end Diagram

end Grid
