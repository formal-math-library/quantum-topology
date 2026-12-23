/-
The change of exponents of a diagonal exchange is the monomial part of a mutation.
-/
import Canon.Lemmas.Links2.QuantumCluster.Lattice
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.FlipMap

/-!
# The change of exponents of a diagonal exchange

Let the diagonal `i` of a square with the sides `j, k, l, m` be exchanged.  The proofs change the
exponents of the monomials of the edges by `Canon.TriangleGluing.exchangeExponent`, which takes `i`
to `-i` and adds `i` to the sides `k` and `m`.  This is the official monomial part of a mutation in
the direction `i`, after renaming the edges, exactly when the positive entries of the exchange
matrix at `i` count the sides `k` and `m`.  The exchange matrix of the triangulation is such a
matrix if `k` and `m` are not glued to `j` or `l`.

## Main results

* `Published2.Links.TriangleGluing.exchangeExponent_eq_iff`: the exchange matrices with this
  monomial part.
* `Published2.Links.TriangleGluing.exchangeExponent_eq`: one of them, for all sides.
* `Published2.Links.TriangleGluing.exchangeExponent_eq_of_isSquare`: that of the triangulation.
-/

open Canon.TriangleGluing (exchangeExponent exchangeShift)
open Published2.QuantumCluster (monomialMap mutatedBasis)

namespace Published2.Links.TriangleGluing

variable {E E' F : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] (e : E' ≃ E)
  {i j k l m : E}

omit [Fintype E'] in
/-- The change of exponents of an exchange is the official monomial part of the mutation for the
exchange matrix `ε` exactly when the positive part of the entry `ε h i` is the number of times that
the edge `h` is one of the sides `k` and `m`. -/
theorem exchangeExponent_eq_iff (hk : k ≠ i) (hm : m ≠ i) {ε : Matrix E E ℤ} :
    (∀ a, exchangeExponent e i k m a = monomialMap ℤ ε i (a ∘ e.symm)) ↔
      ∀ h ≠ i, max (ε h i) 0 = (if k = h then 1 else 0) + if m = h then 1 else 0 := by
  have : Fintype E' := Fintype.ofEquiv E e.symm
  have key : ∀ h, exchangeExponent e i k m (Pi.single (e.symm h) 1) =
      monomialMap ℤ ε i (Pi.single (e.symm h) 1 ∘ e.symm) ↔
        (h ≠ i → max (ε h i) 0 = (if k = h then 1 else 0) + if m = h then 1 else 0) := fun h => by
    have hs : Pi.single (M := fun _ => ℤ) (e.symm h) 1 ∘ e.symm = Pi.single h 1 :=
      funext fun y => by simp [Pi.single_apply]
    rw [Canon.TriangleGluing.exchangeExponent_single, hs, QuantumCluster.monomialMap_single]
    rcases eq_or_ne h i with rfl | hi
    · rw [mutatedBasis, if_pos rfl, show exchangeShift h k m h = -2 by simp [exchangeShift, hk, hm],
        ← Pi.single_add, ← Pi.single_neg]
      simp
    · rw [mutatedBasis, if_neg hi, add_right_inj, ← Pi.single_smul, Pi.single_inj, smul_eq_mul,
        mul_one]
      simp [exchangeShift, hi, hi.symm, eq_comm]
  refine ⟨fun H h => (key h).1 (H _), fun H a => ?_⟩
  let A : (E' → ℤ) →ₗ[ℤ] E → ℤ := (exchangeExponent e i k m).toIntLinearMap
  let B : (E' → ℤ) →ₗ[ℤ] E → ℤ := monomialMap ℤ ε i ∘ₗ LinearMap.funLeft ℤ ℤ e.symm
  refine LinearMap.congr_fun (f := A) (g := B) (LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_) a
  have := (key (e x)).2 (H _)
  rwa [e.symm_apply_apply] at this

omit [Fintype E'] in
/-- The change of exponents of an exchange is the official monomial part of the mutation for the
matrix that counts how often an edge is one of the sides `k` and `m`. -/
theorem exchangeExponent_eq (hk : k ≠ i) (hm : m ≠ i) (a : E' → ℤ) :
    exchangeExponent e i k m a = monomialMap ℤ
      (Matrix.of fun h _ => (if k = h then 1 else 0) + if m = h then 1 else 0) i (a ∘ e.symm) :=
  (exchangeExponent_eq_iff e hk hm).2 (fun h _ => max_eq_left <| by
    rw [Matrix.of_apply]
    split_ifs <;> norm_num) a

omit [Fintype E'] in
/-- In a triangulation in which the sides `k` and `m` of the square around `i` are not glued to the
sides `j` and `l`, the change of exponents of the exchange of `i` is the official monomial part of
the mutation for the exchange matrix of the triangulation, its transposed adjacency matrix. -/
theorem exchangeExponent_eq_of_isSquare [Fintype F] {G : Canon.TriangleGluing E F}
    (hG : G.IsSquare i j k l m) (hjk : j ≠ k) (hjm : j ≠ m) (hlk : l ≠ k) (hlm : l ≠ m)
    (a : E' → ℤ) :
    exchangeExponent e i k m a = monomialMap ℤ G.skewAdjacency.transpose i (a ∘ e.symm) := by
  obtain ⟨-, hk, -, hm⟩ := Canon.TriangleGluing.side_ne_of_square hG
  refine (exchangeExponent_eq_iff e hk hm).2 (fun h _ => ?_) a
  rw [Matrix.transpose_apply, Canon.TriangleGluing.skewAdjacency_row_of_square hG]
  split_ifs <;> simp_all

end Published2.Links.TriangleGluing
