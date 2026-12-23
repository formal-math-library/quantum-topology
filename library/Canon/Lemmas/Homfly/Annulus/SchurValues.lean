/-
Closures of the elements of Aiston and Morton in the skein of the annulus.
-/
import Canon.Lemmas.Homfly.Annulus.ClosureHecke
import Canon.Lemmas.Homfly.Annulus.MulClosure
import Canon.Lemmas.Homfly.AnnulusMulLaws
import Canon.Lemmas.Homfly.SchurClosure

/-!
# Closures of the elements of Aiston and Morton

Closing up is a family of traces on the skein algebras of braids that multiplies when a cycle is
added beside a braid, so a multiplicative map that sends `h_k` to the closure of the normalised
element of the row of `k` cells sends every Jacobi–Trudi determinant of `μ` to that of `μ`.

## Main results

* `Homfly.Annulus.exists_map_row`: such a map exists.
* `Homfly.Annulus.map_jacobiTrudi`: its value on the determinants.
-/

namespace Homfly.Annulus

open YoungDiagram

section Ring

variable {R : Type*} [CommRing R] {x : Rˣ} (v : Rˣ) {z : R}

/-- A braid on no strands closes to the empty diagram. -/
theorem closure_one_zero :
    closure x v z 0 1 = ClosedSkein.mk x v z (ClosedLink.empty region) := by
  rw [← map_one (SkeinAlgebra.ofBraid ((x⁻¹ : Rˣ) : R) z), closure_ofBraid, braidClosure_zero]

/-- The closure is a trace on braids. -/
theorem closure_ofBraid_mul_comm (n : ℕ) (α β : Braid.BraidGroup n) :
    closure x v z n (SkeinAlgebra.ofBraid _ _ (α * β)) =
      closure x v z n (SkeinAlgebra.ofBraid _ _ (β * α)) := by
  rw [closure_ofBraid, closure_ofBraid, braidClosure_mul_comm]

/-- A cycle beside a braid multiplies its closure by the closure of the cycle. -/
theorem closure_cast_mul_cycle (p m : ℕ) (hp : p ≤ m) (β : Braid.BraidGroup p) :
    closure x v z (m + 1) (SkeinAlgebra.ofBraid _ _
        (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β * SkeinAlgebra.cycleBraid m p)) =
      mul x v z (closure x v z p (SkeinAlgebra.ofBraid _ _ β))
        ((fun j : ℕ => braidClosure x v z
          ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod) (m - p)) := by
  rw [closure_ofBraid, closure_ofBraid]
  exact braidClosure_cast_mul_cycle x v z p m hp β

end Ring

variable {K : Type*} [Field K] {x s : Kˣ} (v : Kˣ) {z : K}

variable [CharZero K]

/-- **A multiplicative map that sends `h_k` to the closure of the normalised element of the row of
`k` cells exists.** -/
theorem exists_map_row (hs : Transcendental ℤ (s : K))
    (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K)) :
    ∃ f : MvPolynomial ℕ K →ₗ[K] ClosedSkein region x v z,
      (∀ p q, f (p * q) = mul x v z (f p) (f q)) ∧
      f 1 = ClosedSkein.mk x v z (ClosedLink.empty region) ∧
      ∀ (j : ℕ) (ν : YoungDiagram) (α : K),
        (∀ i, ν.rowLen i = if i = 0 then j + 1 else 0) →
        braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) *
            braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) =
          α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) →
        f (MvPolynomial.X j) = α⁻¹ • closure x v z _
          (braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν)) :=
  Homfly.exists_map_complete s (mul_assoc' (x := x) (v := v) (z := z)) mul_comm' empty_mul
    (closure x v z) hs hz

/-- **Such a map sends the Jacobi–Trudi determinants of `μ`, of every size at least the number of
rows, to the closure of the normalised element of `μ`.** -/
theorem map_jacobiTrudi (hs : Transcendental ℤ (s : K))
    (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K))
    {f : MvPolynomial ℕ K →ₗ[K] ClosedSkein region x v z}
    (hmul : ∀ p q, f (p * q) = mul x v z (f p) (f q))
    (hf1 : f 1 = ClosedSkein.mk x v z (ClosedLink.empty region))
    (hX : ∀ (j : ℕ) (ν : YoungDiagram) (α : K),
      (∀ i, ν.rowLen i = if i = 0 then j + 1 else 0) →
      braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) *
          braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) =
        α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) →
      f (MvPolynomial.X j) = α⁻¹ • closure x v z _
        (braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν)))
    (μ : YoungDiagram) {α : K}
    (hα : braidSkeinClass ((x⁻¹ : Kˣ) : K) z μ.cells.card (aistonMortonSum x s μ) *
          braidSkeinClass ((x⁻¹ : Kˣ) : K) z μ.cells.card (aistonMortonSum x s μ) =
        α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z μ.cells.card (aistonMortonSum x s μ))
    (N : ℕ) (hN : μ.colLen 0 ≤ N) :
    f (Matrix.det (Matrix.of fun i j : Fin N =>
        SymmetricFunction.complete K ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)))) =
      α⁻¹ • closure x v z _
        (braidSkeinClass ((x⁻¹ : Kˣ) : K) z μ.cells.card (aistonMortonSum x s μ)) :=
  Homfly.apply_jacobiTrudi_eq s mul_assoc' mul_comm' empty_mul (closure x v z)
    (closure_one_zero v) (closure_ofBraid_mul_comm v)
    (a := fun j => braidClosure x v z
      ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod)
    (closure_cast_mul_cycle v) hs hz hmul hf1 hX μ hα N hN

end Homfly.Annulus
