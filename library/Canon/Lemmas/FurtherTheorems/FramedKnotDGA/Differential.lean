/-
The differential of the framed knot DGA by its values on the generators.
-/
import Canon.FurtherTheorems.FramedKnotDGA

/-!
# The differential of the framed knot DGA by its defining equations

Ng defines the differential of the framed knot DGA of a braid by equations between matrices of
generators and by the signed Leibniz rule.

## Main results

* `FurtherTheorems.FramedKnotDGA.eq_framedDifferential_iff`: the differential is the only linear map
  with these properties.
-/

namespace FurtherTheorems.FramedKnotDGA

open FreeAlgebra KnotContact NgDGA

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The differential of the framed knot DGA of a braid** is the only linear map that satisfies the
signed Leibniz rule and takes the source's values, in matrices: `∂A = 0`, `∂B = (1 - Λ Φ^L) A`,
`∂C = A (1 - Φ^R Λ⁻¹)`, `∂D = B (1 - Φ^R Λ⁻¹) - (1 - Λ Φ^L) C` and `∂(e i) = (B + Λ Φ^L C) i i`. -/
theorem eq_framedDifferential_iff (lam μ : Rˣ) (w : List (Fin (n - 1) × Bool))
    {A B C D Λ Λ' : Matrix (Fin n) (Fin n) (FreeAlgebra R (FramedGenerator (Fin n)))}
    (hA : ∀ i j, A i j = if h : i = j then algebraMap R _ (-1 - μ) else
      if i < j then (μ : R) • ι R (.a ⟨(i, j), h⟩) else ι R (.a ⟨(i, j), h⟩))
    (hB : ∀ i j, B i j = ι R (.b i j)) (hC : ∀ i j, C i j = ι R (.c i j))
    (hD : ∀ i j, D i j = ι R (.d i j))
    (hΛ : Λ = .diagonal fun i => if (i : ℕ) = 0 then algebraMap R _ lam else 1) (hΛ' : Λ * Λ' = 1)
    (d : FreeAlgebra R (FramedGenerator (Fin n)) →ₗ[R] FreeAlgebra R (FramedGenerator (Fin n))) :
    d = framedDifferential n lam μ w ↔
      (∀ k, ∀ x ∈ homog R FramedGenerator.degree k, ∀ y,
        d (x * y) = d x * y + (-1 : R) ^ k • (x * d y)) ∧
      A.map d = 0 ∧ B.map d = (1 - Λ * (ngLeftMatrix R n w).map ofFramedCord) * A ∧
      C.map d = A * (1 - (ngRightMatrix R n w).map ofFramedCord * Λ') ∧
      D.map d = B * (1 - (ngRightMatrix R n w).map ofFramedCord * Λ') -
        (1 - Λ * (ngLeftMatrix R n w).map ofFramedCord) * C ∧
      ∀ i, d (ι R (.e i)) = (B + Λ * (ngLeftMatrix R n w).map ofFramedCord * C) i i := by
  have eA : A = triangleMatrix (μ : R) 1 (-1 - μ) fun p => ι R (.a p) := by
    ext i j
    rw [hA, triangleMatrix]
    split_ifs <;> simp
  have eΛ : Λ = .diagonal fun i => algebraMap R _ (if (i : ℕ) = 0 then lam else 1 : Rˣ) := by
    rw [hΛ]
    congr! 2
    split_ifs <;> simp
  have eΛ' : Λ' = .diagonal fun i => algebraMap R _ (if (i : ℕ) = 0 then lam⁻¹ else 1 : Rˣ) := by
    refine (left_inv_eq_right_inv ?_ hΛ').symm
    rw [eΛ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr! 2
    split_ifs <;> simp [← map_mul]
  obtain rfl : B = fun i j => ι R (.b i j) := funext fun i => funext (hB i)
  obtain rfl : C = fun i j => ι R (.c i j) := funext fun i => funext (hC i)
  obtain rfl : D = fun i j => ι R (.d i j) := funext fun i => funext (hD i)
  have hval : ∀ g, framedDifferential n lam μ w (ι R g) = framedDifferentialGen n lam μ w g :=
    signedDer_ι _ _
  refine ⟨?_, fun ⟨hd, h₁, h₂, h₃, h₄, h₅⟩ => ?_⟩
  · rintro rfl
    refine ⟨fun k x hx y => ?_, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_,
      Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_, fun i => ?_⟩
    · rw [framedDifferential, signedDer_mul_of_mem hx, add_comm]
    · rw [Matrix.map_apply, hA]
      split_ifs
      · exact signedDer_algebraMap ..
      · rw [map_smul, hval]
        exact smul_zero _
      · exact hval _
    · exact (hval _).trans (by rw [framedDifferentialGen, ← eA, ← eΛ])
    · exact (hval _).trans (by rw [framedDifferentialGen, ← eA, ← eΛ'])
    · exact (hval _).trans (by rw [framedDifferentialGen, ← eΛ, ← eΛ'])
    · exact (hval _).trans (by rw [framedDifferentialGen, ← eΛ])
  · have h1 : d 1 = 0 := by simpa using hd 0 1 one_mem_homog 1
    have hgen : ∀ g, d (ι R g) = framedDifferential n lam μ w (ι R g) := fun g => by
      rw [hval]
      cases g with
      | a p =>
        have h := congrFun (congrFun h₁ p.1.1) p.1.2
        rw [Matrix.map_apply, hA, dif_neg p.2] at h
        split_ifs at h
        · exact (μ.isUnit.smul_eq_zero).1 ((map_smul d _ _).symm.trans h)
        · exact h
      | b i j => rw [framedDifferentialGen, ← eA, ← eΛ]; exact congrFun (congrFun h₂ i) j
      | c i j => rw [framedDifferentialGen, ← eA, ← eΛ']; exact congrFun (congrFun h₃ i) j
      | d i j => rw [framedDifferentialGen, ← eΛ, ← eΛ']; exact congrFun (congrFun h₄ i) j
      | e i => rw [framedDifferentialGen, ← eΛ]; exact h₅ i
    have key : ∀ a x, d x = framedDifferential n lam μ w x →
        d (a * x) = framedDifferential n lam μ w (a * x) := fun a => by
      induction a using FreeAlgebra.induction with
      | grade0 r =>
        intro x hx
        rw [← Algebra.smul_def, map_smul, map_smul, hx]
      | grade1 g =>
        intro x hx
        rw [hd _ _ (ι_mem_homog _ g), hgen, hx, framedDifferential,
          signedDer_mul_of_mem (ι_mem_homog _ g), add_comm]
      | mul a b ha hb =>
        intro x hx
        rw [mul_assoc]
        exact ha _ (hb x hx)
      | add a b ha hb =>
        intro x hx
        rw [add_mul, map_add, map_add, ha x hx, hb x hx]
    refine LinearMap.ext fun a => ?_
    have h := key a 1 (h1.trans (by
      rw [← map_one (algebraMap R _), framedDifferential, signedDer_algebraMap]))
    rwa [mul_one] at h

end FurtherTheorems.FramedKnotDGA
