/-
Words with complex coordinates and prescribed derivatives.
-/
import Canon.Lemmas.FurtherProofs.LaszloVacuum.WordCurves

/-!
# Words with complex coordinates

Finitely many Laurent polynomials in traceless matrices are the logarithmic derivatives of the loop
of one word, at a given word, in the directions of complex coordinates.

## Main definition

* `LaszloHitchin.laurentValue`: the values of a Laurent polynomial in traceless matrices.

## Main result

* `LaszloHitchin.exists_hasDerivAt_loopMatrix`
-/

open LaszloRoute LieAlgebra.SpecialLinear QuantumRep.SUn QuantisationTheory.ThetaGluing
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LaszloHitchin

variable {N : ℕ}

/-- The value at `s` of a Laurent polynomial in traceless matrices. -/
def laurentValue (s : ℂ) : (ℤ →₀ sl (Fin N) ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  Finsupp.lsum ℂ fun n => s ^ n • (sl (Fin N) ℂ).toSubmodule.subtype

/-- The value as a sum. -/
theorem laurentValue_apply (s : ℂ) (X : ℤ →₀ sl (Fin N) ℂ) :
    laurentValue s X = ∑ n ∈ X.support, s ^ n • (X n).1 :=
  rfl

/-- The loop of a word is differentiable in the coefficients. -/
theorem differentiable_loopMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))}
    (hL : ∀ f ∈ L, Differentiable ℂ f.2.2) (s : ℂ) :
    Differentiable ℂ fun x => loopMatrix (wordAt L x) s := by
  induction L with
  | nil => exact differentiable_const _
  | cons f L ih =>
    have h1 : ∀ x, loopMatrix (wordAt (f :: L) x) s =
        (1 + (f.2.2 x * s ^ f.2.1) • Matrix.single f.1.1.1 f.1.1.2 (1 : ℂ)) *
          loopMatrix (wordAt L x) s := fun x => by
      simp [wordAt, loopMatrix, Matrix.smul_single]
    simp only [h1]
    exact ((((hL f List.mem_cons_self).mul_const _).smul_const _).const_add _).mul
      (ih fun f hf => hL f (List.mem_cons_of_mem _ hf))

/-- One Laurent polynomial is the derivative of the loop of a word in a complex coordinate. -/
theorem exists_hasDerivAt_loopMatrix_one (hN : 2 ≤ N) (X : ℤ →₀ sl (Fin N) ℂ) :
    ∃ L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℂ → ℂ)),
      (∀ f ∈ L, ∃ α β, ∀ c, f.2.2 c = α + β * c) ∧
      (∀ s, s ≠ 0 → loopMatrix (wordAt L 0) s = 1) ∧
      ∀ s, s ≠ 0 → HasDerivAt (fun c => loopMatrix (wordAt L c) s) (laurentValue s X) 0 := by
  obtain ⟨u, hu⟩ := LaszloVacuum.exists_hasVelocity (hN := hN) X.support X
  let L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℂ → ℂ)) :=
    u.map fun f => (f.1, f.2.1, fun c => f.2.2 0 + (f.2.2 1 - f.2.2 0) * c)
  have hL : ∀ f ∈ L, ∃ α β, ∀ c, f.2.2 c = α + β * c := fun f hf => by
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    exact ⟨_, _, fun c => rfl⟩
  have hLu : ∀ t : ℝ, wordAt L t = wordAt u t := fun t => by
    rw [wordAt, wordAt, List.map_map]
    refine List.map_congr_left fun f hf => ?_
    obtain ⟨α, β, h⟩ := hu.exists_affine f hf
    simp only [Function.comp_apply, h]
    simp [mul_comm]
  refine ⟨L, hL, fun s hs => ?_, fun s hs => ?_⟩
  · rw [← Complex.ofReal_zero, hLu, hu.loopMatrix_zero s hs]
  · have h1 : Differentiable ℂ fun c => loopMatrix (wordAt L c) s :=
      differentiable_loopMatrix (fun f hf => by
        obtain ⟨α, β, h⟩ := hL f hf
        rw [funext h]
        fun_prop) s
    have h2 := (h1 0).hasDerivAt
    have h3 : HasDerivAt (fun t : ℝ => loopMatrix (wordAt L t) s)
        (deriv (fun c => loopMatrix (wordAt L c) s) 0) 0 :=
      (h2.scomp_of_eq (0 : ℝ) Complex.ofRealCLM.hasDerivAt
        Complex.ofReal_zero.symm).congr_deriv (one_smul ℂ _)
    simp only [hLu] at h3
    have h4 : HasDerivAt (fun t : ℝ => loopMatrix (wordAt u t) s) (laurentValue s X) 0 :=
      hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hu.hasDerivAt_loopMatrix s hs i j
    rwa [h3.unique h4] at h2

/-- **Laurent polynomials as derivatives of loops.**  The word passes at the origin through the loop
of `w`, its coefficients are affine functions of one coordinate each, and the logarithmic derivative
of its loop in the direction of the coordinate `j` is the Laurent polynomial `X j`. -/
theorem exists_hasDerivAt_loopMatrix (hN : 2 ≤ N) {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → ℤ →₀ sl (Fin N) ℂ) (w : List (RootFactor N)) :
    ∃ L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × ((ι → ℂ) → ℂ)),
      (∀ f ∈ L, ∃ α β j, ∀ x, f.2.2 x = α + β * x j) ∧
      (∀ s, s ≠ 0 → loopMatrix (wordAt L 0) s = loopMatrix w s) ∧
      ∀ v s, s ≠ 0 → HasDerivAt (fun τ : ℝ => loopMatrix (wordAt L (τ • v)) s)
        (loopMatrix w s * ∑ j, v j • laurentValue s (X j)) 0 := by
  classical
  choose u hu hu0 hud using fun j => exists_hasDerivAt_loopMatrix_one hN (X j)
  suffices H : ∀ S : Finset ι, ∃ L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × ((ι → ℂ) → ℂ)),
      (∀ f ∈ L, ∃ α β j, ∀ x, f.2.2 x = α + β * x j) ∧
      (∀ s, s ≠ 0 → loopMatrix (wordAt L 0) s = loopMatrix w s) ∧
      ∀ v s, s ≠ 0 → HasDerivAt (fun τ : ℝ => loopMatrix (wordAt L (τ • v)) s)
        (loopMatrix w s * ∑ j ∈ S, v j • laurentValue s (X j)) 0 from H Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨w.map fun f => (f.1, f.2.1, fun _ => f.2.2), fun f hf => ?_, fun s _ => ?_,
      fun v s _ => ?_⟩
    · obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
      exact ⟨f.2.2, 0, Classical.arbitrary ι, fun x => by simp⟩
    · simp [wordAt, Function.comp_def]
    · simpa [wordAt, Function.comp_def] using! hasDerivAt_const (0 : ℝ) (loopMatrix w s)
  | insert j S hj ih =>
    obtain ⟨L, hL, hL0, hLd⟩ := ih
    have happ : ∀ x, wordAt (L ++ (u j).map fun f => (f.1, f.2.1, fun x : ι → ℂ => f.2.2 (x j))) x =
        wordAt L x ++ wordAt (u j) (x j) := fun x => by
      simp [wordAt, Function.comp_def]
    refine ⟨L ++ (u j).map fun f => (f.1, f.2.1, fun x => f.2.2 (x j)), fun f hf => ?_,
      fun s hs => ?_, fun v s hs => ?_⟩
    · rcases List.mem_append.1 hf with hf | hf
      · exact hL f hf
      · obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hf
        obtain ⟨α, β, h⟩ := hu j f hf'
        exact ⟨α, β, j, fun x => h _⟩
    · rw [happ, loopMatrix_append, hL0 s hs, Pi.zero_apply, hu0 j s hs, mul_one]
    · simp only [happ, loopMatrix_append]
      have h1 : HasDerivAt (fun τ : ℝ => (τ • v) j) (v j) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (v j)
      have h2 := (hLd v s hs).mul ((hud j s hs).scomp_of_eq (0 : ℝ) h1 (by simp))
      refine h2.congr_deriv ?_
      simp [hL0 s hs, hu0 j s hs, Finset.sum_insert hj, mul_add, add_comm]

end LaszloHitchin

end
