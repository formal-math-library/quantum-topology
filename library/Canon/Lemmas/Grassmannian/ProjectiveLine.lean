/-
The second cohomology of the projective line.
-/
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Canon.Lemmas.SingularCohomology.SphereClass
import Canon.Lemmas.SingularCohomology.Zero

/-!
# The projective line has cohomology of degree two

The projector of a point of the projective line is an idempotent Hermitian `2 × 2` matrix of trace
one, so it is given by a point of the two-sphere, continuously in both directions.

## Main results

* `Module.Grassmannian.nontrivial_singularCohomology_two_projectiveLine`: the projective line,
  as the pairs of subspaces of `ℂ²` of codimensions `1` and `0`, has `H²(−; ℚ) ≠ 0`.
-/

open Matrix AlgebraicTopology Metric

namespace Module.Grassmannian

attribute [local instance] Grassmannian.classicalTopology

/-- A whole product of two Grassmannians is Zariski closed. -/
theorem isZariskiClosedPair_univ (n a b : ℕ) : IsZariskiClosedPair
    (Set.univ : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)) :=
  ⟨∅, fun _ _ _ _ _ => by simp⟩

/-- The second rational cohomology of the two-sphere is non-zero. -/
theorem nontrivial_singularCohomology_two_sphere :
    Nontrivial (singularCohomologyB ℚ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℚ 2) := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℚ 2
  refine ⟨⟨x, 0, fun h => ?_⟩⟩
  have : PathConnectedSpace PUnit.{1} := ⟨⟨PUnit.unit⟩, fun _ _ => Joined.refl _⟩
  let β := (singularCohomologyZeroEquivOfPathConnected ℚ PUnit.{1} ℚ).symm 1
  have hβ : β = 0 := hx.unique PUnit.{1} 0 0 β (by simp [h])
  exact one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 hβ)

/-- An idempotent Hermitian matrix of trace one gives a point of the two-sphere. -/
theorem bloch_eq_one {p : Matrix (Fin 2) (Fin 2) ℂ} (hp : p ∈ projectorSet 2 1) :
    (2 * (p 0 1).re) ^ 2 + (2 * (p 0 1).im) ^ 2 + ((p 0 0).re - (p 1 1).re) ^ 2 = 1 := by
  obtain ⟨hsq, hH, htr⟩ := hp
  have h00 := congrArg Complex.re (congrFun (congrFun hsq 0) 0)
  have h10 : p 1 0 = star (p 0 1) := by rw [← congrFun (congrFun hH 1) 0]; rfl
  have him : (p 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp at this
    linarith
  have ht := congrArg Complex.re htr
  simp [Matrix.mul_apply, Fin.sum_univ_two, h10, him] at h00
  simp [Matrix.trace, Fin.sum_univ_two] at ht
  nlinarith

/-- The projective line maps to the two-sphere with a continuous section. -/
theorem exists_section_projectiveLine :
    ∃ (r : C((Set.univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0)),
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (s : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (Set.univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0)))),
      r.comp s = ContinuousMap.id _ := by
  obtain ⟨e, -⟩ := exists_homeomorph_projectors (Pi.basisFun ℂ (Fin 2)) 1
  obtain ⟨e₀, -⟩ := exists_homeomorph_projectors (Pi.basisFun ℂ (Fin 2)) 0
  let v : Matrix (Fin 2) (Fin 2) ℂ → EuclideanSpace ℝ (Fin 3) := fun p =>
    WithLp.toLp 2 ![2 * (p 0 1).re, 2 * (p 0 1).im, (p 0 0).re - (p 1 1).re]
  have hv : Continuous v := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop
  let M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ := fun u =>
    !![⟨(1 + u 2) / 2, 0⟩, ⟨u 0 / 2, u 1 / 2⟩; ⟨u 0 / 2, -(u 1 / 2)⟩, ⟨(1 - u 2) / 2, 0⟩]
  have hM : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, M u.1 ∈ projectorSet 2 1 := by
    rintro ⟨u, hu⟩
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hu
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hu
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | linear_combination hu / 4 | linear_combination -hu / 4 | ring
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [M]
    · apply Complex.ext <;> simp [M, Matrix.trace, Fin.sum_univ_two]
      ring
  have hMc : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => M u.1 :=
    continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp [M] <;>
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (Continuous.prodMk (by fun_prop) (by fun_prop))
  have hW : ∃ p : Matrix (Fin 2) (Fin 2) ℂ, p ∈ projectorSet 2 0 := ⟨0, by simp, by simp, by simp⟩
  refine ⟨⟨fun W => ⟨v (e W.1.1).1, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩,
    ⟨fun u => ⟨(e.symm ⟨_, hM u⟩, e₀.symm ⟨_, hW.choose_spec⟩), trivial⟩, ?_⟩, ?_⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [v, Fin.sum_univ_three] using bloch_eq_one (e W.1.1).2
  · exact (hv.comp (continuous_subtype_val.comp (e.continuous.comp
      (continuous_fst.comp continuous_subtype_val)))).subtype_mk _
  · exact ((e.symm.continuous.comp (hMc.subtype_mk _)).prodMk continuous_const).subtype_mk _
  · ext u i
    fin_cases i <;> simp [v, M] <;> ring

/-- The projective line has non-zero second rational cohomology. -/
theorem nontrivial_singularCohomology_two_projectiveLine :
    Nontrivial (singularCohomologyB ℚ
      (Set.univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0)) ℚ 2) := by
  obtain ⟨r, s, hrs⟩ := exists_section_projectiveLine
  have := nontrivial_singularCohomology_two_sphere
  refine Function.Injective.nontrivial (f := singularCohomologyB.map ℚ ℚ 2 r)
    fun x y h => ?_
  have h' := congrArg (singularCohomologyB.map ℚ ℚ 2 s) h
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hrs,
    singularCohomologyB.map_id] at h'

end Module.Grassmannian
