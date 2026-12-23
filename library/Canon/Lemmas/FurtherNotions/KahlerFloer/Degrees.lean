/-
The degrees of the generators of a Floer complex of Lagrangian submanifolds.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Unique
import Canon.Lemmas.FurtherNotions.KahlerFloer.Finiteness

/-!
# Degrees in the Floer complex

Every generator has one degree, a rigid strip leads from a generator to one whose degree is smaller
by one, and so the differential raises the degree by one.

## Main results

* `FurtherNotions.KahlerFloer.existsUnique_hasDegree`
* `FurtherNotions.KahlerFloer.hasDegree_add_one`
* `FurtherNotions.KahlerFloer.map_differential_le`
-/

open Set EmbeddedKahler SeidelSmith
open FurtherTheory.SymplecticKhovanov (hasMaslovDegree_unique)
open scoped Manifold

namespace FurtherNotions.KahlerFloer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Y L₀ L₁ : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ} (D : FloerData Y η L₀ θ₀ L₁ θ₁)

/-- The degrees of the generators are the values of a function, whose differences are the indices of
the discs. -/
theorem exists_degree : ∃ deg : D.M → ℤ,
    (∀ (x : D.Generator) (k : ℤ), D.HasDegree x k ↔ deg x.1 = k) ∧
      HasIndices D.J D.firstSet D.secondSet deg := by
  have := D.finiteDimensional
  obtain ⟨hc, θ, hθ, hg⟩ := exists_isGradedLagrangian D
  have h₀ := D.isGradedLagrangian_fst
  have hη := D.isVolumeFormOn
  rw [← D.range_eq] at h₀ hη
  obtain ⟨deg, hdeg⟩ := exists_maslovDegree D.isKahlerEmbedding h₀ hθ D.isRegularPath.2.1
  refine ⟨deg, fun x k => ?_,
    hasIndices_of_isRegularPath D.isKahlerEmbedding hη h₀ hθ D.isRegularPath hdeg⟩
  have hx := hdeg x.1 x.2
  rw [D.range_eq] at hx
  constructor
  · rintro ⟨y, hy, hyx, h⟩
    rw [← hg y hy, hyx] at h
    exact hasMaslovDegree_unique hx h
  · rintro rfl
    obtain ⟨y, hy, hyx⟩ := x.2.2
    refine ⟨y, hy, hyx, ?_⟩
    rw [← hg y hy, hyx]
    exact hx

/-- **Every generator has exactly one degree.** -/
theorem existsUnique_hasDegree (x : D.Generator) : ∃! k, D.HasDegree x k := by
  obtain ⟨deg, h, -⟩ := exists_degree D
  exact ⟨deg x.1, (h x _).2 rfl, fun k hk => ((h x k).1 hk).symm⟩

variable {D}

/-- **A rigid strip lowers the degree by one** from its end at `-∞` to the one at `+∞`. -/
theorem hasDegree_add_one {x y : D.Generator} {k : ℤ} (hk : D.HasDegree y k)
    (h : (rigidStrips D.J D.firstSet D.secondSet x.1 y.1).Nonempty) : D.HasDegree x (k + 1) := by
  obtain ⟨deg, hdeg, hi⟩ := exists_degree D
  obtain ⟨O, hO⟩ := h
  rw [hi.rigidStrips_eq D.isRegularPath.1.1 x.2 y.2] at hO
  have h1 := (hdeg y k).1 hk
  have h2 := hO.1
  exact (hdeg x _).2 (by omega)

variable (D)

/-- **The differential raises the degree by one.** -/
theorem map_differential_le (k : ℤ) :
    (Finsupp.supported (ZMod 2) (ZMod 2) {x | D.HasDegree x k}).map D.differential ≤
      Finsupp.supported (ZMod 2) (ZMod 2) {x | D.HasDegree x (k + 1)} := by
  rw [Submodule.map_le_iff_le_comap, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  have := finite_generator D
  rw [SetLike.mem_coe, Submodule.mem_comap, FloerData.differential,
    Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_support_subset _
      (s := (toFinite _ : (univ : Set D.Generator).Finite).toFinset) (by simp)]
  refine Submodule.sum_mem _ fun x _ => ?_
  obtain h | h := eq_empty_or_nonempty (rigidStrips D.J D.firstSet D.secondSet x.1 y.1)
  · simp [h]
  · exact Finsupp.single_mem_supported _ _ (hasDegree_add_one hy h)

end FurtherNotions.KahlerFloer
