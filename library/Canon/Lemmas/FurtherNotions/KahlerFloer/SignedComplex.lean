/-
The Floer complex of compact Lagrangian submanifolds over a commutative ring.
-/
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.ModTwoReduction
import Canon.Lemmas.FurtherNotions.KahlerFloer.Degrees
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Velocity

/-!
# The Floer complex over a ring

In every coherent system of orientations each rigid strip has the sign one or minus one.  So modulo
two the differential with signs is the one without.  Over every commutative ring the differential
raises the degree by one, and over a noetherian ring the cohomology is finitely generated.

## Main results

* `SeidelSmith.HasIndices.signsEveryStrip`, `FurtherNotions.KahlerFloer.signsEveryStrip`
* `FurtherNotions.KahlerFloer.differentialOver_zmod_two`
* `FurtherNotions.KahlerFloer.hasDegree_add_one_of_signedCount_ne_zero`
* `FurtherNotions.KahlerFloer.map_differentialOver_le`
* `FurtherNotions.KahlerFloer.finite_cohomologyOver`
-/

open Set EmbeddedKahler SeidelSmith HeegaardFloer
open KhovanovStudies.SymplecticKhovanov (SignsEveryStrip diskSign_eq_zero)
open scoped Manifold ContDiff

namespace SeidelSmith

/-- **Every rigid strip has a sign**, `1` or `-1`, if the discs have the indices that degrees of the
common points give. -/
theorem HasIndices.signsEveryStrip {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X} {deg : X → ℤ}
    (h : HasIndices J Tα Tβ deg) (o : CoherentOrientation {J} Tα Tβ) : SignsEveryStrip o := by
  rintro x y φ O hO ⟨ψ, hψ, u, hu, hcut⟩
  obtain rfl := FloerAnalysis.Stab.eq_of_mem_unparametrizedModuli hψ hO
  obtain ⟨rfl, hmem⟩ := FloerAnalysis.GLUB.eq_setOf_isTranslate hO hu
  refine diskSign_eq_one_or o rfl hmem hcut fun hxy => ?_
  simpa [hxy] using (h x x.2 y y.2 ψ u hmem).2 1 hcut

end SeidelSmith

namespace FurtherNotions.KahlerFloer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Y L₀ L₁ : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ} {D : FloerData Y η L₀ θ₀ L₁ θ₁}
  (o : CoherentOrientation {D.J} D.firstSet D.secondSet)

/-- **Every rigid strip has a sign**, `1` or `-1`. -/
theorem signsEveryStrip : SignsEveryStrip o :=
  let ⟨_, _, h⟩ := exists_degree D
  h.signsEveryStrip o

/-- **Modulo two** the differential with signs is the one without. -/
theorem differentialOver_zmod_two : D.differentialOver (ZMod 2) o = D.differential :=
  KhovanovStudies.SymplecticKhovanov.differentialOver_zmod_two (signsEveryStrip o)

/-- The cohomology over the field with two elements is the one without signs. -/
theorem nonempty_cohomologyOver_zmod_two (k : ℤ) :
    Nonempty (D.cohomologyOver (ZMod 2) o k ≃ₗ[ZMod 2] D.cohomology k) :=
  KhovanovStudies.SymplecticKhovanov.nonempty_cohomologyOver_zmod_two (signsEveryStrip o) k

variable {o} in
/-- **A signed number that is not zero** leads from a generator to one whose degree is smaller by
one. -/
theorem hasDegree_add_one_of_signedCount_ne_zero {x y : D.Generator} {k : ℤ}
    (hk : D.HasDegree y k) (h : o.signedCount D.J x y (fun _ => True) ≠ 0) :
    D.HasDegree x (k + 1) := by
  refine hasDegree_add_one hk (nonempty_iff_ne_empty.2 fun he => h ?_)
  refine finsum_eq_zero_of_forall_eq_zero fun φ => (if_pos trivial).trans
    (finsum_mem_eq_zero_of_forall_eq_zero fun O _ => diskSign_eq_zero o ?_)
  rw [he]
  exact notMem_empty O

variable (R : Type) [CommRing R]

/-- **The differential over a ring raises the degree by one.** -/
theorem map_differentialOver_le (k : ℤ) :
    (Finsupp.supported R R {x | D.HasDegree x k}).map (D.differentialOver R o) ≤
      Finsupp.supported R R {x | D.HasDegree x (k + 1)} := by
  rw [Submodule.map_le_iff_le_comap, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  have := finite_generator D
  rw [SetLike.mem_coe, Submodule.mem_comap, FloerData.differentialOver,
    Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_support_subset _
      (s := (toFinite _ : (univ : Set D.Generator).Finite).toFinset) (by simp)]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases h : o.signedCount D.J x y (fun _ => True) = 0
  · simp [h]
  · exact Finsupp.single_mem_supported _ _ (hasDegree_add_one_of_signedCount_ne_zero hy h)

/-- **The cohomology over a noetherian ring is finitely generated.** -/
theorem finite_cohomologyOver [IsNoetherianRing R] (k : ℤ) :
    Module.Finite R (D.cohomologyOver R o k) := by
  have := finite_generator D
  exact Module.Finite.quotient R (M := ↥(Finsupp.supported R R {x | D.HasDegree x k} ⊓
    LinearMap.ker (D.differentialOver R o))) _

end FurtherNotions.KahlerFloer
