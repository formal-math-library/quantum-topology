/-
The strips of a resolution over the origin, with dots.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.SectionDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.VertexComplex
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Origin

/-!
# The strips of a resolution over the origin, with dots

The strips between a submanifold with lines and a resolution lie over the origin.  So the Floer
cohomology with the dots of conditions on the first factor is that of the submanifolds over the
origin.

## Main results

* `SymplecticKhovanov.IsTrace.hasDots`: the cohomology with dots.
-/

open Set Metric HeegaardFloer EmbeddedKahler SeidelSmith FloerAnalysis MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : M → E} {K T : Set E} {L : (Fin N → Bool) → Set E} {V : Set (PlaneSpace E N)} {r s : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- **The cohomology with dots over the origin** is that of the resolution. -/
theorem IsTrace.hasDots (h : IsTrace d K L V r) (hsc : 0 < s)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : IsRegularFor J (ι ⁻¹' T) (ι ⁻¹' K))
    (hfin : ∀ x ∈ ι ⁻¹' T ∩ ι ⁻¹' K, ∀ y ∈ ι ⁻¹' T ∩ ι ⁻¹' K,
      (rigidStrips J (ι ⁻¹' T) (ι ⁻¹' K) x y).Finite) {P : Fin m → PointCondition d M}
    (hP : ∀ i, ∀ᵐ c : ℂ, ∀ x ∈ ι ⁻¹' T ∩ ι ⁻¹' K, ∀ y ∈ ι ⁻¹' T ∩ ι ⁻¹' K,
      ((P i).rigidMembers J (ι ⁻¹' T) (ι ⁻¹' K) c x y).Finite) {F : Type} [Field F] {deg : M → ℤ}
    {U : DottedSpace F} (hU : HasDots F J (ι ⁻¹' T) (ι ⁻¹' K) deg P U)
    (hne : Nonempty (CoherentOrientation {withPlanes N J} ((ι ⁻¹' T) ×ˢ antidiagonal N)
      (planesEmbedding s N ι ⁻¹' V))) :
    HasDots F (withPlanes N J) ((ι ⁻¹' T) ×ˢ antidiagonal N) (planesEmbedding s N ι ⁻¹' V)
      (fun p => deg p.1 + N) (fun i => (P i).overPlanes N) (U.shift N) := by
  have hA := (isSheared_withPlanes hJ (∅ : Set (M × (Fin N → ℂ)))).isAlmostComplexPath
  have hc := h.isCrossedSection (ι := ι) (T := T) hsc J
  refine hU.of_sameComplex hne fun o => ?_
  obtain ⟨o', ho⟩ := hc.exists_isRestriction (mem_singleton _) hA o
  exact ⟨o', ho.sameComplex (mem_singleton _) hA hJ (fun _ _ h => congrArg Prod.fst h) hr
    (fun x hx => h.exists_eq hsc hx) (fun x hx y hy => h.finite_rigidStrips hsc hJ hr hfin hx hy)
    (fun x hx y hy u hu => h.exists_isDiscBetween hsc hJ hu)
    (fun x y φ r hr hl => isLinearization_crossedRep_origin hJ hr hl) F
    (P := fun i => (P i).overPlanes N) hP (deg := fun p => deg p.1 + N) (deg' := deg)
    fun _ _ => rfl⟩

end SymplecticKhovanov
