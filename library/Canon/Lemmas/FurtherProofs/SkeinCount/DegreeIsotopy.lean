/-
The degree of curves while the resolved conifold moves.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Degree
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscClass

/-!
# The degree along a path of embeddings

The degree of curves in the resolved conifold depends on the class of the projective line only, and
this class does not change when the line moves.

## Main result

* `SkeinCount.IsDegree.of_isotopy`: the degree is the same for all times.
-/

open AlgebraicTopology ConifoldTransition JHolomorphic Set Topology

noncomputable section

namespace SkeinCount

variable {X : Type} [TopologicalSpace X]

/-- The degree does not change when the identification with the resolved conifold moves. -/
theorem IsDegree.of_isotopy {e : ℝ → X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hp : IsProperMap fun q : ℝ × X => (q.1, e q.1 q.2))
    (he : ∀ t, IsEmbedding (e t) ∧ range (e t) = resolvedConifold)
    {i : thickening Homfly.Annulus.region → X}
    {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ} {s t : ℝ}
    (h : IsDegree (e s) i d) : IsDegree (e t) i d := by
  obtain ⟨-, -, hi, P, u, hP, hPz, hdP, hu, hc, hdu⟩ := h
  -- the line moves with the embeddings
  have hm (r : ℝ) (z : OnePoint ℂ) : ∃ x, e r x = e s (P z) := by
    rw [← mem_range, (he r).2, ← (he s).2]
    exact mem_range_self _
  choose Q hQ using hm
  have hQc : Continuous fun q : ℝ × OnePoint ℂ => Q q.1 q.2 := by
    have hi : Function.Injective fun q : ℝ × X => (q.1, e q.1 q.2) := by
      rintro ⟨r, x⟩ ⟨r', y⟩ h
      obtain ⟨rfl, h⟩ := Prod.mk.inj h
      exact congrArg (Prod.mk r) ((he r).1.injective h)
    have h1 : Continuous fun q : ℝ × OnePoint ℂ => (q.1, Q q.1 q.2) :=
      (IsClosedEmbedding.of_continuous_injective_isClosedMap hp.continuous hi
        hp.isClosedMap).isInducing.continuous_iff.2 (by
          simp only [Function.comp_def, hQ]
          exact continuous_fst.prodMk ((he s).1.continuous.comp (hP.comp continuous_snd)))
    exact continuous_snd.comp h1
  have h1 : sphereClass (Q s) = sphereClass (Q t) := by
    have h2 := sphereClass_eq_of_homotopy
      (H := fun (r : unitInterval) z => Q (AffineMap.lineMap s t (r : ℝ)) z)
      (hQc.comp (((AffineMap.lineMap_continuous (p := s) (q := t)).comp
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
    simpa using h2
  have h2 : Q s = P := funext fun z => (he s).1.injective (hQ s z)
  refine ⟨(he t).1, (he t).2, hi, Q t, u, hQc.comp (Continuous.prodMk_right t), fun z => ?_, ?_,
    hu, hc, hdu⟩
  · rw [hQ]
    exact hPz z
  · rw [← h1, h2]
    exact hdP

end SkeinCount
