/-
The strata of the punctual Hilbert scheme of a plane curve germ in coordinates.
-/
import Canon.Lemmas.Links2.Proofs.PlaneCurve.GeneratorCount
import Canon.Lemmas.Links2.Proofs.PlaneCurve.IdealPiece

/-!
# Ideals with a given number of generators, in coordinates

The proofs describe the ideals of colength `l` with `k` generators, in the local ring of a plane
curve germ, by the coordinates of their images in a truncation by the power `N` of the maximal
ideal. For `N ≥ l` the set of these coordinates is homeomorphic to the official stratum of the
punctual Hilbert scheme of `l` points.

## Main result

* `Published2.Links.PlaneCurve.exists_homeomorph_generatorStratum`
-/

open Module Topology _root_.PlaneCurve SkeinStructure.Constructible

namespace Published2.Links.PlaneCurve

variable {f : convergentSeries} {N D : ℕ} (B : Basis (Fin D) ℂ (Truncation f N)) (l k : ℕ)

/-- The coordinates of the ideals of colength `l` with `k` generators, in a truncation by the power
`N ≥ l` of the maximal ideal, form a space homeomorphic to the official stratum of ideals with `k`
generators: the point of an ideal goes to the coordinates of that ideal. -/
theorem exists_homeomorph_generatorStratum (hN : l ≤ N) :
    ∃ e : PunctualHilbert.generatorStratum f l k ≃ₜ generatorPiece B l k,
      ∀ P (I : Ideal (LocalRing f)), Module.rank ℂ (LocalRing f ⧸ I) = l →
        truncate f l I = P.1.1.1.toSubmodule → ∃ W : Grassmannian ℂ (Truncation f N) l,
          truncate f N I = W.toSubmodule ∧ (e P).1 = grassmannianCoord B W := by
  obtain ⟨e, he⟩ := exists_homeomorph_nestedHilbertSpace B l hN
  have hemb : IsEmbedding fun P : PunctualHilbert.generatorStratum f l k => (e P.1).1 :=
    IsEmbedding.subtypeVal.comp (e.isEmbedding.comp IsEmbedding.subtypeVal)
  have hr : Set.range (fun P : PunctualHilbert.generatorStratum f l k => (e P.1).1) =
      generatorPiece B l k := by
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨P, rfl⟩
      obtain ⟨p, hp, hP, hk⟩ := (generatorStratum_eq f l k).le P.2
      obtain ⟨W, hW, h⟩ := he P.1 p.1 hp.2.2.1 hP
      exact ⟨W, ⟨p.1, ⟨le_rfl, Ideal.mul_le_right, hp.2.2.1, hp.2.2.1⟩, hW, hk⟩, h.symm⟩
    · rintro ⟨W, ⟨I, hI, hW, hk⟩, rfl⟩
      obtain ⟨e', he'⟩ := exists_nestedPairsEquiv (f := f) (m := 0) (le_refl l)
      have hP := (he' ⟨(I, I), hI⟩).1.symm
      obtain ⟨W', hW', h⟩ := he (e' ⟨(I, I), hI⟩) I hI.2.2.1 hP
      obtain rfl : W' = W := Grassmannian.ext (hW'.symm.trans hW)
      exact ⟨⟨_, (generatorStratum_eq f l k).ge ⟨(I, I), hI, hP, hk⟩⟩, h⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hr), fun P => he P.1⟩

end Published2.Links.PlaneCurve
